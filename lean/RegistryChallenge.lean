-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Four-dimensional crystallization holds for steep forces: the compared theorems

This file imports Mathlib only. It repeats the definitions of `Defs.lean` that the theorems use, and then states the main theorems of the paper
with open proofs. The library proves all of them.

Two theorems of others enter, and only as the hypotheses `LiLocalCount` and `BorodachovHardinSaff`. Their exact statements stand below.
`LiLocalCount` is a hypothesis of the seven main theorems, `BorodachovHardinSaff` of Theorem 1.4 (2) only. Lemma 1.1 uses neither.
Numbers in parentheses are the equations of the paper.
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter

/-- Euclidean space `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- (1.1) The root lattice `D₄ = {z ∈ ℤ⁴ : z₁ + z₂ + z₃ + z₄ ≡ 0 (mod 2)}`. -/
def D4 : Set E4 := {x | ∃ z : Fin 4 → ℤ, (∀ i, x i = z i) ∧ Even (∑ i, z i)}

/-- (1.2) The packing-scale lattice `H = 2ℤ⁴ ∪ ((1,1,1,1) + 2ℤ⁴)`. -/
def H : Set E4 :=
  {x | ∃ z : Fin 4 → ℤ, ∀ i, x i = 2 * z i} ∪ {x | ∃ z : Fin 4 → ℤ, ∀ i, x i = 1 + 2 * z i}

/-- The nonzero vectors of `H`. -/
def Hnz : Set E4 := {v | v ∈ H ∧ v ≠ 0}

/-- The vectors of `H` of length at least `√8`, the shells `l ≥ √8` of (1.7). -/
def Hfar : Set E4 := {v | v ∈ H ∧ 8 ≤ ‖v‖ ^ 2}

/-- (1.4) The ideal ordered per-particle energy `E_* = ∑_{v ∈ H ∖ 0} V(|v|)`, for a convergent series
(otherwise Lean's value is 0). -/
def Estar (V : ℝ → ℝ) : ℝ := ∑' v : Hnz, V ‖(v : E4)‖

/-- (1.4) The first-shell force `D = -V'(2)`, for `V` differentiable at `2`. -/
def Dforce (V : ℝ → ℝ) : ℝ := -deriv V 2

/-- (1.4) The equilibrium pressure `P = -(1/32) ∑_{v ∈ H ∖ 0} |v| V'(|v|)`, for a convergent series
(otherwise Lean's value is 0). -/
def Ppress (V : ℝ → ℝ) : ℝ := -(1 / 32) * ∑' v : Hnz, ‖(v : E4)‖ * deriv V ‖(v : E4)‖

/-- (1.7) `Ξ(V) = D⁻¹ ∑_{l ∈ L_H, l ≥ √8} n_l l¹² (V(l) + |V'(l)|)`, with the sum over shells
written as the same sum over the vectors `v ∈ H` with `|v| ≥ √8`, for a convergent series and `D > 0`. -/
def Xi (V : ℝ → ℝ) : ℝ :=
  (Dforce V)⁻¹ * ∑' v : Hfar, ‖(v : E4)‖ ^ 12 * (V ‖(v : E4)‖ + |deriv V ‖(v : E4)‖|)

/-- The steep repulsive class `𝒱(η, u₀, K, δ₀)` of Section 1.1: `V ∈ C²((0,∞), (0,∞))`,
`V' < 0` on `(0,∞)`, `V` convex on `[2,∞)`, the series defining `E_*` and `P` converge
absolutely, and (1.5), (1.6), (1.7) hold. The convergence of the series in `Ξ(V)` is part of
(1.7). The constraints on the tuple `(η, u₀, K, δ₀)` stand in the statements. -/
structure SteepClass (η u0 K δ0 : ℝ) (V : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 2 V (Set.Ioi 0)
  pos : ∀ r : ℝ, 0 < r → 0 < V r
  deriv_neg : ∀ r : ℝ, 0 < r → deriv V r < 0
  convexOn : ConvexOn ℝ (Set.Ici 2) V
  summable : Summable fun v : Hnz => V ‖(v : E4)‖ + ‖(v : E4)‖ * |deriv V ‖(v : E4)‖|
  tail_summable :
    Summable fun v : Hfar => ‖(v : E4)‖ ^ 12 * (V ‖(v : E4)‖ + |deriv V ‖(v : E4)‖|)
  prune : Estar V + 8 * Ppress V + Dforce V ≤ 2 * V (2 / (1 + η))
  quad : ∀ u : ℝ, |u| ≤ u0 → V 2 - Dforce V * u + K * Dforce V * u ^ 2 ≤ V (2 + u)
  core : Estar V ≤ δ0 * Dforce V
  tail : Xi V ≤ δ0

/-- The ordered pair energy `∑_{x ≠ y ∈ X} V(|x - y|)` of a finite set `X`. -/
def pairEnergy (V : ℝ → ℝ) (X : Finset E4) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ X.erase x, V ‖x - y‖

/-- The volume `|⋃_{x ∈ X} B_{√2}(x)|` of the union of the open balls of radius `√2`. -/
def unionVolume (X : Finset E4) : ℝ :=
  (volume (⋃ x ∈ X, Metric.ball x (√2))).toReal

/-- The left side of (1.10) without its coercive term on the right:
`∑_{x ≠ y} V(|x - y|) + P (|⋃_{x ∈ X} B_{√2}(x)| - 8|X|)`. -/
def pressureLHS (V : ℝ → ℝ) (X : Finset E4) : ℝ :=
  pairEnergy V X + Ppress V * (unionVolume X - 8 * X.card)

/-- A finite set `Z ⊆ X` is `d`-separated in `X` and maximal for that property (Section 1.2, item
(1) and Lemma 2.1). -/
def MaximalSeparated (d : ℝ) (X Z : Finset E4) : Prop :=
  Z ⊆ X ∧ (∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → d ≤ ‖z - z'‖) ∧
    ∀ x ∈ X, x ∉ Z → ∃ z ∈ Z, ‖x - z‖ < d

/-- The Epstein zeta function `ζ_{D₄}(s) = ∑_{v ∈ D₄ ∖ 0} |v|^{-s}` for `s > 4`, where the series converges. -/
def zetaD4 (s : ℝ) : ℝ := ∑' v : {v : E4 // v ∈ D4 ∧ v ≠ 0}, ‖(v : E4)‖ ^ (-s)

/-- The unit cube `[0,1]⁴`. -/
def unitCube : Set E4 := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- (1.12) The minimal `N`-point Riesz `s`-energy `ℰ_s(A; N)` of a set `A ⊆ ℝ⁴` with at least `N` points: the infimum over its
`N`-point subsets. -/
def minRiesz (s : ℝ) (A : Set E4) (N : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ ω : Finset E4, (ω : Set E4) ⊆ A ∧ ω.card = N ∧
    e = pairEnergy (fun r => r ^ (-s)) ω}

/-- (1.17) The lattice sums `A_t = ∑_{v ∈ H ∖ 0} (2/|v|)^t` for `t > 4`, where the series converges. -/
def Asum (t : ℝ) : ℝ := ∑' v : Hnz, (2 / ‖(v : E4)‖) ^ t

/-- (1.17) The Lennard–Jones potential `U_s(r) = r^{-2s} - 2 r^{-s}` for `r > 0`. -/
def ljPot (s : ℝ) (r : ℝ) : ℝ := r ^ (-2 * s) - 2 * r ^ (-s)

/-- (1.17) `λ_s = (1/2) (A_{2s} / A_s)^{1/s}` for `s > 4`. -/
def ljScale (s : ℝ) : ℝ := (1 / 2) * (Asum (2 * s) / Asum s) ^ (1 / s)

/-- (1.17) `e_s = -A_s² / A_{2s}` for `s > 4`. -/
def ljEnergy (s : ℝ) : ℝ := -(Asum s ^ 2 / Asum (2 * s))

/-- (1.18) The minimal free-boundary `N`-particle Lennard–Jones energy. -/
def ljMin (s : ℝ) (N : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ X : Finset E4, X.card = N ∧ e = pairEnergy (ljPot s) X}

/-- The number `#(Λ ∩ B_ℛ(0))` of points of `Λ` in the open ball of radius `ℛ`, in `ℝ≥0∞`. -/
def ballCount (Λ : Set E4) (ρ : ℝ) : ENNReal := (Λ ∩ Metric.ball 0 ρ).encard

/-- The lower density `liminf_{ℛ→∞} |B_ℛ(0)|⁻¹ #(Λ ∩ B_ℛ(0))`, valued in `[0, ∞]`. -/
def lowerDensity (Λ : Set E4) : ENNReal :=
  liminf (fun ρ : ℝ => ballCount Λ ρ / volume (Metric.ball (0 : E4) ρ)) atTop

/-- The upper density `limsup_{ℛ→∞} |B_ℛ(0)|⁻¹ #(Λ ∩ B_ℛ(0))`, valued in `[0, ∞]`. -/
def upperDensity (Λ : Set E4) : ENNReal :=
  limsup (fun ρ : ℝ => ballCount Λ ρ / volume (Metric.ball (0 : E4) ρ)) atTop

/-- The ordered pair energy per particle of `Λ ∩ B_ℛ(0)` for a nonnegative potential, in `[0, ∞]`,
if the ball holds finitely many points (zero when it holds none). -/
def ballEnergy (V : ℝ → ℝ) (Λ : Set E4) (ρ : ℝ) : ENNReal :=
  (ballCount Λ ρ)⁻¹ *
    ∑' p : {p : E4 × E4 // p.1 ∈ Λ ∩ Metric.ball 0 ρ ∧ p.2 ∈ Λ ∩ Metric.ball 0 ρ ∧ p.1 ≠ p.2},
      ENNReal.ofReal (V ‖(p : E4 × E4).1 - (p : E4 × E4).2‖)

/-- (1.11) The lower limiting per-particle ordered energy `E̲_V(Λ)`, valued in `[0, ∞]`, for `V ≥ 0` and a locally
finite set `Λ`. -/
def lowerEnergy (V : ℝ → ℝ) (Λ : Set E4) : ENNReal := liminf (fun ρ : ℝ => ballEnergy V Λ ρ) atTop

/-- (1.11) The upper limiting per-particle ordered energy `Ē_V(Λ)`, valued in `[0, ∞]`, for `V ≥ 0` and a locally
finite set `Λ`. -/
def upperEnergy (V : ℝ → ℝ) (Λ : Set E4) : ENNReal := limsup (fun ρ : ℝ => ballEnergy V Λ ρ) atTop

/-- `Λ` is locally finite: every ball meets it in finitely many points. -/
def LocallyFiniteSet (Λ : Set E4) : Prop := ∀ ρ : ℝ, (Λ ∩ Metric.ball 0 ρ).Finite

section Main

open scoped ENNReal Classical

/-! ## The cubic count and Li's local count -/

/-- (1.8) The cubic weight `w(d) = ((√8 - d)₊ / (√8 - 2))³`. -/
def cubicWeight (d : ℝ) : ℝ := (max 0 (√8 - d) / (√8 - 2)) ^ 3

/-- The centers of a packing of unit balls: distinct points have distance at least `2`. -/
def IsPacking (X : Set E4) : Prop := X.Pairwise fun x y => 2 ≤ dist x y

/-- The cubic count `B_X(p) = ∑_{q ∈ X ∖ p} w(|p - q|)`. In a packing `X` only the finitely many points at distance less
than `√8` contribute. -/
def cubicCount (X : Set E4) (p : E4) : ℝ :=
  ∑' q : E4, if q ∈ X ∧ q ≠ p then cubicWeight (dist q p) else 0

/-- The positive support of the cubic count at `p`: the points of `X ∖ p` at distance less than `√8`. -/
def closeNeighbors (X : Set E4) (p : E4) : Set E4 := {q | q ∈ X ∧ q ≠ p ∧ dist q p < √8}

/-- `S` is a regular 24-cell of radius two about `p`: it has 24 points at distance `2` from `p`, and in a
suitable orthonormal frame the displacements are the vectors of length two of `√2 D₄`. -/
def IsRegular24Cell (S : Set E4) (p : E4) : Prop :=
  S.ncard = 24 ∧ (∀ q ∈ S, dist q p = 2) ∧
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, ∀ v : E4, ‖v‖ = 2 → ((∃ q ∈ S, q - p = U v) ↔ ∃ z ∈ D4, v = √2 • z)

/-- **Theorem of Li** (*The sphere packing problem in dimension 4*, hexagon:2612.02146, version 2, Proposition 2.1):
in a packing the cubic count at every center is at most `24`, with equality exactly if the positive
support is a regular 24-cell of radius two about the center. Li proves it in Lean as `proposition_2_1` in
https://github.com/Felpix-Studios/sphere-packing, commit 7c17998e. -/
def LiLocalCount : Prop :=
  ∀ X : Set E4, IsPacking X → ∀ p ∈ X,
    cubicCount X p ≤ 24 ∧ (cubicCount X p = 24 ↔ IsRegular24Cell (closeNeighbors X p) p)

/-! ## The quantities of Theorem 1.2 -/

/-- (1.8) The deficit `w_p = 24 - B_Y(p)` of the scaled packing `Y = (1 + η) Z` at the site of `z ∈ Z`, for `η > 0` and a set
`Z` with distances at least `2/(1 + η)`. -/
def deficit (η : ℝ) (Z : Finset E4) (z : E4) : ℝ :=
  24 - ∑ q ∈ Z.erase z, cubicWeight ((1 + η) * ‖q - z‖)

/-- The defective sites `D_τ`, as a subset of `Z`: the sites with deficit at least `τ`. -/
def defectSites (η τ : ℝ) (Z : Finset E4) : Finset E4 := Z.filter fun z => τ ≤ deficit η Z z

/-- (3.14) The interface neighborhood `I_j`, as a subset of `Z`: the sites whose distance in `Y = (1 + η) Z`
from a defective site is at most `j L`, for `η > 0`. -/
def interfaceSites (η τ L : ℝ) (j : ℕ) (Z : Finset E4) : Finset E4 :=
  Z.filter fun z => ∃ d ∈ defectSites η τ Z, (1 + η) * ‖z - d‖ ≤ j * L

/-- The contact neighbors of `z` in `Z`: the points whose distance from `z` in `Y = (1 + η) Z` is less than
`2.2` (Lemma 2.3), for `η > 0`. -/
def contactNeighbors (η : ℝ) (Z : Finset E4) (z : E4) : Finset E4 :=
  (Z.erase z).filter fun q => (1 + η) * ‖q - z‖ < 11 / 5

/-- (1.9) The squared contact strain `Q = ∑_{p ∈ G} ∑_{q} (|q - p| - 2)²` over the contact neighbors `q` of the
sites `p` of the crystalline core `G`. -/
def contactStrain (η : ℝ) (Z G : Finset E4) : ℝ :=
  ∑ p ∈ G, ∑ q ∈ contactNeighbors η Z p, (‖q - p‖ - 2) ^ 2

/-- (1.10) for one potential, one finite set `X`, a subset `Z` and an interface `I ⊆ Z`, with `m = |X ∖ Z|`,
`b = |D_τ|` and `Q` the squared contact strain on `Z ∖ I`:
`∑_{x ≠ y} V(|x - y|) + P (|⋃ B_{√2}(x)| - 8 |X|) ≥ |X| E_* + c D (m + b + Q)`. -/
def PressureInequality (η τ c : ℝ) (V : ℝ → ℝ) (X Z I : Finset E4) : Prop :=
  X.card * Estar V + c * Dforce V * ((X \ Z).card + (defectSites η τ Z).card + contactStrain η Z (Z \ I)) ≤
    pressureLHS V X

/-- The statement of Theorem 1.2 for given constants. For every finite `X` and every maximal subset `Z ⊆ X` with
distances at least `2/(1 + η)` there is a layer `2 ≤ j ≤ J`, which depends on `X` and `Z` only, such that the
interface `I = I_j` has at most `(J L + 1)⁴ b` sites, every site of the core `Z ∖ I` has exactly `24` contact
neighbors and no other point of `Z` nearer than `5/2`, and (1.10) holds for every `V` in `𝒱(η, (4K)⁻¹, K, δ₀)`. -/
def CoercivePressure (L K τ : ℝ) (J : ℕ) (η δ0 c : ℝ) : Prop :=
  ∀ X Z : Finset E4, MaximalSeparated (2 / (1 + η)) X Z → ∃ j : ℕ, 2 ≤ j ∧ j ≤ J ∧
    ((interfaceSites η τ L j Z).card : ℝ) ≤ (J * L + 1) ^ 4 * (defectSites η τ Z).card ∧
    (∀ p ∈ Z \ interfaceSites η τ L j Z, (contactNeighbors η Z p).card = 24 ∧
      ∀ q ∈ Z, q ≠ p → q ∉ contactNeighbors η Z p → 5 / 2 ≤ ‖q - p‖) ∧
    ∀ V : ℝ → ℝ, SteepClass η (1 / (4 * K)) K δ0 V → PressureInequality η τ c V X Z (interfaceSites η τ L j Z)

/-! ## Periodic sets -/

/-- `Λ` is the periodic set `Γ₀ + F` of the full-rank lattice `Γ₀ = ℤ b₁ + ⋯ + ℤ b₄` and the nonempty finite set
`F` of representatives, which are distinct modulo `Γ₀`. -/
structure IsPeriodicWith (Λ : Set E4) (b : Module.Basis (Fin 4) ℝ E4) (F : Finset E4) : Prop where
  nonempty : F.Nonempty
  distinct : ∀ a ∈ F, ∀ a' ∈ F, a - a' ∈ Submodule.span ℤ (Set.range b) → a = a'
  eq : Λ = {x | ∃ a ∈ F, x - a ∈ Submodule.span ℤ (Set.range b)}

/-- `Λ` is periodic: a finite nonempty union of translates of a full-rank lattice. -/
def IsPeriodicSet (Λ : Set E4) : Prop := ∃ b F, IsPeriodicWith Λ b F

/-- (6.3) The ordered energy per particle of a periodic set with representatives `F`:
`|F|⁻¹ ∑_{a ∈ F} ∑_{y ∈ Λ ∖ a} U(|y - a|)`, for nonempty `F` and convergent series. -/
def periodEnergy (U : ℝ → ℝ) (Λ : Set E4) (F : Finset E4) : ℝ :=
  (F.card : ℝ)⁻¹ * ∑ a ∈ F, ∑' y : {y : E4 // y ∈ Λ ∧ y ≠ a}, U ‖(y : E4) - a‖

/-! ## Stationary point processes -/

/-- The number of points of `Λ` in `B`. -/
def pointCount (Λ B : Set E4) : ℕ∞ := (Λ ∩ B).encard

/-- `Φ` is a translation-invariant simple point process in `ℝ⁴`: a random locally finite set, whose
numbers of points in Borel sets are random variables, and the joint law of finitely many of them does
not change under translations. A set has no multiple points, this is the word "simple". The theorems use it for a
probability measure `μ`. -/
structure IsStationaryProcess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Φ : Ω → Set E4) : Prop where
  locallyFinite : ∀ ω, LocallyFiniteSet (Φ ω)
  measurable_count : ∀ B : Set E4, MeasurableSet B → Measurable fun ω => pointCount (Φ ω) B
  stationary : ∀ (t : E4) (n : ℕ) (B : Fin n → Set E4), (∀ i, MeasurableSet (B i)) →
    μ.map (fun ω i => pointCount ((fun x => x + t) '' Φ ω) (B i)) = μ.map (fun ω i => pointCount (Φ ω) (B i))

/-- The half-open unit cube `[0,1)⁴`. -/
def unitCell : Set E4 := {x | ∀ i, 0 ≤ x i ∧ x i < 1}

/-- The intensity of a stationary process: the expected number of points in the cube `[0,1)⁴`. -/
def intensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Φ : Ω → Set E4) : ℝ≥0∞ :=
  ∫⁻ ω, (pointCount (Φ ω) unitCell : ℝ≥0∞) ∂μ

/-- (6.6), (6.7) The Palm energy `𝔼₀[∑_{x ∈ Φ ∖ 0} V(|x|)]` of a stationary process: the expected value of
`∑_{x ∈ Φ ∩ [0,1)⁴} ∑_{y ∈ Φ ∖ x} V(|y - x|)`, divided by the intensity, for `V ≥ 0` and a positive finite intensity. -/
def palmEnergy {Ω : Type*} [MeasurableSpace Ω] (V : ℝ → ℝ) (μ : Measure Ω) (Φ : Ω → Set E4) : ℝ≥0∞ :=
  (∫⁻ ω, ∑' x : {x : E4 // x ∈ Φ ω ∩ unitCell}, ∑' y : {y : E4 // y ∈ Φ ω ∧ y ≠ x},
    ENNReal.ofReal (V ‖(y : E4) - x‖) ∂μ) / intensity μ Φ

/-! ## Riesz energies on rectifiable sets, and the theorem of Borodachov, Hardin and Saff -/

/-- `ℝ^n`. -/
abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A compact 4-rectifiable set in `ℝ^n`: compact, and the image of a bounded subset of `ℝ⁴` under a
Lipschitz map. -/
def IsCompactRectifiable {n : ℕ} (A : Set (En n)) : Prop :=
  IsCompact A ∧ ∃ (T : Set E4) (φ : E4 → En n) (κ : NNReal), Bornology.IsBounded T ∧
    LipschitzOnWith κ φ T ∧ A = φ '' T

/-- A symmetric CPD-weight `w : A × A → [0, ∞]`: continuous on `A × A` at almost every point of the diagonal,
bounded below by a positive constant near the diagonal, and bounded on closed sets off the diagonal.
Here `μHE[4]` is the Hausdorff measure with `ℋ⁴([0,1]⁴) = 1`. -/
structure IsCPDWeight {n : ℕ} (A : Set (En n)) (w : En n → En n → ℝ≥0∞) : Prop where
  symm : ∀ x ∈ A, ∀ y ∈ A, w x y = w y x
  continuous_diag : ∀ᵐ x ∂(Measure.euclideanHausdorffMeasure 4).restrict A,
    ContinuousWithinAt (fun q : En n × En n => w q.1 q.2) (A ×ˢ A) (x, x)
  pos_near_diag : ∃ G : Set (En n × En n), IsOpen G ∧ (∀ x ∈ A, (x, x) ∈ G) ∧
    ∃ κ : ℝ≥0∞, 0 < κ ∧ ∀ q ∈ G ∩ A ×ˢ A, κ ≤ w q.1 q.2
  bounded_off_diag : ∀ B : Set (En n × En n), IsClosed B → B ⊆ A ×ˢ A → (∀ x : En n, (x, x) ∉ B) →
    ∃ κ : ℝ≥0∞, κ < ⊤ ∧ ∀ q ∈ B, w q.1 q.2 ≤ κ

/-- The minimal weighted `N`-point Riesz energy `ℰ_s^w(A; N) = inf ∑_{x ≠ y} w(x, y) |x - y|^{-s}`. -/
def minWeightedRiesz {n : ℕ} (s : ℝ) (w : En n → En n → ℝ≥0∞) (A : Set (En n)) (N : ℕ) : ℝ≥0∞ :=
  ⨅ (ω : Finset (En n)) (_ : (ω : Set (En n)) ⊆ A ∧ ω.card = N),
    ∑ x ∈ ω, ∑ y ∈ ω.erase x, w x y * ENNReal.ofReal (‖x - y‖ ^ (-s))

/-- The weighted Hausdorff measure `∫_A w(x, x)^{-4/s} dℋ⁴(x)`. -/
def weightedHausdorff {n : ℕ} (s : ℝ) (w : En n → En n → ℝ≥0∞) (A : Set (En n)) : ℝ≥0∞ :=
  ∫⁻ x in A, (w x x) ^ (-4 / s) ∂(Measure.euclideanHausdorffMeasure 4)

/-- **Theorem of Borodachov, Hardin and Saff** (Trans. Amer. Math. Soc. 360 (2008), Theorem 2, equation
(14), for `d = 4`): for `s > 4` there is one constant `C_{s,4} > 0` such that
`ℰ_s^w(A; N) / N^{1+s/4} → C_{s,4} / (∫_A w(x,x)^{-4/s} dℋ⁴)^{s/4}` for every compact 4-rectifiable set `A` in every
`ℝ^n`, `n ≥ 4`, and every CPD-weight `w`. For `w = 1` this is their Theorem 1. -/
def BorodachovHardinSaff : Prop :=
  ∀ s : ℝ, 4 < s → ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ ∀ n : ℕ, 4 ≤ n → ∀ A : Set (En n), IsCompactRectifiable A →
    ∀ w : En n → En n → ℝ≥0∞, IsCPDWeight A w →
      Tendsto (fun N : ℕ => minWeightedRiesz s w A N / (N : ℝ≥0∞) ^ (1 + s / 4)) atTop
        (nhds (C / weightedHausdorff s w A ^ (s / 4)))

/-! ## Finite rearrangements -/

/-- The interaction `∑_{y ∈ C, y ≠ x} W(|x - y|)` of a point with a set, for a convergent series. -/
def siteSum (W : ℝ → ℝ) (C : Set E4) (x : E4) : ℝ := ∑' y : {y : E4 // y ∈ C ∧ y ≠ x}, W ‖(y : E4) - x‖

/-- The renormalized change `Δℰ_W(X, Λ₀)` of the ordered pair energy for `X = (Λ₀ ∖ B) ∪ A` with `A` finite and
disjoint from `Λ₀` and `B ⊆ Λ₀` finite. All ordered pairs in `(Λ₀ ∖ B)²` cancel.
It is meant for interaction sums that converge absolutely. -/
def energyChange (W : ℝ → ℝ) (Λ₀ : Set E4) (A B : Finset E4) : ℝ :=
  (pairEnergy W A + 2 * ∑ a ∈ A, siteSum W (Λ₀ \ B) a) -
    (pairEnergy W B + 2 * ∑ b ∈ B, siteSum W (Λ₀ \ B) b)

/-- `Λ₀` is strictly stable under finite rearrangements with chemical potential `μ`: if finitely many points `B` of `Λ₀`
are removed and finitely many points `A` outside `Λ₀` are added, not both none, then the interaction sums converge
absolutely and `Δℰ_W > μ (|A| - |B|)`. -/
def StrictlyStable (W : ℝ → ℝ) (Λ₀ : Set E4) (chem : ℝ) : Prop :=
  ∀ A B : Finset E4, (∀ a ∈ A, a ∉ Λ₀) → (∀ b ∈ B, b ∈ Λ₀) → (A ∪ B).Nonempty →
    (∀ x : E4, Summable fun y : {y : E4 // y ∈ Λ₀ \ B ∧ y ≠ x} => |W ‖(y : E4) - x‖|) ∧
      chem * ((A.card : ℝ) - B.card) < energyChange W Λ₀ A B

/-! ## Minimality and rigidity for a density -/

/-- Theorem 1.3 (1) for the potential `V` and a set `Λ₀` of density `ρ`: every rigid motion of `Λ₀` has lower and upper
density `ρ` and lower and upper energy `E`, every locally finite set of lower density at least `ρ` has lower energy
at least `E`, and every one of upper density at least `ρ` has upper energy at least `E`. -/
def IsGroundState (V : ℝ → ℝ) (ρ E : ℝ≥0∞) (Λ₀ : Set E4) : Prop :=
  (∀ f : E4 ≃ᵢ E4, lowerDensity (f '' Λ₀) = ρ ∧ upperDensity (f '' Λ₀) = ρ ∧ lowerEnergy V (f '' Λ₀) = E ∧
    upperEnergy V (f '' Λ₀) = E) ∧
  ∀ Λ : Set E4, LocallyFiniteSet Λ →
    (ρ ≤ lowerDensity Λ → E ≤ lowerEnergy V Λ) ∧ (ρ ≤ upperDensity Λ → E ≤ upperEnergy V Λ)

/-- Theorem 1.3 (2): every periodic set of density `ρ` with lower energy `E` is a rigid motion of `Λ₀`. -/
def IsPeriodicallyUnique (V : ℝ → ℝ) (ρ E : ℝ≥0∞) (Λ₀ : Set E4) : Prop :=
  ∀ Λ : Set E4, IsPeriodicSet Λ → lowerDensity Λ = ρ → lowerEnergy V Λ = E → ∃ f : E4 ≃ᵢ E4, Λ = f '' Λ₀

/-- Theorem 1.3 (3): every translation-invariant simple point process of intensity `ρ` has Palm energy at least `E`, and with
equality it is almost surely a rigid motion of `Λ₀`. A probability space in `Type` is no restriction, because the law of
`Φ` on the sets of points is such a process (this remark is not formalized). -/
def IsStationaryRigid (V : ℝ → ℝ) (ρ E : ℝ≥0∞) (Λ₀ : Set E4) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Φ : Ω → Set E4),
    IsStationaryProcess μ Φ → intensity μ Φ = ρ →
      E ≤ palmEnergy V μ Φ ∧ (palmEnergy V μ Φ = E → ∀ᵐ ω ∂μ, ∃ f : E4 ≃ᵢ E4, Φ ω = f '' Λ₀)

end Main

/-! ## The compared theorems, with open proofs -/

open scoped ENNReal Classical

/-- Lemma 1.1 (1) and (2): for `0 < η < 1/10`, `K ≥ 2` and `0 < δ₀ < 1/10` there are `a₀` and `s₀` such that the Gaussian potentials
`e^{-a r²}` with `a ≥ a₀` and the Riesz potentials `r^{-s}` with `s ≥ s₀` belong to `𝒱(η, u₀, K, δ₀)` with `u₀ = (4K)⁻¹`. -/
theorem lemma_1_1_gaussian_riesz (η K δ0 : ℝ) (hη : 0 < η ∧ η < 1 / 10) (hK : 2 ≤ K)
    (hδ : 0 < δ0 ∧ δ0 < 1 / 10) :
    ∃ a0 s0 : ℝ,
      (∀ a : ℝ, a0 ≤ a → SteepClass η (1 / (4 * K)) K δ0 fun r => Real.exp (-a * r ^ 2)) ∧
        ∀ s : ℝ, s0 ≤ s → SteepClass η (1 / (4 * K)) K δ0 fun r => r ^ (-s) := by sorry

/-- Lemma 1.1 (3): for `0 < η < 1/10`, `K ≥ 2` and `0 < δ₀ < 1/10` there are thresholds such that the stretched exponentials
`e^{-a r^β}` (`β ≥ 1`, `a ≥ a₀(β)`) and the Yukawa potentials `e^{-κ r}/r` (`κ ≥ κ₀`) belong to `𝒱(η, u₀, K, δ₀)` with `u₀ = (4K)⁻¹`. -/
theorem lemma_1_1_stretched_yukawa (η K δ0 : ℝ) (hη : 0 < η ∧ η < 1 / 10) (hK : 2 ≤ K)
    (hδ : 0 < δ0 ∧ δ0 < 1 / 10) :
    (∀ β : ℝ, 1 ≤ β → ∃ a0 : ℝ, ∀ a : ℝ, a0 ≤ a →
        SteepClass η (1 / (4 * K)) K δ0 fun r => Real.exp (-a * r ^ β)) ∧
      ∃ κ0 : ℝ, ∀ κ : ℝ, κ0 ≤ κ →
        SteepClass η (1 / (4 * K)) K δ0 fun r => Real.exp (-κ * r) / r := by sorry

/-- **Theorems 1.2 and 1.3 and Corollary 1.6 (repulsive case)**, with one common choice of the constants.
Given `LiLocalCount`: there are absolute constants such that the coercive pressure inequality (1.10) holds for the class
`𝒱(η, (4K)⁻¹, K, δ₀)`, the class contains all Gaussians `e^{-a r²}` with `a ≥ a₀` and all Riesz potentials `r^{-s}` with
`s ≥ s₀`, and for every `V` of the class:
(1) every rigid motion of `H` has density `1/8` and energy `E_*`, the least lower (upper) energy among all locally finite sets of lower (upper)
density at least `1/8`;
(2) every periodic set of density `1/8` and energy `E_*` is a rigid motion of `H`;
(3) every translation-invariant simple point process of intensity `1/8` has Palm energy at least `E_*`, and with
equality it is almost surely a rigid motion of `H`;
and `H` is strictly stable under finite rearrangements with chemical potential `E_* + 8 P`. -/
theorem theorems_1_2_and_1_3 (hLi : LiLocalCount) :
    ∃ (L K τ : ℝ) (J : ℕ) (η δ0 c : ℝ), 0 < L ∧ 2 ≤ K ∧ 0 < τ ∧ 2 ≤ J ∧ (0 < η ∧ η < 1 / 10) ∧
      (0 < δ0 ∧ δ0 < 1 / 10) ∧ 0 < c ∧
      CoercivePressure L K τ J η δ0 c ∧
      (∃ a0 s0 : ℝ, (∀ a : ℝ, a0 ≤ a → SteepClass η (1 / (4 * K)) K δ0 fun r => Real.exp (-a * r ^ 2)) ∧
        ∀ s : ℝ, s0 ≤ s → SteepClass η (1 / (4 * K)) K δ0 fun r => r ^ (-s)) ∧
      ∀ V : ℝ → ℝ, SteepClass η (1 / (4 * K)) K δ0 V →
        IsGroundState V (1 / 8) (ENNReal.ofReal (Estar V)) H ∧
          IsPeriodicallyUnique V (1 / 8) (ENNReal.ofReal (Estar V)) H ∧
            IsStationaryRigid V (1 / 8) (ENNReal.ofReal (Estar V)) H ∧
              StrictlyStable V H (Estar V + 8 * Ppress V) := by sorry

/-- **Theorem 1.3 for the Gaussian core model at low density.** Given `LiLocalCount`: there is `ρ₀ > 0` such that for `V(r) = e^{-π r²}` and every
density `ρ ∈ (0, ρ₀]` the scaled root lattice `(2ρ)^{-1/4} D₄`, of density `ρ`, has the least lower (upper) energy among all
locally finite sets of lower (upper) density at least `ρ`. Up to rigid motions it is the only periodic set of density `ρ` with this energy, and
a stationary point process of intensity `ρ` with this energy is almost surely a rigid motion of it. -/
theorem theorem_1_3_gaussian (hLi : LiLocalCount) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 → ∃ E : ℝ≥0∞, E < ⊤ ∧
      IsGroundState (fun r => Real.exp (-π * r ^ 2)) (ENNReal.ofReal ρ) E
          ((fun x : E4 => (2 * ρ) ^ (-(1 / 4 : ℝ)) • x) '' D4) ∧
        IsPeriodicallyUnique (fun r => Real.exp (-π * r ^ 2)) (ENNReal.ofReal ρ) E
          ((fun x : E4 => (2 * ρ) ^ (-(1 / 4 : ℝ)) • x) '' D4) ∧
        IsStationaryRigid (fun r => Real.exp (-π * r ^ 2)) (ENNReal.ofReal ρ) E
          ((fun x : E4 => (2 * ρ) ^ (-(1 / 4 : ℝ)) • x) '' D4) := by sorry

/-- **Theorem 1.4 (1).** Given `LiLocalCount`: there is `s₀` such that for all `s ≥ s₀` the limit of `ℰ_s([0,1]⁴; N) / N^{1+s/4}` is
`2^{s/4} ζ_{D₄}(s)`, and there is `C_s` with
`-C_s N^{-1/4} ≤ ℰ_s([0,1]⁴; N) / N^{1+s/4} - 2^{s/4} ζ_{D₄}(s) ≤ -c_s N^{-1/4}` for all `N ≥ 2`, where
`c_s = 2^{-(s+3)/4}`. -/
theorem theorem_1_4_cube (hLi : LiLocalCount) :
    ∃ s0 : ℝ, 4 < s0 ∧ ∀ s : ℝ, s0 ≤ s →
      Tendsto (fun N : ℕ => minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4)) atTop (nhds (2 ^ (s / 4) * zetaD4 s)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      -C * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4) - 2 ^ (s / 4) * zetaD4 s ∧
        minRiesz s unitCube N / (N : ℝ) ^ (1 + s / 4) - 2 ^ (s / 4) * zetaD4 s ≤
          -(2 : ℝ) ^ (-(s + 3) / 4) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by sorry

/-- **Theorem 1.4 (2).** Given `LiLocalCount` and `BorodachovHardinSaff`: there is `s₀` such that for all `s ≥ s₀`, every compact 4-rectifiable
set `A ⊂ ℝ^n`, `n ≥ 4`, and every CPD-weight `w`:
`ℰ_s^w(A; N) / N^{1+s/4} → 2^{s/4} ζ_{D₄}(s) / (∫_A w(x,x)^{-4/s} dℋ⁴)^{s/4}`. For `w = 1` the integral is `ℋ⁴(A)`. -/
theorem theorem_1_4_rectifiable (hLi : LiLocalCount) (hBHS : BorodachovHardinSaff) :
    ∃ s0 : ℝ, 4 < s0 ∧ ∀ s : ℝ, s0 ≤ s → ∀ n : ℕ, 4 ≤ n → ∀ A : Set (En n), IsCompactRectifiable A →
      Tendsto (fun N : ℕ => minWeightedRiesz s (fun _ _ => 1) A N / (N : ℝ≥0∞) ^ (1 + s / 4)) atTop
          (nhds (ENNReal.ofReal (2 ^ (s / 4) * zetaD4 s) /
            Measure.euclideanHausdorffMeasure 4 A ^ (s / 4))) ∧
        ∀ w : En n → En n → ℝ≥0∞, IsCPDWeight A w →
          Tendsto (fun N : ℕ => minWeightedRiesz s w A N / (N : ℝ≥0∞) ^ (1 + s / 4)) atTop
            (nhds (ENNReal.ofReal (2 ^ (s / 4) * zetaD4 s) / weightedHausdorff s w A ^ (s / 4))) := by sorry

/-- **Theorem 1.5 (1), an energy law.** Given `LiLocalCount`: there is `s₁` such that for all `s ≥ s₁` there are `0 < c_s ≤ C_s` with
`N e_s + c_s N^{3/4} ≤ inf_{|X| = N} ∑_{x ≠ y} U_s(|x - y|) ≤ N e_s + C_s N^{3/4}` for all `N ≥ 2`. The first clause
says that the infimum is over a set of numbers that is bounded below. -/
theorem theorem_1_5_surface (hLi : LiLocalCount) :
    ∃ s1 : ℝ, 4 < s1 ∧ ∀ s : ℝ, s1 ≤ s → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      (∀ X : Finset E4, X.card = N → ljMin s N ≤ pairEnergy (ljPot s) X) ∧
        N * ljEnergy s + c * (N : ℝ) ^ (3 / 4 : ℝ) ≤ ljMin s N ∧
          ljMin s N ≤ N * ljEnergy s + C * (N : ℝ) ^ (3 / 4 : ℝ) := by sorry

/-- **Theorem 1.5 (2).** Given `LiLocalCount`: there is `s₁` such that for all `s ≥ s₁`, among all nonempty periodic sets the least ordered `U_s`-energy per
particle is `e_s`, and it is attained exactly by the rigid motions of `λ_s H`. -/
theorem theorem_1_5_periodic (hLi : LiLocalCount) :
    ∃ s1 : ℝ, 4 < s1 ∧ ∀ s : ℝ, s1 ≤ s →
      IsPeriodicSet ((fun x : E4 => ljScale s • x) '' H) ∧
        ∀ (Λ : Set E4) (b : Module.Basis (Fin 4) ℝ E4) (F : Finset E4), IsPeriodicWith Λ b F →
          (∀ a ∈ F, Summable fun y : {y : E4 // y ∈ Λ ∧ y ≠ a} => |ljPot s ‖(y : E4) - a‖|) ∧
          ljEnergy s ≤ periodEnergy (ljPot s) Λ F ∧
            (periodEnergy (ljPot s) Λ F = ljEnergy s ↔
              ∃ f : E4 ≃ᵢ E4, Λ = f '' ((fun x : E4 => ljScale s • x) '' H)) := by sorry

/-- **Corollary 1.6, Lennard–Jones case.** Given `LiLocalCount`: there is `s₁` such that for all `s ≥ s₁` the lattice `λ_s H` is strictly stable
under finite rearrangements for `U_s`, with chemical potential `e_s`. -/
theorem corollary_1_6_lennard_jones (hLi : LiLocalCount) :
    ∃ s1 : ℝ, 4 < s1 ∧ ∀ s : ℝ, s1 ≤ s →
      StrictlyStable (ljPot s) ((fun x : E4 => ljScale s • x) '' H) (ljEnergy s) := by sorry

end D4Crystallization
