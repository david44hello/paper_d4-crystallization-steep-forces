-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup

/-!
# Definitions

The objects of the paper that the statements in `D4Crystallization.Paper.Statements` use: the
lattices `D₄` and `H`, the root shell `R`, the shell counts, the quantities `E_*`, `D`, `P`, `Ξ` of a
radial potential, the steep repulsive class, the finite-window energy-plus-pressure functional,
minimal Riesz and Lennard–Jones energies, and the lower density and lower limiting energy of a
configuration.
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter

/-- Euclidean space `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Euclidean space `ℝ³`, the target of the coordinate-deletion projections of Section 7. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- (1.1) The root lattice `D₄ = {z ∈ ℤ⁴ : z₁ + z₂ + z₃ + z₄ ≡ 0 (mod 2)}`. -/
def D4 : Set E4 := {x | ∃ z : Fin 4 → ℤ, (∀ i, x i = z i) ∧ Even (∑ i, z i)}

/-- (1.2) The packing-scale lattice `H = 2ℤ⁴ ∪ ((1,1,1,1) + 2ℤ⁴)`. -/
def H : Set E4 :=
  {x | ∃ z : Fin 4 → ℤ, ∀ i, x i = 2 * z i} ∪ {x | ∃ z : Fin 4 → ℤ, ∀ i, x i = 1 + 2 * z i}

/-- (1.2) The matrix `Q₀ = 2^{-1/2} [[1,1,0,0],[1,-1,0,0],[0,0,1,1],[0,0,1,-1]]`. -/
def Q0 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / √2) • !![1, 1, 0, 0; 1, -1, 0, 0; 0, 0, 1, 1; 0, 0, 1, -1]

/-- (1.3) The kissing root shell `R = {r ∈ H : |r| = 2}`. -/
def R : Set E4 := {r | r ∈ H ∧ ‖r‖ = 2}

/-- The shell multiplicity `n_l = #{v ∈ H : |v| = l}` at the radius `l = 2√k`, that is, the number
of `v ∈ H` with `|v|² = 4k` (Appendix A). -/
def shellCount (k : ℕ) : ℕ := Set.ncard {v : E4 | v ∈ H ∧ ‖v‖ ^ 2 = 4 * k}

/-- The nonzero vectors of `H`. -/
def Hnz : Set E4 := {v | v ∈ H ∧ v ≠ 0}

/-- The vectors of `H` of length at least `√8`, the shells `l ≥ √8` of (1.7). -/
def Hfar : Set E4 := {v | v ∈ H ∧ 8 ≤ ‖v‖ ^ 2}

/-- (1.4) The ideal ordered per-particle energy `E_* = ∑_{v ∈ H ∖ 0} V(|v|)`. -/
def Estar (V : ℝ → ℝ) : ℝ := ∑' v : Hnz, V ‖(v : E4)‖

/-- (1.4) The first-shell force `D = -V'(2)`. -/
def Dforce (V : ℝ → ℝ) : ℝ := -deriv V 2

/-- (1.4) The equilibrium pressure `P = -(1/32) ∑_{v ∈ H ∖ 0} |v| V'(|v|)`. -/
def Ppress (V : ℝ → ℝ) : ℝ := -(1 / 32) * ∑' v : Hnz, ‖(v : E4)‖ * deriv V ‖(v : E4)‖

/-- (1.7) `Ξ(V) = D⁻¹ ∑_{l ∈ L_H, l ≥ √8} n_l l¹² (V(l) + |V'(l)|)`, with the sum over shells
written as the same sum over the vectors `v ∈ H` with `|v| ≥ √8`. -/
def Xi (V : ℝ → ℝ) : ℝ :=
  (Dforce V)⁻¹ * ∑' v : Hfar, ‖(v : E4)‖ ^ 12 * (V ‖(v : E4)‖ + |deriv V ‖(v : E4)‖|)

/-- The steep repulsive class `𝒱(η, u₀, K, δ₀)` of Section 1.1: `V ∈ C²((0,∞), (0,∞))`,
`V' < 0` on `(0,∞)`, `V` convex on `[2,∞)`, the series defining `E_*` and `P` converge
absolutely, and (1.5), (1.6), (1.7) hold. The convergence of the series in `Ξ(V)` is part of
(1.7). The constraints on the tuple `(η, u₀, K, δ₀)` are hypotheses of the statements. -/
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

/-- The weak form of (1.10): the coercive term `c D (m + b + Q) ≥ 0` dropped. It follows from
Theorem 1.2, and it is the form that the deductions of §6.1 and §6.4 formalized here use. -/
def WeakPressure (V : ℝ → ℝ) : Prop :=
  ∀ X : Finset E4, (X.card : ℝ) * Estar V ≤ pressureLHS V X

/-- A finite set `Z ⊆ X` is `d`-separated in `X` and maximal for that property (Section 1.2, item
(1) and Lemma 2.1). -/
def MaximalSeparated (d : ℝ) (X Z : Finset E4) : Prop :=
  Z ⊆ X ∧ (∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → d ≤ ‖z - z'‖) ∧
    ∀ x ∈ X, x ∉ Z → ∃ z ∈ Z, ‖x - z‖ < d

/-- The Epstein zeta function `ζ_{D₄}(s) = ∑_{v ∈ D₄ ∖ 0} |v|^{-s}`. -/
def zetaD4 (s : ℝ) : ℝ := ∑' v : {v : E4 // v ∈ D4 ∧ v ≠ 0}, ‖(v : E4)‖ ^ (-s)

/-- The unit cube `[0,1]⁴`. -/
def unitCube : Set E4 := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- (1.12) The minimal `N`-point Riesz `s`-energy `ℰ_s(A; N)` of `A ⊆ ℝ⁴`. -/
def minRiesz (s : ℝ) (A : Set E4) (N : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ ω : Finset E4, (ω : Set E4) ⊆ A ∧ ω.card = N ∧
    e = pairEnergy (fun r => r ^ (-s)) ω}

/-- (1.17) The lattice sums `A_t = ∑_{v ∈ H ∖ 0} (2/|v|)^t`. -/
def Asum (t : ℝ) : ℝ := ∑' v : Hnz, (2 / ‖(v : E4)‖) ^ t

/-- (1.17) The Lennard–Jones potential `U_s(r) = r^{-2s} - 2 r^{-s}`. -/
def ljPot (s : ℝ) (r : ℝ) : ℝ := r ^ (-2 * s) - 2 * r ^ (-s)

/-- (1.17) `λ_s = (1/2) (A_{2s} / A_s)^{1/s}`. -/
def ljScale (s : ℝ) : ℝ := (1 / 2) * (Asum (2 * s) / Asum s) ^ (1 / s)

/-- (1.17) `e_s = -A_s² / A_{2s}`. -/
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

/-- The ordered pair energy per particle of `Λ ∩ B_ℛ(0)` for a nonnegative potential, in `[0, ∞]`
(zero when the ball holds no point). -/
def ballEnergy (V : ℝ → ℝ) (Λ : Set E4) (ρ : ℝ) : ENNReal :=
  (ballCount Λ ρ)⁻¹ *
    ∑' p : {p : E4 × E4 // p.1 ∈ Λ ∩ Metric.ball 0 ρ ∧ p.2 ∈ Λ ∩ Metric.ball 0 ρ ∧ p.1 ≠ p.2},
      ENNReal.ofReal (V ‖(p : E4 × E4).1 - (p : E4 × E4).2‖)

/-- (1.11) The lower limiting per-particle ordered energy `E̲_V(Λ)`, valued in `[0, ∞]`. -/
def lowerEnergy (V : ℝ → ℝ) (Λ : Set E4) : ENNReal := liminf (fun ρ : ℝ => ballEnergy V Λ ρ) atTop

/-- (1.11) The upper limiting per-particle ordered energy `Ē_V(Λ)`, valued in `[0, ∞]`. -/
def upperEnergy (V : ℝ → ℝ) (Λ : Set E4) : ENNReal := limsup (fun ρ : ℝ => ballEnergy V Λ ρ) atTop

/-- `Λ` is locally finite: every ball meets it in finitely many points. -/
def LocallyFiniteSet (Λ : Set E4) : Prop := ∀ ρ : ℝ, (Λ ∩ Metric.ball 0 ρ).Finite

/-- The coordinate-deletion projection `πᵢ : ℝ⁴ → ℝ³` of Section 7. -/
def deleteCoord (i : Fin 4) (x : E4) : E3 := WithLp.toLp 2 fun j => x (i.succAbove j)

end D4Crystallization
