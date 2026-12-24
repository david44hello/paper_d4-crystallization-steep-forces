-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.WindowLower
public import D4Crystallization.LiCells.PhysicalStar

@[expose] public section

/-!
# The finite score inequality with retained local deficits

Two separate inputs appear. The cell geometry and sign checks imply
`FiniteDeficit`, by `deficitOfAccounts`. The bound for the physical cubic
count is `CubicBound`. Their combination gives the finite premise in
`PackingWindow`. The retained deficits will be used for periodic equality.
Paper: summation of the finite volume bound, `account:summation`.
-/

noncomputable section
namespace D4
namespace Window4
open MeasureTheory Metric Filter Real
open scoped Classical

def deficit (s : Finset E) : ℝ := ∑ p ∈ s, (24 - Physical.count s p)

def CubicBound : Prop :=
  ∀ s : Finset E, Packing (s : Set E) → ∀ p ∈ s, Physical.count s p ≤ 24

/-- This keeps the count information, prior to any use of the cubic bound. -/
def FiniteDeficit : Prop :=
  ∀ s : Finset E, Packing (s : Set E) →
    8 * (s.card : ℝ) + deficit s / 6 ≤ volume.real (region (s : Set E) (√2))

/-- A sufficient geometric input. The indexing types can depend on the packing.
The angular bookkeeping is in Account. Every star weight is the physical one. -/
def SignedAccounts : Prop :=
  ∀ s : Finset E, Packing (s : Set E) →
    ∃ (Edge Cell : Type) (A : Account E Edge Cell), A.sites = s ∧
      A.whole = volume.real (region (s : Set E) (√2)) ∧
      (∀ c ∈ A.cells, 0 ≤ A.score c) ∧ (∀ v ∈ s, A.B v = Physical.count s v)

theorem deficitOfAccounts (cells : SignedAccounts) : FiniteDeficit := by
  intro s hs
  obtain ⟨_, _, A, hs', vol, signs, count_eq⟩ := cells s hs
  have ident := A.identity 24
  have z : A.starSum 24 = deficit s := by
    rw [Account.starSum, hs', deficit]
    exact Finset.sum_congr rfl fun v hv => congrArg (24 - ·) (count_eq v hv)
  rw [hs', z, vol] at ident
  linarith only [ident, A.outside, A.linkNonneg, A.cellNonneg signs]

theorem enlargementOfDeficit (cells : FiniteDeficit) (bound : CubicBound) :
    FiniteEnlargement := by
  intro s hs
  have n : 0 ≤ deficit s :=
    Finset.sum_nonneg fun p hp => sub_nonneg.mpr (bound s hs p hp)
  linarith only [cells s hs, n]

/-- A selected finite patch, including the closed boundary. -/
def patch {X : Set E} (h : Packing X) (p : E) (r : ℝ) : Finset E :=
  (finiteSelection h p r).toFinset

variable {X : Set E} (h : Packing X)

theorem patchSet (p : E) (r : ℝ) : (patch h p r : Set E) = X ∩ closedBall p r :=
  (finiteSelection h p r).coe_toFinset

theorem memPatch {x p : E} {r : ℝ} : x ∈ patch h p r ↔ x ∈ X ∧ dist x p ≤ r := by
  rw [← Finset.mem_coe, patchSet, Set.mem_inter_iff, mem_closedBall]

theorem patchPacking (p : E) (r : ℝ) : Packing (patch h p r : Set E) := by
  rw [patchSet]
  exact Set.Pairwise.mono Set.inter_subset_left h

theorem patchCard (p : E) (r : ℝ) : ((patch h p r).card : ℝ) = count X p r := by
  rw [count, ← patchSet h, Set.ncard_coe_finset]

/-- The count of the entire positive support of the star at p. -/
def star (p : E) : ℝ := Physical.count (patch h p R) p

theorem patchCentre {p : E} (hp : p ∈ X) : p ∈ patch h p R :=
  (memPatch h).mpr ⟨hp, by rw [dist_self]; linarith only [radLow]⟩

theorem starBound (bound : CubicBound) {p : E} (hp : p ∈ X) : star h p ≤ 24 :=
  bound _ (patchPacking h p R) p (patchCentre h hp)

def IsPeriod (X : Set E) (v : E) : Prop := ∀ x, x + v ∈ X ↔ x ∈ X

/-- Finitely many classes under translations preserving the packing.
This includes finite unions of cosets of any common lattice. -/
def Periodic (X : Set E) : Prop :=
  ∃ u : Finset E, ∀ x ∈ X, ∃ a ∈ u, IsPeriod X (x - a)

/-- Any finite crop of a translated star has no more mass than the full star.
Use only the strict positive support. The ambient crop need not match the
chosen patch at p, and there is no assumption that p is interior to a window. -/
theorem translatedUpper (s : Finset E) (sub : (s : Set E) ⊆ X)
    (p : E) {v : E} (per : IsPeriod X v) :
    Physical.count s (p + v) ≤ star h p := by
  let T := Physical.support s (p + v)
  let S := Physical.support (patch h p R) p
  have distEq (x : E) : dist (x - v) p = dist x (p + v) := by
    rw [dist_eq_norm, dist_eq_norm, show x - v - p = x - (p + v) by abel]
  have inj : Set.InjOn (fun x => x - v) (T : Set E) :=
    fun _ _ _ _ he => sub_left_inj.mp he
  have incl : T.image (fun x => x - v) ⊆ S := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨ne, xmem⟩, lt⟩ := Physical.mem_support.mp hx
    have back : x - v ∈ X := (per (x - v)).mp (by rw [sub_add_cancel]; exact sub xmem)
    have lt' : dist (x - v) p < R := (distEq x).trans_lt lt
    exact Physical.mem_support.mpr
      ⟨⟨fun eq => ne (sub_eq_iff_eq_add.mp eq), (memPatch h).mpr ⟨back, lt'.le⟩⟩, lt'⟩
  rw [star, Physical.count_eq_mass, Physical.count_eq_mass]
  calc
    mass T (Physical.inward (p+v)) =
        mass (T.image (fun x => x - v)) (Physical.inward p) := by
      rw [mass, mass, Finset.sum_image inj]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Physical.inward, Physical.inward, distEq]
    _ ≤ mass S (Physical.inward p) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg incl
      intro x hx _
      exact pow_nonneg (div_nonneg (sub_nonneg.mpr (Physical.mem_support.mp hx).2.le)
        (by linarith only [radLow])) _


end Window4
end D4
