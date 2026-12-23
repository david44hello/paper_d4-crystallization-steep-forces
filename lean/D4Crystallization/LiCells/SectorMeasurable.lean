-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.BallProportion

@[expose] public section

/-!
# Measurability of the strict sectors and endpoint slices

The strict site coefficients and the positive endpoint coefficient define a
locally closed set in a finite-dimensional parameter space. Its continuous
image is a countable union of compact sets. At a stall the endpoint coefficient
vanishes. We treat this part separately.
Paper: angle fractions and the finite volume bound, `prop:account`.
-/

noncomputable section
namespace D4.Cell
open MeasureTheory Filter Metric Set
open scoped Topology ENNReal

variable {S X : Finset E} {Y : Set E} {T : Set ℝ}

def piece (S : Finset E) (Y : Set E) (T : Set ℝ) : Set E :=
  {x | ∃ (w : E → ℝ) (t : ℝ) (z : E), (∀ s ∈ S, 0 < w s) ∧ t ∈ T ∧
       ((∑ s ∈ S, w s) + t = 1) ∧ z ∈ Y ∧
       x = (∑ s ∈ S, w s • s) + t • z}

def positive (S : Finset E) (Y : Set E) := piece S Y (Ioi 0)
def stalled (S : Finset E) := piece S univ {0}

theorem mixed_eq (S : Finset E) (Y : Set E) :
    mixed S Y = stalled S ∪ positive S Y := by
  ext x
  constructor
  · rintro ⟨w,t,z,hp,ht,hs,hz,hx⟩
    rcases ht.eq_or_lt with he | ht
    · exact Or.inl ⟨w,t,z,hp,he.symm,hs,mem_univ _,hx⟩
    · exact Or.inr ⟨w,t,z,hp,ht,hs,hz ht,hx⟩
  · rintro (⟨w,t,z,hp,ht,hs,hz,hx⟩|⟨w,t,z,hp,ht,hs,hz,hx⟩)
    · have he : t = 0 := ht
      exact ⟨w,t,z,hp,he.ge,hs,fun h => False.elim (h.ne he.symm),hx⟩
    · exact ⟨w,t,z,hp,(mem_Ioi.mp ht).le,hs,fun _ => hz,hx⟩

theorem positive_mono {Y' : Set E} (h : Y ⊆ Y') : positive S Y ⊆ positive S Y' := by
  rintro x ⟨w,t,z,hp,ht,hs,hz,hx⟩
  exact ⟨w,t,z,hp,ht,hs,h hz,hx⟩

abbrev Parameters (S : Finset E) := (S → ℝ) × ℝ × E

def combination (S : Finset E) (p : Parameters S) :=
  (∑ s ∈ S.attach, p.1 s • (s : E)) + p.2.1 • p.2.2

def allowed (S : Finset E) (Y : Set E) (T : Set ℝ) : Set (Parameters S) :=
  {p | ∀ s, 0 < p.1 s} ∩ {p | p.2.1 ∈ T} ∩
  {p | (∑ s ∈ S.attach, p.1 s) + p.2.1 = 1} ∩ {p | p.2.2 ∈ Y}

theorem piece_eq (S : Finset E) (Y : Set E) (T : Set ℝ) :
    piece S Y T = combination S '' allowed S Y T := by
  classical
  ext x
  constructor
  · rintro ⟨w,t,z,hp,ht,hs,hz,hx⟩
    refine ⟨⟨fun s => w s,t,z⟩,⟨⟨⟨fun s => hp s s.2,ht⟩,?_⟩,hz⟩,?_⟩
    · change (∑ s ∈ S.attach, w s) + t = 1
      rw [Finset.sum_attach, hs]
    · change (∑ s ∈ S.attach, w s • (s : E)) + t • z = x
      rw [Finset.sum_attach S (fun s => w s • s), hx]
  · rintro ⟨⟨v,t,z⟩,⟨⟨⟨hp,ht⟩,hs⟩,hz⟩,rfl⟩
    let w : E → ℝ := fun s => if h : s ∈ S then v ⟨s,h⟩ else 0
    have e (s : S) : w s = v s := by simp [w,s.2]
    refine ⟨w,t,z,fun s h => (hp ⟨s,h⟩).trans_eq (e ⟨s,h⟩).symm,ht,?_,hz,?_⟩
    · rw [← Finset.sum_attach S w]
      simp_rw [e]
      exact hs
    · rw [← Finset.sum_attach S (fun s => w s • s)]
      simp_rw [e]
      rfl

theorem piece_measurable (S : Finset E) (hY : IsClosed Y) (hT : IsLocallyClosed T) :
    MeasurableSet (piece S Y T) := by
  have op : IsOpen {p : Parameters S | ∀ s, 0 < p.1 s} := by
    simp_rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
  have cl : IsClosed {p : Parameters S | (∑ s ∈ S.attach, p.1 s) + p.2.1 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have lc : IsLocallyClosed (allowed S Y T) := by
    obtain ⟨U,V,hU,hV,rfl⟩ := hT
    have t : Continuous (fun p : Parameters S => p.2.1) := by fun_prop
    have z : Continuous (fun p : Parameters S => p.2.2) := by fun_prop
    refine ⟨_,_,op.inter (hU.preimage t),((hV.preimage t).inter cl).inter (hY.preimage z),?_⟩
    ext p
    simp only [allowed, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    tauto
  have := lc.locallyCompactSpace
  have sc : IsSigmaCompact (allowed S Y T) := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have cont : Continuous (combination S) := by unfold combination; fun_prop
  obtain ⟨K,hK,eq⟩ := sc.image cont
  rw [piece_eq, ← eq]
  exact MeasurableSet.iUnion fun i => (hK i).measurableSet

theorem positive_measurable (S : Finset E) (hY : IsClosed Y) :
    MeasurableSet (positive S Y) := piece_measurable S hY isOpen_Ioi.isLocallyClosed

theorem stalled_measurable (S : Finset E) :
    MeasurableSet (stalled S) := piece_measurable S isClosed_univ isClosed_singleton.isLocallyClosed

theorem mixed_measurable (S : Finset E) (hY : IsClosed Y) :
    MeasurableSet (mixed S Y) := by
  rw [mixed_eq]
  exact (stalled_measurable S).union (positive_measurable S hY)

theorem normal_closed (S : Finset E) : IsClosed (normal S) := by
  unfold normal
  simp_rw [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) continuous_const

theorem normal_compact (hS : S.Nonempty) : IsCompact (normal S) := by
  obtain ⟨s,hs⟩ := hS
  exact (isCompact_closedBall s (Real.sqrt 2)).of_isClosed_subset (normal_closed S)
    (fun _ hz => mem_closedBall.mpr (hz s hs).le)

theorem visible_closed (X S : Finset E) : IsClosed (visible X S) := by
  suffices hc : IsClosed {z : E | ∀ p ∈ X, Real.sqrt 2 ≤ dist z p} from
    (normal_closed S).inter hc
  simp_rw [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (by fun_prop)

theorem sector_measurable (X S : Finset E) : MeasurableSet (sector X S) :=
  mixed_measurable _ (visible_closed X S)

end D4.Cell
