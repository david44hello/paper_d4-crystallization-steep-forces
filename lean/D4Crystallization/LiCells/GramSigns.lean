-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.BarycentricCone
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# Counting inward sign patterns

Sum over k-subsets of a fixed list of facets. At a displacement v the
number counted is exactly the kth binomial coefficient of the number of
inward signs. Integrate after pairing v and −v in the four-ball.
Paper: angle fractions of a simplex, used in `cells:flag` and `cells:contact`.
-/

noncomputable section
namespace D4.Cell.Gram
open MeasureTheory Metric Set Filter Deformation
open scoped Classical

variable {I : Type*} (B : AffineBasis I ℝ E) (J : Finset I)

/-- Number of positive barycentric differentials among the facets in J. -/
def up (v : E) : ℕ :=
  (J.filter fun i => 0 < coefficient B i v).card

theorem opposite {v : E} (h : ∀ i, coefficient B i v ≠ 0) :
    up B J v + up B J (-v) = J.card := by
  unfold up
  have e : (J.filter fun i => 0 < coefficient B i (-v)) =
      (J.filter fun i => ¬ 0 < coefficient B i v) := by
    apply Finset.filter_congr
    intro i _
    rw [map_neg,neg_pos,not_lt]
    exact ⟨le_of_lt,fun a => lt_of_le_of_ne a (h i)⟩
  rw [e,Finset.card_filter_add_card_filter_not]

theorem up_pos [Fintype I] [Nonempty I] {v : E} (h : ∀ i, coefficient B i v ≠ 0) :
    0 < up B Finset.univ v := by
  by_contra! hp
  have le (i : I) : coefficient B i v < 0 := by
    apply lt_of_le_of_ne _ (h i)
    by_contra! ha
    exact hp.not_gt (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,ha⟩⟩)
  exact (sum_zero B v).not_lt (Finset.sum_neg (fun i _ => le i) Finset.univ_nonempty)

def votes (k : ℕ) (v : E) : ℝ := ((up B J v).choose k : ℝ)

def total (k : ℕ) : ℝ :=
  ∑ K ∈ J.powersetCard k, fraction (region B K)

theorem votes_eq (k : ℕ) (v : E) :
    votes B J k v = ∑ K ∈ J.powersetCard k, (region B K).indicator (fun _ => (1:ℝ)) v := by
  have e : (J.powersetCard k).filter (fun K => v ∈ region B K) =
      (J.filter fun i => 0 < coefficient B i v).powersetCard k := by
    ext K
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨sub,n⟩,a⟩
      exact ⟨fun i hi => Finset.mem_filter.mpr ⟨sub hi,a i hi⟩,n⟩
    · rintro ⟨sub,n⟩
      exact ⟨⟨fun i hi => (Finset.mem_filter.mp (sub hi)).1,n⟩,fun i hi =>
        (Finset.mem_filter.mp (sub hi)).2⟩
  simp only [Set.indicator,← Finset.sum_filter, e,Finset.sum_const,Finset.card_powersetCard,
    nsmul_eq_mul, mul_one,votes, up]

theorem three {v : E} (h : ∀ i, coefficient B i v ≠ 0) (n : J.card = 3) :
    votes B J 2 v + votes B J 2 (-v) =
      1 + 2 * (votes B J 3 v + votes B J 3 (-v)) := by
  have a := (opposite B J h).trans n
  unfold votes
  generalize up B J v = m at *
  generalize up B J (-v) = k at *
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl | rfl <;>
    rw [show k = _ from (Nat.eq_sub_of_add_eq' a)] <;> norm_num [Nat.choose]

theorem five [Fintype I] [Nonempty I] {v : E}
    (h : ∀ i, coefficient B i v ≠ 0) (n : Fintype.card I = 5) :
    votes B Finset.univ 2 v + votes B Finset.univ 2 (-v) =
      4 + 2 * (votes B Finset.univ 4 v + votes B Finset.univ 4 (-v)) := by
  have a := (opposite B Finset.univ h).trans (Finset.card_univ.trans n)
  have mp := up_pos B h
  have kp := up_pos B (v := -v) (by simpa only [map_neg,neg_ne_zero] using h)
  unfold votes
  generalize up B Finset.univ v = m at *
  generalize up B Finset.univ (-v) = k at *
  have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm with rfl | rfl | rfl | rfl <;>
    rw [show k = _ from (Nat.eq_sub_of_add_eq' a)] <;> norm_num [Nat.choose]

end D4.Cell.Gram
