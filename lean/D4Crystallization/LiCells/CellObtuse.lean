-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CellLabel

@[expose] public section

/-!
# Sign restrictions on linear relations of obtuse vectors

The weak version is used at a level tie, where up to eight sites can tie.
Only a strictly smaller radius gives affine independence of the full label.
Paper: the partition into sectors, `prop:partition`.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace D4.Cell

variable {ι : Type*} {I : Finset ι} {v : ι → E} {w : ι → ℝ}

/-- With pairwise nonpositive products, the positive part of a relation
is itself a relation. -/
lemma positive_part (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪v i, v j⟫ ≤ 0)
    (hw : ∑ i ∈ I, w i • v i = 0) : ∑ i ∈ I, max (w i) 0 • v i = 0 := by
  have he : ∑ i ∈ I, max (w i) 0 • v i = ∑ i ∈ I, max (-w i) 0 • v i := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    congr 1
    rcases le_total 0 (w i) with hp | hn
    · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), sub_zero]
    · rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_sub, neg_neg]
  have hn : ⟪∑ i ∈ I, max (w i) 0 • v i, ∑ j ∈ I, max (-w j) 0 • v j⟫ ≤ 0 := by
    rw [sum_inner]
    refine Finset.sum_nonpos fun i hi => ?_
    rw [inner_sum]
    refine Finset.sum_nonpos fun j hj => ?_
    rw [real_inner_smul_left,real_inner_smul_right]
    by_cases e : i = j
    · subst j
      rcases le_total 0 (w i) with hp | hn
      · simp [max_eq_right (neg_nonpos.mpr hp)]
      · simp [max_eq_right hn]
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_right ..)
      (mul_nonpos_of_nonneg_of_nonpos (le_max_right ..) (h i hi j hj e))
  rw [← he, real_inner_self_eq_norm_sq] at hn
  exact norm_eq_zero.mp (by nlinarith)

/-- A relation with some positive coefficient has only positive coefficients
when all off-diagonal products are strictly negative. -/
lemma all_positive (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪v i, v j⟫ < 0)
    (hw : ∑ i ∈ I, w i • v i = 0) (hp : ∃ i ∈ I, 0 < w i) :
    ∀ j ∈ I, 0 < w j := by
  have he := positive_part (fun i hi j hj hne => (h i hi j hj hne).le) hw
  intro j hj
  by_contra! hjw
  have hn : ⟪∑ i ∈ I, max (w i) 0 • v i, v j⟫ < 0 := by
    rw [sum_inner]
    apply Finset.sum_neg'
    · intro i hi
      rw [real_inner_smul_left]
      by_cases e : i = j
      · subst i; simp [max_eq_right hjw]
      exact mul_nonpos_of_nonneg_of_nonpos (le_max_right ..) (h i hi j hj e).le
    obtain ⟨i,hi,hwi⟩ := hp
    have hne : i ≠ j := by rintro rfl; exact (not_lt.mpr hjw) hwi
    refine ⟨i,hi,?_⟩
    rw [real_inner_smul_left, max_eq_left hwi.le]
    exact mul_neg_of_pos_of_neg hwi (h i hi j hj hne)
  rw [he, inner_zero_left] at hn
  exact lt_irrefl _ hn

lemma independent_of_obtuse {f : ι → E} {z : E}
    (ho : ∀ i j, i ≠ j → ⟪f i - z, f j - z⟫ < 0) :
    AffineIndependent ℝ f := by
  refine affineIndependent_iff.mpr ?_
  intro I w hw hx
  have hz : ∑ i ∈ I, w i • (f i - z) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, hx, zero_smul, sub_self]
  by_cases hp : ∃ i ∈ I, 0 < w i
  · have ha := all_positive (v := fun i => f i - z) (fun i _ j _ => ho i j) hz hp
    have hn := Finset.sum_pos ha (show I.Nonempty from ⟨_,hp.choose_spec.1⟩)
    exact False.elim ((ne_of_gt hn) hw)
  push Not at hp
  exact (Finset.sum_eq_zero_iff_of_nonpos hp).mp hw

variable {X S : Finset E}

lemma dist_inner (z p q : E) :
    2 * ⟪p - z, q - z⟫ = dist z p ^ 2 + dist z q ^ 2 - dist p q ^ 2 := by
  have he := norm_sub_sq_real (p - z) (q - z)
  rw [sub_sub_sub_cancel_right] at he
  rw [dist_comm z p, dist_comm z q, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith

lemma obtuse {p q z : E} (hp : dist z p < Real.sqrt 2)
    (hq : dist z q < Real.sqrt 2) (hpq : 2 ≤ dist p q) :
    ⟪p - z, q - z⟫ < 0 := by
  have h1 := pow_lt_pow_left₀ hp dist_nonneg (by decide : 2 ≠ 0)
  have h2 := pow_lt_pow_left₀ hq dist_nonneg (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1 h2
  nlinarith [dist_inner z p q]

lemma legal.indep (hS : legal X S)
    (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) :
    AffineIndependent ℝ (fun p : S => (p : E)) := by
  obtain ⟨hs, _, z, r, hr, hd⟩ := hS
  apply independent_of_obtuse (z := z)
  intro p q hpq
  exact obtuse ((hd p p.2).trans_lt hr) ((hd q q.2).trans_lt hr)
    (hX (hs p.2) (hs q.2) (ne_of_apply_ne id (fun h => hpq (Subtype.ext h))))

lemma legal.card_le (hS : legal X S)
    (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) : S.card ≤ 5 := by
  have hi := (hS.indep hX).card_le_finrank_succ
  have h := hi.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  simpa [E,finrank_euclideanSpace] using h


end D4.Cell
