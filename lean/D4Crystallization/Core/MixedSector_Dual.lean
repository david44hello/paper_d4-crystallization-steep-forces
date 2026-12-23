-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The dual basis of a nearly orthogonal corner
-/

@[expose] public section
noncomputable section
namespace D4Crystallization.MixedSector

open Real MeasureTheory Filter Metric
open scoped ENNReal Classical InnerProductSpace

/-- The four vectors `s i - z` are within `ε` of `√2` times an orthonormal basis. -/
def Corner (s : Fin 4 → E4) (z : E4) (u : OrthonormalBasis (Fin 4) ℝ E4) (ε : ℝ) : Prop :=
  ∀ i, ‖s i - z - √2 • u i‖ ≤ ε

/-- The open simplex with apex `z` and base `s`. -/
def simp4 (s : Fin 4 → E4) (z : E4) : Set E4 :=
  {x | ∃ w : Fin 4 → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i < 1 ∧ x = z + ∑ i, w i • (s i - z)}

lemma sqrt_two_bounds : (1.41 : ℝ) < √2 ∧ √2 < 1.42 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma sqrt_two_mul : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

variable {s : Fin 4 → E4} {z : E4} {u : OrthonormalBasis (Fin 4) ℝ E4} {ε : ℝ}

lemma u_inner (u : OrthonormalBasis (Fin 4) ℝ E4) (i j : Fin 4) : ⟪u i, u j⟫_ℝ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp u.orthonormal i j

lemma norm_le_sum_inner (u : OrthonormalBasis (Fin 4) ℝ E4) (y : E4) : ‖y‖ ≤ ∑ i, |⟪u i, y⟫_ℝ| := by
  conv_lhs => rw [← u.sum_repr y]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, u.norm_eq_one, mul_one, u.repr_apply_apply, Real.norm_eq_abs]

lemma Corner.indep (h : Corner s z u ε) (hε : ε ≤ 1 / 20) : LinearIndependent ℝ fun i => s i - z := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h2 := sqrt_two_bounds
  have key : ∀ i, √2 * |c i| ≤ ε * ∑ j, |c j| := by
    intro i
    have e : √2 * c i = -∑ j, c j * ⟪u i, s j - z - √2 • u j⟫_ℝ := by
      have e0 : ⟪u i, ∑ j, c j • (s j - z)⟫_ℝ = 0 := by rw [hc, inner_zero_right]
      rw [inner_sum] at e0
      have e1 : ∀ j, ⟪u i, c j • (s j - z)⟫_ℝ =
          c j * ⟪u i, s j - z - √2 • u j⟫_ℝ + (if i = j then √2 * c j else 0) := by
        intro j
        rw [real_inner_smul_right, inner_sub_right _ (s j - z), real_inner_smul_right, u_inner]
        split <;> ring
      simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at e0
      linarith
    have e2 : √2 * |c i| = |√2 * c i| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    rw [e2, e, abs_neg, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [u.norm_eq_one, one_mul]
    exact h j
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  rw [← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
  have h0 : 0 ≤ ∑ j, |c j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hz : ∑ j, |c j| = 0 := by nlinarith
  intro i
  exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp hz i (Finset.mem_univ i))

/-- The dual basis of a corner. -/
structure Dual (s : Fin 4 → E4) (z : E4) (u : OrthonormalBasis (Fin 4) ℝ E4) (ε : ℝ) (d : Fin 4 → E4) : Prop where
  dual : ∀ i j, ⟪d i, s j - z⟫_ℝ = if i = j then 1 else 0
  near : ∀ i, ‖d i - (√2 / 2) • u i‖ ≤ 3 * ε
  expand : ∀ y, y = ∑ i, ⟪d i, y⟫_ℝ • (s i - z)

lemma Corner.near_dual {d : Fin 4 → E4} (h : Corner s z u ε) (hε : ε ≤ 1 / 20)
    (hd : ∀ i j, ⟪d i, s j - z⟫_ℝ = if i = j then 1 else 0) (i : Fin 4) :
    ‖d i - (√2 / 2) • u i‖ ≤ 3 * ε := by
  have h2 := sqrt_two_bounds
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (h i)
  have hj : ∀ j, |⟪u j, d i - (√2 / 2) • u i⟫_ℝ| ≤ ε * ‖d i‖ * (√2 / 2) := by
    intro j
    have e1 : ⟪d i, √2 • u j⟫_ℝ = (if i = j then 1 else 0) - ⟪d i, s j - z - √2 • u j⟫_ℝ := by
      rw [inner_sub_right (d i) (s j - z), hd]; ring
    have e2 : ⟪u j, d i - (√2 / 2) • u i⟫_ℝ = -(√2 / 2) * ⟪d i, s j - z - √2 • u j⟫_ℝ := by
      rw [inner_sub_right, real_inner_smul_right, u_inner, real_inner_comm]
      rw [real_inner_smul_right] at e1
      have e3 : ⟪d i, u j⟫_ℝ = (√2 / 2) * (√2 * ⟪d i, u j⟫_ℝ) := by
        linear_combination (-⟪d i, u j⟫_ℝ / 2) * sqrt_two_mul
      rw [e3, e1]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij, Ne.symm hij]
    rw [e2, abs_mul, abs_neg, abs_of_nonneg (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)
  have h1 := (norm_le_sum_inner u (d i - (√2 / 2) • u i)).trans (Finset.sum_le_sum fun j _ => hj j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h1
  have h3 : ‖d i‖ ≤ ‖d i - (√2 / 2) • u i‖ + √2 / 2 := by
    have := norm_add_le (d i - (√2 / 2) • u i) ((√2 / 2) • u i)
    rwa [sub_add_cancel, norm_smul, u.norm_eq_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
  have h4 : 0 ≤ ε * ‖d i‖ := by positivity
  have h5 : ‖d i - (√2 / 2) • u i‖ ≤ 2.84 * (ε * ‖d i‖) := by nlinarith
  have h6 : ‖d i‖ ≤ 1 := by nlinarith [norm_nonneg (d i)]
  nlinarith

theorem Corner.exists_dual (h : Corner s z u ε) (hε : ε ≤ 1 / 20) : ∃ d, Dual s z u ε d := by
  let b := basisOfLinearIndependentOfCardEqFinrank (h.indep hε) (by simp [E4, finrank_euclideanSpace])
  have hb : ∀ j, b j = s j - z := fun j => by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  let d : Fin 4 → E4 := fun i => (InnerProductSpace.toDual ℝ E4).symm (LinearMap.toContinuousLinearMap (b.coord i))
  have hd' : ∀ i y, ⟪d i, y⟫_ℝ = b.coord i y := fun i y => by
    simp only [d, InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap']
  have hd : ∀ i j, ⟪d i, s j - z⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    rw [hd', ← hb j, b.coord_apply, b.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  refine ⟨d, hd, h.near_dual hε hd, fun y => ?_⟩
  conv_lhs => rw [← b.sum_repr y]
  exact Finset.sum_congr rfl fun i _ => by rw [hd', hb, b.coord_apply]

variable {d : Fin 4 → E4}

lemma Dual.sum_inner (h : Dual s z u ε d) (j : Fin 4) : ⟪∑ i, d i, s j - z⟫_ℝ = 1 := by
  rw [_root_.sum_inner]
  simp [h.dual]

lemma Dual.mem_iff (h : Dual s z u ε d) (x : E4) :
    x ∈ simp4 s z ↔ (∀ i, 0 < ⟪d i, x - z⟫_ℝ) ∧ ⟪∑ i, d i, x - z⟫_ℝ < 1 := by
  constructor
  · rintro ⟨w, hw, hs, rfl⟩
    have e : ∀ i, ⟪d i, z + ∑ j, w j • (s j - z) - z⟫_ℝ = w i := by
      intro i
      rw [add_sub_cancel_left, inner_sum]
      simp [real_inner_smul_right, h.dual]
    refine ⟨fun i => by rw [e]; exact hw i, ?_⟩
    rw [_root_.sum_inner]
    simpa only [e] using hs
  · rintro ⟨hp, hs⟩
    refine ⟨fun i => ⟪d i, x - z⟫_ℝ, hp, by rwa [_root_.sum_inner] at hs, ?_⟩
    rw [← h.expand (x - z)]
    abel

lemma Dual.sum_near (h : Dual s z u ε d) : ‖∑ i, d i - ∑ i, (√2 / 2) • u i‖ ≤ 12 * ε := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h.near i).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith

lemma Corner.diff_near (h : Corner s z u ε) (i j : Fin 4) : ‖s i - s j - √2 • (u i - u j)‖ ≤ 2 * ε := by
  have e : s i - s j - √2 • (u i - u j) = (s i - z - √2 • u i) - (s j - z - √2 • u j) := by module
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith [h i, h j]

lemma u_diff_norm (u : OrthonormalBasis (Fin 4) ℝ E4) {i j : Fin 4} (hij : i ≠ j) : ‖√2 • (u i - u j)‖ = 2 := by
  have h1 : ‖√2 • (u i - u j)‖ ^ 2 = 4 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num), norm_sub_sq_real, u_inner,
      u.norm_eq_one, u.norm_eq_one, if_neg hij]
    norm_num
  nlinarith [norm_nonneg (√2 • (u i - u j))]

lemma u_sum_norm (u : OrthonormalBasis (Fin 4) ℝ E4) : ‖∑ i, (√2 / 2) • u i‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, _root_.sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, u_inner]
  simp
  linear_combination 4 * (1 / 4 : ℝ) * sqrt_two_mul

lemma Corner.norm_near (h : Corner s z u ε) (i : Fin 4) : |‖s i - z‖ - √2| ≤ ε := by
  have h1 := abs_norm_sub_norm_le (s i - z) (√2 • u i)
  rw [norm_smul, u.norm_eq_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)] at h1
  exact h1.trans (h i)

lemma simp4_perm (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → E4) (z : E4) : simp4 (s ∘ σ) z = simp4 s z := by
  have key : ∀ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → E4), simp4 (s ∘ σ) z ⊆ simp4 s z := by
    rintro σ s x ⟨w, hw, hs, rfl⟩
    refine ⟨w ∘ σ.symm, fun i => hw _, ?_, ?_⟩
    · simpa only [Function.comp_apply, Equiv.sum_comp σ.symm w] using hs
    · congr 1
      rw [← Equiv.sum_comp σ (fun i => (w ∘ σ.symm) i • (s i - z))]
      simp
  refine (key σ s).antisymm ?_
  have := key σ.symm (s ∘ σ)
  rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this

lemma Corner.perm (h : Corner s z u ε) (σ : Equiv.Perm (Fin 4)) : Corner (s ∘ σ) z (u.reindex σ.symm) ε := by
  intro i
  simpa using h (σ i)

end D4Crystallization.MixedSector
