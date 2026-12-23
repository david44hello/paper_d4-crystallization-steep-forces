-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.Shells
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic

/-!
# Four steps for the rigidity of the star of the 24-cell
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## A finite integer model of the root shell -/

private abbrev RootIndex := (Fin 4 × Bool) ⊕ (Fin 4 → Bool)

private def rootZ : RootIndex → Fin 4 → ℤ
  | .inl (k, b) => fun j => if j = k then if b then 2 else -2 else 0
  | .inr b => fun j => if b j then 1 else -1

private def realZ (z : Fin 4 → ℤ) : E4 :=
  WithLp.toLp 2 (fun k => (z k : ℝ))

private abbrev LinkedI (i j : RootIndex) : Prop :=
  (∑ k : Fin 4, (rootZ i k - rootZ j k) ^ 2) = 4

private abbrev OrthI (i j : RootIndex) : Prop :=
  (∑ k : Fin 4, rootZ i k * rootZ j k) = 0

private lemma rootZ_injective : Function.Injective rootZ := by
  unfold Function.Injective
  decide

private lemma real_root_injective :
    Function.Injective (fun i : RootIndex => realZ (rootZ i)) := by
  intro i j hij
  apply rootZ_injective
  funext k
  have hk := congrArg (fun x : E4 => x k) hij
  change (rootZ i k : ℝ) = (rootZ j k : ℝ) at hk
  exact_mod_cast hk

private lemma root_range :
    R = Set.range (fun i : RootIndex => realZ (rootZ i)) := by
  ext x
  rw [eq_1_3_root_shell_proof.1]
  constructor
  · intro hx
    rcases hx with ⟨k, σ, hσ, rfl⟩ | hx
    · rcases hσ with rfl | rfl
      · refine ⟨Sum.inl (k, true), ?_⟩
        ext j
        by_cases hj : j = k <;> norm_num [realZ, rootZ, hj]
      · refine ⟨Sum.inl (k, false), ?_⟩
        ext j
        by_cases hj : j = k <;> norm_num [realZ, rootZ, hj]
    · refine ⟨Sum.inr (fun j => decide (x j = 1)), ?_⟩
      ext j
      rcases hx j with hj | hj
      · norm_num [realZ, rootZ, hj]
      · norm_num [realZ, rootZ, hj]
  · rintro ⟨i, rfl⟩
    cases i with
    | inl p =>
        rcases p with ⟨k, b⟩
        cases b with
        | false =>
            left
            refine ⟨k, -1, Or.inr rfl, ?_⟩
            ext j
            by_cases hj : j = k <;> norm_num [realZ, rootZ, hj]
        | true =>
            left
            refine ⟨k, 1, Or.inl rfl, ?_⟩
            ext j
            by_cases hj : j = k <;> norm_num [realZ, rootZ, hj]
    | inr b =>
        right
        intro j
        cases hb : b j <;> norm_num [realZ, rootZ, hb]

private lemma root_mem (i : RootIndex) : realZ (rootZ i) ∈ R := by
  rw [root_range]
  exact ⟨i, rfl⟩

private lemma norm_sq_coords (x : E4) :
    ‖x‖ ^ 2 = ∑ k : Fin 4, (x k) ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma norm_realZ_sub_sq (z w : Fin 4 → ℤ) :
    ‖realZ z - realZ w‖ ^ 2 =
      ((∑ k : Fin 4, (z k - w k) ^ 2 : ℤ) : ℝ) := by
  rw [norm_sq_coords]
  push_cast <;> rfl

private lemma norm_realZ_sub_iff (z w : Fin 4 → ℤ) :
    ‖realZ z - realZ w‖ = 2 ↔
      (∑ k : Fin 4, (z k - w k) ^ 2 : ℤ) = 4 := by
  have hs := norm_realZ_sub_sq z w
  constructor
  · intro h
    have heq : ((∑ k : Fin 4, (z k - w k) ^ 2 : ℤ) : ℝ) = 4 := by
      nlinarith
    exact_mod_cast heq
  · intro h
    have heq : ((∑ k : Fin 4, (z k - w k) ^ 2 : ℤ) : ℝ) = 4 := by
      exact_mod_cast h
    nlinarith [norm_nonneg (realZ z - realZ w)]

private lemma inner_realZ (z w : Fin 4 → ℤ) :
    ⟪realZ z, realZ w⟫_ℝ =
      ((∑ k : Fin 4, z k * w k : ℤ) : ℝ) := by
  have hsym : ⟪realZ w, realZ z⟫_ℝ = ⟪realZ z, realZ w⟫_ℝ :=
    real_inner_comm _ _
  have h := real_inner_self_eq_norm_sq (realZ z + realZ w)
  rw [inner_add_left, inner_add_right, inner_add_right] at h
  simp only [real_inner_self_eq_norm_sq, hsym,
    norm_sq_coords, Fin.sum_univ_four] at h
  push_cast
  simp only [Fin.sum_univ_four]
  dsimp [realZ] at h ⊢
  nlinarith

private lemma orth_realZ_iff (z w : Fin 4 → ℤ) :
    ⟪realZ z, realZ w⟫_ℝ = 0 ↔
      (∑ k : Fin 4, z k * w k : ℤ) = 0 := by
  rw [inner_realZ]
  constructor <;> intro h <;> exact_mod_cast h

/-! The order of the existential conditions lets the finite decision short-circuit. -/

private lemma octahedron_index :
    ∀ i j : RootIndex, OrthI i j →
      ∃ b : RootIndex, LinkedI i b ∧ LinkedI j b ∧
        ∃ b' : RootIndex, LinkedI i b' ∧ LinkedI j b' ∧ OrthI b b' ∧
          ∃ c : RootIndex,
            LinkedI i c ∧ LinkedI j c ∧ LinkedI b c ∧ LinkedI b' c ∧
            ∃ c' : RootIndex,
              LinkedI i c' ∧ LinkedI j c' ∧
                LinkedI b c' ∧ LinkedI b' c' ∧ OrthI c c' := by
  decide

private lemma linked_index :
    ∀ i : RootIndex,
      (Finset.univ.filter (fun j : RootIndex => LinkedI j i)).card = 8 ∧
        ∀ k : Fin 4,
          (∑ j ∈ Finset.univ.filter (fun j : RootIndex => LinkedI j i),
            rootZ j k) = 4 * rootZ i k := by
  decide

/-! ## Five-point Gram minors for Step 1 -/

private def octahedronMinorModel (x y : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  !![4, x, 2, 2, 2;
     x, 4, 2, 2, 2;
     2, 2, 4, y, 2;
     2, 2, y, 4, 2;
     2, 2, 2, 2, 4]

private lemma finite_product_stability {ι : Type*} [DecidableEq ι]
    (f g : ι → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    ∀ s : Finset ι,
      (∀ i ∈ s, |f i| ≤ 5) →
      (∀ i ∈ s, |g i| ≤ 5) →
      (∀ i ∈ s, |f i - g i| ≤ t) →
        |∏ i ∈ s, g i| ≤ (5 : ℝ) ^ s.card ∧
        |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤
          (s.card : ℝ) * (5 : ℝ) ^ s.card * t := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro hf hg hd
      simp
  | @insert a s ha ih =>
      intro hf hg hd
      have hfa : |f a| ≤ 5 := hf a (by simp)
      have hga : |g a| ≤ 5 := hg a (by simp)
      have hda : |f a - g a| ≤ t := hd a (by simp)
      obtain ⟨hpg, hpd⟩ := ih
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi))
        (fun i hi => hd i (Finset.mem_insert_of_mem hi))
      constructor
      · rw [Finset.prod_insert ha, abs_mul,
          Finset.card_insert_of_notMem ha, pow_succ]
        calc
          |g a| * |∏ i ∈ s, g i| ≤ 5 * (5 : ℝ) ^ s.card :=
            mul_le_mul hga hpg (abs_nonneg _) (by norm_num)
          _ = (5 : ℝ) ^ s.card * 5 := by ring
      · rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, pow_succ]
        calc
          |f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i)| =
              |f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) +
                (f a - g a) * (∏ i ∈ s, g i)| := by
                  congr 1
                  ring
          _ ≤ |f a| * |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| +
              |f a - g a| * |∏ i ∈ s, g i| := by
                simpa only [abs_mul] using
                  abs_add_le
                    (f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i))
                    ((f a - g a) * (∏ i ∈ s, g i))
          _ ≤ 5 * ((s.card : ℝ) * (5 : ℝ) ^ s.card * t) +
              t * (5 : ℝ) ^ s.card :=
                add_le_add
                  (mul_le_mul hfa hpd (abs_nonneg _) (by norm_num))
                  (mul_le_mul hda hpg (abs_nonneg _) ht)
          _ ≤ ((s.card : ℝ) + 1) * ((5 : ℝ) ^ s.card * 5) * t := by
                nlinarith [mul_nonneg
                  (pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) s.card) ht]

private lemma determinant_stability_five
    (A B : Matrix (Fin 5) (Fin 5) ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hA : ∀ i j, |A i j| ≤ 5)
    (hB : ∀ i j, |B i j| ≤ 5)
    (hd : ∀ i j, |A i j - B i j| ≤ t) :
    |A.det - B.det| ≤
      (∑ σ : Equiv.Perm (Fin 5), |((Equiv.Perm.sign σ : ℤ) : ℝ)|) *
        ((5 : ℝ) * 5 ^ 5) * t := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin 5),
        |((Equiv.Perm.sign σ : ℤ) : ℝ)| * ((5 : ℝ) * 5 ^ 5 * t) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro σ hσ
      rw [← mul_sub, abs_mul]
      apply mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simpa using
        (finite_product_stability
          (fun i : Fin 5 => A (σ i) i)
          (fun i : Fin 5 => B (σ i) i) t ht Finset.univ
          (fun i _ => hA _ _)
          (fun i _ => hB _ _)
          (fun i _ => hd _ _)).2
    _ = _ := by
      rw [← Finset.sum_mul]
      ring

private lemma octahedron_model_det (x y : ℝ) :
    (octahedronMinorModel x y).det =
      4 * (4 - x) * (4 - y) * (2 * x + 2 * y + x * y) := by
  norm_num [octahedronMinorModel, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove] <;> ring

/-- The algebraic estimate is only about a concrete five-by-five matrix. -/
private lemma octahedron_minor_stability :
    ∃ K : ℝ, 0 < K ∧
      ∀ (t x y : ℝ) (A : Matrix (Fin 5) (Fin 5) ℝ),
        0 ≤ t → t ≤ 1 → |x| ≤ 1 / 2 → |y| ≤ 1 / 2 →
          A.det = 0 →
            (∀ i j, |A i j - octahedronMinorModel x y i j| ≤ t) →
              |2 * x + 2 * y + x * y| ≤ K * t := by
  let D : ℝ :=
    ∑ σ : Equiv.Perm (Fin 5), |((Equiv.Perm.sign σ : ℤ) : ℝ)|
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨D * ((5 : ℝ) * 5 ^ 5) + 1, by positivity, ?_⟩
  intro t x y A ht ht1 hx hy hdet hclose
  have hB (i j : Fin 5) : |octahedronMinorModel x y i j| ≤ 4 := by
    fin_cases i <;> fin_cases j <;>
      norm_num [octahedronMinorModel] <;> linarith
  have hA (i j : Fin 5) : |A i j| ≤ 5 := by
    calc
      |A i j| =
          |(A i j - octahedronMinorModel x y i j) +
            octahedronMinorModel x y i j| := by
              congr 1
              ring
      _ ≤ |A i j - octahedronMinorModel x y i j| +
          |octahedronMinorModel x y i j| := abs_add_le _ _
      _ ≤ 5 := by linarith [hclose i j, hB i j]
  have hbound :
      |(octahedronMinorModel x y).det| ≤ D * ((5 : ℝ) * 5 ^ 5) * t := by
    have hb := determinant_stability_five A (octahedronMinorModel x y) t ht
      hA (fun i j => (hB i j).trans (by norm_num)) hclose
    simpa only [hdet, zero_sub, abs_neg, D] using hb
  have hxl : (3 : ℝ) ≤ 4 - x := by
    have hx' := (abs_le.mp hx).2
    linarith
  have hyl : (3 : ℝ) ≤ 4 - y := by
    have hy' := (abs_le.mp hy).2
    linarith
  have hprod : (3 : ℝ) * 3 ≤ (4 - x) * (4 - y) :=
    mul_le_mul hxl hyl (by norm_num) (by linarith)
  have hcoef : 1 ≤ 4 * (4 - x) * (4 - y) := by
    nlinarith
  calc
    |2 * x + 2 * y + x * y| ≤ |(octahedronMinorModel x y).det| := by
      rw [octahedron_model_det, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ 4 * (4 - x) * (4 - y))]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hcoef
          (abs_nonneg (2 * x + 2 * y + x * y))
    _ ≤ D * ((5 : ℝ) * 5 ^ 5) * t := hbound
    _ ≤ (D * ((5 : ℝ) * 5 ^ 5) + 1) * t := by nlinarith

private lemma five_gram_det_zero (v : Fin 5 → E4) :
    (Matrix.gram ℝ v).det = 0 := by
  by_contra hdet
  have hli : LinearIndependent ℝ v :=
    Matrix.linearIndependent_of_det_gram_ne_zero hdet
  have hcard : Fintype.card (Fin 5) ≤ Module.finrank ℝ E4 :=
    hli.fintype_card_le_finrank
  norm_num at hcard

private lemma five_gram_defect :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∀ a a' b b' c : E4,
        (∀ x ∈ ({a, a', b, b', c} : Set E4),
          |⟪x, x⟫_ℝ - 4| ≤ t) →
        (∀ x ∈ ({a, a'} : Set E4), ∀ y ∈ ({b, b', c} : Set E4),
          |⟪x, y⟫_ℝ - 2| ≤ t) →
        (∀ x ∈ ({b, b'} : Set E4), |⟪x, c⟫_ℝ - 2| ≤ t) →
        |⟪a, a'⟫_ℝ| ≤ 1 / 2 →
        |⟪b, b'⟫_ℝ| ≤ 1 / 2 →
          |2 * ⟪a, a'⟫_ℝ + 2 * ⟪b, b'⟫_ℝ +
            ⟪a, a'⟫_ℝ * ⟪b, b'⟫_ℝ| ≤ K * t := by
  obtain ⟨K, hK, hstab⟩ := octahedron_minor_stability
  refine ⟨K, hK, ?_⟩
  intro t ht ht1 a a' b b' c hself hcross hlast haa hbb
  have hs_a := hself a (by simp)
  have hs_a' := hself a' (by simp)
  have hs_b := hself b (by simp)
  have hs_b' := hself b' (by simp)
  have hs_c := hself c (by simp)
  have hc_ab := hcross a (by simp) b (by simp)
  have hc_ab' := hcross a (by simp) b' (by simp)
  have hc_ac := hcross a (by simp) c (by simp)
  have hc_a'b := hcross a' (by simp) b (by simp)
  have hc_a'b' := hcross a' (by simp) b' (by simp)
  have hc_a'c := hcross a' (by simp) c (by simp)
  have hl_bc := hlast b (by simp)
  have hl_b'c := hlast b' (by simp)
  have htriv (x : ℝ) : |x - x| ≤ t := by
    simpa only [sub_self, abs_zero] using ht
  have hswap (x y : E4) (q : ℝ)
      (hxy : |⟪x, y⟫_ℝ - q| ≤ t) :
      |⟪y, x⟫_ℝ - q| ≤ t := by
    have hcomm : ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ := real_inner_comm _ _
    simpa only [hcomm] using hxy
  let v : Fin 5 → E4 := ![a, a', b, b', c]
  refine hstab t ⟪a, a'⟫_ℝ ⟪b, b'⟫_ℝ (Matrix.gram ℝ v)
    ht ht1 haa hbb (five_gram_det_zero v) ?_
  intro i j
  simp only [Matrix.gram_apply]
  fin_cases i <;> fin_cases j
  all_goals
    dsimp [v, octahedronMinorModel]
    first
    | exact hs_a
    | exact hs_a'
    | exact hs_b
    | exact hs_b'
    | exact hs_c
    | exact hc_ab
    | exact hc_ab'
    | exact hc_ac
    | exact hc_a'b
    | exact hc_a'b'
    | exact hc_a'c
    | exact hl_bc
    | exact hl_b'c
    | exact htriv _
    | exact hswap a b 2 hc_ab
    | exact hswap a b' 2 hc_ab'
    | exact hswap a c 2 hc_ac
    | exact hswap a' b 2 hc_a'b
    | exact hswap a' b' 2 hc_a'b'
    | exact hswap a' c 2 hc_a'c
    | exact hswap b c 2 hl_bc
    | exact hswap b' c 2 hl_b'c
    | exact hswap a a' ⟪a, a'⟫_ℝ (htriv _)
    | exact hswap b b' ⟪b, b'⟫_ℝ (htriv _)

private lemma near_two_square_bound {h : ℝ} {x : E4}
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hx : |‖x‖ - 2| ≤ h) :
    |‖x‖ ^ 2 - 4| ≤ 5 * h := by
  have hn : ‖x‖ ≤ 3 := by
    have hu := (abs_le.mp hx).2
    linarith
  calc
    |‖x‖ ^ 2 - 4| = |(‖x‖ - 2) * (‖x‖ + 2)| := by
      congr 1
      ring
    _ = |‖x‖ - 2| * (‖x‖ + 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + 2)]
    _ ≤ h * 5 := mul_le_mul hx (by linarith) (by positivity) hh
    _ = 5 * h := by ring

private lemma near_two_inner_bound {h : ℝ} {x y : E4}
    (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hx : |‖x‖ - 2| ≤ h) (hy : |‖y‖ - 2| ≤ h)
    (hxy : |‖x - y‖ - 2| ≤ h) :
    |⟪x, y⟫_ℝ - 2| ≤ 8 * h := by
  have hi := real_inner_self_eq_norm_sq (x - y)
  simp only [inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq] at hi
  have hcomm : ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ := real_inner_comm _ _
  rw [hcomm] at hi
  rcases abs_le.mp (near_two_square_bound hh hh1 hx) with ⟨hxl, hxu⟩
  rcases abs_le.mp (near_two_square_bound hh hh1 hy) with ⟨hyl, hyu⟩
  rcases abs_le.mp (near_two_square_bound hh hh1 hxy) with ⟨hdl, hdu⟩
  apply abs_le.mpr
  constructor <;> linarith

private lemma three_pair_defects {x y z E : ℝ}
    (hE : 0 ≤ E)
    (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hz : |z| ≤ 1 / 2)
    (hxy : |2 * x + 2 * y + x * y| ≤ E)
    (hxz : |2 * x + 2 * z + x * z| ≤ E)
    (hyz : |2 * y + 2 * z + y * z| ≤ E) :
    |x| ≤ 2 * E := by
  have hsum (p q : ℝ) (hp : |p| ≤ 1 / 2) (hq : |q| ≤ 1 / 2)
      (hpq : |2 * p + 2 * q + p * q| ≤ E) :
      8 * |p + q| ≤ 4 * E + |p| + |q| := by
    have hprod : 4 * |p * q| ≤ |p| + |q| := by
      rw [abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left hp (abs_nonneg q),
        mul_le_mul_of_nonneg_left hq (abs_nonneg p)]
    have hpair : 2 * |p + q| ≤ E + |p * q| := by
      calc
        2 * |p + q| =
            |(2 * p + 2 * q + p * q) + -(p * q)| := by
          rw [show (2 * p + 2 * q + p * q) + -(p * q) =
            2 * (p + q) by ring, abs_mul]
          norm_num
        _ ≤ |2 * p + 2 * q + p * q| + |-(p * q)| :=
          abs_add_le _ _
        _ ≤ E + |p * q| := by
          rw [abs_neg]
          linarith only [hpq]
    linarith
  have htriangle (p q r : ℝ) :
      2 * |p| ≤ |p + q| + |p + r| + |q + r| := by
    calc
      2 * |p| = |((p + q) + (p + r)) + -(q + r)| := by
        rw [show ((p + q) + (p + r)) + -(q + r) = 2 * p by ring,
          abs_mul]
        norm_num
      _ ≤ |(p + q) + (p + r)| + |-(q + r)| := abs_add_le _ _
      _ ≤ |p + q| + |p + r| + |q + r| := by
        rw [abs_neg]
        linarith only [abs_add_le (p + q) (p + r)]
  have hsxy := hsum x y hx hy hxy
  have hsxz := hsum x z hx hz hxz
  have hsyz := hsum y z hy hz hyz
  have htx := htriangle x y z
  have hty := htriangle y x z
  have htz := htriangle z x y
  rw [add_comm y x] at hty
  rw [add_comm z x, add_comm z y] at htz
  linarith

/-- Step 1: two orthogonal roots stay orthogonal up to `C h`. They are opposite points of an octahedron of the 24-cell. -/
theorem octahedron_orthogonal : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ ε₀ → ∀ a a' b b' c c' : E4,
    (∀ x ∈ ({a, a', b, b', c, c'} : Set E4), |‖x‖ - 2| ≤ h) →
      (∀ x ∈ ({a, a'} : Set E4), ∀ y ∈ ({b, b', c, c'} : Set E4), |‖x - y‖ - 2| ≤ h) →
        (∀ x ∈ ({b, b'} : Set E4), ∀ y ∈ ({c, c'} : Set E4), |‖x - y‖ - 2| ≤ h) →
          |⟪a, a'⟫_ℝ| ≤ 1 / 2 → |⟪b, b'⟫_ℝ| ≤ 1 / 2 → |⟪c, c'⟫_ℝ| ≤ 1 / 2 → |⟪a, a'⟫_ℝ| ≤ C * h := by
  obtain ⟨K, hK, hdef⟩ := five_gram_defect
  refine ⟨1 / 8, 16 * K, by norm_num, by positivity, ?_⟩
  intro h hh hh0 a a' b b' c c' hn hABdist hBCdist haa hbb hcc
  let t : ℝ := 8 * h
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hh1 : h ≤ 1 := by linarith
  have hself (x : E4) (hx : x ∈ ({a, a', b, b', c, c'} : Set E4)) :
      |⟪x, x⟫_ℝ - 4| ≤ t := by
    rw [real_inner_self_eq_norm_sq]
    have he := near_two_square_bound hh hh1 (hn x hx)
    dsimp [t]
    linarith
  have hAB :
      ∀ x ∈ ({a, a'} : Set E4), ∀ y ∈ ({b, b', c, c'} : Set E4),
        |⟪x, y⟫_ℝ - 2| ≤ t := by
    intro x hx y hy
    have hxall : x ∈ ({a, a', b, b', c, c'} : Set E4) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    have hyall : y ∈ ({a, a', b, b', c, c'} : Set E4) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      tauto
    exact near_two_inner_bound hh hh1 (hn x hxall) (hn y hyall)
      (hABdist x hx y hy)
  have hBC :
      ∀ x ∈ ({b, b'} : Set E4), ∀ y ∈ ({c, c'} : Set E4),
        |⟪x, y⟫_ℝ - 2| ≤ t := by
    intro x hx y hy
    have hxall : x ∈ ({a, a', b, b', c, c'} : Set E4) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    have hyall : y ∈ ({a, a', b, b', c, c'} : Set E4) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      tauto
    exact near_two_inner_bound hh hh1 (hn x hxall) (hn y hyall)
      (hBCdist x hx y hy)
  have habdef :
      |2 * ⟪a, a'⟫_ℝ + 2 * ⟪b, b'⟫_ℝ +
        ⟪a, a'⟫_ℝ * ⟪b, b'⟫_ℝ| ≤ K * t := by
    refine hdef t ht ht1 a a' b b' c ?_ ?_ ?_ haa hbb
    · intro x hx
      apply hself x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    · intro x hx y hy
      apply hAB x hx y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      tauto
    · intro x hx
      exact hBC x hx c (by simp)
  have hacdef :
      |2 * ⟪a, a'⟫_ℝ + 2 * ⟪c, c'⟫_ℝ +
        ⟪a, a'⟫_ℝ * ⟪c, c'⟫_ℝ| ≤ K * t := by
    refine hdef t ht ht1 a a' c c' b ?_ ?_ ?_ haa hcc
    · intro x hx
      apply hself x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    · intro x hx y hy
      apply hAB x hx y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      tauto
    · intro x hx
      rw [real_inner_comm]
      exact hBC b (by simp) x hx
  have hbcdef :
      |2 * ⟪b, b'⟫_ℝ + 2 * ⟪c, c'⟫_ℝ +
        ⟪b, b'⟫_ℝ * ⟪c, c'⟫_ℝ| ≤ K * t := by
    refine hdef t ht ht1 b b' c c' a ?_ ?_ ?_ hbb hcc
    · intro x hx
      apply hself x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    · intro x hx y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with hy | hy | hy
      · rw [hy]
        exact hBC x hx c (by simp)
      · rw [hy]
        exact hBC x hx c' (by simp)
      · rw [hy, real_inner_comm]
        apply hAB a (by simp) x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        tauto
    · intro x hx
      rw [real_inner_comm]
      apply hAB a (by simp) x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
  have he := three_pair_defects (mul_nonneg (le_of_lt hK) ht)
    haa hbb hcc habdef hacdef hbcdef
  calc
    |⟪a, a'⟫_ℝ| ≤ 2 * (K * t) := he
    _ = (16 * K) * h := by dsimp [t]; ring

/-- Step 2: orthogonal roots belong to an octahedron. -/
theorem octahedron_exists (r : E4) (hr : r ∈ R) (r' : E4) (hr' : r' ∈ R) (h : ⟪r, r'⟫_ℝ = 0) :
    ∃ b ∈ R, ∃ b' ∈ R, ∃ c ∈ R, ∃ c' ∈ R, ⟪b, b'⟫_ℝ = 0 ∧ ⟪c, c'⟫_ℝ = 0 ∧
      (∀ x ∈ ({r, r'} : Set E4), ∀ y ∈ ({b, b', c, c'} : Set E4), ‖x - y‖ = 2) ∧
        ∀ x ∈ ({b, b'} : Set E4), ∀ y ∈ ({c, c'} : Set E4), ‖x - y‖ = 2 := by
  rw [root_range] at hr hr'
  obtain ⟨i, rfl⟩ := hr
  obtain ⟨j, rfl⟩ := hr'
  have hij : OrthI i j := (orth_realZ_iff _ _).mp h
  obtain ⟨b, hib, hjb, b', hib', hjb', hbb',
    c, hic, hjc, hbc, hb'c,
    c', hic', hjc', hbc', hb'c', hcc'⟩ := octahedron_index i j hij
  refine ⟨realZ (rootZ b), root_mem b,
    realZ (rootZ b'), root_mem b',
    realZ (rootZ c), root_mem c,
    realZ (rootZ c'), root_mem c',
    (orth_realZ_iff _ _).mpr hbb',
    (orth_realZ_iff _ _).mpr hcc', ?_, ?_⟩
  · intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl
    all_goals
      apply (norm_realZ_sub_iff _ _).mpr
      assumption
  · intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    all_goals
      apply (norm_realZ_sub_iff _ _).mpr
      assumption

/-! ## Quantitative normalization and Gram–Schmidt estimates -/

private def unitize (x : E4) : E4 := (‖x‖⁻¹ : ℝ) • x

private lemma unitize_inner_zero (x z : E4) (h : ⟪x, z⟫_ℝ = 0) :
    ⟪unitize x, z⟫_ℝ = 0 := by
  simp [unitize, inner_smul_left, h]

private lemma norm_sub_correction (y p : E4) :
    ‖(y - p) - y‖ = ‖p‖ := by
  have h : (y - p) - y = -p := by abel
  rw [h, norm_neg]

private lemma unitize_near (x y : E4) {δ ε : ℝ}
    (hε : 0 ≤ ε) (hxy : ‖x - y‖ ≤ δ)
    (hyy : |⟪y, y⟫_ℝ - 1| ≤ ε) (hsmall : δ + ε < 1) :
    ‖unitize x‖ = 1 ∧ ‖unitize x - y‖ ≤ 2 * δ + ε := by
  have hy2 : |‖y‖ ^ 2 - 1| ≤ ε := by
    simpa only [real_inner_self_eq_norm_sq] using hyy
  have hy : |‖y‖ - 1| ≤ ε := by
    rcases abs_le.mp hy2 with ⟨hl, hu⟩
    apply abs_le.mpr
    constructor
    · by_cases h : ‖y‖ ≤ 1
      · nlinarith [mul_nonneg (norm_nonneg y) (sub_nonneg.mpr h)]
      · linarith
    · by_cases h : ‖y‖ ≤ 1
      · linarith
      · nlinarith [sq_nonneg (‖y‖ - 1)]
  have hxupper : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have hyupper : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
    simpa only [sub_add_cancel, norm_sub_rev] using norm_add_le (y - x) x
  have hx : |‖x‖ - 1| ≤ δ + ε := by
    rcases abs_le.mp hy with ⟨hyl, hyu⟩
    apply abs_le.mpr
    constructor <;> linarith
  have hxpos : 0 < ‖x‖ := by
    have hl := (abs_le.mp hx).1
    linarith
  have hu : ‖unitize x‖ = 1 := by
    dsimp only [unitize]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)]
    exact inv_mul_cancel₀ (ne_of_gt hxpos)
  have hux : ‖unitize x - x‖ ≤ δ + ε := by
    calc
      ‖unitize x - x‖ = ‖(‖x‖⁻¹ - 1) • x‖ := by
        congr 1
        simp only [unitize, sub_smul, one_smul]
      _ = |‖x‖⁻¹ - 1| * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ = |(‖x‖⁻¹ - 1) * ‖x‖| := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg x)]
      _ = |1 - ‖x‖| := by
        congr 1
        rw [sub_mul, inv_mul_cancel₀ (ne_of_gt hxpos), one_mul]
      _ ≤ δ + ε := by
        simpa only [abs_sub_comm] using hx
  refine ⟨hu, ?_⟩
  calc
    ‖unitize x - y‖ = ‖(unitize x - x) + (x - y)‖ := by
      congr 1
      abel
    _ ≤ ‖unitize x - x‖ + ‖x - y‖ := norm_add_le _ _
    _ ≤ 2 * δ + ε := by linarith

private lemma projection_bound {y z u : E4} {ε δ : ℝ}
    (hy : ‖y‖ ≤ 2) (hu : ‖u‖ = 1)
    (hyz : |⟪y, z⟫_ℝ| ≤ ε) (huz : ‖u - z‖ ≤ δ) :
    ‖⟪y, u⟫_ℝ • u‖ ≤ ε + 2 * δ := by
  rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
  calc
    |⟪y, u⟫_ℝ| = |⟪y, z⟫_ℝ + ⟪y, u - z⟫_ℝ| := by
      rw [inner_sub_right]
      congr 1
      ring
    _ ≤ |⟪y, z⟫_ℝ| + |⟪y, u - z⟫_ℝ| := abs_add_le _ _
    _ ≤ ε + 2 * δ := by
      apply add_le_add hyz
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hy huz (norm_nonneg _) (by norm_num))

/-- The finite-dimensional bridge: an orthonormal four-frame is an isometry's frame. -/
private lemma orthonormal_frame_isometry (u : Fin 4 → E4)
    (hu : ∀ i j, ⟪u i, u j⟫_ℝ = if i = j then 1 else 0) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ i, O (EuclideanSpace.single i 1) = u i := by
  have hon : Orthonormal ℝ u := orthonormal_iff_ite.mpr hu
  let b : Module.Basis (Fin 4) ℝ E4 :=
    basisOfLinearIndependentOfCardEqFinrank' u hon.linearIndependent (by simp)
  have hb (i : Fin 4) : b i = u i := by
    simp [b, basisOfLinearIndependentOfCardEqFinrank']
  let T : E4 ≃ₗ[ℝ] E4 :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).trans b.equivFun.symm
  have hT (x : E4) : T x = ∑ i : Fin 4, x i • u i := by
    have hc (i : Fin 4) : b.repr (T x) i = x i := by
      change b.equivFun (b.equivFun.symm (WithLp.ofLp x)) i =
        (WithLp.ofLp x) i
      rw [b.equivFun.apply_symm_apply]
    calc
      T x = ∑ i : Fin 4, b.repr (T x) i • b i := (b.sum_repr _).symm
      _ = ∑ i : Fin 4, x i • u i := by simp only [hc, hb]
  have hinner (x y : E4) : ⟪T x, T y⟫_ℝ = ⟪x, y⟫_ℝ := by
    rw [hT x, hT y]
    simp [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hu,
      PiLp.inner_apply, mul_ite, ite_mul, mul_comm]
  let O : E4 ≃ₗᵢ[ℝ] E4 := LinearEquiv.isometryOfInner T (by
    intro x y
    first
    | exact hinner x y
    | exact (hinner x y).symm)
  refine ⟨O, ?_⟩
  intro i
  change T (EuclideanSpace.single i 1) = u i
  rw [hT]
  simp [EuclideanSpace.single, PiLp.single_apply, ite_smul]

/-- Step 3: four vectors that are orthonormal up to `ε` are within `C ε` of an orthonormal basis. -/
theorem near_orthonormal : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ y : Fin 4 → E4,
    (∀ i j, |⟪y i, y j⟫_ℝ - if i = j then 1 else 0| ≤ ε) →
      ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ i, ‖y i - O (EuclideanSpace.single i 1)‖ ≤ C * ε := by
  refine ⟨1 / 1000, 187, by norm_num, by norm_num, ?_⟩
  intro ε hε hε₀ y hyy
  have hself (i : Fin 4) : |⟪y i, y i⟫_ℝ - 1| ≤ ε := by
    simpa using hyy i i
  have hlink (i j : Fin 4) (hij : i ≠ j) : |⟪y i, y j⟫_ℝ| ≤ ε := by
    simpa [hij] using hyy i j
  have hnorm (i : Fin 4) : ‖y i‖ ≤ 2 := by
    have hi := (abs_le.mp (hself i)).2
    rw [real_inner_self_eq_norm_sq] at hi
    nlinarith [norm_nonneg (y i)]

  let u0 := unitize (y 0)
  have hs0 := unitize_near (y 0) (y 0) (δ := 0) hε
    (by simp) (hself 0) (by linarith)
  have hu0 : ‖u0‖ = 1 := hs0.1
  have he0 : ‖u0 - y 0‖ ≤ ε := by
    simpa only [mul_zero, zero_add] using hs0.2
  have h00 : ⟪u0, u0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu0]
    norm_num
  have hp0 (i : Fin 4) (hi : i ≠ 0) :
      ‖⟪y i, u0⟫_ℝ • u0‖ ≤ 3 * ε := by
    have hh := projection_bound (hnorm i) hu0 (hlink i 0 hi) he0
    linarith

  let x1 := y 1 - ⟪y 1, u0⟫_ℝ • u0
  have hx1 : ‖x1 - y 1‖ ≤ 3 * ε := by
    calc
      ‖x1 - y 1‖ = ‖⟪y 1, u0⟫_ℝ • u0‖ := norm_sub_correction _ _
      _ ≤ 3 * ε := hp0 1 (by decide)
  let u1 := unitize x1
  have hs1 := unitize_near x1 (y 1) hε hx1 (hself 1) (by linarith)
  have hu1 : ‖u1‖ = 1 := hs1.1
  have he1 : ‖u1 - y 1‖ ≤ 7 * ε := by
    have hh := hs1.2
    change ‖u1 - y 1‖ ≤ 2 * (3 * ε) + ε at hh
    linarith
  have h10 : ⟪u1, u0⟫_ℝ = 0 := by
    apply unitize_inner_zero
    simp [x1, inner_sub_left, inner_smul_left, h00, hu0]
  have h01 : ⟪u0, u1⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact h10
  have h11 : ⟪u1, u1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu1]
    norm_num
  have hp1 (i : Fin 4) (hi : i ≠ 1) :
      ‖⟪y i, u1⟫_ℝ • u1‖ ≤ 15 * ε := by
    have hh := projection_bound (hnorm i) hu1 (hlink i 1 hi) he1
    linarith

  let x2 := y 2 - (⟪y 2, u0⟫_ℝ • u0 + ⟪y 2, u1⟫_ℝ • u1)
  have hx2 : ‖x2 - y 2‖ ≤ 18 * ε := by
    calc
      ‖x2 - y 2‖ = ‖⟪y 2, u0⟫_ℝ • u0 + ⟪y 2, u1⟫_ℝ • u1‖ :=
        norm_sub_correction _ _
      _ ≤ ‖⟪y 2, u0⟫_ℝ • u0‖ + ‖⟪y 2, u1⟫_ℝ • u1‖ :=
        norm_add_le _ _
      _ ≤ 18 * ε := by
        linarith [hp0 2 (by decide), hp1 2 (by decide)]
  let u2 := unitize x2
  have hs2 := unitize_near x2 (y 2) hε hx2 (hself 2) (by linarith)
  have hu2 : ‖u2‖ = 1 := hs2.1
  have he2 : ‖u2 - y 2‖ ≤ 37 * ε := by
    have hh := hs2.2
    change ‖u2 - y 2‖ ≤ 2 * (18 * ε) + ε at hh
    linarith
  have h20 : ⟪u2, u0⟫_ℝ = 0 := by
    apply unitize_inner_zero
    simp [x2, inner_sub_left, inner_add_left, inner_smul_left, h00, h10, hu0]
  have h21 : ⟪u2, u1⟫_ℝ = 0 := by
    apply unitize_inner_zero
    simp [x2, inner_sub_left, inner_add_left, inner_smul_left, h01, h11, hu1]
  have h02 : ⟪u0, u2⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact h20
  have h12 : ⟪u1, u2⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact h21
  have h22 : ⟪u2, u2⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu2]
    norm_num
  have hp2 (i : Fin 4) (hi : i ≠ 2) :
      ‖⟪y i, u2⟫_ℝ • u2‖ ≤ 75 * ε := by
    have hh := projection_bound (hnorm i) hu2 (hlink i 2 hi) he2
    linarith

  let x3 := y 3 -
    ((⟪y 3, u0⟫_ℝ • u0 + ⟪y 3, u1⟫_ℝ • u1) + ⟪y 3, u2⟫_ℝ • u2)
  have hx3 : ‖x3 - y 3‖ ≤ 93 * ε := by
    calc
      ‖x3 - y 3‖ =
          ‖(⟪y 3, u0⟫_ℝ • u0 + ⟪y 3, u1⟫_ℝ • u1) +
            ⟪y 3, u2⟫_ℝ • u2‖ :=
        norm_sub_correction _ _
      _ ≤ (‖⟪y 3, u0⟫_ℝ • u0‖ + ‖⟪y 3, u1⟫_ℝ • u1‖) +
          ‖⟪y 3, u2⟫_ℝ • u2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 93 * ε := by
        linarith [hp0 3 (by decide), hp1 3 (by decide), hp2 3 (by decide)]
  let u3 := unitize x3
  have hs3 := unitize_near x3 (y 3) hε hx3 (hself 3) (by linarith)
  have hu3 : ‖u3‖ = 1 := hs3.1
  have he3 : ‖u3 - y 3‖ ≤ 187 * ε := by
    have hh := hs3.2
    change ‖u3 - y 3‖ ≤ 2 * (93 * ε) + ε at hh
    linarith
  have h30 : ⟪u3, u0⟫_ℝ = 0 := by
    apply unitize_inner_zero
    simp [x3, inner_sub_left, inner_add_left, inner_smul_left,
      h00, h10, h20, hu0]
  have h31 : ⟪u3, u1⟫_ℝ = 0 := by
    apply unitize_inner_zero
    simp [x3, inner_sub_left, inner_add_left, inner_smul_left,
      h01, h11, h21, hu1]
  have h32 : ⟪u3, u2⟫_ℝ = 0 := by
    apply unitize_inner_zero
    simp [x3, inner_sub_left, inner_add_left, inner_smul_left,
      h02, h12, h22, hu2]
  have h03 : ⟪u0, u3⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact h30
  have h13 : ⟪u1, u3⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact h31
  have h23 : ⟪u2, u3⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact h32
  have h33 : ⟪u3, u3⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu3]
    norm_num

  let u : Fin 4 → E4 := ![u0, u1, u2, u3]
  have hframe : ∀ i j, ⟪u i, u j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [u, h00, h01, h02, h03, h10, h11, h12, h13,
        h20, h21, h22, h23, h30, h31, h32, h33, hu0, hu1, hu2, hu3]
  obtain ⟨O, hO⟩ := orthonormal_frame_isometry u hframe
  refine ⟨O, ?_⟩
  intro i
  rw [hO i, norm_sub_rev]
  fin_cases i
  · change ‖u0 - y 0‖ ≤ 187 * ε
    linarith
  · change ‖u1 - y 1‖ ≤ 187 * ε
    linarith
  · change ‖u2 - y 2‖ ≤ 187 * ε
    linarith
  · change ‖u3 - y 3‖ ≤ 187 * ε
    exact he3

/-- Step 4: every root has eight linked roots, and their sum is `4 r`. -/
theorem linked_sum (hR : R.Finite) (r : E4) (hr : r ∈ R) :
    (hR.toFinset.filter fun s => ‖s - r‖ = 2).card = 8 ∧ ∑ s ∈ hR.toFinset.filter (fun s => ‖s - r‖ = 2), s = (4 : ℝ) • r := by
  rw [root_range] at hr
  obtain ⟨i, rfl⟩ := hr
  let S : Finset RootIndex :=
    Finset.univ.filter (fun j : RootIndex => LinkedI j i)
  have hfilter :
      hR.toFinset.filter (fun s => ‖s - realZ (rootZ i)‖ = 2) =
        S.image (fun j => realZ (rootZ j)) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hs
      have hsR : s ∈ R := by simpa using hs
      rw [root_range] at hsR
      obtain ⟨j, rfl⟩ := hsR
      apply Finset.mem_image.mpr
      refine ⟨j, ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (norm_realZ_sub_iff _ _).mp hd⟩
    · intro hs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      apply Finset.mem_filter.mpr
      refine ⟨?_, (norm_realZ_sub_iff _ _).mpr
        (Finset.mem_filter.mp hj).2⟩
      simpa using root_mem j
  constructor
  · rw [hfilter, Finset.card_image_of_injective _ real_root_injective]
    exact (linked_index i).1
  · rw [hfilter]
    rw [Finset.sum_image]
    · ext k
      let ev : E4 →+ ℝ :=
        { toFun := fun x => x k
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      change ev (∑ j ∈ S, realZ (rootZ j)) =
        (4 : ℝ) * (rootZ i k : ℝ)
      rw [map_sum]
      change (∑ j ∈ S, (rootZ j k : ℝ)) =
        (4 : ℝ) * (rootZ i k : ℝ)
      exact_mod_cast (linked_index i).2 k
    · intro x hx y hy hxy
      exact real_root_injective hxy

end D4Crystallization
