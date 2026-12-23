-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Core.StarSteps
public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.Shells
public import Mathlib.Tactic

/-!
# Linear rigidity of the star of the 24-cell
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

private lemma star_root_nonempty : R.Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i : Fin 4 => if i = 0 then 2 else 0), ?_⟩
  rw [eq_1_3_root_shell_proof.1]
  exact Or.inl ⟨0, 1, Or.inl rfl, by simp⟩

private lemma star_square_error {h s : ℝ}
    (hh : 0 ≤ h) (h1 : h ≤ 1) (hs : |s - 2| ≤ h) :
    |s ^ 2 - 4| ≤ 5 * h := by
  obtain ⟨hslo, hshi⟩ := abs_le.mp hs
  have hs0 : 0 ≤ s + 2 := by linarith
  have hs5 : |s + 2| ≤ 5 := by
    rw [abs_of_nonneg hs0]
    linarith
  calc
    |s ^ 2 - 4| = |s - 2| * |s + 2| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ h * 5 := mul_le_mul hs hs5 (abs_nonneg _) hh
    _ = 5 * h := by ring

private lemma star_linked_inner_error {h : ℝ}
    (hh : 0 ≤ h) (h1 : h ≤ 1) (a b : E4)
    (ha : |‖a‖ - 2| ≤ h) (hb : |‖b‖ - 2| ≤ h)
    (hab : |‖a - b‖ - 2| ≤ h) :
    |⟪a, b⟫_ℝ - 2| ≤ 8 * h := by
  have hsa := star_square_error hh h1 ha
  have hsb := star_square_error hh h1 hb
  have hsab := star_square_error hh h1 hab
  have hid : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * ⟪a, b⟫_ℝ := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
    rw [real_inner_comm b a]
    ring
  obtain ⟨halo, hahi⟩ := abs_le.mp hsa
  obtain ⟨hblo, hbhi⟩ := abs_le.mp hsb
  obtain ⟨hablo, habhi⟩ := abs_le.mp hsab
  apply abs_le.mpr
  constructor <;> nlinarith

private lemma star_root_inner_perturbation (ε : ℝ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (x : E4 → E4)
    (hx : ∀ r ∈ R, ‖x r - r‖ ≤ ε)
    (r : E4) (hr : r ∈ R) (s : E4) (hs : s ∈ R) :
    |⟪x r, x s⟫_ℝ - ⟪r, s⟫_ℝ| ≤ 5 * ε := by
  have hxs : ‖x s‖ ≤ 3 := by
    calc
      ‖x s‖ = ‖(x s - s) + s‖ := by
        congr 1
        abel
      _ ≤ ‖x s - s‖ + ‖s‖ := norm_add_le _ _
      _ ≤ 3 := by
        rw [hs.2]
        linarith [hx s hs]
  calc
    |⟪x r, x s⟫_ℝ - ⟪r, s⟫_ℝ| =
        |⟪x r - r, x s⟫_ℝ + ⟪r, x s - s⟫_ℝ| := by
      congr 1
      simp only [inner_sub_left, inner_sub_right]
      ring
    _ ≤ |⟪x r - r, x s⟫_ℝ| + |⟪r, x s - s⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖x r - r‖ * ‖x s‖ + ‖r‖ * ‖x s - s‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ε * 3 + 2 * ε := by
      apply add_le_add
      · exact mul_le_mul (hx r hr) hxs (norm_nonneg _) hε
      · rw [hr.2]
        exact mul_le_mul_of_nonneg_left (hx s hs) (by norm_num)
    _ = 5 * ε := by ring

/-- Transfer the octahedron estimate to all orthogonal pairs of roots. -/
private lemma star_orthogonal_control :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ ε₀ → ∀ x : E4 → E4,
        (∀ r ∈ R, ‖x r - r‖ ≤ ε₀) →
        (∀ r ∈ R, |‖x r‖ - 2| ≤ h) →
        (∀ r ∈ R, ∀ s ∈ R, ‖r - s‖ = 2 → |‖x r - x s‖ - 2| ≤ h) →
        ∀ r ∈ R, ∀ s ∈ R, ⟪r, s⟫_ℝ = 0 →
          |⟪x r, x s⟫_ℝ| ≤ C * h := by
  obtain ⟨δ, C, hδ, hC, hoct⟩ := octahedron_orthogonal
  refine ⟨min δ (1 / 10), C, lt_min hδ (by norm_num), hC, ?_⟩
  intro h hh hsmall x hx hn hl r hr s hs hrs
  have he : min δ (1 / 10 : ℝ) ≤ 1 / 10 := min_le_right _ _
  have he0 : 0 ≤ min δ (1 / 10 : ℝ) :=
    le_of_lt (lt_min hδ (by norm_num))
  have he1 : min δ (1 / 10 : ℝ) ≤ 1 := by linarith
  have hcoarse (u : E4) (hu : u ∈ R) (v : E4) (hv : v ∈ R)
      (huv : ⟪u, v⟫_ℝ = 0) :
      |⟪x u, x v⟫_ℝ| ≤ 1 / 2 := by
    have hp := star_root_inner_perturbation
      (min δ (1 / 10)) he0 he1 x hx u hu v hv
    rw [huv, sub_zero] at hp
    linarith
  obtain ⟨b, hb, b', hb', c, hc, c', hc', hbb, hcc, hab, hbc⟩ :=
    octahedron_exists r hr s hs hrs
  refine hoct h hh (hsmall.trans (min_le_left _ _))
    (x r) (x s) (x b) (x b') (x c) (x c') ?_ ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact hn _ hr
      | exact hn _ hs
      | exact hn _ hb
      | exact hn _ hb'
      | exact hn _ hc
      | exact hn _ hc'
  · intro z hz w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hw
    rcases hz with rfl | rfl <;>
      rcases hw with rfl | rfl | rfl | rfl
    all_goals
      apply hl _ (by assumption) _ (by assumption)
      exact hab _ (by simp) _ (by simp)
  · intro z hz w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hw
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
    all_goals
      apply hl _ (by assumption) _ (by assumption)
      exact hbc _ (by simp) _ (by simp)
  · exact hcoarse r hr s hs hrs
  · exact hcoarse b hb b' hb' hbb
  · exact hcoarse c hc c' hc' hcc

/-- Spoke and off-diagonal inner-product estimates give an approximate frame. -/
private lemma star_frame_control (A : ℝ) (hA : 0 < A) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ ε₀ → ∀ y : Fin 4 → E4,
        (∀ i, |‖y i‖ - 2| ≤ h) →
        (∀ i j, i ≠ j → |⟪y i, y j⟫_ℝ| ≤ A * h) →
        ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ i,
          ‖(1 / 2 : ℝ) • y i - O (EuclideanSpace.single i 1)‖ ≤ C * h := by
  obtain ⟨δ, K, hδ, hK, hnear⟩ := near_orthonormal
  have hA2 : 0 < A + 2 := by linarith
  refine ⟨min 1 (δ / (A + 2)), K * (A + 2),
    lt_min zero_lt_one (div_pos hδ hA2), mul_pos hK hA2, ?_⟩
  intro h hh hsmall y hn hi
  have hh1 : h ≤ 1 := hsmall.trans (min_le_left _ _)
  have hhδ : (A + 2) * h ≤ δ := by
    have hd : h ≤ δ / (A + 2) := hsmall.trans (min_le_right _ _)
    have hm := (le_div_iff₀ hA2).mp hd
    nlinarith
  have hscale (i j : Fin 4) :
      ⟪(1 / 2 : ℝ) • y i, (1 / 2 : ℝ) • y j⟫_ℝ =
        (1 / 4 : ℝ) * ⟪y i, y j⟫_ℝ := by
    simp [inner_smul_left, inner_smul_right] <;> ring
  have hg : ∀ i j,
      |⟪(1 / 2 : ℝ) • y i, (1 / 2 : ℝ) • y j⟫_ℝ -
        if i = j then 1 else 0| ≤ (A + 2) * h := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      rw [hscale, real_inner_self_eq_norm_sq]
      have heq : (1 / 4 : ℝ) * ‖y i‖ ^ 2 - 1 =
          (1 / 4 : ℝ) * (‖y i‖ ^ 2 - 4) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hs := mul_le_mul_of_nonneg_left
        (star_square_error hh hh1 (hn i)) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      nlinarith [mul_nonneg hA.le hh]
    · simp only [hij, ite_false, sub_zero]
      rw [hscale, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hs := mul_le_mul_of_nonneg_left
        (hi i j hij) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      nlinarith [mul_nonneg hA.le hh]
  obtain ⟨O, hO⟩ := hnear ((A + 2) * h) (mul_nonneg hA2.le hh) hhδ
    (fun i => (1 / 2 : ℝ) • y i) hg
  refine ⟨O, ?_⟩
  intro i
  simpa [mul_assoc] using hO i

private def star_axis (i : Fin 4) (σ : ℝ) : E4 :=
  WithLp.toLp 2 (fun j => if j = i then 2 * σ else 0)

private lemma star_axis_mem (i : Fin 4) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) : star_axis i σ ∈ R := by
  rw [eq_1_3_root_shell_proof.1]
  exact Or.inl ⟨i, σ, hσ, rfl⟩

private lemma star_axis_eq_smul (i : Fin 4) (σ : ℝ) :
    star_axis i σ = (2 * σ) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [star_axis, EuclideanSpace.single, PiLp.single_apply, mul_ite]

private lemma star_axis_orthogonal (i j : Fin 4) (hij : i ≠ j)
    (σ τ : ℝ) :
    ⟪star_axis i σ, star_axis j τ⟫_ℝ = 0 := by
  rw [star_axis_eq_smul, star_axis_eq_smul]
  simp [inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.single,
    PiLp.single_apply, hij, Ne.symm hij]

private lemma star_axis_link (r : E4) (hr : r ∈ R)
    (hs : ∀ j, r j = 1 ∨ r j = -1) (i : Fin 4) :
    ‖r - star_axis i (r i)‖ = 2 := by
  have hp : star_axis i (r i) ∈ R := star_axis_mem i (r i) (hs i)
  have hi : ⟪r, star_axis i (r i)⟫_ℝ = 2 := by
    rw [star_axis_eq_smul, inner_smul_right, EuclideanSpace.inner_single_right]
    rcases hs i with hi | hi <;> simp [hi]
  have hid :
      ‖r - star_axis i (r i)‖ ^ 2 =
        ‖r‖ ^ 2 + ‖star_axis i (r i)‖ ^ 2 -
          2 * ⟪r, star_axis i (r i)⟫_ℝ := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
    rw [real_inner_comm (star_axis i (r i)) r]
    ring
  rw [hr.2, hp.2, hi] at hid
  nlinarith [norm_nonneg (r - star_axis i (r i))]

private lemma star_norm_sq (v : E4) :
    ‖v‖ ^ 2 = ∑ i, (v i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change v i * v i = (v i) ^ 2
  ring

private lemma star_norm_le_four_mul (v : E4) (d : ℝ)
    (hd : 0 ≤ d) (hv : ∀ i, |v i| ≤ d) :
    ‖v‖ ≤ 4 * d := by
  have hs (i : Fin 4) : (v i) ^ 2 ≤ d ^ 2 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hv i)
    have hm : 0 ≤ (d - v i) * (d + v i) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hn := star_norm_sq v
  rw [Fin.sum_univ_four] at hn
  have hs0 := hs 0
  have hs1 := hs 1
  have hs2 := hs 2
  have hs3 := hs 3
  by_contra h
  have hpos : 0 < ‖v‖ - 4 * d := by linarith
  have hsum : 0 < ‖v‖ + 4 * d := by linarith [norm_nonneg v]
  have hm := mul_pos hpos hsum
  nlinarith [sq_nonneg d]

private lemma star_coordinate_error (O : E4 ≃ₗᵢ[ℝ] E4)
    (u v : E4) (d : ℝ) (hd : 0 ≤ d)
    (hc : ∀ i,
      |⟪u, O (EuclideanSpace.single i 1)⟫_ℝ - v i| ≤ d) :
    ‖u - O v‖ ≤ 4 * d := by
  have he (i : Fin 4) :
      ⟪u, O (EuclideanSpace.single i 1)⟫_ℝ = (O.symm u) i := by
    have hm := O.inner_map_map (O.symm u) (EuclideanSpace.single i (1 : ℝ))
    simpa [EuclideanSpace.inner_single_right] using hm
  have hc' (i : Fin 4) : |(O.symm u - v) i| ≤ d := by
    change |(O.symm u) i - v i| ≤ d
    rw [← he i]
    exact hc i
  calc
    ‖u - O v‖ = ‖O (O.symm u - v)‖ := by
      rw [map_sub, O.apply_symm_apply]
    _ = ‖O.symm u - v‖ := O.norm_map _
    _ ≤ 4 * d := star_norm_le_four_mul _ d hd hc'

/-- A negative axial vector is recovered from its norm, transverse coordinates,
and the coarse choice of its sign. -/
private lemma star_antipodal_estimate (K h : ℝ)
    (hK : 0 ≤ K) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (O : E4 ≃ₗᵢ[ℝ] E4) (i : Fin 4) (u : E4)
    (hn : |‖u‖ - 2| ≤ h)
    (hneg : ⟪u, O (EuclideanSpace.single i 1)⟫_ℝ ≤ -1)
    (hoff : ∀ j, j ≠ i →
      |⟪u, O (EuclideanSpace.single j 1)⟫_ℝ| ≤ K * h) :
    ‖u - O (star_axis i (-1))‖ ≤ 4 * (5 + 4 * K ^ 2 + K) * h := by
  let c : Fin 4 → ℝ := fun j => ⟪u, O (EuclideanSpace.single j 1)⟫_ℝ
  have hc (j : Fin 4) : (O.symm u) j = c j := by
    have hm := O.inner_map_map (O.symm u) (EuclideanSpace.single j (1 : ℝ))
    simpa [c, EuclideanSpace.inner_single_right] using hm.symm
  have hsum : ‖u‖ ^ 2 = ∑ j, (c j) ^ 2 := by
    calc
      ‖u‖ ^ 2 = ‖O.symm u‖ ^ 2 := by rw [O.symm.norm_map]
      _ = ∑ j, ((O.symm u) j) ^ 2 := star_norm_sq _
      _ = ∑ j, (c j) ^ 2 := by simp_rw [hc]
  have hhh : h ^ 2 ≤ h := by nlinarith
  have hterm (j : Fin 4) :
      (c j) ^ 2 ≤ (if j = i then (c i) ^ 2 else 0) + K ^ 2 * h := by
    by_cases hji : j = i
    · subst j
      simp only [ite_true]
      nlinarith [mul_nonneg (sq_nonneg K) hh]
    · simp only [if_neg hji, zero_add]
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hoff j hji)
      have hm : 0 ≤ (K * h - c j) * (K * h + c j) := by
        apply mul_nonneg <;> dsimp [c] <;> linarith
      have hm' := mul_le_mul_of_nonneg_left hhh (sq_nonneg K)
      nlinarith
  have htotal : ‖u‖ ^ 2 ≤ (c i) ^ 2 + 4 * K ^ 2 * h := by
    rw [hsum]
    calc
      ∑ j, (c j) ^ 2 ≤
          ∑ j : Fin 4, ((if j = i then (c i) ^ 2 else 0) + K ^ 2 * h) :=
        Finset.sum_le_sum fun j _ => hterm j
      _ = (c i) ^ 2 + 4 * K ^ 2 * h := by
        simp [Finset.sum_add_distrib] <;> ring
  have hsingle : (c i) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [hsum]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
  have hsq := star_square_error hh hh1 hn
  have hci : |(c i) ^ 2 - 4| ≤ (5 + 4 * K ^ 2) * h := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hsq
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (sq_nonneg K) hh]
  have hfac : 1 ≤ |c i - 2| := by
    have hni : c i ≤ -1 := hneg
    rw [abs_of_nonpos (by linarith : c i - 2 ≤ 0)]
    linarith
  have habs : |c i + 2| ≤ (5 + 4 * K ^ 2) * h := by
    calc
      |c i + 2| ≤ |c i + 2| * |c i - 2| := by
        nlinarith [mul_nonneg (abs_nonneg (c i + 2)) (sub_nonneg.mpr hfac)]
      _ = |(c i) ^ 2 - 4| := by
        rw [← abs_mul]
        congr 1
        ring
      _ ≤ (5 + 4 * K ^ 2) * h := hci
  have hL : 0 ≤ 5 + 4 * K ^ 2 + K := by positivity
  calc
    ‖u - O (star_axis i (-1))‖ ≤
        4 * ((5 + 4 * K ^ 2 + K) * h) := by
      apply star_coordinate_error O u (star_axis i (-1))
        ((5 + 4 * K ^ 2 + K) * h) (mul_nonneg hL hh)
      intro j
      by_cases hji : j = i
      · subst j
        have hb : |c i + 2| ≤ (5 + 4 * K ^ 2 + K) * h := by
          nlinarith [mul_nonneg hK hh]
        simpa [star_axis, c] using hb
      · have hb :
            |⟪u, O (EuclideanSpace.single j 1)⟫_ℝ| ≤
              (5 + 4 * K ^ 2 + K) * h := by
          have ho := hoff j hji
          nlinarith [mul_nonneg (sq_nonneg K) hh]
        simpa [star_axis, hji] using hb
    _ = 4 * (5 + 4 * K ^ 2 + K) * h := by ring

/--
Reconstruction step: use an approximate frame and the controlled root
inner products to recover every root, including the negative axial roots.
-/
private lemma star_reconstruction (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ ε₀ → ∀ x : E4 → E4,
        (∀ r ∈ R, ‖x r - r‖ ≤ ε₀) →
        (∀ r ∈ R, |‖x r‖ - 2| ≤ h) →
        (∀ r ∈ R, ∀ s ∈ R, ‖r - s‖ = 2 →
          |⟪x r, x s⟫_ℝ - 2| ≤ 8 * h) →
        (∀ r ∈ R, ∀ s ∈ R, ⟪r, s⟫_ℝ = 0 →
          |⟪x r, x s⟫_ℝ| ≤ A * h) →
        (∀ v : Fin 4 → E4, (∀ i, v i ∈ R) →
          (∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0) →
          ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ i,
            ‖(1 / 2 : ℝ) • x (v i) -
              O (EuclideanSpace.single i 1)‖ ≤ B * h) →
        ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ r ∈ R, ‖x r - O r‖ ≤ C * h := by
  let ε : ℝ := min 1 (1 / (10 * (B + 1)))
  let K : ℝ := A + 3 * B + 1
  let D : ℝ := 4 * (5 + 4 * K ^ 2 + K) + 2 * B + 1
  let E : ℝ := 8 + 3 * D
  let C : ℝ := D + 4 * E + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min zero_lt_one (div_pos zero_lt_one (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεdiv : ε ≤ 1 / (10 * (B + 1)) := min_le_right _ _
  have hεprod : ε * (10 * (B + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 10 * (B + 1))).mp hεdiv
  have hDC : D ≤ C := by
    dsimp [C]
    linarith
  refine ⟨ε, C, hε, hC, ?_⟩
  intro h hh hsmall x hx hn hl ho hf
  have hh1 : h ≤ 1 := hsmall.trans hε1
  have hpos (i : Fin 4) : star_axis i 1 ∈ R :=
    star_axis_mem i 1 (Or.inl rfl)
  have hnegroot (i : Fin 4) : star_axis i (-1) ∈ R :=
    star_axis_mem i (-1) (Or.inr rfl)
  obtain ⟨O, hO⟩ := hf (fun i => star_axis i 1) hpos
    (fun i j hij => star_axis_orthogonal i j hij 1 1)
  have hnorm (r : E4) (hr : r ∈ R) : ‖x r‖ ≤ 3 := by
    have hu := (abs_le.mp (hn r hr)).2
    linarith
  have hcoord (r : E4) (hr : r ∈ R) (j : Fin 4) :
      |⟪x r, O (EuclideanSpace.single j 1)⟫_ℝ -
          (1 / 2 : ℝ) * ⟪x r, x (star_axis j 1)⟫_ℝ| ≤
        3 * B * h := by
    calc
      |⟪x r, O (EuclideanSpace.single j 1)⟫_ℝ -
          (1 / 2 : ℝ) * ⟪x r, x (star_axis j 1)⟫_ℝ| =
          |⟪x r, O (EuclideanSpace.single j 1) -
            (1 / 2 : ℝ) • x (star_axis j 1)⟫_ℝ| := by
        rw [inner_sub_right, inner_smul_right]
      _ ≤ ‖x r‖ * ‖O (EuclideanSpace.single j 1) -
            (1 / 2 : ℝ) • x (star_axis j 1)‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ 3 * (B * h) := by
        apply mul_le_mul (hnorm r hr)
        · rw [norm_sub_rev]
          exact hO j
        · exact norm_nonneg _
        · norm_num
      _ = 3 * B * h := by ring
  have hpositive (i : Fin 4) :
      ‖x (star_axis i 1) - O (star_axis i 1)‖ ≤ 2 * B * h := by
    have heq :
        x (star_axis i 1) - O (star_axis i 1) =
          (2 : ℝ) • ((1 / 2 : ℝ) • x (star_axis i 1) -
            O (EuclideanSpace.single i 1)) := by
      rw [star_axis_eq_smul, map_smul, smul_sub, smul_smul]
      norm_num
    rw [heq, norm_smul]
    norm_num
    nlinarith [hO i]
  have hnegative (i : Fin 4) :
      ‖x (star_axis i (-1)) - O (star_axis i (-1))‖ ≤ D * h := by
    have hraw :
        ⟪star_axis i (-1), star_axis i 1⟫_ℝ = -4 := by
      simp [star_axis_eq_smul, inner_smul_left, inner_smul_right,
        EuclideanSpace.inner_single_left, EuclideanSpace.single,
        PiLp.single_apply] <;> norm_num
    have hp := star_root_inner_perturbation ε hε.le hε1 x hx
      (star_axis i (-1)) (hnegroot i) (star_axis i 1) (hpos i)
    rw [hraw] at hp
    have hsign :
        ⟪x (star_axis i (-1)), O (EuclideanSpace.single i 1)⟫_ℝ ≤ -1 := by
      have hu := (abs_le.mp (hcoord (star_axis i (-1)) (hnegroot i) i)).2
      have hp' := (abs_le.mp hp).2
      have hBh : B * h ≤ B * ε :=
        mul_le_mul_of_nonneg_left hsmall hB.le
      nlinarith [mul_nonneg hB.le hε.le]
    have hoff (j : Fin 4) (hji : j ≠ i) :
        |⟪x (star_axis i (-1)), O (EuclideanSpace.single j 1)⟫_ℝ| ≤
          K * h := by
      have ha := ho (star_axis i (-1)) (hnegroot i)
        (star_axis j 1) (hpos j)
        (star_axis_orthogonal i j (Ne.symm hji) (-1) 1)
      have hb := hcoord (star_axis i (-1)) (hnegroot i) j
      obtain ⟨halo, hahi⟩ := abs_le.mp ha
      obtain ⟨hblo, hbhi⟩ := abs_le.mp hb
      apply abs_le.mpr
      dsimp [K]
      constructor <;> nlinarith [mul_nonneg hA.le hh]
    have hb := star_antipodal_estimate K h hK.le hh hh1 O i
      (x (star_axis i (-1))) (hn _ (hnegroot i)) hsign hoff
    exact hb.trans (mul_le_mul_of_nonneg_right
      (by dsimp [D]; linarith) hh)
  have hsigned (i : Fin 4) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      ‖x (star_axis i σ) - O (star_axis i σ)‖ ≤ D * h := by
    rcases hσ with rfl | rfl
    · exact (hpositive i).trans (mul_le_mul_of_nonneg_right
        (by dsimp [D]; nlinarith [sq_nonneg K]) hh)
    · exact hnegative i
  refine ⟨O, ?_⟩
  intro r hr
  have hcases := hr
  rw [eq_1_3_root_shell_proof.1] at hcases
  rcases hcases with ⟨i, σ, hσ, heq⟩ | hsign
  · change r = star_axis i σ at heq
    subst r
    exact (hsigned i σ hσ).trans (mul_le_mul_of_nonneg_right hDC hh)
  · have hcoordinates (i : Fin 4) :
        |⟪x r, O (EuclideanSpace.single i 1)⟫_ℝ - r i| ≤ E * h := by
      let p : E4 := star_axis i (r i)
      have hpR : p ∈ R := star_axis_mem i (r i) (hsign i)
      have hdist : ‖r - p‖ = 2 := star_axis_link r hr hsign i
      have hpe : ‖x p - O p‖ ≤ D * h := hsigned i (r i) (hsign i)
      have he :
          |⟪x r, O p⟫_ℝ - ⟪x r, x p⟫_ℝ| ≤ 3 * D * h := by
        calc
          |⟪x r, O p⟫_ℝ - ⟪x r, x p⟫_ℝ| =
              |⟪x r, O p - x p⟫_ℝ| := by rw [inner_sub_right]
          _ ≤ ‖x r‖ * ‖O p - x p‖ := abs_real_inner_le_norm _ _
          _ ≤ 3 * (D * h) := by
            apply mul_le_mul (hnorm r hr)
            · rw [norm_sub_rev]
              exact hpe
            · exact norm_nonneg _
            · norm_num
          _ = 3 * D * h := by ring
      have ha : |⟪x r, O p⟫_ℝ - 2| ≤ E * h := by
        calc
          |⟪x r, O p⟫_ℝ - 2| =
              |(⟪x r, O p⟫_ℝ - ⟪x r, x p⟫_ℝ) +
                (⟪x r, x p⟫_ℝ - 2)| := by
            congr 1
            ring
          _ ≤ |⟪x r, O p⟫_ℝ - ⟪x r, x p⟫_ℝ| +
                |⟪x r, x p⟫_ℝ - 2| := abs_add_le _ _
          _ ≤ 3 * D * h + 8 * h :=
            add_le_add he (hl r hr p hpR hdist)
          _ = E * h := by dsimp [E]; ring
      change |⟪x r, O (star_axis i (r i))⟫_ℝ - 2| ≤ E * h at ha
      rw [star_axis_eq_smul, map_smul, inner_smul_right] at ha
      rcases hsign i with hi | hi
      · rw [hi] at ha ⊢
        obtain ⟨hlo, hhi⟩ := abs_le.mp ha
        apply abs_le.mpr
        constructor <;> nlinarith [mul_nonneg hE.le hh]
      · rw [hi] at ha ⊢
        obtain ⟨hlo, hhi⟩ := abs_le.mp ha
        apply abs_le.mpr
        constructor <;> nlinarith [mul_nonneg hE.le hh]
    calc
      ‖x r - O r‖ ≤ 4 * (E * h) :=
        star_coordinate_error O (x r) r (E * h)
          (mul_nonneg hE.le hh) hcoordinates
      _ ≤ C * h := by
        dsimp [C]
        nlinarith [mul_nonneg hD.le hh]

/-- 24 points near the roots, with spokes and link edges within `h` of `2`, are within `C h` of a rotated copy of
the root shell. -/
theorem star_rigidity : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ ε₀ → ∀ x : E4 → E4,
    (∀ r ∈ R, ‖x r - r‖ ≤ ε₀) → (∀ r ∈ R, |‖x r‖ - 2| ≤ h) →
      (∀ r ∈ R, ∀ r' ∈ R, ‖r - r'‖ = 2 → |‖x r - x r'‖ - 2| ≤ h) →
        ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ r ∈ R, ‖x r - O r‖ ≤ C * h := by
  obtain ⟨δ₁, A, hδ₁, hA, horth⟩ := star_orthogonal_control
  obtain ⟨δ₂, B, hδ₂, hB, hframe⟩ := star_frame_control A hA
  obtain ⟨δ₃, C, hδ₃, hC, hrec⟩ := star_reconstruction A B hA hB
  let ε : ℝ := min 1 (min δ₁ (min δ₂ δ₃))
  have hε : 0 < ε :=
    lt_min zero_lt_one (lt_min hδ₁ (lt_min hδ₂ hδ₃))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε₂ : ε ≤ δ₁ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hε₃ : ε ≤ δ₂ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₄ : ε ≤ δ₃ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, C, hε, hC, ?_⟩
  intro h hh hsmall x hx hn hl
  have ho : ∀ r ∈ R, ∀ s ∈ R, ⟪r, s⟫_ℝ = 0 →
      |⟪x r, x s⟫_ℝ| ≤ A * h :=
    horth h hh (hsmall.trans hε₂) x
      (fun r hr => (hx r hr).trans hε₂) hn hl
  refine hrec h hh (hsmall.trans hε₄) x
    (fun r hr => (hx r hr).trans hε₄) hn ?_ ho ?_
  · intro r hr s hs hrs
    exact star_linked_inner_error hh (hsmall.trans hε1)
      (x r) (x s) (hn r hr) (hn s hs) (hl r hr s hs hrs)
  · intro v hv hvorth
    exact hframe h hh (hsmall.trans hε₃) (fun i => x (v i))
      (fun i => hn (v i) (hv i))
      (fun i j hij => ho (v i) (hv i) (v j) (hv j) (hvorth i j hij))

private lemma star_root_finite : R.Finite := by
  apply Set.finite_of_ncard_pos
  rw [eq_1_3_root_shell_proof.2]
  norm_num

private def star_roots : Finset E4 := star_root_finite.toFinset

private lemma star_mem_roots {r : E4} : r ∈ star_roots ↔ r ∈ R := by
  simp [star_roots]

private lemma star_roots_card : star_roots.card = 24 := by
  change star_root_finite.toFinset.card = 24
  rw [← Set.ncard_eq_toFinset_card R star_root_finite]
  exact eq_1_3_root_shell_proof.2

private def star_links (r : E4) : Finset E4 :=
  star_roots.filter fun s => ‖s - r‖ = 2

private lemma star_mem_links {r s : E4} :
    s ∈ star_links r ↔ s ∈ R ∧ ‖s - r‖ = 2 := by
  simp [star_links, star_mem_roots]

private lemma star_links_data (r : E4) (hr : r ∈ R) :
    (star_links r).card = 8 ∧
      ∑ s ∈ star_links r, s = (4 : ℝ) • r := by
  simpa only [star_links, star_roots] using linked_sum star_root_finite r hr

/-- Sum over the 192 ordered linked pairs. -/
private def star_edge_sum (f : E4 → E4 → ℝ) : ℝ :=
  ∑ r ∈ star_roots, ∑ s ∈ star_links r, f r s

private lemma star_edge_sum_mono (f g : E4 → E4 → ℝ)
    (hfg : ∀ r ∈ star_roots, ∀ s ∈ star_links r, f r s ≤ g r s) :
    star_edge_sum f ≤ star_edge_sum g := by
  unfold star_edge_sum
  exact Finset.sum_le_sum fun r hr =>
    Finset.sum_le_sum fun s hs => hfg r hr s hs

private lemma star_edge_sum_nonneg (f : E4 → E4 → ℝ)
    (hf : ∀ r ∈ star_roots, ∀ s ∈ star_links r, 0 ≤ f r s) :
    0 ≤ star_edge_sum f := by
  unfold star_edge_sum
  exact Finset.sum_nonneg fun r hr =>
    Finset.sum_nonneg fun s hs => hf r hr s hs

private lemma star_edge_sum_single (f : E4 → E4 → ℝ)
    (hf : ∀ r ∈ star_roots, ∀ s ∈ star_links r, 0 ≤ f r s)
    (r : E4) (hr : r ∈ star_roots) (s : E4) (hs : s ∈ star_links r) :
    f r s ≤ star_edge_sum f := by
  unfold star_edge_sum
  have hrow : f r s ≤ ∑ z ∈ star_links r, f r z :=
    Finset.single_le_sum (fun z hz => hf r hr z hz) hs
  exact hrow.trans (Finset.single_le_sum
    (fun z hz => Finset.sum_nonneg fun w hw => hf z hz w hw) hr)

private lemma star_edge_sum_add (f g : E4 → E4 → ℝ) :
    star_edge_sum (fun r s => f r s + g r s) =
      star_edge_sum f + star_edge_sum g := by
  simp only [star_edge_sum, Finset.sum_add_distrib]

private lemma star_edge_sum_mul (c : ℝ) (f : E4 → E4 → ℝ) :
    star_edge_sum (fun r s => c * f r s) = c * star_edge_sum f := by
  simp only [star_edge_sum, Finset.mul_sum]

private lemma star_edge_sum_const (c : ℝ) :
    star_edge_sum (fun _ _ => c) = 192 * c := by
  unfold star_edge_sum
  calc
    ∑ r ∈ star_roots, ∑ _s ∈ star_links r, c =
        ∑ r ∈ star_roots, (8 : ℝ) * c := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.sum_const, nsmul_eq_mul,
        (star_links_data r (star_mem_roots.mp hr)).1]
      norm_num
    _ = 192 * c := by
      simp only [Finset.sum_const, nsmul_eq_mul, star_roots_card]
      norm_num <;> ring

private lemma star_edge_sum_swap (f : E4 → E4 → ℝ) :
    star_edge_sum f = star_edge_sum (fun r s => f s r) := by
  unfold star_edge_sum star_links
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : ‖s - r‖ = 2
  · have h' : ‖r - s‖ = 2 := (norm_sub_rev r s).trans h
    simp only [h, h', if_true]
  · have h' : ¬‖r - s‖ = 2 := by
      intro hrs
      exact h ((norm_sub_rev s r).trans hrs)
    simp only [h, h', if_false]

/-- The linear part of the ordered edge energy is a spoke sum. -/
private lemma star_edge_linear (O : E4 ≃ₗᵢ[ℝ] E4) (e : E4 → E4) :
    star_edge_sum (fun r s => ⟪O r - O s, e r - e s⟫_ℝ) =
      8 * ∑ r ∈ star_roots, ⟪O r, e r⟫_ℝ := by
  let f : E4 → E4 → ℝ := fun r s => ⟪O r - O s, e r⟫_ℝ
  have hrow (r : E4) (hr : r ∈ star_roots) :
      ∑ s ∈ star_links r, ⟪O r - O s, e r⟫_ℝ =
        4 * ⟪O r, e r⟫_ℝ := by
    simp only [inner_sub_left, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
    rw [(star_links_data r (star_mem_roots.mp hr)).1,
      ← sum_inner, ← map_sum,
      (star_links_data r (star_mem_roots.mp hr)).2,
      map_smul, inner_smul_left]
    norm_num <;> ring
  have hleft :
      star_edge_sum f = 4 * ∑ r ∈ star_roots, ⟪O r, e r⟫_ℝ := by
    unfold star_edge_sum
    calc
      ∑ r ∈ star_roots, ∑ s ∈ star_links r, f r s =
          ∑ r ∈ star_roots, 4 * ⟪O r, e r⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro r hr
        exact hrow r hr
      _ = 4 * ∑ r ∈ star_roots, ⟪O r, e r⟫_ℝ := by
        rw [Finset.mul_sum]
  have hneg (r s : E4) :
      ⟪O s - O r, e r⟫_ℝ = -⟪O r - O s, e r⟫_ℝ := by
    rw [← neg_sub (O r) (O s), inner_neg_left]
  have hright :
      star_edge_sum (fun r s => ⟪O r - O s, e s⟫_ℝ) =
        -star_edge_sum f := by
    calc
      star_edge_sum (fun r s => ⟪O r - O s, e s⟫_ℝ) =
          star_edge_sum (fun r s => ⟪O s - O r, e r⟫_ℝ) :=
        star_edge_sum_swap _
      _ = -star_edge_sum f := by
        simp only [star_edge_sum, f, hneg, Finset.sum_neg_distrib]
  calc
    star_edge_sum (fun r s => ⟪O r - O s, e r - e s⟫_ℝ) =
        star_edge_sum f -
          star_edge_sum (fun r s => ⟪O r - O s, e s⟫_ℝ) := by
      simp only [star_edge_sum, f, inner_sub_right, Finset.sum_sub_distrib]
    _ = 8 * ∑ r ∈ star_roots, ⟪O r, e r⟫_ℝ := by
      rw [hright, hleft]
      ring

private lemma star_norm_add_square (a b : E4) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right]
  rw [real_inner_comm b a]
  ring

/-- The total squared link excess is linear in the spoke excess, up to
a quadratic reconstruction error. -/
private lemma star_packing_stress_bound
    (B h t : ℝ) (hB : 0 ≤ B) (hh : 0 ≤ h)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (x : E4 → E4) (O : E4 ≃ₗᵢ[ℝ] E4)
    (hn : ∀ r ∈ R, 2 ≤ ‖x r‖ ∧ ‖x r‖ ≤ 2 + t)
    (he : ∀ r ∈ R, ‖x r - O r‖ ≤ B * h) :
    star_edge_sum (fun r s => ‖x r - x s‖ ^ 2 - 4) ≤
      960 * t + 768 * B ^ 2 * h ^ 2 := by
  let e : E4 → E4 := fun r => x r - O r
  have hx (r : E4) : x r = O r + e r := by
    dsimp [e]
    abel
  have hspoke (r : E4) (hr : r ∈ R) :
      2 * ⟪O r, e r⟫_ℝ ≤ 5 * t := by
    have hnt : |‖x r‖ - 2| ≤ t := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hn r hr).1)]
      linarith [(hn r hr).2]
    have hs := star_square_error ht ht1 hnt
    have hid :
        ‖x r‖ ^ 2 = 4 + 2 * ⟪O r, e r⟫_ℝ + ‖e r‖ ^ 2 := by
      calc
        ‖x r‖ ^ 2 = ‖O r + e r‖ ^ 2 :=
          congrArg (fun v : E4 => ‖v‖ ^ 2) (hx r)
        _ = 4 + 2 * ⟪O r, e r⟫_ℝ + ‖e r‖ ^ 2 := by
          rw [star_norm_add_square, O.norm_map, hr.2]
          norm_num
    have hu := (abs_le.mp hs).2
    nlinarith [sq_nonneg ‖e r‖]
  have hsum :
      2 * (∑ r ∈ star_roots, ⟪O r, e r⟫_ℝ) ≤ 120 * t := by
    calc
      2 * (∑ r ∈ star_roots, ⟪O r, e r⟫_ℝ) =
          ∑ r ∈ star_roots, 2 * ⟪O r, e r⟫_ℝ := by
        rw [Finset.mul_sum]
      _ ≤ ∑ _r ∈ star_roots, 5 * t := by
        exact Finset.sum_le_sum fun r hr =>
          hspoke r (star_mem_roots.mp hr)
      _ = 120 * t := by
        simp only [Finset.sum_const, nsmul_eq_mul, star_roots_card]
        norm_num <;> ring
  have hquad (r : E4) (hr : r ∈ R) (s : E4) (hs : s ∈ R) :
      ‖e r - e s‖ ^ 2 ≤ 4 * B ^ 2 * h ^ 2 := by
    have hu : ‖e r - e s‖ ≤ 2 * (B * h) := by
      calc
        ‖e r - e s‖ ≤ ‖e r‖ + ‖e s‖ := norm_sub_le _ _
        _ ≤ B * h + B * h := add_le_add (he r hr) (he s hs)
        _ = 2 * (B * h) := by ring
    have hm := mul_self_le_mul_self (norm_nonneg (e r - e s)) hu
    nlinarith
  have hedge (r : E4) (hr : r ∈ star_roots)
      (s : E4) (hs : s ∈ star_links r) :
      ‖x r - x s‖ ^ 2 - 4 ≤
        2 * ⟪O r - O s, e r - e s⟫_ℝ + 4 * B ^ 2 * h ^ 2 := by
    have hrR := star_mem_roots.mp hr
    have hsR := (star_mem_links.mp hs).1
    have hrs : ‖r - s‖ = 2 :=
      (norm_sub_rev r s).trans (star_mem_links.mp hs).2
    have hdist : ‖O r - O s‖ = 2 := by
      rw [← map_sub, O.norm_map, hrs]
    have heq :
        x r - x s = (O r - O s) + (e r - e s) := by
      dsimp [e]
      abel
    have hid :
        ‖x r - x s‖ ^ 2 - 4 =
          2 * ⟪O r - O s, e r - e s⟫_ℝ + ‖e r - e s‖ ^ 2 := by
      rw [heq, star_norm_add_square, hdist]
      ring
    rw [hid]
    have hq := hquad r hrR s hsR
    linarith
  calc
    star_edge_sum (fun r s => ‖x r - x s‖ ^ 2 - 4) ≤
        star_edge_sum (fun r s =>
          2 * ⟪O r - O s, e r - e s⟫_ℝ + 4 * B ^ 2 * h ^ 2) :=
      star_edge_sum_mono _ _ hedge
    _ = 2 * star_edge_sum (fun r s => ⟪O r - O s, e r - e s⟫_ℝ) +
        192 * (4 * B ^ 2 * h ^ 2) := by
      rw [star_edge_sum_add, star_edge_sum_mul, star_edge_sum_const]
    _ ≤ 960 * t + 768 * B ^ 2 * h ^ 2 := by
      rw [star_edge_linear O e]
      nlinarith [hsum]

private lemma star_link_coarse (ε : ℝ) (x : E4 → E4)
    (hx : ∀ r ∈ R, ‖x r - r‖ ≤ ε)
    (r : E4) (hr : r ∈ R) (s : E4) (hs : s ∈ R)
    (hrs : ‖r - s‖ = 2) :
    ‖x r - x s‖ ≤ 2 + 2 * ε := by
  calc
    ‖x r - x s‖ =
        ‖((x r - r) + (r - s)) - (x s - s)‖ := by
      congr 1
      abel
    _ ≤ ‖(x r - r) + (r - s)‖ + ‖x s - s‖ := norm_sub_le _ _
    _ ≤ (‖x r - r‖ + ‖r - s‖) + ‖x s - s‖ := by
      linarith [norm_add_le (x r - r) (r - s)]
    _ ≤ 2 + 2 * ε := by
      rw [hrs]
      linarith [hx r hr, hx s hs]

/--
Packing step: the one-sided spoke estimates control the link
excesses. The subsequent passage to a rigid motion is proved below.
-/
private lemma star_packing_link_control :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ x : E4 → E4, ∀ t : ℝ,
        (∀ r ∈ R, ‖x r - r‖ ≤ ε₀) →
        (∀ r ∈ R, 2 ≤ ‖x r‖ ∧ ‖x r‖ ≤ 2 + t) →
        (∀ r ∈ R, ∀ s ∈ R, ‖r - s‖ = 2 → 2 ≤ ‖x r - x s‖) →
        ∀ r ∈ R, ∀ s ∈ R, ‖r - s‖ = 2 →
          ‖x r - x s‖ ≤ 2 + C * t := by
  obtain ⟨δ, B, hδ, hB, hstar⟩ := star_rigidity
  let Q : ℝ := 768 * B ^ 2 + 1
  have hQ : 0 < Q := by
    dsimp [Q]
    positivity
  let ε : ℝ := min δ (min 1 (min (δ / 2305) (1 / (4610 * Q))))
  have hε : 0 < ε :=
    lt_min hδ (lt_min zero_lt_one
      (lt_min (div_pos hδ (by norm_num))
        (div_pos zero_lt_one (by positivity))))
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε1 : ε ≤ 1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hεd : ε ≤ δ / 2305 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεq : ε ≤ 1 / (4610 * Q) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεd' : ε * 2305 ≤ δ :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 2305)).mp hεd
  have hεq' : ε * (4610 * Q) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 4610 * Q)).mp hεq
  refine ⟨ε, 1922, hε, by norm_num, ?_⟩
  intro x t hx hn hl
  have ht : 0 ≤ t := by
    obtain ⟨r, hr⟩ := star_root_nonempty
    obtain ⟨hlo, hhi⟩ := hn r hr
    linarith
  by_cases hlarge : ε ≤ t
  · intro r hr s hs hrs
    have hu := star_link_coarse ε x hx r hr s hs hrs
    linarith
  have htε : t ≤ ε := le_of_lt (lt_of_not_ge hlarge)
  have ht1 : t ≤ 1 := htε.trans hε1
  let f : E4 → E4 → ℝ := fun r s => ‖x r - x s‖ ^ 2 - 4
  let S : ℝ := star_edge_sum f
  have hf : ∀ r ∈ star_roots, ∀ s ∈ star_links r, 0 ≤ f r s := by
    intro r hr s hs
    have hd := hl r (star_mem_roots.mp hr) s (star_mem_links.mp hs).1
      ((norm_sub_rev r s).trans (star_mem_links.mp hs).2)
    dsimp [f]
    nlinarith [sq_nonneg (‖x r - x s‖ - 2)]
  have hS0 : 0 ≤ S := star_edge_sum_nonneg f hf
  have hcoarse : ∀ r ∈ star_roots, ∀ s ∈ star_links r,
      f r s ≤ 12 * ε := by
    intro r hr s hs
    have hrR := star_mem_roots.mp hr
    have hsR := (star_mem_links.mp hs).1
    have hrs : ‖r - s‖ = 2 :=
      (norm_sub_rev r s).trans (star_mem_links.mp hs).2
    have hu := star_link_coarse ε x hx r hrR s hsR hrs
    have hd := norm_nonneg (x r - x s)
    have hm : 0 ≤
        (2 + 2 * ε - ‖x r - x s‖) *
          (2 + 2 * ε + ‖x r - x s‖) :=
      mul_nonneg (by linarith) (by linarith [hε.le])
    have hepssq : ε ^ 2 ≤ ε := by nlinarith [hε.le, hε1]
    dsimp [f]
    nlinarith
  have hSε : S ≤ 2304 * ε := by
    calc
      S ≤ star_edge_sum (fun _ _ => 12 * ε) :=
        star_edge_sum_mono f _ hcoarse
      _ = 2304 * ε := by
        rw [star_edge_sum_const]
        ring
  let h : ℝ := t + S
  have hh : 0 ≤ h := by
    dsimp [h]
    linarith
  have hhε : h ≤ 2305 * ε := by
    dsimp [h]
    linarith
  have hhδ : h ≤ δ := by
    nlinarith [hεd']
  have hqh : 2 * Q * h ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hhε hQ.le
    nlinarith [hεq']
  have hspoke : ∀ r ∈ R, |‖x r‖ - 2| ≤ h := by
    intro r hr
    rw [abs_of_nonneg (sub_nonneg.mpr (hn r hr).1)]
    have hu := (hn r hr).2
    dsimp [h]
    linarith
  have hedge : ∀ r ∈ R, ∀ s ∈ R, ‖r - s‖ = 2 →
      |‖x r - x s‖ - 2| ≤ h := by
    intro r hr s hs hrs
    have hslink : s ∈ star_links r :=
      star_mem_links.mpr ⟨hs, (norm_sub_rev s r).trans hrs⟩
    have hsingle : f r s ≤ S :=
      star_edge_sum_single f hf r (star_mem_roots.mpr hr) s hslink
    have hd := hl r hr s hs hrs
    have hu : ‖x r - x s‖ - 2 ≤ S := by
      dsimp [f] at hsingle
      nlinarith [sq_nonneg (‖x r - x s‖ - 2)]
    rw [abs_of_nonneg (sub_nonneg.mpr hd)]
    dsimp [h]
    linarith
  obtain ⟨O, hO⟩ := hstar h hh hhδ x
    (fun r hr => (hx r hr).trans hεδ) hspoke hedge
  have henergy : S ≤ 960 * t + 768 * B ^ 2 * h ^ 2 :=
    star_packing_stress_bound B h t hB.le hh ht ht1 x O hn hO
  have hcoefficient : 768 * B ^ 2 * h ^ 2 ≤ Q * h ^ 2 := by
    dsimp [Q]
    nlinarith [sq_nonneg h]
  have hmain : h ≤ 961 * t + Q * h ^ 2 := by
    have hid : h = t + S := rfl
    linarith
  have habsorb : Q * h ^ 2 ≤ h / 2 := by
    have hm := mul_le_mul_of_nonneg_right hqh hh
    nlinarith
  have hfinal : h ≤ 1922 * t := by
    linarith
  intro r hr s hs hrs
  have hu := (abs_le.mp (hedge r hr s hs hrs)).2
  linarith

/-- The one-sided form for packings: if all distances are at least `2`, the sum `t` of the spoke excesses controls
the whole star. -/
theorem star_rigidity_packing : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ x : E4 → E4, ∀ t : ℝ,
    (∀ r ∈ R, ‖x r - r‖ ≤ ε₀) → (∀ r ∈ R, 2 ≤ ‖x r‖ ∧ ‖x r‖ ≤ 2 + t) →
      (∀ r ∈ R, ∀ r' ∈ R, ‖r - r'‖ = 2 → 2 ≤ ‖x r - x r'‖) →
        (∀ r ∈ R, ∀ r' ∈ R, ‖r - r'‖ = 2 → ‖x r - x r'‖ ≤ 2 + C * t) ∧
          ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ r ∈ R, ‖x r - O r‖ ≤ C * t := by
  obtain ⟨δs, B, hδs, hB, hstar⟩ := star_rigidity
  obtain ⟨δp, A, hδp, hA, hlinks⟩ := star_packing_link_control
  have hAp : 0 < A + 1 := by linarith
  let ε : ℝ := min δp (min δs (δs / (A + 1)))
  let C : ℝ := A + B * (A + 1) + 1
  have hε : 0 < ε :=
    lt_min hδp (lt_min hδs (div_pos hδs hAp))
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hεp : ε ≤ δp := min_le_left _ _
  have hεs : ε ≤ δs :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hεdiv : ε ≤ δs / (A + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, C, hε, hC, ?_⟩
  intro x t hx hn hl
  have ht : 0 ≤ t := by
    obtain ⟨r, hr⟩ := star_root_nonempty
    obtain ⟨hlo, hhi⟩ := hn r hr
    linarith
  let s : ℝ := min t ε
  have hs0 : 0 ≤ s := le_min ht hε.le
  have hst : s ≤ t := min_le_left _ _
  have hsε : s ≤ ε := min_le_right _ _
  have hnε : ∀ r ∈ R, ‖x r‖ ≤ 2 + ε := by
    intro r hr
    calc
      ‖x r‖ = ‖(x r - r) + r‖ := by
        congr 1
        abel
      _ ≤ ‖x r - r‖ + ‖r‖ := norm_add_le _ _
      _ ≤ 2 + ε := by
        rw [hr.2]
        linarith [hx r hr]
  have hns : ∀ r ∈ R, 2 ≤ ‖x r‖ ∧ ‖x r‖ ≤ 2 + s := by
    intro r hr
    refine ⟨(hn r hr).1, ?_⟩
    have hb : ‖x r‖ - 2 ≤ s := by
      apply le_min
      · linarith [(hn r hr).2]
      · linarith [hnε r hr]
    linarith
  have hlink : ∀ r ∈ R, ∀ r' ∈ R, ‖r - r'‖ = 2 →
      ‖x r - x r'‖ ≤ 2 + A * s :=
    hlinks x s (fun r hr => (hx r hr).trans hεp) hns hl
  have hhδ : (A + 1) * s ≤ δs := by
    have hd : s ≤ δs / (A + 1) := hsε.trans hεdiv
    have hm := (le_div_iff₀ hAp).mp hd
    nlinarith
  have hsp : ∀ r ∈ R, |‖x r‖ - 2| ≤ (A + 1) * s := by
    intro r hr
    rw [abs_of_nonneg (sub_nonneg.mpr (hns r hr).1)]
    have hu := (hns r hr).2
    nlinarith [mul_nonneg hA.le hs0]
  have hedge : ∀ r ∈ R, ∀ r' ∈ R, ‖r - r'‖ = 2 →
      |‖x r - x r'‖ - 2| ≤ (A + 1) * s := by
    intro r hr r' hr' hrr'
    rw [abs_of_nonneg (sub_nonneg.mpr (hl r hr r' hr' hrr'))]
    have hu := hlink r hr r' hr' hrr'
    nlinarith
  obtain ⟨O, hO⟩ := hstar ((A + 1) * s) (mul_nonneg hAp.le hs0) hhδ x
    (fun r hr => (hx r hr).trans hεs) hsp hedge
  constructor
  · intro r hr r' hr' hrr'
    have hstA : A * s ≤ A * t :=
      mul_le_mul_of_nonneg_left hst hA.le
    have hAC : A ≤ C := by
      dsimp [C]
      linarith [mul_pos hB hAp]
    have hCt : A * t ≤ C * t :=
      mul_le_mul_of_nonneg_right hAC ht
    linarith [hlink r hr r' hr' hrr']
  · refine ⟨O, ?_⟩
    intro r hr
    have hstB : B * ((A + 1) * s) ≤ (B * (A + 1)) * t := by
      have hm := mul_le_mul_of_nonneg_left hst (mul_nonneg hB.le hAp.le)
      simpa [mul_assoc] using hm
    have hBC : B * (A + 1) ≤ C := by
      dsimp [C]
      linarith
    exact (hO r hr).trans
      (hstB.trans (mul_le_mul_of_nonneg_right hBC ht))

end D4Crystallization
