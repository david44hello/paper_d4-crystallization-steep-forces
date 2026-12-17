-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import Mathlib.NumberTheory.SumFourSquares

public section
noncomputable section
namespace D4Crystallization

open Real

/-! ## Helper lemmas for the lattice `H` -/

private lemma mem_H_iff {x : E4} :
    x ∈ H ↔ (∃ z : Fin 4 → ℤ, ∀ i, x i = 2 * z i) ∨ ∃ z : Fin 4 → ℤ, ∀ i, x i = 1 + 2 * z i :=
  Iff.rfl

private lemma norm_sq_E4 (x : E4) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

private lemma one_le_odd_sq (z : ℤ) : (1 : ℝ) ≤ (2 * (z : ℝ) + 1) ^ 2 := by
  have h : (1 : ℤ) ≤ (2 * z + 1) ^ 2 := by
    rcases le_or_gt 0 z with h | h <;> nlinarith
  exact_mod_cast h

private lemma one_le_one_sub_sq (z : ℤ) : (1 : ℝ) ≤ (1 - 2 * (z : ℝ)) ^ 2 := by
  have h : (1 : ℤ) ≤ (1 - 2 * z) ^ 2 := by
    rcases le_or_gt 1 z with h | h <;> nlinarith
  exact_mod_cast h

private lemma int_sq_add_self_nonneg (z : ℤ) : 0 ≤ z ^ 2 + z := by
  rcases le_or_gt 0 z with h | h <;> nlinarith

private lemma Q0_apply (x : E4) :
    Matrix.toEuclideanLin Q0 ((√2 : ℝ) • x) =
      WithLp.toLp 2 ![x 0 + x 1, x 0 - x 1, x 2 + x 3, x 2 - x 3] := by
  ext i
  fin_cases i <;>
    simp [Matrix.toLpLin_apply, Q0, dotProduct, Fin.sum_univ_four] <;>
    field_simp <;> ring

private lemma Q0_orth : Q0 ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (√2 : ℝ) ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q0, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp <;> linarith

/-- (1.2) `Q₀ ∈ O(4)` and `Q₀(√2 D₄) = H`. -/
theorem eq_1_2_Q0_orthogonal_image_proof :
    Q0 ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      (fun x : E4 => Matrix.toEuclideanLin Q0 ((√2 : ℝ) • x)) '' D4 = H := by
  refine ⟨Q0_orth, ?_⟩
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, ⟨z, hz, ⟨b, hb⟩⟩, rfl⟩
    rw [Q0_apply, mem_H_iff]
    rw [Fin.sum_univ_four] at hb
    have hb' : (z 0 : ℝ) + z 1 + z 2 + z 3 = b + b := by exact_mod_cast hb
    rcases Int.even_or_odd (z 0 + z 1) with ⟨a, ha⟩ | ⟨a, ha⟩
    · have ha' : (z 0 : ℝ) + z 1 = a + a := by exact_mod_cast ha
      left
      refine ⟨![a, a - z 1, b - a, b - a - z 3], fun i => ?_⟩
      fin_cases i <;> simp [hz] <;> linarith
    · have ha' : (z 0 : ℝ) + z 1 = 2 * a + 1 := by exact_mod_cast ha
      right
      refine ⟨![a, a - z 1, b - a - 1, b - a - 1 - z 3], fun i => ?_⟩
      fin_cases i <;> simp [hz] <;> linarith
  · rw [mem_H_iff]
    rintro (⟨w, hw⟩ | ⟨w, hw⟩)
    · refine ⟨WithLp.toLp 2 (fun i => (((![w 0 + w 1, w 0 - w 1, w 2 + w 3, w 2 - w 3] :
          Fin 4 → ℤ) i : ℤ) : ℝ)), ⟨_, fun i => rfl, ⟨w 0 + w 2, ?_⟩⟩, ?_⟩
      · simp [Fin.sum_univ_four]; ring
      · rw [Q0_apply]
        ext i
        fin_cases i <;> simp [hw] <;> ring
    · refine ⟨WithLp.toLp 2 (fun i => (((![1 + w 0 + w 1, w 0 - w 1, 1 + w 2 + w 3, w 2 - w 3] :
          Fin 4 → ℤ) i : ℤ) : ℝ)), ⟨_, fun i => rfl, ⟨1 + w 0 + w 2, ?_⟩⟩, ?_⟩
      · simp [Fin.sum_univ_four]; ring
      · rw [Q0_apply]
        ext i
        fin_cases i <;> simp [hw] <;> ring

/-- `H ∩ [0,2)⁴ = {0, (1,1,1,1)}`. -/
private lemma H_inter_cube :
    H ∩ {x : E4 | ∀ i, 0 ≤ x i ∧ x i < 2} = {0, WithLp.toLp 2 (fun _ => (1 : ℝ))} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    mem_H_iff]
  constructor
  · rintro ⟨(⟨z, hz⟩ | ⟨z, hz⟩), hc⟩
    · left
      ext i
      have h1 := (hc i).1
      have h2 := (hc i).2
      rw [hz] at h1 h2
      have a1 : (0 : ℝ) ≤ z i := by linarith
      have a2 : (z i : ℝ) < 1 := by linarith
      have b1 : 0 ≤ z i := by exact_mod_cast a1
      have b2 : z i < 1 := by exact_mod_cast a2
      have hzi : z i = 0 := by omega
      simp [hz, hzi]
    · right
      ext i
      have h1 := (hc i).1
      have h2 := (hc i).2
      rw [hz] at h1 h2
      have a1 : (-1 : ℝ) < z i := by linarith
      have a2 : (z i : ℝ) < 1 := by linarith
      have b1 : -1 < z i := by exact_mod_cast a1
      have b2 : z i < 1 := by exact_mod_cast a2
      have hzi : z i = 0 := by omega
      simp [hz, hzi]
  · rintro (rfl | rfl)
    · exact ⟨Or.inl ⟨0, fun i => by simp⟩, fun i => by simp⟩
    · exact ⟨Or.inr ⟨0, fun i => by simp⟩, fun i => by norm_num⟩

/-- §1.1: `H` is a lattice of covolume `8`. -/
theorem sec1_1_H_lattice_covolume_proof :
    (0 : E4) ∈ H ∧ (∀ v ∈ H, ∀ w ∈ H, v - w ∈ H) ∧
      (∀ z : Fin 4 → ℤ, WithLp.toLp 2 (fun i => 2 * (z i : ℝ)) ∈ H) ∧
      (H ∩ {x : E4 | ∀ i, 0 ≤ x i ∧ x i < 2}).ncard = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Or.inl ⟨0, fun i => by simp⟩
  · intro v hv w hw
    rw [mem_H_iff] at hv hw ⊢
    rcases hv with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases hw with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact Or.inl ⟨a - b, fun i => by simp [ha, hb]; ring⟩
    · exact Or.inr ⟨a - b - 1, fun i => by simp [ha, hb]; ring⟩
    · exact Or.inr ⟨a - b, fun i => by simp [ha, hb]; ring⟩
    · exact Or.inl ⟨a - b, fun i => by simp [ha, hb]; ring⟩
  · intro z
    exact Or.inl ⟨z, fun i => by simp⟩
  · rw [H_inter_cube, Set.ncard_pair]
    intro h
    have := congrArg (fun x : E4 => x 0) h
    simp at this

/-- Every nonzero vector of `H` has squared length at least `4`. -/
private lemma four_le_norm_sq {v : E4} (hv : v ∈ H) (hne : v ≠ 0) : 4 ≤ ‖v‖ ^ 2 := by
  rcases mem_H_iff.1 hv with ⟨z, hz⟩ | ⟨z, hz⟩
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      apply hne
      ext j
      simp [hz, h j]
    have h1 : (1 : ℝ) ≤ (z i : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ (z i) ^ 2 := by
        rcases lt_or_gt_of_ne hi with h | h <;> nlinarith
      exact_mod_cast this
    rw [EuclideanSpace.real_norm_sq_eq]
    calc (4 : ℝ) ≤ (v i) ^ 2 := by rw [hz i]; nlinarith [h1]
      _ ≤ ∑ j, (v j) ^ 2 :=
        Finset.single_le_sum (f := fun j => (v j) ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
  · rw [norm_sq_E4, hz 0, hz 1, hz 2, hz 3]
    nlinarith [one_le_odd_sq (z 0), one_le_odd_sq (z 1), one_le_odd_sq (z 2),
      one_le_odd_sq (z 3)]

/-- §1.1: `H` has minimal nonzero vector length `2`, and its nonzero squared lengths form
`4ℤ_{≥1}`. -/
theorem sec1_1_H_norms_proof :
    (∀ v ∈ H, v ≠ 0 → 2 ≤ ‖v‖) ∧ (∀ v ∈ H, ∃ k : ℕ, ‖v‖ ^ 2 = 4 * k) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ v ∈ H, ‖v‖ ^ 2 = 4 * k := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv hne
    have h4 := four_le_norm_sq hv hne
    nlinarith [norm_nonneg v]
  · intro v hv
    rcases mem_H_iff.1 hv with ⟨z, hz⟩ | ⟨z, hz⟩
    · have hnn : 0 ≤ (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by positivity
      refine ⟨((z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2).toNat, ?_⟩
      have hk : ((((z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2).toNat : ℕ) : ℝ) =
          (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 + (z 2 : ℝ) ^ 2 + (z 3 : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
        push_cast
        ring
      rw [hk, norm_sq_E4, hz 0, hz 1, hz 2, hz 3]
      ring
    · have hnn : 0 ≤ 1 + ((z 0) ^ 2 + z 0) + ((z 1) ^ 2 + z 1) + ((z 2) ^ 2 + z 2) +
          ((z 3) ^ 2 + z 3) := by
        nlinarith [int_sq_add_self_nonneg (z 0), int_sq_add_self_nonneg (z 1),
          int_sq_add_self_nonneg (z 2), int_sq_add_self_nonneg (z 3)]
      refine ⟨(1 + ((z 0) ^ 2 + z 0) + ((z 1) ^ 2 + z 1) + ((z 2) ^ 2 + z 2) +
          ((z 3) ^ 2 + z 3)).toNat, ?_⟩
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn, norm_sq_E4, hz 0, hz 1, hz 2, hz 3]
      push_cast
      ring
  · intro k _
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares k
    refine ⟨WithLp.toLp 2 ![2 * (a : ℝ), 2 * b, 2 * c, 2 * d],
      Or.inl ⟨![(a : ℤ), b, c, d], fun i => ?_⟩, ?_⟩
    · fin_cases i <;> simp
    · rw [norm_sq_E4, ← h]
      simp
      ring

/-- Each real number has an even integer and an odd integer whose squared distances to it sum
to at most `1`. -/
private lemma coord_cover (t : ℝ) :
    ∃ a b : ℤ, (t - 2 * a) ^ 2 + (t - (1 + 2 * b)) ^ 2 ≤ 1 := by
  have h1 : ((⌊t / 2⌋ : ℤ) : ℝ) ≤ t / 2 := Int.floor_le _
  have h2 : t / 2 < ((⌊t / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases ht : t ≤ 2 * ((⌊t / 2⌋ : ℤ) : ℝ) + 1
  · refine ⟨⌊t / 2⌋, ⌊t / 2⌋, ?_⟩
    have e1 : 0 ≤ t - 2 * ((⌊t / 2⌋ : ℤ) : ℝ) := by linarith
    have e2 : 0 ≤ 2 * ((⌊t / 2⌋ : ℤ) : ℝ) + 1 - t := by linarith
    nlinarith [mul_nonneg e1 e2]
  · refine ⟨⌊t / 2⌋ + 1, ⌊t / 2⌋, ?_⟩
    push_cast
    have e1 : 0 ≤ t - (2 * ((⌊t / 2⌋ : ℤ) : ℝ) + 1) := by linarith
    have e2 : 0 ≤ 2 * ((⌊t / 2⌋ : ℤ) : ℝ) + 2 - t := by linarith
    nlinarith [mul_nonneg e1 e2]

/-- §1.1: `H` has covering radius `√2`. -/
theorem sec1_1_H_covering_radius_proof :
    (∀ x : E4, ∃ h ∈ H, dist x h ≤ √2) ∧ ∃ x : E4, ∀ h ∈ H, √2 ≤ dist x h := by
  refine ⟨fun x => ?_, ?_⟩
  · choose a b hab using fun i => coord_cover (x i)
    have hsum : (∑ i, (x i - 2 * a i) ^ 2) + ∑ i, (x i - (1 + 2 * b i)) ^ 2 ≤ 4 := by
      rw [← Finset.sum_add_distrib]
      calc _ ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => hab i
        _ = 4 := by simp
    by_cases hA : ∑ i, (x i - 2 * a i) ^ 2 ≤ 2
    · refine ⟨WithLp.toLp 2 (fun i => 2 * (a i : ℝ)), Or.inl ⟨a, fun i => by simp⟩, ?_⟩
      rw [EuclideanSpace.dist_eq]
      apply Real.sqrt_le_sqrt
      simpa [Real.dist_eq, sq_abs] using hA
    · refine ⟨WithLp.toLp 2 (fun i => 1 + 2 * (b i : ℝ)), Or.inr ⟨b, fun i => by simp⟩, ?_⟩
      rw [EuclideanSpace.dist_eq]
      apply Real.sqrt_le_sqrt
      have hB : ∑ i, (x i - (1 + 2 * b i)) ^ 2 ≤ 2 := by linarith
      simpa [Real.dist_eq, sq_abs] using hB
  · refine ⟨WithLp.toLp 2 ![1, 1, 0, 0], fun h hh => ?_⟩
    rw [EuclideanSpace.dist_eq]
    apply Real.sqrt_le_sqrt
    rcases mem_H_iff.1 hh with ⟨z, hz⟩ | ⟨z, hz⟩
    · simp only [Fin.sum_univ_four, Real.dist_eq, sq_abs, hz]
      simp
      nlinarith [one_le_one_sub_sq (z 0), one_le_one_sub_sq (z 1), sq_nonneg (z 2 : ℝ),
        sq_nonneg (z 3 : ℝ)]
    · simp only [Fin.sum_univ_four, Real.dist_eq, sq_abs, hz]
      simp
      nlinarith [one_le_odd_sq (z 2), one_le_odd_sq (z 3), sq_nonneg (z 0 : ℝ),
        sq_nonneg (z 1 : ℝ)]

end D4Crystallization
