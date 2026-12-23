-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.Shells
public import Mathlib.Tactic

/-!
# Two small sets near the ridges and the vertices of the 24-cell
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

private lemma inner_coordinates (x y : E4) :
    ⟪x, y⟫_ℝ =
      x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_four, mul_comm]

private lemma norm_sq_coordinates (x : E4) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))]
  exact Fin.sum_univ_four _

private lemma axis_mem_R (i : Fin 4) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    WithLp.toLp 2 (fun j => if j = i then 2 * σ else 0) ∈ R := by
  rw [eq_1_3_root_shell_proof.1]
  exact Or.inl ⟨i, σ, hσ, rfl⟩

private lemma corner_coordinate_bounds (ε : ℝ) {x : E4}
    (hx : ∀ r ∈ R, ⟪x, r⟫_ℝ ≤ 2 * (1 + ε)) :
    ∀ i, |x i| ≤ 1 + ε := by
  intro i
  have hp := hx _ (axis_mem_R i 1 (Or.inl rfl))
  have hm := hx _ (axis_mem_R i (-1) (Or.inr rfl))
  have hp' : 2 * x i ≤ 2 * (1 + ε) := by
    fin_cases i <;> simpa [inner_coordinates, mul_comm] using hp
  have hm' : -(2 * x i) ≤ 2 * (1 + ε) := by
    fin_cases i <;> simpa [inner_coordinates, mul_comm] using hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma corner_l1_bound (ε : ℝ) {x : E4}
    (hx : ∀ r ∈ R, ⟪x, r⟫_ℝ ≤ 2 * (1 + ε)) :
    |x 0| + |x 1| + |x 2| + |x 3| ≤ 2 * (1 + ε) := by
  let y : E4 :=
    WithLp.toLp 2 (fun i => if 0 ≤ x i then (1 : ℝ) else -1)
  have hy : y ∈ R := by
    rw [eq_1_3_root_shell_proof.1]
    right
    intro i
    change
      (if 0 ≤ x i then (1 : ℝ) else -1) = 1 ∨
        (if 0 ≤ x i then (1 : ℝ) else -1) = -1
    by_cases hi : 0 ≤ x i <;> simp [hi]
  have hsign (t : ℝ) :
      t * (if 0 ≤ t then (1 : ℝ) else -1) = |t| := by
    by_cases ht : 0 ≤ t
    · simp [ht, abs_of_nonneg ht]
    · simp [ht, abs_of_neg (lt_of_not_ge ht)]
  have hinner :
      ⟪x, y⟫_ℝ = |x 0| + |x 1| + |x 2| + |x 3| := by
    rw [inner_coordinates]
    change
      x 0 * (if 0 ≤ x 0 then (1 : ℝ) else -1) +
          x 1 * (if 0 ≤ x 1 then (1 : ℝ) else -1) +
          x 2 * (if 0 ≤ x 2 then (1 : ℝ) else -1) +
          x 3 * (if 0 ≤ x 3 then (1 : ℝ) else -1) =
        |x 0| + |x 1| + |x 2| + |x 3|
    simp only [hsign]
  simpa only [hinner] using hx y hy

private lemma corner_norm_lower (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : E4) (hx : √2 - ε ≤ ‖x‖) :
    2 - 4 * ε ≤
      |x 0| ^ 2 + |x 1| ^ 2 + |x 2| ^ 2 + |x 3| ^ 2 := by
  have hsqrt_nonneg : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg _
  have hsqrt_sq : (√(2 : ℝ)) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have hsqrt_lower : 1 ≤ √(2 : ℝ) := by
    nlinarith
  have hsqrt_upper : √(2 : ℝ) ≤ 2 := by
    nlinarith
  have hprod :=
    mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ ‖x‖ + (√2 - ε) by
        linarith [norm_nonneg x])
  have hprodε :=
    mul_nonneg (show 0 ≤ 2 - √(2 : ℝ) by linarith) hε
  simp only [sq_abs]
  rw [← norm_sq_coordinates x]
  nlinarith [sq_nonneg ε]

/-- If all but one coordinate are below the proposed threshold, the
squared-norm lower bound is impossible. -/
private lemma four_coordinate_obstruction
    (ε a b c d : ℝ)
    (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 32)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hau : a ≤ 1 + ε)
    (hblt : b < 1 - 32 * ε)
    (hclt : c < 1 - 32 * ε)
    (hdlt : d < 1 - 32 * ε)
    (hsum : a + b + c + d ≤ 2 * (1 + ε))
    (hsq : 2 - 4 * ε ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :
    False := by
  have hqa : a ^ 2 ≤ (1 + ε) * a := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hau)]
  have hqb : b ^ 2 ≤ (1 - 32 * ε) * b := by
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hblt.le)]
  have hqc : c ^ 2 ≤ (1 - 32 * ε) * c := by
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hclt.le)]
  have hqd : d ^ 2 ≤ (1 - 32 * ε) * d := by
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hdlt.le)]
  have hweight : 0 ≤ 1 - 32 * ε := by
    linarith
  have hsum_mul :=
    mul_nonneg hweight (sub_nonneg.mpr hsum)
  have ha_mul :=
    mul_nonneg (show 0 ≤ 33 * ε by positivity)
      (sub_nonneg.mpr hau)
  have hεzero : ε = 0 := by
    nlinarith [sq_nonneg ε]
  subst ε
  norm_num at *
  have hbzero : b = 0 := by
    by_contra hne
    have hbpos : 0 < b := by
      by_contra hnot
      exact hne (by linarith)
    nlinarith [mul_pos hbpos (sub_pos.mpr hblt)]
  have hczero : c = 0 := by
    by_contra hne
    have hcpos : 0 < c := by
      by_contra hnot
      exact hne (by linarith)
    nlinarith [mul_pos hcpos (sub_pos.mpr hclt)]
  have hdzero : d = 0 := by
    by_contra hne
    have hdpos : 0 < d := by
      by_contra hnot
      exact hne (by linarith)
    nlinarith [mul_pos hdpos (sub_pos.mpr hdlt)]
  subst b
  subst c
  subst d
  nlinarith

private lemma two_large_coordinates (ε : ℝ) (a : Fin 4 → ℝ)
    (hε : 0 ≤ ε)
    (ha : ∀ i, 0 ≤ a i)
    (hu : ∀ i, a i ≤ 1 + ε)
    (hsum : a 0 + a 1 + a 2 + a 3 ≤ 2 * (1 + ε))
    (hsq : 2 - 4 * ε ≤
      a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) :
    ∃ i j : Fin 4, i ≠ j ∧
      1 - 32 * ε ≤ a i ∧ 1 - 32 * ε ≤ a j := by
  by_cases hlarge : (1 / 32 : ℝ) ≤ ε
  · refine ⟨0, 1, by decide, ?_, ?_⟩ <;>
      linarith [ha 0, ha 1]
  have hεsmall : ε ≤ 1 / 32 := le_of_lt (lt_of_not_ge hlarge)
  by_contra htwo
  have hexception :
      ∃ i : Fin 4, ∀ j : Fin 4, j ≠ i → a j < 1 - 32 * ε := by
    by_cases hex : ∃ i : Fin 4, 1 - 32 * ε ≤ a i
    · obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_⟩
      intro j hji
      by_contra hj
      exact htwo ⟨i, j, Ne.symm hji, hi, le_of_not_gt hj⟩
    · refine ⟨0, ?_⟩
      intro j _
      exact lt_of_not_ge (fun hj => hex ⟨j, hj⟩)
  obtain ⟨i, hi⟩ := hexception
  fin_cases i
  · exact four_coordinate_obstruction ε (a 0) (a 1) (a 2) (a 3)
      hε hεsmall (ha 0) (ha 1) (ha 2) (ha 3) (hu 0)
      (hi 1 (by decide)) (hi 2 (by decide)) (hi 3 (by decide))
      hsum hsq
  · exact four_coordinate_obstruction ε (a 1) (a 0) (a 2) (a 3)
      hε hεsmall (ha 1) (ha 0) (ha 2) (ha 3) (hu 1)
      (hi 0 (by decide)) (hi 2 (by decide)) (hi 3 (by decide))
      (by linarith) (by linarith)
  · exact four_coordinate_obstruction ε (a 2) (a 0) (a 1) (a 3)
      hε hεsmall (ha 2) (ha 0) (ha 1) (ha 3) (hu 2)
      (hi 0 (by decide)) (hi 1 (by decide)) (hi 3 (by decide))
      (by linarith) (by linarith)
  · exact four_coordinate_obstruction ε (a 3) (a 0) (a 1) (a 2)
      hε hεsmall (ha 3) (ha 0) (ha 1) (ha 2) (hu 3)
      (hi 0 (by decide)) (hi 1 (by decide)) (hi 2 (by decide))
      (by linarith) (by linarith)

private def band_lower (ε : ℝ) (b : Bool) : ℝ :=
  if b then 1 - 32 * ε else -(1 + ε)

private def band_upper (ε : ℝ) (b : Bool) : ℝ :=
  if b then 1 + ε else -(1 - 32 * ε)

private lemma band_point_mem (ε a : ℝ)
    (hu : |a| ≤ 1 + ε) (hl : 1 - 32 * ε ≤ |a|) :
    ∃ b : Bool, band_lower ε b ≤ a ∧ a ≤ band_upper ε b := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha] at hu hl
    exact ⟨true, hl, hu⟩
  · rw [abs_of_neg (lt_of_not_ge ha)] at hu hl
    refine ⟨false, ?_, ?_⟩ <;>
      dsimp [band_lower, band_upper] <;> linarith

private def coordinate_box (ε : ℝ) (i j : Fin 4) (s t : Bool) : Set E4 :=
  {x | ∀ k,
    (if k = i then band_lower ε s
      else if k = j then band_lower ε t else -2) ≤ x k ∧
    x k ≤ (if k = i then band_upper ε s
      else if k = j then band_upper ε t else 2)}

private lemma coordinate_box_volume (ε : ℝ) (hε : 0 ≤ ε)
    (i j : Fin 4) (hij : i ≠ j) (s t : Bool) :
    volume (coordinate_box ε i j s t) =
      ENNReal.ofReal (17424 * ε ^ 2) := by
  let l : Fin 4 → ℝ := fun k =>
    if k = i then band_lower ε s
      else if k = j then band_lower ε t else -2
  let u : Fin 4 → ℝ := fun k =>
    if k = i then band_upper ε s
      else if k = j then band_upper ε t else 2
  have hset :
      coordinate_box ε i j s t =
        (@WithLp.ofLp 2 (Fin 4 → ℝ)) ⁻¹' Set.Icc l u := by
    ext x
    change
      (∀ k, l k ≤ x k ∧ x k ≤ u k) ↔
        ((∀ k, l k ≤ x k) ∧ ∀ k, x k ≤ u k)
    exact forall_and
  have hmeasure :
      volume ((@WithLp.ofLp 2 (Fin 4 → ℝ)) ⁻¹' Set.Icc l u) =
        volume (Set.Icc l u) := by
    first
    | exact (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
        measurableSet_Icc
    | exact (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
        measurableSet_Icc.nullMeasurableSet
  have hwidth (b : Bool) :
      band_upper ε b - band_lower ε b = 33 * ε := by
    cases b <;> simp [band_lower, band_upper] <;> ring
  have h33 : 0 ≤ 33 * ε := by positivity
  have hconstant :
      ENNReal.ofReal (17424 * ε ^ 2) =
        ENNReal.ofReal (33 * ε) * ENNReal.ofReal (33 * ε) * 16 := by
    rw [show 17424 * ε ^ 2 = (33 * ε) * (33 * ε) * 16 by ring,
      ENNReal.ofReal_mul (mul_nonneg h33 h33),
      ENNReal.ofReal_mul h33]
    norm_num
  rw [hset, hmeasure]
  first
  | rw [Real.volume_Icc_pi]
  | rw [volume_Icc_pi]
  rw [hconstant]
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact (hij rfl).elim
    | norm_num [l, u, Fin.prod_univ_four, hwidth] <;> ring

/-- There are twelve ordered coordinate pairs and four sign choices.
Each corresponding box has two side lengths `33ε` and two side lengths `4`. -/
private lemma coordinate_band_bound (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    volume {x : E4 |
      (∀ i, |x i| ≤ 1 + ε) ∧
        ∃ i j : Fin 4, i ≠ j ∧
          1 - 32 * ε ≤ |x i| ∧ 1 - 32 * ε ≤ |x j|} ≤
      ENNReal.ofReal (836352 * ε ^ 2) := by
  let P := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}
  have hcard : Fintype.card P = 12 := by decide
  have hbool : Fintype.card Bool = 2 := by decide
  have hbox (p : P) (s t : Bool) :
      volume (coordinate_box ε p.val.1 p.val.2 s t) =
        ENNReal.ofReal (17424 * ε ^ 2) :=
    coordinate_box_volume ε hε p.val.1 p.val.2 p.property s t
  have hcover :
      {x : E4 |
        (∀ i, |x i| ≤ 1 + ε) ∧
          ∃ i j : Fin 4, i ≠ j ∧
            1 - 32 * ε ≤ |x i| ∧ 1 - 32 * ε ≤ |x j|} ⊆
        ⋃ p : P, ⋃ s : Bool, ⋃ t : Bool,
          coordinate_box ε p.val.1 p.val.2 s t := by
    intro x hx
    obtain ⟨i, j, hij, hi, hj⟩ := hx.2
    obtain ⟨s, hsi⟩ := band_point_mem ε (x i) (hx.1 i) hi
    obtain ⟨t, htj⟩ := band_point_mem ε (x j) (hx.1 j) hj
    refine Set.mem_iUnion.mpr ⟨(⟨(i, j), hij⟩ : P),
      Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨t, ?_⟩⟩⟩
    change ∀ k,
      (if k = i then band_lower ε s
        else if k = j then band_lower ε t else -2) ≤ x k ∧
      x k ≤ (if k = i then band_upper ε s
        else if k = j then band_upper ε t else 2)
    intro k
    by_cases hki : k = i
    · subst k
      simpa using hsi
    · by_cases hkj : k = j
      · subst k
        simpa [hki] using htj
      · have hk := abs_le.mp (hx.1 k)
        simp only [if_neg hki, if_neg hkj]
        constructor <;> linarith
  have htotal :
      ENNReal.ofReal (836352 * ε ^ 2) =
        12 * (2 * (2 * ENNReal.ofReal (17424 * ε ^ 2))) := by
    rw [show 836352 * ε ^ 2 =
        12 * (2 * (2 * (17424 * ε ^ 2))) by ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc
    volume {x : E4 |
        (∀ i, |x i| ≤ 1 + ε) ∧
          ∃ i j : Fin 4, i ≠ j ∧
            1 - 32 * ε ≤ |x i| ∧ 1 - 32 * ε ≤ |x j|} ≤
        volume (⋃ p : P, ⋃ s : Bool, ⋃ t : Bool,
          coordinate_box ε p.val.1 p.val.2 s t) :=
      measure_mono hcover
    _ ≤ ∑' p : P, ∑' s : Bool, ∑' t : Bool,
        volume (coordinate_box ε p.val.1 p.val.2 s t) := by
      exact (measure_iUnion_le _).trans
        (ENNReal.tsum_le_tsum fun p =>
          (measure_iUnion_le _).trans
            (ENNReal.tsum_le_tsum fun s => measure_iUnion_le _))
    _ = ENNReal.ofReal (836352 * ε ^ 2) := by
      simp_rw [hbox]
      simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ,
        hcard, hbool, nsmul_eq_mul, Nat.cast_ofNat] using htotal.symm

/-- The part of the slightly enlarged 24-cell at distance almost `√2` or more from the center has volume `O(ε²)`. -/
theorem corner_volume : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
    volume {x : E4 | (∀ r ∈ R, ⟪x, r⟫_ℝ ≤ 2 * (1 + ε)) ∧ √2 - ε ≤ ‖x‖} ≤ ENNReal.ofReal (C * ε ^ 2) := by
  refine ⟨836352, by norm_num, ?_⟩
  intro ε hε hε1
  refine le_trans (measure_mono ?_) (coordinate_band_bound ε hε hε1)
  intro x hx
  have hcoords := corner_coordinate_bounds ε hx.1
  refine ⟨hcoords, ?_⟩
  exact two_large_coordinates ε (fun i => |x i|) hε
    (fun i => abs_nonneg (x i)) hcoords
    (corner_l1_bound ε hx.1)
    (corner_norm_lower ε hε hε1 x hx.2)

private lemma root_ne_zero {r : E4} (hr : r ∈ R) : r ≠ 0 := by
  intro h
  have hn : ‖r‖ = 2 := hr.2
  rw [h, norm_zero] at hn
  norm_num at hn

private lemma roots_transverse {r s : E4}
    (hr : r ∈ R) (hs : s ∈ R)
    (hsr : s ≠ r) (hsneg : s ≠ -r) :
    ¬ ∃ a : ℝ, r - s = a • r := by
  rintro ⟨a, ha⟩
  have hs_eq : s = (1 - a) • r := by
    calc
      s = r - (r - s) := by abel
      _ = r - a • r := by rw [ha]
      _ = (1 - a) • r := by rw [sub_smul, one_smul]
  have habs : |1 - a| = 1 := by
    have hn := congrArg norm hs_eq
    rw [norm_smul, Real.norm_eq_abs, hr.2, hs.2] at hn
    linarith
  rcases le_total 0 (1 - a) with hnonneg | hnonpos
  · have hcoeff : 1 - a = 1 := by
      simpa only [abs_of_nonneg hnonneg] using habs
    apply hsr
    simpa only [hcoeff, one_smul] using hs_eq
  · have hcoeff : 1 - a = -1 := by
      rw [abs_of_nonpos hnonpos] at habs
      linarith
    apply hsneg
    simpa only [hcoeff, neg_one_smul] using hs_eq

/-- The analytic estimate is independent of the root system:
two independent linear functionals give a quadratic slab-volume bound. -/
private lemma transverse_slabs_measure (u v : E4)
    (hu : u ≠ 0) (huv : ¬ ∃ a : ℝ, v = a • u) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 ≤ ε →
      volume {x : E4 |
        ‖x‖ ≤ 3 ∧ |⟪x, v⟫_ℝ| ≤ ε ∧ |⟪x, u⟫_ℝ - 2| ≤ ε} ≤
        ENNReal.ofReal (C * ε ^ 2) := by
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [LinearIndependent.pair_iff' hu]
    intro a ha
    exact huv ⟨a, ha.symm⟩
  have hdim : Module.finrank ℝ E4 = 4 := by simp
  obtain ⟨y, hy⟩ := exists_linearIndependent_cons_of_lt_finrank hli (by rw [hdim]; norm_num)
  obtain ⟨z, hz⟩ := exists_linearIndependent_cons_of_lt_finrank hy (by rw [hdim]; norm_num)
  let b : Fin 4 → E4 := Fin.cons z (Fin.cons y ![u, v])
  have hb : LinearIndependent ℝ b := hz
  have hspan : Submodule.span ℝ (Set.range b) = ⊤ :=
    hb.span_eq_top_of_card_eq_finrank' (by rw [hdim]; simp)
  let f : E4 →ₗ[ℝ] E4 :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun i => (innerₛₗ ℝ (b i) : E4 →ₗ[ℝ] ℝ)
  have hf (x : E4) (i : Fin 4) : (f x) i = ⟪b i, x⟫_ℝ := rfl
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hall : ∀ w ∈ Submodule.span ℝ (Set.range b), ⟪w, x⟫_ℝ = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        rw [← hf, hx]
        rfl
      | zero => exact inner_zero_left _
      | add w w' _ _ hw hw' => rw [inner_add_left, hw, hw', add_zero]
      | smul a w _ hw => rw [real_inner_smul_left, hw, mul_zero]
    have hxx := hall x (by rw [hspan]; trivial)
    exact inner_self_eq_zero.mp hxx
  have hdet : LinearMap.det f ≠ 0 :=
    (LinearMap.isUnit_det f ((LinearMap.isUnit_iff_ker_eq_bot f).2 hker)).ne_zero
  let M : ℝ := ‖z‖ + ‖y‖
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
  let D : ℝ := |(LinearMap.det f)⁻¹|
  have hD : 0 ≤ D := abs_nonneg _
  refine ⟨D * (144 * M ^ 2) + 1, by positivity, ?_⟩
  intro ε hε
  let l : Fin 4 → ℝ := ![-(3 * M), -(3 * M), 2 - ε, -ε]
  let w : Fin 4 → ℝ := ![3 * M, 3 * M, 2 + ε, ε]
  let B : Set E4 := (@WithLp.ofLp 2 (Fin 4 → ℝ)) ⁻¹' Set.Icc l w
  have hB : volume B = ENNReal.ofReal (144 * M ^ 2 * ε ^ 2) := by
    have h1 : volume B = volume (Set.Icc l w) :=
      (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage measurableSet_Icc.nullMeasurableSet
    have h6 : 0 ≤ 6 * M := by positivity
    have h2 : 0 ≤ 2 * ε := by positivity
    rw [h1, Real.volume_Icc_pi, Fin.prod_univ_four]
    rw [show l 0 = -(3 * M) from rfl, show l 1 = -(3 * M) from rfl, show l 2 = 2 - ε from rfl,
      show l 3 = -ε from rfl, show w 0 = 3 * M from rfl, show w 1 = 3 * M from rfl,
      show w 2 = 2 + ε from rfl, show w 3 = ε from rfl,
      show 3 * M - -(3 * M) = 6 * M by ring, show 2 + ε - (2 - ε) = 2 * ε by ring,
      show ε - -ε = 2 * ε by ring, ← ENNReal.ofReal_mul h6, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hsub : {x : E4 | ‖x‖ ≤ 3 ∧ |⟪x, v⟫_ℝ| ≤ ε ∧ |⟪x, u⟫_ℝ - 2| ≤ ε} ⊆ f ⁻¹' B := by
    rintro x ⟨hx, hv, hu'⟩
    have hv' := abs_le.mp hv
    have hu'' := abs_le.mp hu'
    have hz3 : |⟪z, x⟫_ℝ| ≤ 3 * M := by
      refine (abs_real_inner_le_norm z x).trans ?_
      have h1 : ‖z‖ ≤ M := le_add_of_nonneg_right (norm_nonneg _)
      nlinarith [norm_nonneg z, norm_nonneg x]
    have hy3 : |⟪y, x⟫_ℝ| ≤ 3 * M := by
      refine (abs_real_inner_le_norm y x).trans ?_
      have h1 : ‖y‖ ≤ M := le_add_of_nonneg_left (norm_nonneg _)
      nlinarith [norm_nonneg y, norm_nonneg x]
    have hz4 := abs_le.mp hz3
    have hy4 := abs_le.mp hy3
    have e0 : (f x) 0 = ⟪z, x⟫_ℝ := rfl
    have e1 : (f x) 1 = ⟪y, x⟫_ℝ := rfl
    have e2 : (f x) 2 = ⟪x, u⟫_ℝ := by rw [real_inner_comm]; rfl
    have e3 : (f x) 3 = ⟪x, v⟫_ℝ := by rw [real_inner_comm]; rfl
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · change -(3 * M) ≤ (f x) 0
        rw [e0]; exact hz4.1
      · change -(3 * M) ≤ (f x) 1
        rw [e1]; exact hy4.1
      · change 2 - ε ≤ (f x) 2
        rw [e2]; linarith [hu''.1]
      · change -ε ≤ (f x) 3
        rw [e3]; exact hv'.1
    · intro i
      fin_cases i
      · change (f x) 0 ≤ 3 * M
        rw [e0]; exact hz4.2
      · change (f x) 1 ≤ 3 * M
        rw [e1]; exact hy4.2
      · change (f x) 2 ≤ 2 + ε
        rw [e2]; linarith [hu''.2]
      · change (f x) 3 ≤ ε
        rw [e3]; exact hv'.2
  calc
    volume {x : E4 | ‖x‖ ≤ 3 ∧ |⟪x, v⟫_ℝ| ≤ ε ∧ |⟪x, u⟫_ℝ - 2| ≤ ε} ≤ volume (f ⁻¹' B) :=
      measure_mono hsub
    _ = ENNReal.ofReal D * ENNReal.ofReal (144 * M ^ 2 * ε ^ 2) := by
      rw [Measure.addHaar_preimage_linearMap volume hdet, hB]
    _ = ENNReal.ofReal (D * (144 * M ^ 2 * ε ^ 2)) := (ENNReal.ofReal_mul hD).symm
    _ ≤ ENNReal.ofReal ((D * (144 * M ^ 2) + 1) * ε ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_nonneg ε]

/-- The intersection of two transverse slabs of width `ε` in a ball has volume `O(ε²)`. -/
theorem ridge_volume : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ r ∈ R, ∀ s ∈ R, s ≠ r → s ≠ -r →
    volume {x : E4 | ‖x‖ ≤ 3 ∧ |⟪x, r - s⟫_ℝ| ≤ ε ∧ |⟪x, r⟫_ℝ - 2| ≤ ε} ≤ ENNReal.ofReal (C * ε ^ 2) := by
  have hR : R.Finite := Set.finite_of_ncard_ne_zero (by
    rw [eq_1_3_root_shell_proof.2]
    norm_num)
  letI : Fintype R := hR.fintype
  have hpair : ∀ p : R × R, ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, 0 ≤ ε →
        p.2.val ≠ p.1.val → p.2.val ≠ -p.1.val →
        volume {x : E4 |
          ‖x‖ ≤ 3 ∧
            |⟪x, p.1.val - p.2.val⟫_ℝ| ≤ ε ∧
            |⟪x, p.1.val⟫_ℝ - 2| ≤ ε} ≤
          ENNReal.ofReal (C * ε ^ 2) := by
    intro p
    by_cases hgood :
        p.2.val ≠ p.1.val ∧ p.2.val ≠ -p.1.val
    · obtain ⟨C, hC, hbound⟩ :=
        transverse_slabs_measure p.1.val (p.1.val - p.2.val)
          (root_ne_zero p.1.property)
          (roots_transverse p.1.property p.2.property hgood.1 hgood.2)
      exact ⟨C, hC, fun ε hε _ _ => hbound ε hε⟩
    · refine ⟨1, by norm_num, ?_⟩
      intro ε hε hne hnneg
      exact False.elim (hgood ⟨hne, hnneg⟩)
  choose C hCpos hCbound using hpair
  refine ⟨1 + ∑ p : R × R, C p, ?_, ?_⟩
  · have hsum : 0 ≤ ∑ p : R × R, C p :=
      Finset.sum_nonneg (fun p _ => (hCpos p).le)
    linarith
  · intro ε hε r hr s hs hsr hsneg
    let p : R × R := (⟨r, hr⟩, ⟨s, hs⟩)
    have hp := hCbound p ε hε hsr hsneg
    refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg ε)
    have hterm : C p ≤ ∑ q : R × R, C q :=
      Finset.single_le_sum
        (fun q _ => (hCpos q).le) (Finset.mem_univ p)
    linarith

end D4Crystallization
