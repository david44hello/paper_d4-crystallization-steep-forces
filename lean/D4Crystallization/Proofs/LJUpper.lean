-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section
noncomputable section
namespace D4Crystallization

open Real Finset

namespace LJUpperAux

/-! ## Integer coordinates of `H`

`Φ a = 2a - a₃ (1,1,1,1)` is a bijection `ℤ⁴ → H` (basis `2e₁, 2e₂, 2e₃, (1,1,1,1)` up to a
unimodular change), with `|aᵢ| ≤ ‖Φ a‖`. -/

/-- Integer coordinates of `H`. -/
def Φ (a : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => 2 * (a i : ℝ) - a 3)

lemma Φ_apply (a : Fin 4 → ℤ) (i : Fin 4) : Φ a i = 2 * (a i : ℝ) - a 3 := by
  simp [Φ]

lemma Φ_sub (a b : Fin 4 → ℤ) : Φ (a - b) = Φ a - Φ b := by
  ext i
  simp only [Φ_apply, PiLp.sub_apply, Pi.sub_apply, Int.cast_sub]
  ring

lemma Φ_zero : Φ 0 = 0 := by
  ext i
  simp [Φ_apply]

lemma Φ_injective : Function.Injective Φ := by
  intro a b h
  have h3 : (a 3 : ℝ) = b 3 := by
    have := congrArg (fun x : E4 => x 3) h
    simp only [Φ_apply] at this
    linarith
  funext i
  have hi := congrArg (fun x : E4 => x i) h
  simp only [Φ_apply] at hi
  have : (a i : ℝ) = b i := by linarith
  exact_mod_cast this

lemma Φ_ne_zero {a : Fin 4 → ℤ} (ha : a ≠ 0) : Φ a ≠ 0 := by
  intro h
  apply ha
  apply Φ_injective
  rw [h, Φ_zero]

lemma Φ_mem (a : Fin 4 → ℤ) : Φ a ∈ H := by
  unfold H
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' (a 3)
  · left
    refine ⟨fun i => a i - m, fun i => ?_⟩
    rw [Φ_apply, hm]
    push_cast
    ring
  · right
    refine ⟨fun i => a i - m - 1, fun i => ?_⟩
    rw [Φ_apply, hm]
    push_cast
    ring

lemma Φ_surj {v : E4} (hv : v ∈ H) : ∃ a, Φ a = v := by
  unfold H at hv
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hv
  rcases hv with ⟨z, hz⟩ | ⟨z, hz⟩
  · refine ⟨fun i => z i + z 3, ?_⟩
    ext i
    rw [Φ_apply, hz i]
    push_cast
    ring
  · refine ⟨fun i => z i + z 3 + 1, ?_⟩
    ext i
    rw [Φ_apply, hz i]
    push_cast
    ring

/-- `Φ` restricted to nonzero coordinates is an equivalence onto `H ∖ 0`. -/
def Φe : ({d : Fin 4 → ℤ | d ≠ 0} : Set (Fin 4 → ℤ)) ≃ Hnz :=
  Equiv.ofBijective (fun d => ⟨Φ d.1, Φ_mem d.1, Φ_ne_zero d.2⟩)
    ⟨fun d₁ d₂ h => Subtype.ext (Φ_injective (congrArg Subtype.val h)),
     fun v => by
       obtain ⟨a, ha⟩ := Φ_surj v.2.1
       have ha0 : a ≠ 0 := by
         rintro rfl
         exact v.2.2 (by rw [← ha, Φ_zero])
       exact ⟨⟨a, ha0⟩, Subtype.ext ha⟩⟩

lemma abs_apply_le_norm (x : E4) (i : Fin 4) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  simpa [Real.norm_eq_abs] using this

lemma abs_coord_le (d : Fin 4 → ℤ) (i : Fin 4) : |(d i : ℝ)| ≤ ‖Φ d‖ := by
  have h : (d i : ℝ) = (Φ d i + Φ d 3) / 2 := by
    simp only [Φ_apply]
    ring
  rw [h, abs_div, abs_two]
  have h1 := abs_apply_le_norm (Φ d) i
  have h2 := abs_apply_le_norm (Φ d) 3
  have h3 := abs_add_le (Φ d i) (Φ d 3)
  linarith

lemma one_le_norm_Φ {d : Fin 4 → ℤ} (hd : d ≠ 0) : 1 ≤ ‖Φ d‖ := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (funext h)
  have h1 : (1 : ℝ) ≤ |(d i : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hi
  linarith [abs_coord_le d i]

/-! ## Lattice sums -/

lemma summable_prod4 (h : ℤ → ℝ) (h0 : ∀ j, 0 ≤ h j) (hs : Summable h) :
    Summable (fun p : Fin 4 → ℤ => ∏ i, h (p i)) := by
  classical
  refine summable_of_sum_le (c := (∑' j, h j) ^ 4) (fun p => prod_nonneg fun i _ => h0 _) ?_
  intro u
  calc ∑ p ∈ u, ∏ i, h (p i)
      ≤ ∑ p ∈ Fintype.piFinset (fun i : Fin 4 => u.image (fun p => p i)), ∏ i, h (p i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_image_of_mem _ hp
        · intro p _ _
          exact prod_nonneg fun i _ => h0 _
    _ = ∏ i : Fin 4, ∑ j ∈ u.image (fun p => p i), h j := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _i : Fin 4, ∑' j, h j := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact sum_nonneg fun j _ => h0 j
        · intro i _
          exact hs.sum_le_tsum _ (fun j _ => h0 j)
    _ = (∑' j, h j) ^ 4 := by simp

lemma summable_norm_Φ_rpow {t : ℝ} (ht : 4 < t) :
    Summable (fun d : Fin 4 → ℤ => ‖Φ d‖ ^ (-t)) := by
  set b := t / 4 with hb_def
  have hb : 1 < b := by rw [hb_def]; linarith
  have hb0 : 0 < b := by linarith
  have hh : Summable (fun j : ℤ => (|(j : ℝ) + 1 / 2| / 2) ^ (-b)) := by
    have := ((Real.summable_one_div_int_add_rpow (1 / 2) b).mpr hb).mul_left ((2 : ℝ) ^ b)
    refine this.congr fun j => ?_
    rw [Real.rpow_neg (by positivity), Real.div_rpow (abs_nonneg _) (by norm_num), inv_div]
    ring
  have hP := summable_prod4 _ (fun j => by positivity) hh
  refine Summable.of_nonneg_of_le (fun d => by positivity) (fun d => ?_) hP
  by_cases hd : d = 0
  · subst hd
    rw [Φ_zero, norm_zero, Real.zero_rpow (by linarith)]
    exact prod_nonneg fun i _ => by positivity
  · have hr := one_le_norm_Φ hd
    have hr0 : 0 < ‖Φ d‖ := by linarith
    calc ‖Φ d‖ ^ (-t) = ∏ _i : Fin 4, ‖Φ d‖ ^ (-b) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
            ← Real.rpow_mul hr0.le]
          congr 1
          rw [hb_def]
          push_cast
          ring
      _ ≤ ∏ i, (|(d i : ℝ) + 1 / 2| / 2) ^ (-b) := by
          apply Finset.prod_le_prod₀
          · intro i _
            positivity
          · intro i _
            have hne : (d i : ℝ) + 1 / 2 ≠ 0 := by
              intro h
              have h2 : ((2 * d i + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
              have h3 : (2 * d i + 1 : ℤ) = 0 := by exact_mod_cast h2
              omega
            apply Real.rpow_le_rpow_of_nonpos (div_pos (abs_pos.mpr hne) two_pos)
            · have h1 := abs_coord_le d i
              have h2 := abs_add_le (d i : ℝ) (1 / 2)
              rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
              linarith
            · linarith

/-- `B t = ∑_{d ∈ ℤ⁴} ‖Φ d‖^{-t}` (the `d = 0` term vanishes). -/
def Bsum (t : ℝ) : ℝ := ∑' d : Fin 4 → ℤ, ‖Φ d‖ ^ (-t)

lemma Bsum_pos {t : ℝ} (ht : 4 < t) : 0 < Bsum t := by
  have hne : Φ (fun _ => 1) ≠ 0 := Φ_ne_zero (by
    intro h
    have := congrFun h 0
    simp at this)
  have hpos := norm_pos_iff.mpr hne
  exact (summable_norm_Φ_rpow ht).tsum_pos (fun d => by positivity) (fun _ => 1) (by positivity)

lemma Asum_eq {t : ℝ} (ht : 0 < t) : Asum t = 2 ^ t * Bsum t := by
  unfold Asum Bsum
  rw [← Equiv.tsum_eq Φe (fun v : Hnz => (2 / ‖(v : E4)‖) ^ t)]
  have hΦe : ∀ d, ((Φe d : Hnz) : E4) = Φ d.1 := fun d => rfl
  simp only [hΦe]
  rw [tsum_subtype_eq_of_support_subset (f := fun d : Fin 4 → ℤ => (2 / ‖Φ d‖) ^ t)]
  · rw [← tsum_mul_left]
    congr 1
    funext d
    rw [Real.div_rpow (by norm_num) (norm_nonneg _), Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
  · intro d hd
    simp only [Function.mem_support] at hd
    simp only [Set.mem_ofPred_eq]
    rintro rfl
    apply hd
    rw [Φ_zero, norm_zero, div_zero, Real.zero_rpow ht.ne']

lemma Asum_pos {t : ℝ} (ht : 4 < t) : 0 < Asum t := by
  rw [Asum_eq (by linarith)]
  have := Bsum_pos ht
  positivity

lemma ljScale_pos {s : ℝ} (hs : 5 < s) : 0 < ljScale s := by
  unfold ljScale
  have h1 := Asum_pos (t := s) (by linarith)
  have h2 := Asum_pos (t := 2 * s) (by linarith)
  have := Real.rpow_pos_of_pos (div_pos h2 h1) (1 / s)
  positivity

lemma ljScale_rpow_neg {s : ℝ} (hs : 5 < s) : ljScale s ^ (-s) = Bsum s / Bsum (2 * s) := by
  have hs0 : 0 < s := by linarith
  have hB1 := Bsum_pos (t := s) (by linarith)
  have hB2 := Bsum_pos (t := 2 * s) (by linarith)
  have hA1 := Asum_eq (t := s) hs0
  have hA2 := Asum_eq (t := 2 * s) (by linarith)
  have h2s : (2 : ℝ) ^ (2 * s) = 2 ^ s * 2 ^ s := by
    rw [← Real.rpow_add two_pos]
    ring_nf
  have hp : 0 < (2 : ℝ) ^ s := by positivity
  have hR : 0 < Asum (2 * s) / Asum s := div_pos (Asum_pos (by linarith)) (Asum_pos (by linarith))
  unfold ljScale
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
  have e1 : (1 / s) * (-s) = -1 := by field_simp
  rw [e1, Real.rpow_neg_one, Real.rpow_neg (by norm_num), Real.div_rpow (by norm_num) (by norm_num),
    Real.one_rpow, hA1, hA2, h2s]
  field_simp

lemma ljPot_mul_eq {s μ r : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r) :
    ljPot s (μ * r) = μ ^ (-2 * s) * r ^ (-(2 * s)) - 2 * μ ^ (-s) * r ^ (-s) := by
  unfold ljPot
  rw [Real.mul_rpow hμ hr, Real.mul_rpow hμ hr, neg_mul]
  ring

/-- The per-site energy of `λ_s H` under `U_s` is `e_s`. -/
lemma tsum_g_eq {s : ℝ} (hs : 5 < s) :
    ∑' d : Fin 4 → ℤ, ljPot s (ljScale s * ‖Φ d‖) = ljEnergy s := by
  have hμ := ljScale_pos hs
  have hS1 := summable_norm_Φ_rpow (t := s) (by linarith)
  have hS2 := summable_norm_Φ_rpow (t := 2 * s) (by linarith)
  simp_rw [ljPot_mul_eq hμ.le (norm_nonneg _)]
  rw [Summable.tsum_sub (hS2.mul_left _) (hS1.mul_left _), tsum_mul_left, tsum_mul_left]
  have hq := ljScale_rpow_neg hs
  have hq2 : ljScale s ^ (-2 * s) = (Bsum s / Bsum (2 * s)) ^ 2 := by
    rw [show -2 * s = -s * 2 by ring, Real.rpow_mul hμ.le, Real.rpow_two, hq]
  have hB1 := Bsum_pos (t := s) (by linarith)
  have hB2 := Bsum_pos (t := 2 * s) (by linarith)
  have hA1 := Asum_eq (t := s) (by linarith)
  have hA2 := Asum_eq (t := 2 * s) (by linarith)
  have h2s : (2 : ℝ) ^ (2 * s) = 2 ^ s * 2 ^ s := by
    rw [← Real.rpow_add two_pos]
    ring_nf
  have hp : 0 < (2 : ℝ) ^ s := by positivity
  change ljScale s ^ (-2 * s) * Bsum (2 * s) - 2 * ljScale s ^ (-s) * Bsum s = ljEnergy s
  rw [hq2, hq]
  unfold ljEnergy
  rw [hA1, hA2, h2s]
  field_simp
  ring

/-- Absolute summability of the potential with the boundary weight `15 + ∑ |dᵢ|`. -/
lemma summable_weighted {s : ℝ} (hs : 5 < s) (μ : ℝ) (hμ : 0 < μ) :
    Summable (fun d : Fin 4 → ℤ => |ljPot s (μ * ‖Φ d‖)| * (15 + ∑ i, |(d i : ℝ)|)) := by
  have hS := (summable_norm_Φ_rpow (t := s - 1) (by linarith)).mul_left
    (19 * (μ ^ (-2 * s) + 2 * μ ^ (-s)))
  refine Summable.of_nonneg_of_le (fun d => by positivity) (fun d => ?_) hS
  by_cases hd : d = 0
  · subst hd
    have h0 : ljPot s (μ * ‖Φ 0‖) = 0 := by
      rw [Φ_zero, norm_zero, mul_zero]
      unfold ljPot
      rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
      ring
    rw [h0, abs_zero, zero_mul]
    positivity
  · set r := ‖Φ d‖ with hr_def
    have hr : 1 ≤ r := one_le_norm_Φ hd
    have hsum : ∑ i, |(d i : ℝ)| ≤ 4 * r := by
      calc ∑ i, |(d i : ℝ)| ≤ ∑ _i : Fin 4, r := Finset.sum_le_sum fun i _ => abs_coord_le d i
        _ = 4 * r := by simp
    have hU : |ljPot s (μ * r)| ≤ (μ ^ (-2 * s) + 2 * μ ^ (-s)) * r ^ (-s) := by
      unfold ljPot
      rw [Real.mul_rpow hμ.le (by linarith), Real.mul_rpow hμ.le (by linarith)]
      have h1 : r ^ (-2 * s) ≤ r ^ (-s) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
      have h4 : 0 ≤ μ ^ (-2 * s) := by positivity
      have h6 : 0 ≤ μ ^ (-s) * r ^ (-s) := by positivity
      have h7 : 0 ≤ μ ^ (-2 * s) * r ^ (-2 * s) := by positivity
      have h8 := mul_le_mul_of_nonneg_left h1 h4
      rw [abs_le]
      constructor <;> nlinarith
    have hpos : 0 ≤ (μ ^ (-2 * s) + 2 * μ ^ (-s)) * r ^ (-s) := by positivity
    calc |ljPot s (μ * r)| * (15 + ∑ i, |(d i : ℝ)|)
        ≤ ((μ ^ (-2 * s) + 2 * μ ^ (-s)) * r ^ (-s)) * (19 * r) := by
          apply mul_le_mul hU (by linarith) (by positivity) hpos
      _ = 19 * (μ ^ (-2 * s) + 2 * μ ^ (-s)) * (r ^ (-s) * r) := by ring
      _ = 19 * (μ ^ (-2 * s) + 2 * μ ^ (-s)) * r ^ (-(s - 1)) := by
          rw [← Real.rpow_add_one (by linarith : r ≠ 0)]
          congr 2
          ring

/-! ## The cube-plus-fill configuration -/

/-- The cube `{0,…,k-1}⁴` of coordinates. -/
def cube (k : ℕ) : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) k

lemma mem_cube {k : ℕ} {a : Fin 4 → ℤ} : a ∈ cube k ↔ ∀ i, a i ∈ Finset.Ico (0 : ℤ) k := by
  simp only [cube, Fintype.mem_piFinset]

lemma card_cube (k : ℕ) : (cube k).card = k ^ 4 := by
  simp [cube, Fintype.card_piFinset, Int.card_Ico]

lemma cube_mono {k l : ℕ} (h : k ≤ l) : cube k ⊆ cube l := by
  intro a ha
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Ico] at ha ⊢
  intro i
  exact ⟨(ha i).1, lt_of_lt_of_le (ha i).2 (by exact_mod_cast h)⟩

lemma card_bad_coord (k : ℕ) (d : Fin 4 → ℤ) (i : Fin 4) :
    (((cube k).filter (fun a => a i + d i ∉ Finset.Ico (0 : ℤ) k)).card : ℝ) ≤
      (k : ℝ) ^ 3 * |(d i : ℝ)| := by
  set T := (Finset.Ico (0 : ℤ) k).filter (fun t => t + d i ∉ Finset.Ico (0 : ℤ) k) with hT_def
  have hsub : (cube k).filter (fun a => a i + d i ∉ Finset.Ico (0 : ℤ) k) ⊆
      Fintype.piFinset (fun j => if j = i then T else Finset.Ico (0 : ℤ) k) := by
    intro a ha
    simp only [Finset.mem_filter, cube, Fintype.mem_piFinset] at ha
    rw [Fintype.mem_piFinset]
    intro j
    split_ifs with hj
    · subst hj
      simp only [hT_def, Finset.mem_filter]
      exact ⟨ha.1 j, ha.2⟩
    · exact ha.1 j
  have hT : (T.card : ℝ) ≤ |(d i : ℝ)| := by
    have hT' : T ⊆ Finset.Ico ((k : ℤ) - d i) k ∪ Finset.Ico 0 (-d i) := by
      intro t ht
      simp only [hT_def, Finset.mem_filter, Finset.mem_Ico] at ht
      simp only [Finset.mem_union, Finset.mem_Ico]
      omega
    have h1 := Finset.card_le_card hT'
    have h2 := Finset.card_union_le (Finset.Ico ((k : ℤ) - d i) k) (Finset.Ico 0 (-d i))
    rw [Int.card_Ico, Int.card_Ico] at h2
    have h3 : (T.card : ℤ) ≤ |d i| := by
      rcases abs_cases (d i) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
    calc (T.card : ℝ) = ((T.card : ℤ) : ℝ) := by norm_cast
      _ ≤ ((|d i| : ℤ) : ℝ) := by exact_mod_cast h3
      _ = |(d i : ℝ)| := Int.cast_abs
  calc _ ≤ ((Fintype.piFinset (fun j => if j = i then T else Finset.Ico (0 : ℤ) k)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = T.card * (k : ℝ) ^ 3 := by
        rw [Fintype.card_piFinset]
        fin_cases i <;> simp [Fin.prod_univ_four, Int.card_Ico] <;> ring
    _ ≤ |(d i : ℝ)| * (k : ℝ) ^ 3 := by gcongr
    _ = (k : ℝ) ^ 3 * |(d i : ℝ)| := by ring

lemma card_bad (k : ℕ) (hk : 1 ≤ k) (S : Finset (Fin 4 → ℤ)) (hCS : cube k ⊆ S)
    (hSB : S ⊆ cube (k + 1)) (d : Fin 4 → ℤ) :
    ((S.filter (fun a => a + d ∉ S)).card : ℝ) ≤ (k : ℝ) ^ 3 * (15 + ∑ i, |(d i : ℝ)|) := by
  classical
  set F := fun i : Fin 4 => (cube k).filter (fun a => a i + d i ∉ Finset.Ico (0 : ℤ) k) with hF
  have hsub : S.filter (fun a => a + d ∉ S) ⊆ (S \ cube k) ∪ Finset.univ.biUnion F := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_union]
    by_cases hac : a ∈ cube k
    · right
      rw [Finset.mem_biUnion]
      have hnot : a + d ∉ cube k := fun h => ha.2 (hCS h)
      simp only [cube, Fintype.mem_piFinset, not_forall] at hnot
      obtain ⟨i, hi⟩ := hnot
      refine ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hac, ?_⟩⟩
      simpa using hi
    · left
      exact Finset.mem_sdiff.mpr ⟨ha.1, hac⟩
  have h1 : (S.filter (fun a => a + d ∉ S)).card ≤ (S \ cube k).card + ∑ i, (F i).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have h1' : ((S.filter (fun a => a + d ∉ S)).card : ℝ) ≤
      ((S \ cube k).card : ℝ) + ∑ i, ((F i).card : ℝ) := by
    exact_mod_cast h1
  have h2 : ((S \ cube k).card : ℝ) ≤ 15 * (k : ℝ) ^ 3 := by
    have e1 := Finset.card_sdiff_add_card_eq_card hCS
    have e2 := Finset.card_le_card hSB
    rw [card_cube] at e1 e2
    have e3 : (S \ cube k).card + k ^ 4 ≤ (k + 1) ^ 4 := by omega
    have e4 : ((S \ cube k).card : ℝ) + (k : ℝ) ^ 4 ≤ ((k : ℝ) + 1) ^ 4 := by exact_mod_cast e3
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk'
    have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ hk' (by norm_num)
    have hk1 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ hk' (by norm_num)
    nlinarith
  have h3 : ∑ i, ((F i).card : ℝ) ≤ ∑ i, (k : ℝ) ^ 3 * |(d i : ℝ)| :=
    Finset.sum_le_sum fun i _ => card_bad_coord k d i
  rw [mul_add, Finset.mul_sum]
  linarith

lemma exists_k (N : ℕ) (hN : 1 ≤ N) : ∃ k : ℕ, 1 ≤ k ∧ k ^ 4 ≤ N ∧ N ≤ (k + 1) ^ 4 := by
  refine ⟨Nat.sqrt (Nat.sqrt N), ?_, ?_, ?_⟩
  · apply Nat.sqrt_pos.mpr
    apply Nat.sqrt_pos.mpr
    omega
  · have h1 := Nat.sqrt_le' N
    have h2 := Nat.sqrt_le' (Nat.sqrt N)
    calc Nat.sqrt (Nat.sqrt N) ^ 4 = (Nat.sqrt (Nat.sqrt N) ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left h2 2
      _ ≤ N := h1
  · have h1 := Nat.lt_succ_sqrt' N
    have h2 := Nat.lt_succ_sqrt' (Nat.sqrt N)
    have h3 : Nat.sqrt N + 1 ≤ (Nat.sqrt (Nat.sqrt N) + 1) ^ 2 := h2
    calc N ≤ (Nat.sqrt N + 1) ^ 2 := h1.le
      _ ≤ ((Nat.sqrt (Nat.sqrt N) + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (Nat.sqrt (Nat.sqrt N) + 1) ^ 4 := by ring

lemma cube_le_rpow (k N : ℕ) (h : k ^ 4 ≤ N) : (k : ℝ) ^ 3 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
  have h' : ((k : ℝ) ^ 4) ≤ (N : ℝ) := by exact_mod_cast h
  calc (k : ℝ) ^ 3 = ((k : ℝ) ^ 4) ^ (3 / 4 : ℝ) := by
        rw [show ((k : ℝ) ^ 4) = (k : ℝ) ^ ((4 : ℕ) : ℝ) by rw [Real.rpow_natCast],
          ← Real.rpow_mul (Nat.cast_nonneg k),
          show ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h' (by norm_num)

/-! ## Energy of a finite lattice patch -/

lemma pairEnergy_image_eq (μ : ℝ) (hμ : 0 < μ) (U : ℝ → ℝ) (S : Finset (Fin 4 → ℤ)) :
    pairEnergy U (S.image (fun a => μ • Φ a)) =
      ∑ a ∈ S, ∑ b ∈ S.erase a, U (μ * ‖Φ (b - a)‖) := by
  have hinj : Function.Injective (fun a : Fin 4 → ℤ => μ • Φ a) := fun a b h =>
    Φ_injective (smul_right_injective E4 hμ.ne' h)
  unfold pairEnergy
  rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.image_erase hinj, Finset.sum_image (fun x _ y _ h => hinj h)]
  apply Finset.sum_congr rfl
  intro b _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hμ, norm_sub_rev, ← Φ_sub]

lemma site_identity (g : (Fin 4 → ℤ) → ℝ) (hg : Summable g) (hg0 : g 0 = 0)
    (S : Finset (Fin 4 → ℤ)) (a : Fin 4 → ℤ) :
    ∑ b ∈ S.erase a, g (b - a) = ∑' d, g d - ∑' d, (if a + d ∈ S then 0 else g d) := by
  have hfin : ∀ d ∉ S.image (fun b => b - a), (if a + d ∈ S then g d else 0) = 0 := by
    intro d hd
    split_ifs with h
    · exact absurd (Finset.mem_image.mpr ⟨a + d, h, by abel⟩) hd
    · rfl
  have hs1 : Summable (fun d => if a + d ∈ S then g d else 0) := summable_of_ne_finset_zero hfin
  have hs2 : Summable (fun d => if a + d ∈ S then 0 else g d) := by
    refine (hg.sub hs1).congr fun d => ?_
    split_ifs <;> simp
  have h1 : ∑' d, (if a + d ∈ S then g d else 0) = ∑ b ∈ S.erase a, g (b - a) := by
    rw [tsum_eq_sum hfin, Finset.sum_image (fun x _ y _ h => sub_left_injective h),
      Finset.sum_erase S (f := fun b => g (b - a)) (by simp [hg0])]
    apply Finset.sum_congr rfl
    intro b hb
    have hb' : a + (b - a) ∈ S := by rw [add_sub_cancel]; exact hb
    simp only [hb', ↓reduceIte]
  have h2 : ∑' d, g d = ∑' d, (if a + d ∈ S then g d else 0) +
      ∑' d, (if a + d ∈ S then 0 else g d) := by
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun d => ?_
    split_ifs <;> simp
  rw [← h1, h2]
  ring

lemma pairEnergy_le (μ : ℝ) (hμ : 0 < μ) (s : ℝ) (hs : s ≠ 0) (habs : Summable fun d => |ljPot s (μ * ‖Φ d‖)|)
    (S : Finset (Fin 4 → ℤ)) (c : (Fin 4 → ℤ) → ℝ)
    (hc : ∀ d, ((S.filter (fun a => a + d ∉ S)).card : ℝ) ≤ c d)
    (hcs : Summable (fun d => |ljPot s (μ * ‖Φ d‖)| * c d)) :
    pairEnergy (ljPot s) (S.image (fun a => μ • Φ a)) ≤
      S.card * ∑' d, ljPot s (μ * ‖Φ d‖) + ∑' d, |ljPot s (μ * ‖Φ d‖)| * c d := by
  set g : (Fin 4 → ℤ) → ℝ := fun d => ljPot s (μ * ‖Φ d‖) with hg_def
  have hg : Summable g := summable_abs_iff.mp habs
  have hg0 : g 0 = 0 := by
    simp only [hg_def, Φ_zero, norm_zero, mul_zero]
    unfold ljPot
    rw [Real.zero_rpow (by simpa using hs), Real.zero_rpow (by simpa using hs)]
    ring
  rw [pairEnergy_image_eq μ hμ]
  change ∑ a ∈ S, ∑ b ∈ S.erase a, g (b - a) ≤ S.card * ∑' d, g d + ∑' d, |g d| * c d
  have hq : ∀ a, Summable (fun d => if a + d ∈ S then 0 else |g d|) := fun a =>
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> first | exact le_rfl | exact abs_nonneg _)
      (fun d => by split_ifs <;> first | exact abs_nonneg _ | exact le_rfl) habs
  have hp : ∀ a, Summable (fun d => if a + d ∈ S then 0 else g d) := fun a =>
    summable_abs_iff.mp ((hq a).congr fun d => by split_ifs <;> simp)
  have step1 : ∀ a, -(∑' d, (if a + d ∈ S then 0 else g d)) ≤
      ∑' d, (if a + d ∈ S then 0 else |g d|) := by
    intro a
    rw [← tsum_neg]
    exact (hp a).neg.tsum_le_tsum
      (fun d => by split_ifs <;> first | simp | exact neg_le_abs _) (hq a)
  have step2 : ∀ d, ∑ a ∈ S, (if a + d ∈ S then (0 : ℝ) else |g d|) =
      ((S.filter (fun a => a + d ∉ S)).card : ℝ) * |g d| := by
    intro d
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  calc ∑ a ∈ S, ∑ b ∈ S.erase a, g (b - a)
      = ∑ a ∈ S, (∑' d, g d - ∑' d, (if a + d ∈ S then 0 else g d)) :=
        Finset.sum_congr rfl (fun a _ => site_identity g hg hg0 S a)
    _ = S.card * ∑' d, g d + ∑ a ∈ S, -(∑' d, (if a + d ∈ S then 0 else g d)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_neg_distrib]
        ring
    _ ≤ S.card * ∑' d, g d + ∑ a ∈ S, ∑' d, (if a + d ∈ S then 0 else |g d|) := by
        gcongr with a ha
        exact step1 a
    _ = S.card * ∑' d, g d + ∑' d, ∑ a ∈ S, (if a + d ∈ S then 0 else |g d|) := by
        rw [Summable.tsum_finsetSum (fun a _ => hq a)]
    _ ≤ S.card * ∑' d, g d + ∑' d, |g d| * c d := by
        have hle : ∑' d, ∑ a ∈ S, (if a + d ∈ S then 0 else |g d|) ≤ ∑' d, |g d| * c d := by
          refine Summable.tsum_le_tsum (fun d => ?_) (summable_sum fun a _ => hq a) hcs
          rw [step2, mul_comm]
          exact mul_le_mul_of_nonneg_left (hc d) (abs_nonneg _)
        linarith

/-! ## Lower bound for the defining set of `ljMin` -/

lemma ljPot_ge (s r : ℝ) (hr : 0 ≤ r) : -1 ≤ ljPot s r := by
  unfold ljPot
  have h : r ^ (-2 * s) = (r ^ (-s)) ^ 2 := by
    rw [show -2 * s = -s * 2 by ring, Real.rpow_mul hr, Real.rpow_two]
  rw [h]
  nlinarith [sq_nonneg (r ^ (-s) - 1)]

lemma ljMin_bddBelow (s : ℝ) (N : ℕ) :
    BddBelow {e : ℝ | ∃ X : Finset E4, X.card = N ∧ e = pairEnergy (ljPot s) X} := by
  refine ⟨-((N : ℝ) * N), ?_⟩
  rintro e ⟨X, hX, rfl⟩
  unfold pairEnergy
  have hx : ∀ x ∈ X, -(N : ℝ) ≤ ∑ y ∈ X.erase x, ljPot s ‖x - y‖ := by
    intro x _
    calc -(N : ℝ) ≤ -((X.erase x).card : ℝ) := by
          rw [← hX]
          have : (X.erase x).card ≤ X.card := Finset.card_erase_le
          have : ((X.erase x).card : ℝ) ≤ X.card := by exact_mod_cast this
          linarith
      _ = ∑ y ∈ X.erase x, (-1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun y _ => ljPot_ge s _ (norm_nonneg _)
  calc -((N : ℝ) * N) = ∑ x ∈ X, -(N : ℝ) := by simp [hX]
    _ ≤ _ := Finset.sum_le_sum hx

end LJUpperAux

open LJUpperAux in
/-- Theorem 1.5 (1), upper half of (1.18): the lattice-cube construction. -/
theorem theorem_1_5_1_upper_proof (s : ℝ) (hs : 5 < s) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ljMin s N ≤ N * ljEnergy s + C * (N : ℝ) ^ (3 / 4 : ℝ) := by
  set μ := ljScale s with hμ_def
  have hμ : 0 < μ := ljScale_pos hs
  have hw := summable_weighted hs μ hμ
  have habs : Summable fun d : Fin 4 → ℤ => |ljPot s (μ * ‖Φ d‖)| := by
    refine Summable.of_nonneg_of_le (fun d => abs_nonneg _) (fun d => ?_) hw
    have : (1 : ℝ) ≤ 15 + ∑ i, |(d i : ℝ)| := by
      have := Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
        abs_nonneg (d i : ℝ))
      linarith
    nlinarith [abs_nonneg (ljPot s (μ * ‖Φ d‖))]
  set K := ∑' d : Fin 4 → ℤ, |ljPot s (μ * ‖Φ d‖)| * (15 + ∑ i, |(d i : ℝ)|) with hK_def
  have hK0 : 0 ≤ K := tsum_nonneg fun d => by positivity
  refine ⟨K, fun N hN => ?_⟩
  obtain ⟨k, hk1, hk4, hkN⟩ := exists_k N (by omega)
  obtain ⟨S, hCS, hSB, hScard⟩ := Finset.exists_subsuperset_card_eq (n := N)
    (cube_mono (Nat.le_succ k))
    (by rw [card_cube]; exact hk4) (by rw [card_cube]; exact hkN)
  have hinj : Function.Injective (fun a : Fin 4 → ℤ => μ • Φ a) := fun a b h =>
    Φ_injective (smul_right_injective E4 hμ.ne' h)
  have hXcard : (S.image (fun a => μ • Φ a)).card = N := by
    rw [Finset.card_image_of_injective _ hinj, hScard]
  have hmem : pairEnergy (ljPot s) (S.image (fun a => μ • Φ a)) ∈
      {e : ℝ | ∃ X : Finset E4, X.card = N ∧ e = pairEnergy (ljPot s) X} :=
    ⟨_, hXcard, rfl⟩
  have hc : ∀ d, ((S.filter (fun a => a + d ∉ S)).card : ℝ) ≤
      (k : ℝ) ^ 3 * (15 + ∑ i, |(d i : ℝ)|) := card_bad k hk1 S hCS hSB
  have hcs : Summable (fun d : Fin 4 → ℤ =>
      |ljPot s (μ * ‖Φ d‖)| * ((k : ℝ) ^ 3 * (15 + ∑ i, |(d i : ℝ)|))) :=
    (hw.mul_left ((k : ℝ) ^ 3)).congr fun d => by ring
  have hE := pairEnergy_le μ hμ s (by linarith) habs S _ hc hcs
  have htail : ∑' d : Fin 4 → ℤ, |ljPot s (μ * ‖Φ d‖)| * ((k : ℝ) ^ 3 * (15 + ∑ i, |(d i : ℝ)|)) =
      (k : ℝ) ^ 3 * K := by
    rw [hK_def, ← tsum_mul_left]
    exact tsum_congr fun d => by ring
  have hgeq : ∑' d : Fin 4 → ℤ, ljPot s (μ * ‖Φ d‖) = ljEnergy s := tsum_g_eq hs
  rw [htail, hScard, hgeq] at hE
  have hk3 := cube_le_rpow k N hk4
  have hmul := mul_le_mul_of_nonneg_left hk3 hK0
  calc ljMin s N ≤ pairEnergy (ljPot s) (S.image (fun a => μ • Φ a)) :=
        csInf_le (ljMin_bddBelow s N) hmem
    _ ≤ N * ljEnergy s + (k : ℝ) ^ 3 * K := hE
    _ ≤ N * ljEnergy s + K * (N : ℝ) ^ (3 / 4 : ℝ) := by linarith

end D4Crystallization
