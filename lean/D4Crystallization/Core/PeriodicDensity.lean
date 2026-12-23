-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.PeriodicWindow

/-!
# Density and energy of periodic sets in large balls
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-- The volume of the unit ball. -/
def ballVol : ℝ := (volume (Metric.ball (0 : E4) 1)).toReal

theorem ballVol_pos : 0 < ballVol := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

theorem volume_ball_real (c : E4) {r : ℝ} (hr : 0 ≤ r) : (volume (Metric.ball c r)).toReal = r ^ 4 * ballVol := by
  rw [Measure.addHaar_ball volume c hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

variable (b : Module.Basis (Fin 4) ℝ E4)

/-- The volume of a cell. -/
def cellVol : ℝ := (volume (ZSpan.fundamentalDomain b)).toReal

theorem cellVol_pos : 0 < cellVol b :=
  ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b) (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne

/-- The indices of the points of the class of `a` in the ball of radius `ρ`. -/
def classIdx (a : E4) (ρ : ℝ) : Finset (Fin 4 → ℤ) := (finite_near b (-a) ρ).toFinset.filter fun n => ‖a + per b n‖ < ρ

theorem mem_classIdx {a : E4} {ρ : ℝ} {n : Fin 4 → ℤ} : n ∈ classIdx b a ρ ↔ ‖a + per b n‖ < ρ := by
  rw [classIdx, Finset.mem_filter, Set.Finite.mem_toFinset]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  change ‖per b n - -a‖ ≤ ρ
  rw [sub_neg_eq_add, add_comm]
  exact h.le

theorem cell_decompose (z : E4) : ∃ n : Fin 4 → ℤ, z - per b n ∈ ZSpan.fundamentalDomain b := by
  refine ⟨fun i => ⌊b.repr z i⌋, ?_⟩
  rw [ZSpan.mem_fundamentalDomain]
  intro i
  rw [map_sub, Finsupp.sub_apply, per_repr]
  exact ⟨by linarith [Int.floor_le (b.repr z i)], by linarith [Int.lt_floor_add_one (b.repr z i)]⟩

theorem cell_unique {z : E4} {n n' : Fin 4 → ℤ} (h : z - per b n ∈ ZSpan.fundamentalDomain b) (h' : z - per b n' ∈ ZSpan.fundamentalDomain b) :
    n = n' := by
  rw [ZSpan.mem_fundamentalDomain] at h h'
  funext i
  have h1 := h i
  have h2 := h' i
  rw [map_sub, Finsupp.sub_apply, per_repr] at h1 h2
  have h3 : (n i : ℝ) < n' i + 1 := by linarith [h1.1, h2.2]
  have h4 : (n' i : ℝ) < n i + 1 := by linarith [h2.1, h1.2]
  have h5 : n i < n' i + 1 := by exact_mod_cast h3
  have h6 : n' i < n i + 1 := by exact_mod_cast h4
  omega

/-- The number of points of a class in a ball, compared with volumes of balls. -/
theorem class_count (a : E4) : ∃ c : ℝ, 0 ≤ c ∧ ∀ ρ : ℝ, c ≤ ρ →
    (ρ - c) ^ 4 * ballVol ≤ (classIdx b a ρ).card * cellVol b ∧ (classIdx b a ρ).card * cellVol b ≤ (ρ + c) ^ 4 * ballVol := by
  obtain ⟨D, hD⟩ := (isBounded_iff_forall_norm_le).1 (ZSpan.fundamentalDomain_isBounded b)
  refine ⟨|D| + ‖a‖, by positivity, fun ρ hρ => ?_⟩
  set A : (Fin 4 → ℤ) → Set E4 := fun n => (fun z => per b n + z) '' ZSpan.fundamentalDomain b with hA
  have hAm : ∀ n z, z ∈ A n ↔ z - per b n ∈ ZSpan.fundamentalDomain b := by
    intro n z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro h
      exact ⟨z - per b n, h, by abel⟩
  have hvolA : ∀ n, volume (A n) = volume (ZSpan.fundamentalDomain b) := fun n => by rw [hA]; simp only [Set.image_add_left, measure_preimage_add]
  have hmeas : ∀ n, MeasurableSet (A n) := by
    intro n
    simp only [hA, Set.image_add_left]
    exact (measurable_const_add _) (ZSpan.fundamentalDomain_measurableSet b)
  have hfin : volume (ZSpan.fundamentalDomain b) ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hU : (volume (⋃ n ∈ classIdx b a ρ, A n)).toReal = (classIdx b a ρ).card * cellVol b := by
    rw [measure_biUnion_finset (fun n _ n' _ hne => Set.disjoint_left.2 fun z hz hz' => hne (cell_unique b ((hAm n z).1 hz) ((hAm n' z).1 hz')))
      fun n _ => hmeas n, Finset.sum_congr rfl fun n _ => hvolA n, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rfl
  have hUfin : volume (⋃ n ∈ classIdx b a ρ, A n) ≠ ⊤ :=
    ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun n _ => by rw [hvolA]; exact hfin.lt_top)).ne
  have hw : ∀ w ∈ ZSpan.fundamentalDomain b, ‖w‖ ≤ |D| := fun w hw => (hD w hw).trans (le_abs_self D)
  constructor
  · rw [← hU, ← volume_ball_real 0 (by linarith)]
    refine ENNReal.toReal_mono hUfin (measure_mono fun z hz => ?_)
    rw [mem_ball_zero_iff] at hz
    obtain ⟨n, hn⟩ := cell_decompose b z
    refine Set.mem_iUnion₂.2 ⟨n, (mem_classIdx b).2 ?_, (hAm n z).2 hn⟩
    have h1 : a + per b n = a + z - (z - per b n) := by abel
    rw [h1]
    have h2 := norm_sub_le (a + z) (z - per b n)
    have h3 := norm_add_le a z
    have h4 := hw _ hn
    linarith
  · rw [← hU, ← volume_ball_real 0 (by linarith [abs_nonneg D, norm_nonneg a])]
    refine ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono fun z hz => ?_)
    obtain ⟨n, hn, hz⟩ := Set.mem_iUnion₂.1 hz
    rw [mem_ball_zero_iff]
    have h1 := hw _ ((hAm n z).1 hz)
    have h2 := (mem_classIdx b).1 hn
    have h3 : z = (z - per b n) + ((a + per b n) - a) := by abel
    rw [h3]
    have h4 := norm_add_le (z - per b n) ((a + per b n) - a)
    have h5 := norm_sub_le (a + per b n) a
    linarith

theorem shifted_ratio (c : ℝ) : Tendsto (fun ρ : ℝ => (ρ + c) ^ 4 / ρ ^ 4) atTop (nhds 1) := by
  have h1 : Tendsto (fun ρ : ℝ => (1 + c / ρ) ^ 4) atTop (nhds 1) := by
    have := ((tendsto_const_nhds (x := c)).div_atTop tendsto_id).const_add 1 |>.pow 4
    simpa using this
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with ρ hρ
  rw [← div_pow]
  congr 1
  field_simp

theorem class_limit (a : E4) (c' : ℝ) :
    Tendsto (fun ρ : ℝ => ((classIdx b a (ρ + c')).card : ℝ) / ρ ^ 4) atTop (nhds (ballVol / cellVol b)) := by
  obtain ⟨c, hc, hcount⟩ := class_count b a
  have hV := cellVol_pos b
  have hlow := (shifted_ratio (c' - c)).mul_const (ballVol / cellVol b)
  have hup := (shifted_ratio (c' + c)).mul_const (ballVol / cellVol b)
  rw [one_mul] at hlow hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (c + |c'| + 1)] with ρ hρ
    have hρ0 : 0 < ρ := by linarith [abs_nonneg c']
    have h1 := (hcount (ρ + c') (by linarith [neg_abs_le c'])).1
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ρ + c' - c = ρ + (c' - c) := by ring
    rw [h2] at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ρ ^ 4)]
  · filter_upwards [Filter.eventually_ge_atTop (c + |c'| + 1)] with ρ hρ
    have hρ0 : 0 < ρ := by linarith [abs_nonneg c']
    have h1 := (hcount (ρ + c') (by linarith [neg_abs_le c'])).2
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ρ + c' + c = ρ + (c' + c) := by ring
    rw [h2] at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ρ ^ 4)]

/-! ## The points in a ball -/

/-- The points of the periodic set in the ball of radius `ρ`. -/
def ballPts (F : Finset E4) (ρ : ℝ) : Finset E4 := (F.sigma fun a => classIdx b a ρ).image fun x => x.1 + per b x.2

variable {Λ : Set E4} {F : Finset E4}

theorem ballPts_injOn (hΛ : IsPeriodicWith Λ b F) (ρ : ℝ) :
    Set.InjOn (fun x : (_ : E4) × (Fin 4 → ℤ) => x.1 + per b x.2) (F.sigma fun a => classIdx b a ρ : Finset ((_ : E4) × (Fin 4 → ℤ))) := by
  rintro ⟨a, n⟩ hx ⟨a', n'⟩ hy h
  obtain ⟨h1, h2⟩ := periodic_unique b hΛ (Finset.mem_sigma.1 (Finset.mem_coe.1 hx)).1 (Finset.mem_sigma.1 (Finset.mem_coe.1 hy)).1 h
  change a = a' at h1
  change n = n' at h2
  rw [h1, h2]

theorem sum_ballPts (hΛ : IsPeriodicWith Λ b F) (ρ : ℝ) (f : E4 → ℝ) :
    ∑ x ∈ ballPts b F ρ, f x = ∑ a ∈ F, ∑ n ∈ classIdx b a ρ, f (a + per b n) := by
  rw [ballPts, Finset.sum_image (ballPts_injOn b hΛ ρ), Finset.sum_sigma]

theorem card_ballPts (hΛ : IsPeriodicWith Λ b F) (ρ : ℝ) : ((ballPts b F ρ).card : ℝ) = ∑ a ∈ F, ((classIdx b a ρ).card : ℝ) := by
  rw [ballPts, Finset.card_image_of_injOn (ballPts_injOn b hΛ ρ), Finset.card_sigma]
  push_cast
  rfl

theorem coe_ballPts (hΛ : IsPeriodicWith Λ b F) (ρ : ℝ) : (ballPts b F ρ : Set E4) = Λ ∩ Metric.ball 0 ρ := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨a, n⟩, han, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨ha, hn⟩ := Finset.mem_sigma.1 han
    exact ⟨(mem_periodic b hΛ _).2 ⟨a, ha, n, rfl⟩, mem_ball_zero_iff.2 ((mem_classIdx b).1 hn)⟩
  · rintro ⟨hx, hd⟩
    obtain ⟨a, ha, n, rfl⟩ := (mem_periodic b hΛ x).1 hx
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨a, n⟩, Finset.mem_sigma.2 ⟨ha, (mem_classIdx b).2 (mem_ball_zero_iff.1 hd)⟩, rfl⟩)

theorem card_limit (hΛ : IsPeriodicWith Λ b F) :
    Tendsto (fun ρ : ℝ => ((ballPts b F ρ).card : ℝ) / ρ ^ 4) atTop (nhds (F.card * (ballVol / cellVol b))) := by
  simp only [card_ballPts b hΛ, Finset.sum_div]
  have h1 : (F.card : ℝ) * (ballVol / cellVol b) = ∑ _a ∈ F, ballVol / cellVol b := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  refine tendsto_finset_sum _ fun a _ => ?_
  have := class_limit b a 0
  simpa using this

theorem ballCount_periodic (hΛ : IsPeriodicWith Λ b F) (ρ : ℝ) : ballCount Λ ρ = ((ballPts b F ρ).card : ℝ≥0∞) := by
  rw [ballCount, ← coe_ballPts b hΛ, Set.encard_coe_eq_coe_finsetCard]
  rfl

/-- The density of a periodic set. -/
theorem density_periodic (hΛ : IsPeriodicWith Λ b F) :
    Tendsto (fun ρ : ℝ => ballCount Λ ρ / volume (Metric.ball (0 : E4) ρ)) atTop (nhds (ENNReal.ofReal (F.card / cellVol b))) := by
  have hβ := ballVol_pos
  have h1 : Tendsto (fun ρ : ℝ => ENNReal.ofReal (((ballPts b F ρ).card : ℝ) / ρ ^ 4 / ballVol)) atTop
      (nhds (ENNReal.ofReal (F.card / cellVol b))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h2 := (card_limit b hΛ).div_const ballVol
    have h3 : (F.card : ℝ) * (ballVol / cellVol b) / ballVol = F.card / cellVol b := by field_simp
    rwa [h3] at h2
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with ρ hρ
  have hvol : volume (Metric.ball (0 : E4) ρ) = ENNReal.ofReal (ρ ^ 4 * ballVol) := by
    rw [← volume_ball_real 0 hρ.le, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [ballCount_periodic b hΛ, hvol, div_div, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]

/-! ## The energy in a ball -/

theorem ballEnergy_finite {V : ℝ → ℝ} (hV : ∀ r : ℝ, 0 < r → 0 ≤ V r) {Λ : Set E4} {ρ : ℝ} (X : Finset E4) (hX : (X : Set E4) = Λ ∩ Metric.ball 0 ρ) :
    ballEnergy V Λ ρ = (X.card : ℝ≥0∞)⁻¹ * ENNReal.ofReal (pairEnergy V X) := by
  have hcount : ballCount Λ ρ = (X.card : ℝ≥0∞) := by
    rw [ballCount, ← hX, Set.encard_coe_eq_coe_finsetCard]
    rfl
  rw [ballEnergy, hcount, ← hX]
  congr 1
  have h1 : pairEnergy V X = ∑ p ∈ X.offDiag, V ‖p.1 - p.2‖ := by
    unfold pairEnergy
    refine (Finset.sum_finset_product X.offDiag X (fun x => X.erase x) (fun p => ?_) (f := fun p : E4 × E4 => V ‖p.1 - p.2‖)).symm
    simp only [Finset.mem_offDiag, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, Ne.symm h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, Ne.symm h2⟩⟩
  have hiff : ∀ p : E4 × E4, (p.1 ∈ (X : Set E4) ∧ p.2 ∈ (X : Set E4) ∧ p.1 ≠ p.2) ↔ p ∈ (X.offDiag : Set (E4 × E4)) := by
    intro p
    simp
  rw [h1, ENNReal.ofReal_sum_of_nonneg fun p hp => hV _ (norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2))]
  rw [← Finset.tsum_subtype' X.offDiag fun p : E4 × E4 => ENNReal.ofReal (V ‖p.1 - p.2‖)]
  exact (Equiv.subtypeEquivRight hiff).tsum_eq (fun p : (X.offDiag : Set (E4 × E4)) => ENNReal.ofReal (V ‖(p : E4 × E4).1 - (p : E4 × E4).2‖))

theorem pairEnergy_ballPts (W : ℝ → ℝ) (hΛ : IsPeriodicWith Λ b F) (ρ : ℝ) :
    pairEnergy W (ballPts b F ρ) = ∑ a ∈ F, ∑ a' ∈ F, ∑ n ∈ classIdx b a ρ, ∑ n' ∈ classIdx b a' ρ, latTerm b W (a - a') (n' - n) := by
  have h1 : ∀ x ∈ ballPts b F ρ, ∑ y ∈ (ballPts b F ρ).erase x, W ‖x - y‖ = ∑ y ∈ ballPts b F ρ, if y = x then 0 else W ‖y - x‖ := by
    intro x hx
    rw [← Finset.sum_erase (ballPts b F ρ) (f := fun y => if y = x then 0 else W ‖y - x‖) (a := x) (by simp)]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [if_neg (Finset.mem_erase.1 hy).1, norm_sub_rev]
  rw [pairEnergy, Finset.sum_congr rfl h1, sum_ballPts b hΛ]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sum_ballPts b hΛ]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun n' _ => ?_
  have h2 : a' + per b n' - (a + per b n) = per b (n' - n) - (a - a') := by rw [per_sub]; abel
  have h3 : a' + per b n' = a + per b n ↔ per b (n' - n) = a - a' := by rw [← sub_eq_zero, h2, sub_eq_zero]
  simp only [latTerm, h2, h3]

theorem latTerm_nonneg {W : ℝ → ℝ} (hpos : ∀ r, 0 < r → 0 ≤ W r) (z : E4) (d : Fin 4 → ℤ) : 0 ≤ latTerm b W z d := by
  rw [latTerm]
  split_ifs with h
  · exact le_rfl
  · exact hpos _ (norm_pos_iff.2 (sub_ne_zero.2 h))

/-- Upper bound: every site sees at most its full site sum. -/
theorem ballEnergy_upper {W : ℝ → ℝ} (hpos : ∀ r, 0 < r → 0 ≤ W r) (hd : LatticeDecay W) (hΛ : IsPeriodicWith Λ b F) (ρ : ℝ) :
    pairEnergy W (ballPts b F ρ) ≤ ∑ a ∈ F, ((classIdx b a ρ).card : ℝ) * ∑ a' ∈ F, ∑' d, latTerm b W (a - a') d := by
  rw [pairEnergy_ballPts b W hΛ]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a' _ => ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun n _ => ?_
  have h1 : ∑ n' ∈ classIdx b a' ρ, latTerm b W (a - a') (n' - n) = ∑ d ∈ (classIdx b a' ρ).image (fun x => x - n), latTerm b W (a - a') d := by
    rw [Finset.sum_image fun x _ y _ h => sub_left_injective h]
  rw [h1]
  exact (summable_abs_iff.1 (latTerm_summable b hd _)).sum_le_tsum _ fun d _ => latTerm_nonneg b hpos _ d

/-- Lower bound: a site far from the boundary sees all partners from a finite set of displacements. -/
theorem ballEnergy_lower {W : ℝ → ℝ} (hpos : ∀ r, 0 < r → 0 ≤ W r) (hΛ : IsPeriodicWith Λ b F) (D : Finset (Fin 4 → ℤ)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ρ : ℝ, ∑ a ∈ F, ((classIdx b a (ρ + -c)).card : ℝ) * ∑ a' ∈ F, ∑ d ∈ D, latTerm b W (a - a') d ≤ pairEnergy W (ballPts b F ρ) := by
  set c : ℝ := 2 * ∑ a ∈ F, ‖a‖ + ∑ d ∈ D, ‖per b d‖ with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c, hc0, fun ρ => ?_⟩
  rw [pairEnergy_ballPts b W hΛ]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a' ha' => ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  have hsub : classIdx b a (ρ + -c) ⊆ classIdx b a ρ := by
    intro n hn
    have := (mem_classIdx b).1 hn
    exact (mem_classIdx b).2 (by linarith)
  refine le_trans (Finset.sum_le_sum fun n hn => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => Finset.sum_nonneg fun n' _ => latTerm_nonneg b hpos _ _)
  have h1 : ∑ d ∈ D, latTerm b W (a - a') d = ∑ n' ∈ D.image (fun d => d + n), latTerm b W (a - a') (n' - n) := by
    rw [Finset.sum_image fun x _ y _ h => add_left_injective n h]
    exact Finset.sum_congr rfl fun d _ => by rw [add_sub_cancel_right]
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun n' hn' => ?_) fun n' _ _ => latTerm_nonneg b hpos _ _
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hn'
  refine (mem_classIdx b).2 ?_
  have h2 := (mem_classIdx b).1 hn
  have h3 : a' + per b (d + n) = (a + per b n) + (a' - a) + per b d := by rw [per_add]; abel
  rw [h3]
  have h4 := norm_add_le ((a + per b n) + (a' - a)) (per b d)
  have h5 := norm_add_le (a + per b n) (a' - a)
  have h6 := norm_sub_le a' a
  have h7 : ‖a‖ ≤ ∑ a ∈ F, ‖a‖ := Finset.single_le_sum (f := fun a : E4 => ‖a‖) (fun _ _ => norm_nonneg _) ha
  have h8 : ‖a'‖ ≤ ∑ a ∈ F, ‖a‖ := Finset.single_le_sum (f := fun a : E4 => ‖a‖) (fun _ _ => norm_nonneg _) ha'
  have h9 : ‖per b d‖ ≤ ∑ d ∈ D, ‖per b d‖ := Finset.single_le_sum (f := fun d => ‖per b d‖) (fun _ _ => norm_nonneg _) hd
  linarith

/-- A weighted sum of class counts, divided by the number of points. -/
theorem weighted_limit (hΛ : IsPeriodicWith Λ b F) (t : E4 → ℝ) (c : ℝ) :
    Tendsto (fun ρ : ℝ => (∑ a ∈ F, ((classIdx b a (ρ + c)).card : ℝ) * t a) / (ballPts b F ρ).card) atTop
      (nhds ((F.card : ℝ)⁻¹ * ∑ a ∈ F, t a)) := by
  have hθ : 0 < ballVol / cellVol b := div_pos ballVol_pos (cellVol_pos b)
  have hN : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.2 hΛ.nonempty
  have h1 : Tendsto (fun ρ : ℝ => (∑ a ∈ F, ((classIdx b a (ρ + c)).card : ℝ) / ρ ^ 4 * t a) / (((ballPts b F ρ).card : ℝ) / ρ ^ 4)) atTop
      (nhds ((∑ a ∈ F, ballVol / cellVol b * t a) / (F.card * (ballVol / cellVol b)))) :=
    (tendsto_finset_sum _ fun a _ => (class_limit b a c).mul_const (t a)).div (card_limit b hΛ) (by positivity)
  have h2 : (∑ a ∈ F, ballVol / cellVol b * t a) / (F.card * (ballVol / cellVol b)) = (F.card : ℝ)⁻¹ * ∑ a ∈ F, t a := by
    have hβ := ballVol_pos.ne'
    have hv := (cellVol_pos b).ne'
    rw [← Finset.mul_sum]
    field_simp
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with ρ hρ
  have h3 : ∑ a ∈ F, ((classIdx b a (ρ + c)).card : ℝ) / ρ ^ 4 * t a = (∑ a ∈ F, ((classIdx b a (ρ + c)).card : ℝ) * t a) / ρ ^ 4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h3, div_div_div_cancel_right₀ (by positivity)]

/-- The energy per particle in a large ball converges to the energy per period. -/
theorem ballEnergy_limit {W : ℝ → ℝ} (hpos : ∀ r, 0 < r → 0 ≤ W r) (hd : LatticeDecay W) (hΛ : IsPeriodicWith Λ b F) :
    Tendsto (fun ρ : ℝ => pairEnergy W (ballPts b F ρ) / (ballPts b F ρ).card) atTop (nhds (periodEnergy W Λ F)) := by
  set t : E4 → ℝ := fun a => ∑ a' ∈ F, ∑' d, latTerm b W (a - a') d with ht
  have hE : periodEnergy W Λ F = (F.card : ℝ)⁻¹ * ∑ a ∈ F, t a := by
    rw [periodEnergy]
    congr 1
    exact Finset.sum_congr rfl fun a _ => (tsum_periodic b hd hΛ a).2
  rw [hE]
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · -- choose finitely many displacements
    have hsum : Tendsto (fun D : Finset (Fin 4 → ℤ) => (F.card : ℝ)⁻¹ * ∑ a ∈ F, ∑ a' ∈ F, ∑ d ∈ D, latTerm b W (a - a') d) atTop
        (nhds ((F.card : ℝ)⁻¹ * ∑ a ∈ F, t a)) :=
      (tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun a' _ =>
        (summable_abs_iff.1 (latTerm_summable b hd (a - a'))).hasSum).const_mul _
    obtain ⟨D, hD⟩ := (hsum.eventually (lt_mem_nhds hx)).exists
    obtain ⟨c, -, hlow⟩ := ballEnergy_lower b hpos hΛ D
    have hlim := weighted_limit b hΛ (fun a => ∑ a' ∈ F, ∑ d ∈ D, latTerm b W (a - a') d) (-c)
    filter_upwards [hlim.eventually (lt_mem_nhds hD)] with ρ hρ
    exact hρ.trans_le (div_le_div_of_nonneg_right (hlow ρ) (Nat.cast_nonneg _))
  · have hlim := weighted_limit b hΛ t 0
    simp only [add_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hx)] with ρ hρ
    exact (div_le_div_of_nonneg_right (ballEnergy_upper b hpos hd hΛ ρ) (Nat.cast_nonneg _)).trans_lt hρ

end D4Crystallization
