-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecificLimits.Basic

public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter Topology

/-! ## Volumes of balls in `ℝ⁴` -/

/-- The real volume of the unit ball of `ℝ⁴`. -/
private def c1 : ℝ := (volume (Metric.ball (0 : E4) 1)).toReal

private lemma c1_pos : 0 < c1 :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

private lemma volume_ball_eq (c : E4) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball c r) = ENNReal.ofReal (r ^ 4) * volume (Metric.ball (0 : E4) 1) := by
  rw [Measure.addHaar_ball volume c hr, finrank_euclideanSpace_fin]

private lemma volume_ball_toReal (c : E4) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball c r)).toReal = r ^ 4 * c1 := by
  rw [volume_ball_eq c hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-! ## The pressure is nonnegative -/

private lemma Ppress_nonneg {η u0 K δ0 : ℝ} {V : ℝ → ℝ} (hV : SteepClass η u0 K δ0 V) :
    0 ≤ Ppress V := by
  unfold Ppress
  have h : ∑' v : Hnz, ‖(v : E4)‖ * deriv V ‖(v : E4)‖ ≤ 0 := by
    apply tsum_nonpos
    intro v
    have hv : 0 < ‖(v : E4)‖ := norm_pos_iff.mpr v.2.2
    exact mul_nonpos_of_nonneg_of_nonpos hv.le (hV.deriv_neg _ hv).le
  linarith

/-! ## Ball counts and ball energies as finite quantities -/

private lemma ballCount_eq {Λ : Set E4} (hΛ : LocallyFiniteSet Λ) (ρ : ℝ) :
    ballCount Λ ρ = ((hΛ ρ).toFinset.card : ENNReal) := by
  unfold ballCount
  rw [(hΛ ρ).encard_eq_coe_toFinset_card]
  simp

private lemma mem_ballFinset {Λ : Set E4} (hΛ : LocallyFiniteSet Λ) {ρ : ℝ} {x : E4} :
    x ∈ (hΛ ρ).toFinset ↔ x ∈ Λ ∧ ‖x‖ < ρ := by
  simp [Set.Finite.mem_toFinset]

private lemma pairEnergy_eq_offDiag (V : ℝ → ℝ) (X : Finset E4) :
    ∑ p ∈ X.offDiag, V ‖p.1 - p.2‖ = pairEnergy V X := by
  unfold pairEnergy
  refine Finset.sum_finset_product X.offDiag X (fun x => X.erase x) (fun p => ?_)
    (f := fun p : E4 × E4 => V ‖p.1 - p.2‖)
  simp only [Finset.mem_offDiag, Finset.mem_erase]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, Ne.symm h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, Ne.symm h2⟩⟩

private lemma ballEnergy_eq {V : ℝ → ℝ} (hVpos : ∀ r : ℝ, 0 < r → 0 < V r) {Λ : Set E4}
    (hΛ : LocallyFiniteSet Λ) (ρ : ℝ) :
    ballEnergy V Λ ρ = ((hΛ ρ).toFinset.card : ENNReal)⁻¹ *
      ENNReal.ofReal (pairEnergy V (hΛ ρ).toFinset) := by
  set X := (hΛ ρ).toFinset with hX
  unfold ballEnergy
  rw [ballCount_eq hΛ ρ]
  congr 1
  have hiff : ∀ p : E4 × E4,
      (p.1 ∈ Λ ∩ Metric.ball 0 ρ ∧ p.2 ∈ Λ ∩ Metric.ball 0 ρ ∧ p.1 ≠ p.2) ↔
        p ∈ (X.offDiag : Set (E4 × E4)) := by
    intro p
    simp [X]
  calc ∑' p : {p : E4 × E4 // p.1 ∈ Λ ∩ Metric.ball 0 ρ ∧ p.2 ∈ Λ ∩ Metric.ball 0 ρ ∧ p.1 ≠ p.2},
        ENNReal.ofReal (V ‖(p : E4 × E4).1 - (p : E4 × E4).2‖)
      = ∑' p : (X.offDiag : Set (E4 × E4)),
          ENNReal.ofReal (V ‖(p : E4 × E4).1 - (p : E4 × E4).2‖) :=
        (Equiv.subtypeEquivRight hiff).tsum_eq
          (fun p : (X.offDiag : Set (E4 × E4)) =>
            ENNReal.ofReal (V ‖(p : E4 × E4).1 - (p : E4 × E4).2‖))
    _ = ∑ p ∈ X.offDiag, ENNReal.ofReal (V ‖p.1 - p.2‖) :=
        Finset.tsum_subtype' _ (fun p : E4 × E4 => ENNReal.ofReal (V ‖p.1 - p.2‖))
    _ = ENNReal.ofReal (∑ p ∈ X.offDiag, V ‖p.1 - p.2‖) := by
        refine (ENNReal.ofReal_sum_of_nonneg fun p hp => ?_).symm
        have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
        exact (hVpos _ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).le
    _ = ENNReal.ofReal (pairEnergy V X) := by rw [pairEnergy_eq_offDiag]

private lemma ofReal_le_inv_mul {N : ℕ} {e t : ℝ} (hN : 0 < N) (h : t * N ≤ e) :
    ENNReal.ofReal t ≤ (N : ENNReal)⁻¹ * ENNReal.ofReal e := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hNr]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hNr).mpr h)

/-! ## The finite-window estimate -/

private lemma unionVolume_le {X : Finset E4} {ρ : ℝ} (hρ : 0 ≤ ρ) (hX : ∀ x ∈ X, ‖x‖ < ρ) :
    unionVolume X ≤ (ρ + √2) ^ 4 * c1 := by
  unfold unionVolume
  rw [← volume_ball_toReal 0 (by positivity : 0 ≤ ρ + √2)]
  apply ENNReal.toReal_mono measure_ball_lt_top.ne
  apply measure_mono
  intro z hz
  simp only [Set.mem_iUnion, Metric.mem_ball] at hz
  obtain ⟨x, hx, hzx⟩ := hz
  rw [Metric.mem_ball, dist_zero_right]
  have hxρ := hX x hx
  rw [dist_eq_norm] at hzx
  calc ‖z‖ = ‖x + (z - x)‖ := by rw [add_sub_cancel]
    _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
    _ < ρ + √2 := by linarith

private lemma pair_lower {η u0 K δ0 : ℝ} {V : ℝ → ℝ} (hV : SteepClass η u0 K δ0 V)
    (hP : WeakPressure V) {X : Finset E4} {ρ : ℝ} (hρ : 0 ≤ ρ) (hX : ∀ x ∈ X, ‖x‖ < ρ) :
    (X.card : ℝ) * (Estar V + 8 * Ppress V) - Ppress V * ((ρ + √2) ^ 4 * c1) ≤
      pairEnergy V X := by
  have h1 := hP X
  have h2 := mul_le_mul_of_nonneg_left (unionVolume_le hρ hX) (Ppress_nonneg hV)
  unfold pressureLHS at h1
  nlinarith

private lemma ratio_real {N : ℕ} {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 ≤ α)
    (h : ENNReal.ofReal α < (N : ENNReal) / volume (Metric.ball (0 : E4) ρ)) :
    α * (ρ ^ 4 * c1) < N := by
  have hv0 : volume (Metric.ball (0 : E4) ρ) ≠ 0 := (Metric.measure_ball_pos _ _ hρ).ne'
  have hvt : volume (Metric.ball (0 : E4) ρ) ≠ ⊤ := measure_ball_lt_top.ne
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hv0) (Or.inl hvt)] at h
  have h' := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvt)
    (ENNReal.natCast_ne_top N)).mpr h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα, volume_ball_toReal 0 hρ.le,
    ENNReal.toReal_natCast] at h'

private lemma ofReal_lt_one_eighth {α : ℝ} (h : α < 1 / 8) : ENNReal.ofReal α < 1 / 8 := by
  have h8 : (1 / 8 : ENNReal) = ENNReal.ofReal (1 / 8) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h8]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr h

/-- The core estimate: for `t < E_*` there is a density threshold `α < 1/8` such that, for large
`ℛ`, density above `α` in `B_ℛ(0)` forces per-particle energy at least `t`. -/
private lemma core {η u0 K δ0 : ℝ} {V : ℝ → ℝ} (hV : SteepClass η u0 K δ0 V)
    (hP : WeakPressure V) {Λ : Set E4} (hΛ : LocallyFiniteSet Λ) {t : ℝ} (ht : t < Estar V) :
    ∃ α : ℝ, ENNReal.ofReal α < 1 / 8 ∧
      ∀ᶠ ρ in atTop, ENNReal.ofReal α < ballCount Λ ρ / volume (Metric.ball (0 : E4) ρ) →
        ENNReal.ofReal t ≤ ballEnergy V Λ ρ := by
  have hP0 : 0 ≤ Ppress V := Ppress_nonneg hV
  have hMpos : 0 < Estar V - t + 8 * Ppress V := by linarith
  have hPM : Ppress V / (Estar V - t + 8 * Ppress V) < 1 / 8 := by
    rw [div_lt_iff₀ hMpos]; linarith
  obtain ⟨α, hα1, hα2⟩ := exists_between hPM
  have hαpos : 0 < α := lt_of_le_of_lt (div_nonneg hP0 hMpos.le) hα1
  have hαM : Ppress V < α * (Estar V - t + 8 * Ppress V) := by rwa [div_lt_iff₀ hMpos] at hα1
  refine ⟨α, ofReal_lt_one_eighth hα2, ?_⟩
  have htend : Tendsto (fun ρ : ℝ => Ppress V * (1 + √2 * ρ⁻¹) ^ 4) atTop
      (𝓝 (Ppress V * (1 + √2 * 0) ^ 4)) :=
    ((tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul √2)).pow 4).const_mul _
  have hlim : Ppress V * (1 + √2 * 0) ^ 4 < α * (Estar V - t + 8 * Ppress V) := by
    simpa using hαM
  filter_upwards [htend.eventually (eventually_lt_nhds hlim), eventually_gt_atTop 0]
    with ρ hρ1 hρ0 hdens
  rw [ballCount_eq hΛ ρ] at hdens
  have hreal := ratio_real hρ0 hαpos.le hdens
  have hXb : ∀ x ∈ (hΛ ρ).toFinset, ‖x‖ < ρ := fun x hx => ((mem_ballFinset hΛ).mp hx).2
  have hpair := pair_lower hV hP hρ0.le hXb
  have hc1 := c1_pos
  have hNpos : 0 < (hΛ ρ).toFinset.card := by
    have : 0 < α * (ρ ^ 4 * c1) := by positivity
    exact_mod_cast this.trans hreal
  rw [ballEnergy_eq hV.pos hΛ ρ]
  apply ofReal_le_inv_mul hNpos
  have hexp : (ρ + √2) ^ 4 = ρ ^ 4 * (1 + √2 * ρ⁻¹) ^ 4 := by
    rw [← mul_pow]; congr 1; field_simp
  have hρ4 : 0 < ρ ^ 4 * c1 := by positivity
  have key : Ppress V * ((ρ + √2) ^ 4 * c1) ≤
      ((hΛ ρ).toFinset.card : ℝ) * (Estar V - t + 8 * Ppress V) := by
    rw [hexp]
    calc Ppress V * (ρ ^ 4 * (1 + √2 * ρ⁻¹) ^ 4 * c1)
        = (Ppress V * (1 + √2 * ρ⁻¹) ^ 4) * (ρ ^ 4 * c1) := by ring
      _ ≤ (α * (Estar V - t + 8 * Ppress V)) * (ρ ^ 4 * c1) :=
          mul_le_mul_of_nonneg_right hρ1.le hρ4.le
      _ = (α * (ρ ^ 4 * c1)) * (Estar V - t + 8 * Ppress V) := by ring
      _ ≤ ((hΛ ρ).toFinset.card : ℝ) * (Estar V - t + 8 * Ppress V) :=
          mul_le_mul_of_nonneg_right hreal.le hMpos.le
  nlinarith

private lemma toReal_lt_of_lt_ofReal {b : ENNReal} {E : ℝ} (hb : b < ENNReal.ofReal E) :
    b.toReal < E := by
  have hbt : b ≠ ⊤ := ne_top_of_lt hb
  rw [← ENNReal.ofReal_toReal hbt] at hb
  exact (ENNReal.ofReal_lt_ofReal_iff'.mp hb).1

theorem theorem_1_3_1_of_weakPressure_proof (η u0 K δ0 : ℝ) (V : ℝ → ℝ)
    (hV : SteepClass η u0 K δ0 V) (hP : WeakPressure V) (Λ : Set E4) (hΛ : LocallyFiniteSet Λ) :
    (1 / 8 ≤ lowerDensity Λ → ENNReal.ofReal (Estar V) ≤ lowerEnergy V Λ) ∧
      (1 / 8 ≤ upperDensity Λ → ENNReal.ofReal (Estar V) ≤ upperEnergy V Λ) := by
  constructor
  · intro hd
    refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
    obtain ⟨α, hα8, hev⟩ := core hV hP hΛ (toReal_lt_of_lt_ofReal hb)
    rw [← ENNReal.ofReal_toReal (ne_top_of_lt hb)]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    have hlt : ENNReal.ofReal α < lowerDensity Λ := lt_of_lt_of_le hα8 hd
    filter_upwards [eventually_lt_of_lt_liminf hlt, hev] with ρ h1 h2 using h2 h1
  · intro hd
    refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
    obtain ⟨α, hα8, hev⟩ := core hV hP hΛ (toReal_lt_of_lt_ofReal hb)
    rw [← ENNReal.ofReal_toReal (ne_top_of_lt hb)]
    refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    have hlt : ENNReal.ofReal α < upperDensity Λ := lt_of_lt_of_le hα8 hd
    exact (frequently_lt_of_lt_limsup (by isBoundedDefault) hlt).mp hev


/-! ## Theorem 1.3 (1), equality for rigid motions of `H` -/

/-! ### Upper bound: every site of `H` sees at most `E_*` -/

private lemma H_sub_mem {v w : E4} (hv : v ∈ H) (hw : w ∈ H) : v - w ∈ H := by
  rcases hv with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases hw with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact Or.inl ⟨fun i => a i - b i, fun i => by simp [ha, hb]; ring⟩
  · exact Or.inr ⟨fun i => a i - b i - 1, fun i => by simp [ha, hb]; ring⟩
  · exact Or.inr ⟨fun i => a i - b i, fun i => by simp [ha, hb]; ring⟩
  · exact Or.inl ⟨fun i => a i - b i, fun i => by simp [ha, hb]; ring⟩

private lemma V_nonneg_Hnz {η u0 K δ0 : ℝ} {V : ℝ → ℝ} (hV : SteepClass η u0 K δ0 V) (v : Hnz) :
    0 ≤ V ‖(v : E4)‖ :=
  (hV.pos _ (norm_pos_iff.mpr v.2.2)).le

private lemma summable_V {η u0 K δ0 : ℝ} {V : ℝ → ℝ} (hV : SteepClass η u0 K δ0 V) :
    Summable fun v : Hnz => V ‖(v : E4)‖ :=
  Summable.of_nonneg_of_le (V_nonneg_Hnz hV)
    (fun _ => le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (abs_nonneg _))) hV.summable

private lemma inner_le {η u0 K δ0 : ℝ} {V : ℝ → ℝ} (hV : SteepClass η u0 K δ0 V)
    (f : E4 ≃ᵢ E4) {X : Finset E4} (hX : ∀ y ∈ X, f.symm y ∈ H) {x : E4} (hx : x ∈ X) :
    ∑ y ∈ X.erase x, V ‖x - y‖ ≤ Estar V := by
  let G : (X.erase x) → Hnz := fun y =>
    ⟨f.symm y - f.symm x, H_sub_mem (hX _ (Finset.mem_of_mem_erase y.2)) (hX x hx), by
      rw [sub_ne_zero]
      intro h
      exact (Finset.ne_of_mem_erase y.2) (f.symm.injective h)⟩
  have hG : Function.Injective G := by
    intro a b hab
    have h : f.symm a - f.symm x = f.symm b - f.symm x := congrArg Subtype.val hab
    exact Subtype.ext (f.symm.injective (sub_left_injective h))
  have hnorm : ∀ y : (X.erase x), ‖((G y : Hnz) : E4)‖ = ‖x - (y : E4)‖ := by
    intro y
    change ‖f.symm y - f.symm x‖ = _
    rw [← dist_eq_norm, f.symm.dist_eq, dist_eq_norm, norm_sub_rev]
  calc ∑ y ∈ X.erase x, V ‖x - y‖ = ∑' y : (X.erase x), V ‖x - (y : E4)‖ :=
        (Finset.tsum_subtype _ (fun y => V ‖x - y‖)).symm
    _ = ∑' y : (X.erase x), (fun v : Hnz => V ‖(v : E4)‖) (G y) := by
        congr 1; ext y; simp only [hnorm]
    _ ≤ Estar V := tsum_comp_le_tsum_of_inj (summable_V hV) (V_nonneg_Hnz hV) hG

private lemma pairEnergy_le {η u0 K δ0 : ℝ} {V : ℝ → ℝ} (hV : SteepClass η u0 K δ0 V)
    (f : E4 ≃ᵢ E4) {X : Finset E4} (hX : ∀ y ∈ X, f.symm y ∈ H) :
    pairEnergy V X ≤ X.card * Estar V := by
  unfold pairEnergy
  calc ∑ x ∈ X, ∑ y ∈ X.erase x, V ‖x - y‖ ≤ ∑ _x ∈ X, Estar V :=
        Finset.sum_le_sum fun x hx => inner_le hV f hX hx
    _ = X.card * Estar V := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma inv_mul_ofReal_le {N : ℕ} {e E : ℝ} (h : e ≤ N * E) :
    (N : ENNReal)⁻¹ * ENNReal.ofReal e ≤ ENNReal.ofReal E := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [Nat.cast_zero, zero_mul] at h
    rw [ENNReal.ofReal_of_nonpos h, mul_zero]
    exact bot_le
  · have hN0 : (N : ENNReal) ≠ 0 := by exact_mod_cast hN.ne'
    calc (N : ENNReal)⁻¹ * ENNReal.ofReal e ≤ (N : ENNReal)⁻¹ * ENNReal.ofReal (N * E) := by
          gcongr
      _ = ENNReal.ofReal E := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← mul_assoc,
            ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top N), one_mul]

/-! ### `H` is locally finite -/

private def intPt (z : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => (z i : ℝ))

private lemma H_finite_ball (c : E4) (ρ : ℝ) : (H ∩ Metric.ball c ρ).Finite := by
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ‖c‖ + ρ ≤ M := ⟨⌈‖c‖ + ρ⌉, Int.le_ceil _⟩
  refine ((Set.Finite.pi (t := fun _ : Fin 4 => Set.Icc (-M) M)
    fun _ => Set.finite_Icc _ _).image intPt).subset ?_
  rintro x ⟨hxH, hxb⟩
  have hint : ∃ z : Fin 4 → ℤ, x = intPt z := by
    rcases hxH with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact ⟨fun i => 2 * z i, by ext i; simp [intPt, hz]⟩
    · exact ⟨fun i => 1 + 2 * z i, by ext i; simp [intPt, hz]⟩
  obtain ⟨z, rfl⟩ := hint
  refine ⟨z, fun i _ => ?_, rfl⟩
  have h1 : |(z i : ℝ)| ≤ ‖intPt z‖ := by
    have h := PiLp.norm_apply_le (intPt z) i
    simpa [intPt] using h
  have h2 : ‖intPt z‖ < ‖c‖ + ρ := by
    rw [Metric.mem_ball, dist_eq_norm] at hxb
    calc ‖intPt z‖ = ‖(intPt z - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖intPt z - c‖ + ‖c‖ := norm_add_le _ _
      _ < ‖c‖ + ρ := by linarith
  have h3 : |(z i : ℝ)| ≤ (M : ℝ) := by linarith
  rw [abs_le] at h3
  constructor
  · have h4 : ((-M : ℤ) : ℝ) ≤ (z i : ℝ) := by push_cast; linarith [h3.1]
    exact_mod_cast h4
  · exact_mod_cast h3.2

private lemma image_inter_ball (f : E4 ≃ᵢ E4) (ρ : ℝ) :
    f '' H ∩ Metric.ball 0 ρ = f '' (H ∩ Metric.ball (f.symm 0) ρ) := by
  rw [Set.image_inter f.injective, f.image_ball, f.apply_symm_apply]

private lemma fH_locallyFinite (f : E4 ≃ᵢ E4) : LocallyFiniteSet (f '' H) := fun ρ => by
  rw [image_inter_ball]
  exact (H_finite_ball _ ρ).image f

/-! ### `H` has lower density at least `1/8` -/

/-- The coset `s(1,1,1,1) + 2ℤ⁴`. -/
private def Lsh (s : ℝ) : Set E4 := {x | ∃ z : Fin 4 → ℤ, ∀ i, x i = s + 2 * z i}

private lemma H_eq_union : H = Lsh 0 ∪ Lsh 1 := by
  ext x
  simp [H, Lsh]

private lemma Lsh_disjoint : Disjoint (Lsh 0) (Lsh 1) := by
  rw [Set.disjoint_left]
  rintro x ⟨a, ha⟩ ⟨b, hb⟩
  have h := (ha 0).symm.trans (hb 0)
  have h' : ((2 * a 0 : ℤ) : ℝ) = ((1 + 2 * b 0 : ℤ) : ℝ) := by push_cast; linarith
  have h'' := Int.cast_injective h'
  omega

/-- The half-open cube `[0,2)⁴`. -/
private def cube : Set E4 := {y | ∀ i, 0 ≤ y i ∧ y i < 2}

private lemma volume_cube : volume cube = 16 := by
  have hc : cube = (WithLp.ofLp : E4 → (Fin 4 → ℝ)) ⁻¹' (Set.univ.pi fun _ => Set.Ico 0 2) := by
    ext y
    simp [cube]
  have hpi := Real.volume_pi_Ico (ι := Fin 4) (a := fun _ => 0) (b := fun _ => 2)
  rw [hc, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, hpi]
  simp
  norm_num

private lemma cube_norm_lt {y : E4} (hy : y ∈ cube) : ‖y‖ < 4 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num)]
  calc ∑ i, ‖y i‖ ^ 2 < ∑ _i : Fin 4, (2 : ℝ) ^ 2 := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro i _
        rw [Real.norm_eq_abs, sq_abs]
        have h := hy i
        nlinarith [h.1, h.2]
    _ = 4 ^ 2 := by simp; norm_num

private lemma cover_count (s : ℝ) (c : E4) (ρ : ℝ) :
    volume (Metric.ball c (ρ - 4)) ≤ 16 * ((Lsh s ∩ Metric.ball c ρ).encard : ENNReal) := by
  set S := Lsh s ∩ Metric.ball c ρ with hS
  have hScount : S.Countable := by
    refine (Set.countable_range
      (fun z : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => s + 2 * (z i : ℝ)) : E4))).mono ?_
    rintro x ⟨⟨z, hz⟩, -⟩
    exact ⟨z, by ext i; simp [hz]⟩
  have hcover : Metric.ball c (ρ - 4) ⊆ ⋃ p ∈ S, (fun x => -p + x) ⁻¹' cube := by
    intro x hx
    let z : Fin 4 → ℤ := fun i => ⌊(x i - s) / 2⌋
    let p : E4 := WithLp.toLp 2 (fun i => s + 2 * (z i : ℝ))
    have hcube : -p + x ∈ cube := by
      intro i
      have h1 := Int.floor_le ((x i - s) / 2)
      have h2 := Int.lt_floor_add_one ((x i - s) / 2)
      simp only [p, z]
      simp
      constructor <;> linarith
    have hpx : dist p x < 4 := by
      rw [dist_comm, dist_eq_norm, ← neg_add_eq_sub]
      exact cube_norm_lt hcube
    have hpS : p ∈ S := by
      refine ⟨⟨z, fun i => by simp [p]⟩, ?_⟩
      rw [Metric.mem_ball] at hx ⊢
      calc dist p c ≤ dist p x + dist x c := dist_triangle _ _ _
        _ < ρ := by linarith
    exact Set.mem_biUnion hpS hcube
  calc volume (Metric.ball c (ρ - 4)) ≤ volume (⋃ p ∈ S, (fun x => -p + x) ⁻¹' cube) :=
        measure_mono hcover
    _ ≤ ∑' p : S, volume ((fun x => -(p : E4) + x) ⁻¹' cube) := measure_biUnion_le _ hScount _
    _ = ∑' _p : S, (16 : ENNReal) := by
        congr 1
        ext p
        rw [measure_preimage_add, volume_cube]
    _ = (S.encard : ENNReal) * 16 := ENNReal.tsum_set_const S 16
    _ = 16 * (S.encard : ENNReal) := mul_comm _ _

private lemma count_H (c : E4) (ρ : ℝ) :
    volume (Metric.ball c (ρ - 4)) ≤ 8 * ((H ∩ Metric.ball c ρ).encard : ENNReal) := by
  have h0 := cover_count 0 c ρ
  have h1 := cover_count 1 c ρ
  have hsplit : H ∩ Metric.ball c ρ = (Lsh 0 ∩ Metric.ball c ρ) ∪ (Lsh 1 ∩ Metric.ball c ρ) := by
    rw [H_eq_union, Set.union_inter_distrib_right]
  have hdisj : Disjoint (Lsh 0 ∩ Metric.ball c ρ) (Lsh 1 ∩ Metric.ball c ρ) :=
    Lsh_disjoint.mono Set.inter_subset_left Set.inter_subset_left
  rw [hsplit, Set.encard_union_eq hdisj]
  push_cast
  have h2 : 2 * volume (Metric.ball c (ρ - 4)) ≤
      2 * (8 * (((Lsh 0 ∩ Metric.ball c ρ).encard : ENNReal) +
        ((Lsh 1 ∩ Metric.ball c ρ).encard : ENNReal))) := by
    calc 2 * volume (Metric.ball c (ρ - 4))
        = volume (Metric.ball c (ρ - 4)) + volume (Metric.ball c (ρ - 4)) := two_mul _
      _ ≤ 16 * ((Lsh 0 ∩ Metric.ball c ρ).encard : ENNReal) +
            16 * ((Lsh 1 ∩ Metric.ball c ρ).encard : ENNReal) := add_le_add h0 h1
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h2

private lemma count_H_real (c : E4) {ρ : ℝ} (hρ : 4 ≤ ρ) :
    (ρ - 4) ^ 4 * c1 ≤ 8 * ((H_finite_ball c ρ).toFinset.card : ℝ) := by
  have h := count_H c ρ
  rw [(H_finite_ball c ρ).encard_eq_coe_toFinset_card] at h
  simp only [ENat.toENNReal_coe] at h
  have h' := (ENNReal.toReal_le_toReal measure_ball_lt_top.ne
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))).mpr h
  rwa [volume_ball_toReal c (by linarith), ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat] at h'

private lemma fH_ballCount (f : E4 ≃ᵢ E4) (ρ : ℝ) :
    ballCount (f '' H) ρ = ((H_finite_ball (f.symm 0) ρ).toFinset.card : ENNReal) := by
  unfold ballCount
  rw [image_inter_ball, f.injective.encard_image,
    (H_finite_ball (f.symm 0) ρ).encard_eq_coe_toFinset_card]
  simp

private lemma one_eighth_eq : (1 / 8 : ENNReal) = ENNReal.ofReal (1 / 8) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

private lemma fH_lowerDensity (f : E4 ≃ᵢ E4) : 1 / 8 ≤ lowerDensity (f '' H) := by
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  have hbt : b ≠ ⊤ := ne_top_of_lt hb
  have hβ : 8 * b.toReal < 1 := by
    have h := hb
    rw [← ENNReal.ofReal_toReal hbt, one_eighth_eq] at h
    have := (ENNReal.ofReal_lt_ofReal_iff'.mp h).1
    linarith
  rw [← ENNReal.ofReal_toReal hbt]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  have htend : Tendsto (fun ρ : ℝ => (1 - 4 * ρ⁻¹) ^ 4) atTop (𝓝 ((1 - 4 * 0) ^ 4)) :=
    (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul 4)).pow 4
  have hlim : 8 * b.toReal < (1 - 4 * 0) ^ 4 := by simpa using hβ
  filter_upwards [htend.eventually (eventually_gt_nhds hlim), eventually_ge_atTop 4]
    with ρ hρ1 hρ4
  have hρ0 : 0 < ρ := by linarith
  have hc := count_H_real (f.symm 0) hρ4
  have hv0 : volume (Metric.ball (0 : E4) ρ) ≠ 0 := (Metric.measure_ball_pos _ _ hρ0).ne'
  have hvt : volume (Metric.ball (0 : E4) ρ) ≠ ⊤ := measure_ball_lt_top.ne
  rw [fH_ballCount, ENNReal.le_div_iff_mul_le (Or.inl hv0) (Or.inl hvt),
    ← ENNReal.ofReal_toReal hvt, volume_ball_toReal 0 hρ0.le,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  have hexp : (ρ - 4) ^ 4 = (1 - 4 * ρ⁻¹) ^ 4 * ρ ^ 4 := by
    rw [← mul_pow]; congr 1; field_simp
  have hc1 := c1_pos
  have hρc : 0 ≤ ρ ^ 4 * c1 := by positivity
  have key : 8 * (b.toReal * (ρ ^ 4 * c1)) ≤ (ρ - 4) ^ 4 * c1 := by
    calc 8 * (b.toReal * (ρ ^ 4 * c1)) = (8 * b.toReal) * (ρ ^ 4 * c1) := by ring
      _ ≤ (1 - 4 * ρ⁻¹) ^ 4 * (ρ ^ 4 * c1) := mul_le_mul_of_nonneg_right hρ1.le hρc
      _ = (ρ - 4) ^ 4 * c1 := by rw [hexp]; ring
  linarith

theorem theorem_1_3_1_H_attains_proof (η u0 K δ0 : ℝ) (V : ℝ → ℝ) (hV : SteepClass η u0 K δ0 V)
    (hP : WeakPressure V) (f : E4 ≃ᵢ E4) :
    lowerEnergy V (f '' H) = ENNReal.ofReal (Estar V) ∧
      upperEnergy V (f '' H) = ENNReal.ofReal (Estar V) := by
  have hΛ := fH_locallyFinite f
  have hlow : ENNReal.ofReal (Estar V) ≤ lowerEnergy V (f '' H) :=
    (theorem_1_3_1_of_weakPressure_proof η u0 K δ0 V hV hP _ hΛ).1 (fH_lowerDensity f)
  have hup : upperEnergy V (f '' H) ≤ ENNReal.ofReal (Estar V) := by
    unfold upperEnergy
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun ρ => ?_)
    rw [ballEnergy_eq hV.pos hΛ ρ]
    apply inv_mul_ofReal_le
    apply pairEnergy_le hV f
    intro y hy
    obtain ⟨⟨h, hh, rfl⟩, -⟩ := (Set.Finite.mem_toFinset _).mp hy
    simpa using hh
  have hle : lowerEnergy V (f '' H) ≤ upperEnergy V (f '' H) := by
    unfold lowerEnergy upperEnergy
    exact liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
  exact ⟨le_antisymm (hle.trans hup) hlow, le_antisymm hup (hlow.trans hle)⟩

end D4Crystallization
