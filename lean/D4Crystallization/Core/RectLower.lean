-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.RectCount
public import D4Crystallization.Core.RectWeight
public import D4Crystallization.Core.RectScaled
public import D4Crystallization.Proofs.LatticeSum

/-!
# Rectifiable sets, step 8: the lower bound for all finite subsets of a rectifiable set
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal NNReal Classical Topology

private theorem ofReal_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ S, f i) ≤ ∑ i ∈ S, ENNReal.ofReal (f i) :=
  Finset.le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) S f

private theorem fin_min {m : ℕ} (h : Fin m → ℝ) (hpos : ∀ i, 0 < h i) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, ρ ≤ h i := by
  induction m with
  | zero => exact ⟨1, one_pos, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨ρ, hρ, hle⟩ := ih (fun i => h i.castSucc) fun i => hpos _
    refine ⟨min ρ (h (Fin.last m)), lt_min hρ (hpos _), fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => exact min_le_right _ _
    | cast i => exact (min_le_left _ _).trans (hle i)

/-- A lower bound for the weight on a finite set. -/
private theorem weighted_piece {n : ℕ} (s : ℝ) (w : En n → En n → ℝ≥0∞) (Y : Finset (En n)) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ x ∈ Y, ∀ y ∈ Y, ENNReal.ofReal a ≤ w x y) :
    ENNReal.ofReal (a * ∑ x ∈ Y, ∑ y ∈ Y.erase x, ‖x - y‖ ^ (-s)) ≤ weightedEnergy s w Y := by
  rw [Finset.mul_sum, weightedEnergy]
  refine (ofReal_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [Finset.mul_sum]
  refine (ofReal_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
  rw [ENNReal.ofReal_mul ha]
  gcongr
  exact h x hx y (Finset.mem_of_mem_erase hy)

/-- The energy of a finite set is at least the energy of the points of a part and the energies inside disjoint groups. -/
private theorem energy_split {n m : ℕ} (s : ℝ) (w : En n → En n → ℝ≥0∞) (X : Finset (En n)) (P : En n → Prop)
    (idx : En n → Option (Fin m)) (t : ℝ≥0∞)
    (hP : ∀ x ∈ X, ¬ P x → t ≤ ∑ y ∈ X.erase x, w x y * ENNReal.ofReal (‖x - y‖ ^ (-s))) :
    ((X.filter fun x => ¬ P x).card : ℝ≥0∞) * t +
      ∑ i : Fin m, weightedEnergy s w ((X.filter P).filter fun x => idx x = some i) ≤ weightedEnergy s w X := by
  set f : En n → ℝ≥0∞ := fun x => ∑ y ∈ X.erase x, w x y * ENNReal.ofReal (‖x - y‖ ^ (-s)) with hf
  have h1 : weightedEnergy s w X = ∑ x ∈ X.filter P, f x + ∑ x ∈ X.filter (fun x => ¬ P x), f x :=
    (Finset.sum_filter_add_sum_filter_not X P f).symm
  have h2 : ((X.filter fun x => ¬ P x).card : ℝ≥0∞) * t ≤ ∑ x ∈ X.filter (fun x => ¬ P x), f x := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun x hx => hP x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  have h3 : ∑ i : Fin m, weightedEnergy s w ((X.filter P).filter fun x => idx x = some i) ≤ ∑ x ∈ X.filter P, f x := by
    rw [← Finset.sum_fiberwise (X.filter P) idx f, Fintype.sum_option]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) le_add_self
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset ?_
    exact Finset.erase_subset_erase x ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  rw [h1, add_comm]
  exact add_le_add h3 h2

private theorem card_split {n m : ℕ} (X : Finset (En n)) (P : En n → Prop) (idx : En n → Option (Fin m)) :
    (X.card : ℝ) = (X.filter fun x => ¬ P x).card + ((X.filter P).filter fun x => idx x = none).card +
      ∑ i : Fin m, (((X.filter P).filter fun x => idx x = some i).card : ℝ) := by
  have h1 := Finset.card_filter_add_card_filter_not (s := X) P
  have h2 : (X.filter P).card = ∑ o : Option (Fin m), ((X.filter P).filter fun x => idx x = o).card :=
    Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_coe.mpr (Finset.mem_univ (idx x))
  rw [Fintype.sum_option] at h2
  have h3 : X.card = (X.filter fun x => ¬ P x).card + ((X.filter P).filter fun x => idx x = none).card +
      ∑ i : Fin m, ((X.filter P).filter fun x => idx x = some i).card := by omega
  exact_mod_cast h3

/-- The groups of points: `R` with a close neighbor, `F` near no piece, `G i` near the piece `i`. -/
private theorem groups {n m : ℕ} (s : ℝ) (w : En n → En n → ℝ≥0∞) (X : Finset (En n)) (P : En n → Prop)
    (idx : En n → Option (Fin m)) (t : ℝ≥0∞)
    (hP : ∀ x ∈ X, ¬ P x → t ≤ ∑ y ∈ X.erase x, w x y * ENNReal.ofReal (‖x - y‖ ^ (-s))) :
    ∃ (R F : Finset (En n)) (G : Fin m → Finset (En n)), (∀ x ∈ F, x ∈ X ∧ P x ∧ idx x = none) ∧
      (∀ i, ∀ x ∈ G i, x ∈ X ∧ P x ∧ idx x = some i) ∧ (X.card : ℝ) = R.card + F.card + ∑ i, ((G i).card : ℝ) ∧
      (R.card : ℝ≥0∞) * t + ∑ i, weightedEnergy s w (G i) ≤ weightedEnergy s w X := by
  refine ⟨_, _, _, fun x hx => ?_, fun i x hx => ?_, card_split X P idx, energy_split s w X P idx t hP⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h1).2, h2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h1).2, h2⟩

/-- The scale of one piece: with `q = a^{1/4}` and `l' = l / q` the weight `a^{-s/4}` disappears. -/
private theorem piece_scale (s l a Q e k z n : ℝ) (hl : 0 < l) (ha : 0 < a) :
    a ^ (-s / 4) * (Q * ((l / a ^ (1 / 4 : ℝ)) ^ (-s) * e * (k * n - s / 32 * z / (l / a ^ (1 / 4 : ℝ)) ^ 4))) =
      Q * (l ^ (-s) * e * (k * n - s / 32 * (a * z) / l ^ 4)) := by
  have h1 : (a ^ (1 / 4 : ℝ)) ^ 4 = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
  have h2 : a ^ (-s / 4) * (l / a ^ (1 / 4 : ℝ)) ^ (-s) = l ^ (-s) := by
    rw [Real.div_rpow hl.le (by positivity), ← Real.rpow_mul ha.le, show 1 / 4 * -s = -s / 4 by ring]
    field_simp
  have h3 : z / (l / a ^ (1 / 4 : ℝ)) ^ 4 = a * z / l ^ 4 := by
    rw [div_pow, h1]
    field_simp
  rw [mul_div_assoc (s / 32), h3, ← h2]
  ring

/-- The last step in real numbers. -/
private theorem real_combine {σ Q Λ k N R F S u s W Z : ℝ} (hσ : 0 < σ) (hQ : (1 + σ)⁻¹ ≤ Q) (hQ1 : Q ≤ 1) (hΛ : 0 ≤ Λ)
    (hk : 0 ≤ k) (hR : 0 ≤ R) (hs : 0 ≤ s) (hu : 0 ≤ u) (hN : N = R + F + S) (hF : k * F ≤ s / 32 * (σ / 4) * u)
    (hZ : Z ≤ W + 3 * σ / 4) (hbr : 0 ≤ k * N - s / 32 * (W + σ) * u) :
    (1 + σ)⁻¹ * (Λ * (k * N - s / 32 * (W + σ) * u)) ≤ R * (Λ * k) + Q * (Λ * (k * S - s / 32 * Z * u)) := by
  have h1 : s / 32 * Z * u ≤ s / 32 * (W + 3 * σ / 4) * u := by gcongr
  have h2 : k * N - s / 32 * (W + σ) * u ≤ k * R + (k * S - s / 32 * Z * u) := by
    rw [hN] at *
    linarith
  have hQ0 : 0 ≤ Q := le_trans (by positivity) hQ
  calc (1 + σ)⁻¹ * (Λ * (k * N - s / 32 * (W + σ) * u)) ≤ Q * (Λ * (k * N - s / 32 * (W + σ) * u)) := by gcongr
    _ ≤ Q * (Λ * (k * R + (k * S - s / 32 * Z * u))) := by gcongr
    _ = Q * (R * (Λ * k)) + Q * (Λ * (k * S - s / 32 * Z * u)) := by ring
    _ ≤ 1 * (R * (Λ * k)) + Q * (Λ * (k * S - s / 32 * Z * u)) := by gcongr
    _ = _ := by rw [one_mul]

/-- The choice of the distortion. -/
private theorem choose_eps (s W a σ : ℝ) (hσ : 0 < σ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ (1 + ε) ^ (2 * s) ≤ 1 + σ ∧ (1 + ε) ^ 4 * (W + σ / 8 + ε * a) ≤ W + σ / 2 := by
  have h1 : ContinuousAt (fun ε : ℝ => (1 + ε) ^ (2 * s)) 0 :=
    ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
  have h2 : ContinuousAt (fun ε : ℝ => (1 + ε) ^ 4 * (W + σ / 8 + ε * a)) 0 := by fun_prop
  have p1 : (1 + (0 : ℝ)) ^ (2 * s) < 1 + σ := by
    rw [add_zero, Real.one_rpow]
    linarith
  have p2 : (1 + (0 : ℝ)) ^ 4 * (W + σ / 8 + 0 * a) < W + σ / 2 := by
    rw [add_zero, one_pow, zero_mul]
    linarith
  have e1 := h1.tendsto.eventually (gt_mem_nhds p1)
  have e2 := h2.tendsto.eventually (gt_mem_nhds p2)
  have e3 : ∀ᶠ ε : ℝ in 𝓝 0, ε < 1 := gt_mem_nhds one_pos
  have e4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (((1 + ε) ^ (2 * s) < 1 + σ ∧ (1 + ε) ^ 4 * (W + σ / 8 + ε * a) < W + σ / 2) ∧ ε < 1) ∧
      ε ∈ Set.Ioi (0 : ℝ) :=
    (eventually_nhdsWithin_of_eventually_nhds ((e1.and e2).and e3)).and self_mem_nhdsWithin
  obtain ⟨ε, ⟨⟨h3, h4⟩, h5⟩, h6⟩ := e4.exists
  exact ⟨ε, h6, h5.le, h3.le, h4.le⟩

private theorem choose_sep (s κ B : ℝ) (hs : 0 < s) (hκ : 0 < κ) (hB : 0 < B) : ∃ c : ℝ, 0 < c ∧ B ≤ κ * c ^ (-s) := by
  refine ⟨(κ / B) ^ (1 / s), by positivity, ?_⟩
  rw [← Real.rpow_mul (by positivity), show 1 / s * -s = -1 by field_simp, Real.rpow_neg_one, inv_div]
  field_simp
  exact le_rfl

/-- The pressure inequality for finite subsets of a compact 4-rectifiable set at every small scale `l`. -/
theorem lower_step {n : ℕ} (s : ℝ) (hs : 4 < s) (hP : WeakPressure fun r => r ^ (-s)) (A : Set (En n))
    (hA : IsCompactRectifiable A) (w : En n → En n → ℝ≥0∞) (hw : IsCPDWeight A w) (σ : ℝ) (hσ : 0 < σ) :
    ∃ l0 : ℝ, 0 < l0 ∧ ∀ l : ℝ, 0 < l → l < l0 → ∀ X : Finset (En n), (X : Set (En n)) ⊆ A →
      ENNReal.ofReal ((1 + σ)⁻¹ * (l ^ (-s) * Estar (fun r => r ^ (-s)) * ((1 + s / 4) * X.card -
          s / 32 * ((weightedHausdorff s w A).toReal + σ) / l ^ 4))) ≤ weightedEnergy s w X := by
  have he := estar_rpow_pos hs
  set e : ℝ := Estar fun r => r ^ (-s)
  set W : ℝ := (weightedHausdorff s w A).toReal
  set μ : Measure (En n) := Measure.euclideanHausdorffMeasure 4
  have hAfin : μ A ≠ ⊤ := (rect_measure_lt_top A hA).ne
  set k : ℝ := 1 + s / 4
  have hk : 0 < k := by positivity
  have hs0 : 0 < s := by linarith
  -- the constants
  obtain ⟨κ, r₀, hκ, hr₀, hwpos⟩ := weight_pos_near A hA w hw
  obtain ⟨c, hc, hcκ⟩ := choose_sep s κ (k * e) hs0 hκ (by positivity)
  obtain ⟨ε, hε, hε1, hεs, hεW⟩ := choose_eps s W (μ A).toReal σ hσ
  let η : ℝ := ε * c / 4
  have hη : 0 < η := by positivity
  have hηc : η ≤ c := by
    have : ε * c ≤ 1 * c := by gcongr
    simp only [η]
    linarith
  obtain ⟨δ, hδ, hcount⟩ := remainder_count A hA (s / 32 * (σ / 4) * η ^ 4 / k) (by positivity)
  obtain ⟨m, C, g, b, ρ, hCP, hCδ, hCW⟩ := rect_decomposition s hs A hA w hw ε hε (σ / 8) (by positivity) δ hδ
  let a : Fin m → ℝ := fun i => b i + ε
  have ha (i : Fin m) : 0 < a i := add_pos_of_nonneg_of_pos (hCP.b_nonneg i) hε
  let q : Fin m → ℝ := fun i => a i ^ (1 / 4 : ℝ)
  have hq (i : Fin m) : 0 < q i := Real.rpow_pos_of_pos (ha i) _
  have haS : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => (ha i).le
  let σ' : ℝ := σ / (4 * (∑ i, a i + 1))
  have hσ' : 0 < σ' := by positivity
  have hpiece (i : Fin m) := piece_lower s hs hP ε hε hε1 (C i) (hCP.compact i) (g i) (hCP.chart i) (c * q i) (η * q i)
    (by have := hq i; positivity) (by have := hq i; positivity) (by simp only [η]; linarith) σ' hσ'
  choose l1 hl1 hpl using hpiece
  have hKc : IsCompact (⋃ i, C i) := isCompact_iUnion hCP.compact
  obtain ⟨r1, hr1, hfar⟩ := hcount (⋃ i, C i) hKc (Set.iUnion_subset hCP.subset) hCδ
  obtain ⟨l2, hl2, hl2le⟩ := fin_min (fun i => l1 i * q i) fun i => mul_pos (hl1 i) (hq i)
  have hρ := hCP.rho_pos
  refine ⟨min (min (r₀ / c) (ρ / η)) (min (r1 / η) l2), by positivity, fun l hl hll X hXA => ?_⟩
  have hlc : c * l < r₀ := by
    have := hll.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ hc] at this
    linarith
  have hlρ : η * l < ρ := by
    have := hll.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ hη] at this
    linarith
  have hlr : η * l < r1 := by
    have := hll.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ hη] at this
    linarith
  have hli (i : Fin m) : l / q i < l1 i := by
    rw [div_lt_iff₀ (hq i)]
    exact hll.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (hl2le i))
  -- the groups of points
  let P : En n → Prop := fun x => ∀ y ∈ X, y ≠ x → c * l ≤ ‖x - y‖
  let near : Fin m → En n → Prop := fun i x => ∃ p ∈ C i, ‖x - p‖ < η * l
  let idx : En n → Option (Fin m) := fun x => if h : ∃ i, near i x then some h.choose else none
  have hidx (i : Fin m) (x : En n) (h : idx x = some i) : near i x := by
    by_cases hex : ∃ i, near i x
    · simp only [idx, hex, dif_pos, Option.some.injEq] at h
      rw [← h]
      exact hex.choose_spec
    · simp [idx, hex] at h
  have hidn (x : En n) (h : idx x = none) (i : Fin m) : ¬ near i x := fun hn => by
    have hex : ∃ i, near i x := ⟨i, hn⟩
    simp [idx, hex] at h
  let Λ : ℝ := l ^ (-s) * e
  have hΛ : 0 < Λ := by positivity
  -- points with a close neighbor
  have hclose : ∀ x ∈ X, ¬ P x →
      ENNReal.ofReal (Λ * k) ≤ ∑ y ∈ X.erase x, w x y * ENNReal.ofReal (‖x - y‖ ^ (-s)) := by
    intro x hx hPx
    simp only [P] at hPx
    push Not at hPx
    obtain ⟨y, hy, hyx, hlt⟩ := hPx
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
    refine le_trans ?_ (Finset.single_le_sum (f := fun y => w x y * ENNReal.ofReal (‖x - y‖ ^ (-s)))
      (fun _ _ => zero_le) (Finset.mem_erase.mpr ⟨hyx, hy⟩))
    refine le_trans ?_ (mul_le_mul' (hwpos x (hXA hx) y (hXA hy) (hlt.trans hlc)) le_rfl)
    rw [← ENNReal.ofReal_mul hκ.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (c * l) ^ (-s) ≤ ‖x - y‖ ^ (-s) := Real.rpow_le_rpow_of_nonpos hpos hlt.le (by linarith)
    calc Λ * k = k * e * l ^ (-s) := by simp only [Λ]; ring
      _ ≤ κ * c ^ (-s) * l ^ (-s) := by gcongr
      _ = κ * (c * l) ^ (-s) := by rw [Real.mul_rpow hc.le hl.le]; ring
      _ ≤ κ * ‖x - y‖ ^ (-s) := by gcongr
  obtain ⟨R, F, G, hmem, hG', hcard, hsplit⟩ := groups s w X P idx _ hclose
  have hG (i : Fin m) (x : En n) (hx : x ∈ G i) : x ∈ X ∧ P x ∧ near i x :=
    ⟨(hG' i x hx).1, (hG' i x hx).2.1, hidx i x (hG' i x hx).2.2⟩
  -- the groups near one piece
  let Q : ℝ := (1 + ε) ^ (-2 * s)
  let z : Fin m → ℝ := fun i => (1 + ε) ^ 4 * (μ (C i)).toReal + σ'
  have hgroup (i : Fin m) : ENNReal.ofReal (Q * (Λ * (k * (G i).card - s / 32 * (a i * z i) / l ^ 4))) ≤
      weightedEnergy s w (G i) := by
    have h1 := hpl i (l / q i) (div_pos hl (hq i)) (hli i) (G i)
      (fun x hx => by
        obtain ⟨p, hp, hxp⟩ := (hG i x hx).2.2
        refine ⟨p, hp, hxp.le.trans (le_of_eq ?_)⟩
        have := (hq i).ne'
        field_simp)
      (fun x hx y hy hxy => by
        refine le_trans (le_of_eq ?_) ((hG i x hx).2.1 y (hG i y hy).1 hxy.symm)
        have := (hq i).ne'
        field_simp)
    have h2 : ∀ x ∈ G i, ∀ y ∈ G i, ENNReal.ofReal (a i ^ (-s / 4)) ≤ w x y := by
      intro x hx y hy
      obtain ⟨hxX, -, p, hp, hxp⟩ := hG i x hx
      obtain ⟨hyX, -, p', hp', hyp⟩ := hG i y hy
      exact hCP.lower i x (hXA hxX) y (hXA hyX) ⟨p, hp, hxp.trans hlρ⟩ ⟨p', hp', hyp.trans hlρ⟩
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (weighted_piece s w (G i) _ (Real.rpow_nonneg (ha i).le _) h2)
    have h3 := piece_scale s l (a i) Q e k (z i) (G i).card hl (ha i)
    rw [show Λ * (k * (G i).card - s / 32 * (a i * z i) / l ^ 4) =
      l ^ (-s) * e * (k * (G i).card - s / 32 * (a i * z i) / l ^ 4) from rfl, ← h3]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (ha i).le _)
  -- few points are far from the pieces
  have hF : k * F.card ≤ s / 32 * (σ / 4) * (l ^ 4)⁻¹ := by
    have h1 := hfar (η * l) (by positivity) hlr F (fun x hx => hXA (hmem x hx).1)
      (fun x hx y hy => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        by_contra hlt
        exact hidn x (hmem x hx).2.2 i ⟨y, hi, not_le.mp hlt⟩)
      (fun x hx y hy hxy => by
        refine le_trans ?_ ((hmem x hx).2.1 y (hmem y hy).1 hxy.symm)
        gcongr)
    rw [le_div_iff₀ hk] at h1
    have h2 : k * F.card * l ^ 4 ≤ s / 32 * (σ / 4) := by
      refine le_of_mul_le_mul_right (a := η ^ 4) ?_ (by positivity)
      calc k * F.card * l ^ 4 * η ^ 4 = F.card * (η * l) ^ 4 * k := by ring
        _ ≤ _ := h1
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h2
  -- the weighted measure of the pieces
  have hμsum : ∑ i, (μ (C i)).toReal ≤ (μ A).toReal := by
    have hfin (i : Fin m) : μ (C i) ≠ ⊤ := ne_top_of_le_ne_top hAfin (measure_mono (hCP.subset i))
    rw [← ENNReal.toReal_sum fun i _ => hfin i, ← measure_biUnion_finset (fun i _ j _ hij => hCP.disjoint i j hij)
      fun i _ => (hCP.compact i).measurableSet]
    exact ENNReal.toReal_mono hAfin (measure_mono (Set.iUnion₂_subset fun i _ => hCP.subset i))
  have hZ : ∑ i, a i * z i ≤ W + 3 * σ / 4 := by
    have h1 : ∑ i, a i * z i = (1 + ε) ^ 4 * (∑ i, b i * (μ (C i)).toReal + ε * ∑ i, (μ (C i)).toReal) +
        (∑ i, a i) * σ' := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [a, z]; ring
    have h2 : (∑ i, a i) * σ' ≤ σ / 4 := by
      simp only [σ']
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have h3 : ∑ i, b i * (μ (C i)).toReal ≤ W + σ / 8 := by linarith [(abs_le.mp hCW).2]
    have h4 : (1 + ε) ^ 4 * (∑ i, b i * (μ (C i)).toReal + ε * ∑ i, (μ (C i)).toReal) ≤
        (1 + ε) ^ 4 * (W + σ / 8 + ε * (μ A).toReal) := by gcongr
    rw [h1]
    linarith
  have hQ1 : Q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hQσ : (1 + σ)⁻¹ ≤ Q := by
    have h1 : Q = ((1 + ε) ^ (2 * s))⁻¹ := by
      simp only [Q]
      rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg (by positivity)]
    rw [h1]
    exact inv_anti₀ (by positivity) hεs
  -- the end
  rcases le_or_gt (k * X.card - s / 32 * (W + σ) / l ^ 4) 0 with hbr | hbr
  · rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hΛ.le hbr)
  · refine le_trans ?_ hsplit
    have h1 : ENNReal.ofReal (∑ i, Q * (Λ * (k * (G i).card - s / 32 * (a i * z i) / l ^ 4))) ≤
        ∑ i, weightedEnergy s w (G i) := (ofReal_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hgroup i)
    have h2 : (R.card : ℝ≥0∞) * ENNReal.ofReal (Λ * k) = ENNReal.ofReal (R.card * (Λ * k)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine le_trans ?_ (add_le_add h2.ge h1)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    have h3 : ∑ i, Q * (Λ * (k * (G i).card - s / 32 * (a i * z i) / l ^ 4)) =
        Q * (Λ * (k * ∑ i, ((G i).card : ℝ) - s / 32 * (∑ i, a i * z i) * (l ^ 4)⁻¹)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.mul_sum (a := s / 32),
        Finset.sum_mul]
      simp only [div_eq_mul_inv]
    rw [h3]
    rw [div_eq_mul_inv] at hbr ⊢
    exact real_combine hσ hQσ hQ1 hΛ.le hk.le (Nat.cast_nonneg _) hs0.le (by positivity) hcard hF hZ hbr.le

end D4Crystallization
