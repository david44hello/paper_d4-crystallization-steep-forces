-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.DefectCost
public import D4Crystallization.Core.QuadraticForm
public import D4Crystallization.Proofs.LJUpper
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The window inequality for periodic sets
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace
open LJUpperAux (cube mem_cube card_cube cube_mono card_bad)

/-- The decay that all potentials of the paper have: the sums over `H` of a majorant that also controls half the distance converge. -/
def LatticeDecay (W : ℝ → ℝ) : Prop :=
  ∃ m : ℝ → ℝ, AntitoneOn m (Set.Ioi 0) ∧ (∀ r, 2 ≤ r → |W r| ≤ m r) ∧ ContinuousOn W (Set.Ioi 0) ∧
    Summable fun v : Hnz => m (‖(v : E4)‖ / 4)

/-! ## The period lattice -/

variable (b : Module.Basis (Fin 4) ℝ E4)

/-- The lattice vector `∑ n_i b_i`. -/
def per (n : Fin 4 → ℤ) : E4 := ∑ i, n i • b i

theorem per_add (m n : Fin 4 → ℤ) : per b (m + n) = per b m + per b n := by
  simp [per, add_smul, Finset.sum_add_distrib]

theorem per_sub (m n : Fin 4 → ℤ) : per b (m - n) = per b m - per b n := by
  simp [per, sub_smul, Finset.sum_sub_distrib]

theorem per_repr (n : Fin 4 → ℤ) (i : Fin 4) : b.repr (per b n) i = n i := by
  have h : per b n = ∑ i, (n i : ℝ) • b i := by
    simp only [per, Int.cast_smul_eq_zsmul]
  rw [h, b.repr_sum_self]

theorem per_injective : Function.Injective (per b) := by
  intro m n h
  funext i
  have h1 := per_repr b m i
  rw [h, per_repr] at h1
  exact_mod_cast h1.symm

theorem mem_span_iff_per (x : E4) : x ∈ Submodule.span ℤ (Set.range b) ↔ ∃ n, x = per b n := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, rfl⟩

theorem coord_bound : ∃ c : ℝ, 0 < c ∧ ∀ (x : E4) (i : Fin 4), |b.repr x i| ≤ c * ‖x‖ := by
  refine ⟨‖(b.equivFunL : E4 →L[ℝ] (Fin 4 → ℝ))‖ + 1, by positivity, fun x i => ?_⟩
  have h1 := (b.equivFunL : E4 →L[ℝ] (Fin 4 → ℝ)).le_opNorm x
  have h2 := norm_le_pi_norm (b.equivFunL x) i
  have h3 : b.equivFunL x i = b.repr x i := rfl
  rw [h3, Real.norm_eq_abs] at h2
  have h4 : ‖b.equivFunL x‖ ≤ ‖(b.equivFunL : E4 →L[ℝ] (Fin 4 → ℝ))‖ * ‖x‖ := h1
  nlinarith [norm_nonneg x]

theorem finite_near (z : E4) (r : ℝ) : {d : Fin 4 → ℤ | ‖per b d - z‖ ≤ r}.Finite := by
  obtain ⟨c, hc, hb⟩ := coord_bound b
  set N : ℤ := ⌈c * (|r| + ‖z‖)⌉ with hN
  refine (Set.Finite.pi' (ι := Fin 4) (κ := fun _ => ℤ) fun _ => Set.finite_Icc (-N) N).subset ?_
  intro d hd i
  have h1 := hb (per b d) i
  rw [per_repr] at h1
  have h2 : ‖per b d‖ ≤ |r| + ‖z‖ := by
    have h3 : per b d = (per b d - z) + z := by abel
    rw [h3]
    exact (norm_add_le _ _).trans (add_le_add (hd.trans (le_abs_self r)) le_rfl)
  have h4 : |(d i : ℝ)| ≤ N := (h1.trans (mul_le_mul_of_nonneg_left h2 hc.le)).trans (Int.le_ceil _)
  rw [abs_le] at h4
  exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩

/-! ## Convergence -/

/-- The interaction of the point `z` with the lattice point `d`. -/
def latTerm (W : ℝ → ℝ) (z : E4) (d : Fin 4 → ℤ) : ℝ := if per b d = z then 0 else W ‖per b d - z‖

theorem latTerm_summable {W : ℝ → ℝ} (hd : LatticeDecay W) (z : E4) : Summable fun d => |latTerm b W z d| := by
  obtain ⟨m, hanti, hWm, -, hsum⟩ := hd
  have hm0 : ∀ r, 0 < r → 0 ≤ m r := by
    intro r hr
    have h1 : m (max r 2) ≤ m r := hanti hr (lt_of_lt_of_le hr (le_max_left _ _)) (le_max_left _ _)
    exact ((abs_nonneg _).trans (hWm _ (le_max_right _ _))).trans h1
  choose v hv hvd using fun x : E4 => sec1_1_H_covering_radius_proof.1 x
  have hs2 : √2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  set S₀ := (finite_near b z 4).toFinset with hS₀
  set D := (finite_near b 0 3).toFinset with hD
  set M := ∑' x : Hnz, m (‖(x : E4)‖ / 4) with hM
  have hM0 : ∀ x : Hnz, 0 ≤ m (‖(x : E4)‖ / 4) := fun x => hm0 _ (by have := norm_pos_iff.2 x.2.2; positivity)
  -- one far term
  have hfar : ∀ d, d ∉ S₀ → v (per b d - z) ≠ 0 ∧ |latTerm b W z d| ≤ m (‖v (per b d - z)‖ / 4) := by
    intro d hdS
    have h4 : 4 < ‖per b d - z‖ := by
      by_contra h
      exact hdS ((Set.Finite.mem_toFinset _).2 (not_lt.1 h))
    have h1 := hvd (per b d - z)
    rw [dist_eq_norm] at h1
    have h2 : ‖v (per b d - z)‖ ≤ ‖per b d - z‖ + √2 := by
      have : v (per b d - z) = (per b d - z) - ((per b d - z) - v (per b d - z)) := by abel
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
    have h3 : 0 < ‖v (per b d - z)‖ := by
      have := norm_sub_norm_le (per b d - z) (v (per b d - z))
      linarith
    refine ⟨norm_pos_iff.1 h3, ?_⟩
    have hne : per b d ≠ z := fun h => by rw [h, sub_self, norm_zero] at h4; linarith
    rw [latTerm, if_neg hne]
    refine (hWm _ (by linarith)).trans (hanti (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by linarith)) (by linarith))
  refine summable_of_sum_le (c := ∑ d ∈ S₀, |latTerm b W z d| + D.card * M) (fun d => abs_nonneg _) fun T => ?_
  have hsplit : ∑ d ∈ T, |latTerm b W z d| ≤ ∑ d ∈ S₀, |latTerm b W z d| + ∑ d ∈ T \ S₀, |latTerm b W z d| := by
    calc ∑ d ∈ T, |latTerm b W z d| ≤ ∑ d ∈ S₀ ∪ (T \ S₀), |latTerm b W z d| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hdT => ?_) fun d _ _ => abs_nonneg _
          by_cases h : d ∈ S₀
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hdT, h⟩)
      _ = _ := Finset.sum_union Finset.disjoint_sdiff
  refine hsplit.trans (add_le_add le_rfl ?_)
  -- the far terms, sorted by the lattice point of `H`
  let φ : (Fin 4 → ℤ) → Hnz := fun d => if h : v (per b d - z) ≠ 0 then ⟨v (per b d - z), hv _, h⟩ else
    ⟨axisVec 0 1, axisVec_mem 0 1, fun h => by have := axisVec_norm 0 1; rw [h, norm_zero] at this; norm_num at this⟩
  have hφ : ∀ d ∈ T \ S₀, ((φ d : Hnz) : E4) = v (per b d - z) := by
    intro d hd
    have h := (hfar d (Finset.mem_sdiff.1 hd).2).1
    simp only [φ, dif_pos h]
  calc ∑ d ∈ T \ S₀, |latTerm b W z d| ≤ ∑ d ∈ T \ S₀, m (‖((φ d : Hnz) : E4)‖ / 4) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [hφ d hd]
        exact (hfar d (Finset.mem_sdiff.1 hd).2).2
    _ = ∑ x ∈ (T \ S₀).image φ, ((T \ S₀).filter fun d => φ d = x).card • m (‖(x : E4)‖ / 4) :=
        Finset.sum_comp (fun x : Hnz => m (‖(x : E4)‖ / 4)) φ
    _ ≤ ∑ x ∈ (T \ S₀).image φ, D.card * m (‖(x : E4)‖ / 4) := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hM0 x)
        obtain ⟨d0, hd0, hd0x⟩ := Finset.mem_image.1 hx
        have hcard : ((T \ S₀).filter fun d => φ d = x).card ≤ D.card := by
          refine Finset.card_le_card_of_injOn (fun d => d - d0) (fun d hd => ?_) fun a _ c _ h => sub_left_injective h
          obtain ⟨hdT, hdx⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hd)
          have e1 := hφ d hdT
          have e2 := hφ d0 hd0
          rw [hdx] at e1
          rw [hd0x] at e2
          have h1 := hvd (per b d - z)
          have h2 := hvd (per b d0 - z)
          rw [dist_eq_norm, ← e1] at h1
          rw [dist_eq_norm, ← e2] at h2
          refine Finset.mem_coe.2 ((Set.Finite.mem_toFinset _).2 ?_)
          change ‖per b (d - d0) - 0‖ ≤ 3
          have h3 : per b (d - d0) - 0 = ((per b d - z) - (x : E4)) - ((per b d0 - z) - (x : E4)) := by rw [per_sub]; abel
          rw [h3]
          exact (norm_sub_le _ _).trans (by linarith)
        exact_mod_cast hcard
    _ = D.card * ∑ x ∈ (T \ S₀).image φ, m (‖(x : E4)‖ / 4) := by rw [Finset.mul_sum]
    _ ≤ D.card * M := mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun x _ => hM0 x) (Nat.cast_nonneg _)

/-! ## Averages over cubes -/

theorem cube_shift_sum (u : (Fin 4 → ℤ) → ℝ) (hu : Summable fun d => |u d|) (S : Finset (Fin 4 → ℤ)) :
    ∑ n ∈ S, ∑ n' ∈ S, u (n' - n) = ∑' d, ((S.filter fun n => n + d ∈ S).card : ℝ) * u d := by
  have h1 : ∀ n, ∑ n' ∈ S, u (n' - n) = ∑' d, if n + d ∈ S then u d else 0 := by
    intro n
    have hfin : ∀ d ∉ S.image (fun x => x - n), (if n + d ∈ S then u d else 0) = 0 := by
      intro d hd
      split_ifs with h
      · exact absurd (Finset.mem_image.mpr ⟨n + d, h, by abel⟩) hd
      · rfl
    rw [tsum_eq_sum hfin, Finset.sum_image (fun x _ y _ h => sub_left_injective h)]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [if_pos (by rwa [add_sub_cancel])]
  have hs : ∀ n ∈ S, Summable fun d => if n + d ∈ S then u d else 0 := by
    intro n _
    refine Summable.of_norm_bounded hu fun d => ?_
    split_ifs
    · rw [Real.norm_eq_abs]
    · simp
  rw [Finset.sum_congr rfl fun n _ => h1 n, ← Summable.tsum_finsetSum hs]
  refine tsum_congr fun d => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem cube_average (u : (Fin 4 → ℤ) → ℝ) (hu : Summable fun d => |u d|) :
    Tendsto (fun k : ℕ => (∑ n ∈ cube k, ∑ n' ∈ cube k, u (n' - n)) / (k : ℝ) ^ 4) atTop (nhds (∑' d, u d)) := by
  have h1 : ∀ k : ℕ, (∑ n ∈ cube k, ∑ n' ∈ cube k, u (n' - n)) / (k : ℝ) ^ 4 =
      ∑' d, ((cube k).filter fun n => n + d ∈ cube k).card / (k : ℝ) ^ 4 * u d := by
    intro k
    rw [cube_shift_sum u hu, div_eq_inv_mul, ← tsum_mul_left]
    refine tsum_congr fun d => ?_
    ring
  simp only [h1]
  refine tendsto_tsum_of_dominated_convergence hu (fun d => ?_) (Filter.Eventually.of_forall fun k d => ?_)
  · have hlim : Tendsto (fun k : ℕ => (((cube k).filter fun n => n + d ∈ cube k).card : ℝ) / (k : ℝ) ^ 4) atTop (nhds 1) := by
      set c : ℝ := 15 + ∑ i, |(d i : ℝ)| with hc
      have hlow : Tendsto (fun k : ℕ => 1 - c / (k : ℝ)) atTop (nhds 1) := by
        have := (tendsto_const_div_atTop_nhds_zero_nat c).const_sub 1
        rwa [sub_zero] at this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
        have h2 := card_bad k hk (cube k) subset_rfl (cube_mono (Nat.le_succ k)) d
        have h3 : (((cube k).filter fun n => n + d ∈ cube k).card : ℝ) + ((cube k).filter fun n => n + d ∉ cube k).card = (k : ℝ) ^ 4 := by
          have := Finset.card_filter_add_card_filter_not (s := cube k) (fun n => n + d ∈ cube k)
          rw [card_cube] at this
          exact_mod_cast this
        rw [le_div_iff₀ (by positivity)]
        have h4 : (1 - c / (k : ℝ)) * (k : ℝ) ^ 4 = (k : ℝ) ^ 4 - (k : ℝ) ^ 3 * c := by field_simp
        rw [h4]
        linarith
      · refine Filter.Eventually.of_forall fun k => ?_
        have h2 : (((cube k).filter fun n => n + d ∈ cube k).card : ℝ) ≤ (k : ℝ) ^ 4 := by
          have := Finset.card_filter_le (cube k) fun n => n + d ∈ cube k
          rw [card_cube] at this
          exact_mod_cast this
        exact div_le_one_of_le₀ h2 (by positivity)
    simpa using hlim.mul_const (u d)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h2 : (((cube k).filter fun n => n + d ∈ cube k).card : ℝ) ≤ (k : ℝ) ^ 4 := by
      have := Finset.card_filter_le (cube k) fun n => n + d ∈ cube k
      rw [card_cube] at this
      exact_mod_cast this
    have h3 : |(((cube k).filter fun n => n + d ∈ cube k).card : ℝ) / (k : ℝ) ^ 4| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ h2 (by positivity)
    exact mul_le_of_le_one_left (abs_nonneg _) h3

/-! ## The windows of a periodic set -/

theorem mem_periodic {Λ : Set E4} {F : Finset E4} (hΛ : IsPeriodicWith Λ b F) (y : E4) : y ∈ Λ ↔ ∃ a ∈ F, ∃ n, y = a + per b n := by
  rw [hΛ.eq]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨n, hn⟩ := (mem_span_iff_per b _).1 h
    exact ⟨a, ha, n, by rw [← hn]; abel⟩
  · rintro ⟨a, ha, n, rfl⟩
    exact ⟨a, ha, (mem_span_iff_per b _).2 ⟨n, by abel⟩⟩

theorem periodic_unique {Λ : Set E4} {F : Finset E4} (hΛ : IsPeriodicWith Λ b F) {a a' : E4} (ha : a ∈ F) (ha' : a' ∈ F) {n n' : Fin 4 → ℤ}
    (h : a + per b n = a' + per b n') : a = a' ∧ n = n' := by
  have h1 : a - a' = per b (n' - n) := by
    rw [per_sub, sub_eq_sub_iff_add_eq_add, h]
    abel
  have h2 := hΛ.distinct a ha a' ha' ((mem_span_iff_per b _).2 ⟨_, h1⟩)
  refine ⟨h2, per_injective b ?_⟩
  rw [h2] at h
  exact add_left_cancel h

theorem cube_mem (n : Fin 4 → ℤ) (k : ℕ) : n ∈ cube k ↔ ∀ i, n i ∈ Finset.Ico (0 : ℤ) k := mem_cube

/-- The points of the first `k⁴` cells. -/
def periodWindow (F : Finset E4) (k : ℕ) : Finset E4 := (F ×ˢ cube k).image fun x => x.1 + per b x.2

theorem periodWindow_injOn {Λ : Set E4} {F : Finset E4} (hΛ : IsPeriodicWith Λ b F) (k : ℕ) :
    Set.InjOn (fun x : E4 × (Fin 4 → ℤ) => x.1 + per b x.2) (F ×ˢ cube k : Finset (E4 × (Fin 4 → ℤ))) := by
  intro x hx y hy h
  have hx := (Finset.mem_product.1 (Finset.mem_coe.1 hx)).1
  have hy := (Finset.mem_product.1 (Finset.mem_coe.1 hy)).1
  obtain ⟨h1, h2⟩ := periodic_unique b hΛ hx hy h
  exact Prod.ext h1 h2

theorem sum_periodWindow {Λ : Set E4} {F : Finset E4} (hΛ : IsPeriodicWith Λ b F) (k : ℕ) (f : E4 → ℝ) :
    ∑ x ∈ periodWindow b F k, f x = ∑ a ∈ F, ∑ n ∈ cube k, f (a + per b n) := by
  rw [periodWindow, Finset.sum_image (periodWindow_injOn b hΛ k), Finset.sum_product]

theorem card_periodWindow {Λ : Set E4} {F : Finset E4} (hΛ : IsPeriodicWith Λ b F) (k : ℕ) :
    ((periodWindow b F k).card : ℝ) = F.card * (k : ℝ) ^ 4 := by
  rw [periodWindow, Finset.card_image_of_injOn (periodWindow_injOn b hΛ k), Finset.card_product, card_cube]
  push_cast
  ring

/-- The energy of a window as a sum over pairs of cells. -/
theorem pairEnergy_periodWindow (W : ℝ → ℝ) {Λ : Set E4} {F : Finset E4} (hΛ : IsPeriodicWith Λ b F) (k : ℕ) :
    pairEnergy W (periodWindow b F k) = ∑ a ∈ F, ∑ a' ∈ F, ∑ n ∈ cube k, ∑ n' ∈ cube k, latTerm b W (a - a') (n' - n) := by
  have h1 : ∀ x ∈ periodWindow b F k, ∑ y ∈ (periodWindow b F k).erase x, W ‖x - y‖ =
      ∑ y ∈ periodWindow b F k, if y = x then 0 else W ‖y - x‖ := by
    intro x hx
    rw [← Finset.sum_erase (periodWindow b F k) (f := fun y => if y = x then 0 else W ‖y - x‖) (a := x) (by simp)]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [if_neg (Finset.mem_erase.1 hy).1, norm_sub_rev]
  rw [pairEnergy, Finset.sum_congr rfl h1, sum_periodWindow b hΛ]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sum_periodWindow b hΛ]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun n' _ => ?_
  have h2 : a' + per b n' - (a + per b n) = per b (n' - n) - (a - a') := by rw [per_sub]; abel
  have h3 : a' + per b n' = a + per b n ↔ per b (n' - n) = a - a' := by
    rw [← sub_eq_zero, h2, sub_eq_zero]
  simp only [latTerm, h2, h3]

/-- The sum over a periodic set without one point, sorted by the classes. -/
theorem tsum_periodic {W : ℝ → ℝ} (hd : LatticeDecay W) {Λ : Set E4} {F : Finset E4} (hΛ : IsPeriodicWith Λ b F) (a : E4) :
    (Summable fun y : {y : E4 // y ∈ Λ ∧ y ≠ a} => |W ‖(y : E4) - a‖|) ∧
      ∑' y : {y : E4 // y ∈ Λ ∧ y ≠ a}, W ‖(y : E4) - a‖ = ∑ a' ∈ F, ∑' d, latTerm b W (a - a') d := by
  set φ : F × (Fin 4 → ℤ) → E4 := fun x => (x.1 : E4) + per b x.2 with hφ
  have hφi : Function.Injective φ := by
    intro x y h
    obtain ⟨h1, h2⟩ := periodic_unique b hΛ x.1.2 y.1.2 h
    exact Prod.ext (Subtype.ext h1) h2
  set w : E4 → ℝ := fun y => if y = a then 0 else W ‖y - a‖ with hw
  have hwφ : ∀ x, w (φ x) = latTerm b W (a - x.1) x.2 := by
    intro x
    have h2 : (x.1 : E4) + per b x.2 - a = per b x.2 - (a - x.1) := by abel
    have h3 : (x.1 : E4) + per b x.2 = a ↔ per b x.2 = a - x.1 := by rw [← sub_eq_zero, h2, sub_eq_zero]
    simp only [hw, hφ, latTerm, h2, h3]
  have habs : Summable fun x : F × (Fin 4 → ℤ) => |w (φ x)| := by
    rw [summable_prod_of_nonneg fun x => abs_nonneg _]
    refine ⟨fun x => ?_, .of_finite⟩
    simp only [hwφ]
    exact latTerm_summable b hd _
  have hsupp : Function.support (Set.indicator {y : E4 | y ∈ Λ ∧ y ≠ a} w) ⊆ Set.range φ := by
    intro y hy
    have hyΛ : y ∈ Λ := (Set.mem_of_indicator_ne_zero hy).1
    obtain ⟨a', ha', n, rfl⟩ := (mem_periodic b hΛ y).1 hyΛ
    exact ⟨(⟨a', ha'⟩, n), rfl⟩
  have hind : ∀ x, Set.indicator {y : E4 | y ∈ Λ ∧ y ≠ a} w (φ x) = w (φ x) := by
    intro x
    by_cases h : φ x = a
    · rw [Set.indicator_of_notMem (fun h' => h'.2 h)]
      simp [hw, h]
    · exact Set.indicator_of_mem (s := {y : E4 | y ∈ Λ ∧ y ≠ a}) (a := φ x) ⟨(mem_periodic b hΛ _).2 ⟨x.1, x.1.2, x.2, rfl⟩, h⟩ w
  have hval : ∀ y : {y : E4 // y ∈ Λ ∧ y ≠ a}, w y = W ‖(y : E4) - a‖ := fun y => if_neg y.2.2
  constructor
  · have h1 : Summable (Set.indicator {y : E4 | y ∈ Λ ∧ y ≠ a} w) := by
      rw [← hφi.summable_iff (fun y hy => Function.notMem_support.1 fun h => hy (hsupp h))]
      refine (summable_abs_iff.1 habs).congr fun x => ?_
      exact (hind x).symm
    have h2 := (summable_subtype_iff_indicator.2 h1).abs
    refine h2.congr fun y => ?_
    change |w y| = _
    rw [hval y]
  · have h1 : ∑' y : {y : E4 // y ∈ Λ ∧ y ≠ a}, W ‖(y : E4) - a‖ = ∑' y : ({y : E4 | y ∈ Λ ∧ y ≠ a} : Set E4), w y :=
      tsum_congr fun y => (hval y).symm
    rw [h1, tsum_subtype, ← hφi.tsum_eq hsupp]
    simp only [hind]
    rw [(summable_abs_iff.1 habs).tsum_prod' fun x => (summable_abs_iff.1 (by simp only [hwφ]; exact latTerm_summable b hd _)), tsum_fintype]
    simp only [hwφ]
    exact Finset.sum_coe_sort F fun a' => ∑' d, latTerm b W (a - a') d

theorem window_energy_limit {W : ℝ → ℝ} (hd : LatticeDecay W) {Λ : Set E4} {F : Finset E4} (hΛ : IsPeriodicWith Λ b F) :
    Tendsto (fun k : ℕ => pairEnergy W (periodWindow b F k) / (k : ℝ) ^ 4) atTop (nhds (F.card * periodEnergy W Λ F)) := by
  have hN : (F.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hΛ.nonempty).ne'
  have h1 : F.card * periodEnergy W Λ F = ∑ a ∈ F, ∑ a' ∈ F, ∑' d, latTerm b W (a - a') d := by
    rw [periodEnergy, mul_inv_cancel_left₀ hN]
    exact Finset.sum_congr rfl fun a _ => (tsum_periodic b hd hΛ a).2
  rw [h1]
  simp only [pairEnergy_periodWindow b W hΛ, Finset.sum_div]
  refine tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun a' _ => ?_
  have := cube_average (latTerm b W (a - a')) (latTerm_summable b hd _)
  simpa only [Finset.sum_div] using this

/-! ## The volume of a window -/

theorem window_volume (F : Finset E4) : ∃ m : ℕ, ∀ k : ℕ,
    unionVolume (periodWindow b F k) ≤ ((k : ℝ) + 2 * m + 1) ^ 4 * (volume (ZSpan.fundamentalDomain b)).toReal := by
  obtain ⟨c, hc, hb⟩ := coord_bound b
  set r : ℝ := ∑ a ∈ F, ‖a‖ + √2 with hr
  set m : ℕ := ⌈c * r⌉₊ with hm
  refine ⟨m, fun k => ?_⟩
  set E : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) (k + m) with hE
  have hsub : (⋃ x ∈ periodWindow b F k, Metric.ball x (√2)) ⊆ ⋃ e ∈ E, (fun z => per b e + z) '' ZSpan.fundamentalDomain b := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨⟨a, n⟩, han, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨ha, hn⟩ := Finset.mem_product.1 han
    set e : Fin 4 → ℤ := fun i => ⌊b.repr z i⌋ with he
    have hze : b.repr (z - per b e) = b.repr z - b.repr (per b e) := map_sub _ _ _
    refine Set.mem_iUnion₂.2 ⟨e, ?_, z - per b e, ?_, by abel⟩
    · refine Fintype.mem_piFinset.2 fun i => ?_
      have h1 := hb (z - per b n) i
      have h2 : ‖z - per b n‖ ≤ r := by
        have h3 : z - per b n = (z - (a + per b n)) + a := by abel
        rw [h3]
        have h4 : ‖z - (a + per b n)‖ < √2 := by simpa [dist_eq_norm] using hzx
        have h5 : ‖a‖ ≤ ∑ a ∈ F, ‖a‖ := Finset.single_le_sum (f := fun a : E4 => ‖a‖) (fun _ _ => norm_nonneg _) ha
        exact (norm_add_le _ _).trans (by linarith)
      have h6 : |b.repr (z - per b n) i| ≤ m := (h1.trans (mul_le_mul_of_nonneg_left h2 hc.le)).trans (Nat.le_ceil _)
      rw [map_sub, Finsupp.sub_apply, per_repr, abs_le] at h6
      have hni := Finset.mem_Ico.1 ((cube_mem n k).1 hn i)
      have h7 : (n i : ℝ) < k := by exact_mod_cast hni.2
      have h8 : (0 : ℝ) ≤ n i := by exact_mod_cast hni.1
      refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, ?_⟩
      · push_cast
        linarith [h6.1]
      · have h9 := Int.floor_le (b.repr z i)
        have h10 : ((⌊b.repr z i⌋ : ℤ) : ℝ) ≤ ((k + m : ℤ) : ℝ) := by
          push_cast
          linarith [h6.2]
        exact_mod_cast h10
    · rw [ZSpan.mem_fundamentalDomain]
      intro i
      rw [hze, Finsupp.sub_apply, per_repr]
      exact ⟨by simp only [he]; linarith [Int.floor_le (b.repr z i)], by simp only [he]; linarith [Int.lt_floor_add_one (b.repr z i)]⟩
  have hfin : volume (ZSpan.fundamentalDomain b) ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hcard : (E.card : ℝ) = ((k : ℝ) + 2 * m + 1) ^ 4 := by
    have h1 : E.card = (k + 2 * m + 1) ^ 4 := by
      rw [hE, Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      omega
    rw [h1]
    push_cast
    ring
  have hle : volume (⋃ x ∈ periodWindow b F k, Metric.ball x (√2)) ≤ E.card * volume (ZSpan.fundamentalDomain b) := by
    calc volume (⋃ x ∈ periodWindow b F k, Metric.ball x (√2)) ≤ volume (⋃ e ∈ E, (fun z => per b e + z) '' ZSpan.fundamentalDomain b) :=
          measure_mono hsub
      _ ≤ ∑ e ∈ E, volume ((fun z => per b e + z) '' ZSpan.fundamentalDomain b) := measure_biUnion_finset_le _ _
      _ = ∑ _e ∈ E, volume (ZSpan.fundamentalDomain b) := Finset.sum_congr rfl fun e _ => by rw [Set.image_add_left, measure_preimage_add]
      _ = E.card * volume (ZSpan.fundamentalDomain b) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [unionVolume, ← hcard]
  calc (volume (⋃ x ∈ periodWindow b F k, Metric.ball x (√2))).toReal ≤ (E.card * volume (ZSpan.fundamentalDomain b)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) hle
    _ = E.card * (volume (ZSpan.fundamentalDomain b)).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-! ## The defects of a window -/

theorem defectCost_nonneg (X : Set E4) (x : E4) : 0 ≤ defectCost X x :=
  le_min zero_le_one (add_nonneg (abs_nonneg _) (tsum_nonneg fun _ => sq_nonneg _))

/-- The cost depends only on the displacements of the near points. -/
theorem defectCost_translate {X Y : Set E4} {x y : E4} (h : ∀ d : E4, ‖d‖ < 5 / 2 → (x + d ∈ X ↔ y + d ∈ Y)) : defectCost X x = defectCost Y y := by
  have hnear : nearPoints Y y = (fun z => z + (y - x)) '' nearPoints X x := by
    ext z
    constructor
    · rintro ⟨hz, hzy, hn⟩
      refine ⟨z - (y - x), ⟨?_, ?_, ?_⟩, by abel⟩
      · have := (h (z - y) hn).2 (by rwa [add_sub_cancel])
        rwa [show z - (y - x) = x + (z - y) by abel]
      · intro he
        exact hzy (by rw [sub_eq_iff_eq_add] at he; rw [he]; abel)
      · rwa [show z - (y - x) - x = z - y by abel]
    · rintro ⟨w, ⟨hw, hwx, hn⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · have := (h (w - x) hn).1 (by rwa [add_sub_cancel])
        change w + (y - x) ∈ Y
        rwa [show w + (y - x) = y + (w - x) by abel]
      · intro he
        change w + (y - x) = y at he
        exact hwx (by rw [← sub_eq_zero] at he ⊢; rw [← he]; abel)
      · change ‖w + (y - x) - y‖ < 5 / 2
        rwa [show w + (y - x) - y = w - x by abel]
  have hinj : Function.Injective fun z : E4 => z + (y - x) := add_left_injective _
  have h1 : (nearPoints Y y).ncard = (nearPoints X x).ncard := by rw [hnear, Set.ncard_image_of_injective _ hinj]
  have h2 : ∑' z : nearPoints Y y, (‖(z : E4) - y‖ - 2) ^ 2 = ∑' z : nearPoints X x, (‖(z : E4) - x‖ - 2) ^ 2 := by
    rw [hnear, tsum_image (fun z => (‖z - y‖ - 2) ^ 2) hinj.injOn]
    refine tsum_congr fun z => ?_
    rw [show (z : E4) + (y - x) - y = z - x by abel]
  rw [defectCost, defectCost, h1, h2]

theorem window_defects {Λ : Set E4} {F : Finset E4} (hΛ : IsPeriodicWith Λ b F) : ∃ m : ℕ, ∀ k : ℕ, 2 * m ≤ k →
    ((k : ℝ) - 2 * m) ^ 4 * ∑ a ∈ F, defectCost Λ a ≤ ∑ x ∈ periodWindow b F k, defectCost (periodWindow b F k : Set E4) x := by
  obtain ⟨c, hc, hb⟩ := coord_bound b
  set r : ℝ := 5 / 2 + 2 * ∑ a ∈ F, ‖a‖ with hr
  set m : ℕ := ⌈c * r⌉₊ with hm
  refine ⟨m, fun k hk => ?_⟩
  set E : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Finset.Ico (m : ℤ) (k - m) with hE
  have hEc : E ⊆ cube k := by
    intro n hn
    refine (cube_mem n k).2 fun i => ?_
    have h1 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hn i)
    exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
  have hcard : (E.card : ℝ) = ((k : ℝ) - 2 * m) ^ 4 := by
    have h1 : E.card = (k - 2 * m) ^ 4 := by
      rw [hE, Fintype.card_piFinset]
      simp only [Int.card_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      omega
    rw [h1, Nat.cast_pow, Nat.cast_sub hk]
    push_cast
    ring
  have hcost : ∀ a ∈ F, ∀ n ∈ E, defectCost (periodWindow b F k : Set E4) (a + per b n) = defectCost Λ a := by
    intro a ha n hn
    refine defectCost_translate fun d hdn => ?_
    constructor
    · intro h
      obtain ⟨⟨a', n'⟩, han, he⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
      refine (mem_periodic b hΛ _).2 ⟨a', (Finset.mem_product.1 han).1, n' - n, ?_⟩
      change a' + per b n' = a + per b n + d at he
      rw [per_sub, ← sub_eq_zero]
      rw [← sub_eq_zero] at he
      rw [← neg_eq_zero, ← he]
      abel
    · intro h
      obtain ⟨a', ha', e, he⟩ := (mem_periodic b hΛ _).1 h
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(a', e + n), Finset.mem_product.2 ⟨ha', (cube_mem _ k).2 fun i => ?_⟩, ?_⟩)
      · have h1 : per b e = d + a - a' := by rw [← sub_eq_zero]; rw [← sub_eq_zero] at he; rw [← neg_eq_zero, ← he]; abel
        have h2 : ‖per b e‖ ≤ r := by
          have h3 : ‖a‖ ≤ ∑ a ∈ F, ‖a‖ := Finset.single_le_sum (f := fun a : E4 => ‖a‖) (fun _ _ => norm_nonneg _) ha
          have h4 : ‖a'‖ ≤ ∑ a ∈ F, ‖a‖ := Finset.single_le_sum (f := fun a : E4 => ‖a‖) (fun _ _ => norm_nonneg _) ha'
          rw [h1]
          have h5 := norm_sub_le (d + a) a'
          have h6 := norm_add_le d a
          linarith
        have h7 := (hb (per b e) i).trans (mul_le_mul_of_nonneg_left h2 hc.le)
        rw [per_repr] at h7
        have h8 : |(e i : ℝ)| ≤ (m : ℝ) := h7.trans (Nat.le_ceil _)
        rw [abs_le] at h8
        have h9 : -(m : ℤ) ≤ e i := by exact_mod_cast h8.1
        have h10 : e i ≤ (m : ℤ) := by exact_mod_cast h8.2
        have h11 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hn i)
        change e i + n i ∈ _
        exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
      · change a' + per b (e + n) = a + per b n + d
        rw [per_add, ← add_assoc, ← he]
        abel
  rw [sum_periodWindow b hΛ, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  calc ((k : ℝ) - 2 * m) ^ 4 * defectCost Λ a = ∑ n ∈ E, defectCost (periodWindow b F k : Set E4) (a + per b n) := by
        rw [Finset.sum_congr rfl fun n hn => hcost a ha n hn, Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hEc fun n _ _ => defectCost_nonneg _ _

/-! ## The inequality for one period -/

theorem ratio_limit (c : ℝ) : Tendsto (fun k : ℕ => ((k : ℝ) + c) ^ 4 / (k : ℝ) ^ 4) atTop (nhds 1) := by
  have h1 : Tendsto (fun k : ℕ => (1 + c / (k : ℝ)) ^ 4) atTop (nhds 1) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat c).const_add 1).pow 4
    simpa using this
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [← div_pow]
  congr 1
  field_simp

/-- The window inequality for one period of a periodic set: energy, pressure times the excess volume of a cell, and all defect costs. -/
theorem periodic_window {W : ℝ → ℝ} {P e κ : ℝ} (hP : 0 ≤ P) (hκ : 0 ≤ κ) (hW : WindowCoercive W P e κ) (hd : LatticeDecay W) {Λ : Set E4}
    {F : Finset E4} (hΛ : IsPeriodicWith Λ b F) :
    e * F.card + κ * ∑ a ∈ F, defectCost Λ a ≤
      F.card * periodEnergy W Λ F + P * ((volume (ZSpan.fundamentalDomain b)).toReal - 8 * F.card) := by
  obtain ⟨m, hm⟩ := window_volume b F
  obtain ⟨m', hm'⟩ := window_defects b hΛ
  set V := (volume (ZSpan.fundamentalDomain b)).toReal with hV
  set S := ∑ a ∈ F, defectCost Λ a with hS
  have hleft : Tendsto (fun k : ℕ => e * F.card + κ * (((k : ℝ) + -(2 * m' : ℝ)) ^ 4 / (k : ℝ) ^ 4 * S)) atTop (nhds (e * F.card + κ * (1 * S))) :=
    (((ratio_limit (-(2 * m' : ℝ))).mul_const S).const_mul κ).const_add _
  have hright : Tendsto (fun k : ℕ => pairEnergy W (periodWindow b F k) / (k : ℝ) ^ 4 +
      P * (((k : ℝ) + (2 * m + 1 : ℝ)) ^ 4 / (k : ℝ) ^ 4 * V - 8 * F.card)) atTop (nhds (F.card * periodEnergy W Λ F + P * (1 * V - 8 * F.card))) :=
    (window_energy_limit b hd hΛ).add ((((ratio_limit (2 * m + 1 : ℝ)).mul_const V).sub_const _).const_mul P)
  rw [one_mul] at hleft hright
  refine le_of_tendsto_of_tendsto hleft hright ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * m' + 1)] with k hk
  have hk1 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk0 : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
  have hkne : (k : ℝ) ≠ 0 := hk1.ne'
  have h1 := hW (periodWindow b F k)
  have h2 := mul_le_mul_of_nonneg_left (hm' k (by omega)) hκ
  have h3 := mul_le_mul_of_nonneg_left (hm k) hP
  rw [card_periodWindow b hΛ] at h1
  have h4 : e * F.card + κ * (((k : ℝ) + -(2 * m' : ℝ)) ^ 4 / (k : ℝ) ^ 4 * S) =
      (e * (F.card * (k : ℝ) ^ 4) + κ * (((k : ℝ) - 2 * m') ^ 4 * S)) / (k : ℝ) ^ 4 := by
    rw [← sub_eq_add_neg]
    field_simp
  have h5 : pairEnergy W (periodWindow b F k) / (k : ℝ) ^ 4 + P * (((k : ℝ) + (2 * m + 1 : ℝ)) ^ 4 / (k : ℝ) ^ 4 * V - 8 * F.card) =
      (pairEnergy W (periodWindow b F k) + P * (((k : ℝ) + 2 * m + 1) ^ 4 * V - 8 * (F.card * (k : ℝ) ^ 4))) / (k : ℝ) ^ 4 := by
    rw [← add_assoc]
    field_simp
  rw [h4, h5]
  refine div_le_div_of_nonneg_right ?_ hk0.le
  linarith

end D4Crystallization
