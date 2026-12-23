-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.PeriodicRigidity
public import D4Crystallization.Core.LatticeDensity

/-!
# The lattice H as a periodic set, and its sums over sublattices
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace
open LJUpperAux (Φ Φ_apply Φ_mem Φ_surj)

/-! ## A basis of `K H` -/

theorem hVec_independent (K : ℝ) (hK : 0 < K) : LinearIndependent ℝ fun i : Fin 4 => K • Φ (Pi.single i 1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hc : ∀ j : Fin 4, ∑ i, g i * (K * (2 * ((Pi.single i 1 : Fin 4 → ℤ) j : ℝ) - ((Pi.single i 1 : Fin 4 → ℤ) 3 : ℝ))) = 0 := by
    intro j
    have h1 := congrArg (fun v : E4 => v j) hg
    simpa [Φ_apply] using h1
  have δ : ∀ i j : Fin 4, ((Pi.single i 1 : Fin 4 → ℤ) j : ℝ) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have h3 := hc 3
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp only [Fin.sum_univ_four, δ, Fin.reduceEq, ↓reduceIte] at h0 h1 h2 h3
  have hK0 : K ≠ 0 := hK.ne'
  have g3 : g 3 = 0 := by
    have : g 3 * K = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hK0
  rw [g3] at h0 h1 h2
  have e0 : g 0 = 0 := (mul_eq_zero.1 (by linarith : g 0 * K = 0)).resolve_right hK0
  have e1 : g 1 = 0 := (mul_eq_zero.1 (by linarith : g 1 * K = 0)).resolve_right hK0
  have e2 : g 2 = 0 := (mul_eq_zero.1 (by linarith : g 2 * K = 0)).resolve_right hK0
  intro i
  fin_cases i <;> assumption

/-- The basis of `K H`. -/
def hBasis (K : ℝ) (hK : 0 < K) : Module.Basis (Fin 4) ℝ E4 :=
  basisOfLinearIndependentOfCardEqFinrank (hVec_independent K hK) (by simp)

theorem hBasis_apply (K : ℝ) (hK : 0 < K) (i : Fin 4) : hBasis K hK i = K • Φ (Pi.single i 1) := by
  rw [hBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

theorem per_hBasis (K : ℝ) (hK : 0 < K) (n : Fin 4 → ℤ) : per (hBasis K hK) n = K • Φ n := by
  ext j
  simp only [per, hBasis_apply]
  fin_cases j <;> simp [Fin.sum_univ_four, Φ_apply, Pi.single_apply] <;> ring

theorem per_one (n : Fin 4 → ℤ) : per (hBasis 1 one_pos) n = Φ n := by rw [per_hBasis, one_smul]

theorem mem_H_iff_per (x : E4) : x ∈ H ↔ ∃ n, x = per (hBasis 1 one_pos) n := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := Φ_surj hx
    exact ⟨n, by rw [per_one, hn]⟩
  · rintro ⟨n, rfl⟩
    rw [per_one]
    exact Φ_mem n

/-- `K H` is periodic with one point in the cell. -/
theorem scaledH_periodic (K : ℝ) (hK : 0 < K) : IsPeriodicWith ((fun x : E4 => K • x) '' H) (hBasis K hK) {0} where
  nonempty := Finset.singleton_nonempty 0
  distinct := by
    intro a ha a' ha' _
    rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 ha']
  eq := by
    ext x
    simp only [Finset.mem_singleton, exists_eq_left, sub_zero, Set.mem_setOf_eq, mem_span_iff_per, per_hBasis]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨n, hn⟩ := Φ_surj hv
      exact ⟨n, by rw [hn]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨Φ n, Φ_mem n, rfl⟩

theorem H_periodic : IsPeriodicWith H (hBasis 1 one_pos) {0} := by
  have h := scaledH_periodic 1 one_pos
  simpa using h

/-- The cell of `K H` has volume `8 K⁴`. -/
theorem cellVol_hBasis (K : ℝ) (hK : 0 < K) : cellVol (hBasis K hK) = 8 * K ^ 4 := by
  have h1 := (density_periodic _ (scaledH_periodic K hK)).liminf_eq
  have h2 := (density_scaled_H K hK).1
  rw [lowerDensity] at h2
  have hV := cellVol_pos (hBasis K hK)
  rw [h2, Finset.card_singleton, Nat.cast_one, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity), div_eq_div_iff (by positivity) hV.ne'] at h1
  linarith

/-! ## Lattice sums -/

/-- The sum `∑ W ‖t - z‖` over the points `t ≠ z` of the lattice `K H`. -/
def latSum (W : ℝ → ℝ) (K : ℝ) (hK : 0 < K) (z : E4) : ℝ := ∑' d, latTerm (hBasis K hK) W z d

theorem latSum_neg (W : ℝ → ℝ) (K : ℝ) (hK : 0 < K) (z : E4) : latSum W K hK (-z) = latSum W K hK z := by
  rw [latSum, latSum, ← (Equiv.neg (Fin 4 → ℤ)).tsum_eq]
  refine tsum_congr fun d => ?_
  have h1 : per (hBasis K hK) (-d) = -per (hBasis K hK) d := by
    have := per_sub (hBasis K hK) 0 d
    have h0 : per (hBasis K hK) 0 = 0 := by simp [per]
    rwa [zero_sub, h0, zero_sub] at this
  simp only [Equiv.neg_apply, latTerm, h1, neg_inj]
  rw [show -per (hBasis K hK) d - -z = -(per (hBasis K hK) d - z) by abel, norm_neg]

theorem latSum_H (W : ℝ → ℝ) {z : E4} (hz : z ∈ H) : latSum W 1 one_pos z = ∑' v : Hnz, W ‖(v : E4)‖ := by
  obtain ⟨n, rfl⟩ := (mem_H_iff_per z).1 hz
  let φ : (Fin 4 → ℤ) → E4 := fun d => per (hBasis 1 one_pos) d
  have hφ : Function.Injective φ := per_injective _
  have h1 : ∑' v : Hnz, W ‖(v : E4)‖ = ∑' y, Set.indicator Hnz (fun y => W ‖y‖) y := tsum_subtype Hnz fun y => W ‖y‖
  have hsupp : Function.support (Set.indicator Hnz fun y => W ‖y‖) ⊆ Set.range φ := by
    intro y hy
    obtain ⟨m, hm⟩ := (mem_H_iff_per y).1 (Set.mem_of_indicator_ne_zero hy).1
    exact ⟨m, hm.symm⟩
  rw [h1, ← hφ.tsum_eq hsupp, latSum, ← (Equiv.addRight n).tsum_eq]
  refine tsum_congr fun d => ?_
  rw [Equiv.coe_addRight, latTerm, per_add]
  by_cases h : per (hBasis 1 one_pos) d = 0
  · rw [if_pos (by rw [h, zero_add]), Set.indicator_of_notMem]
    exact fun h' => h'.2 h
  · rw [if_neg (by simpa using h), Set.indicator_of_mem (s := Hnz) (a := φ d) ⟨(mem_H_iff_per _).2 ⟨d, rfl⟩, h⟩, add_sub_cancel_right]

/-- Representatives of `H / K H`. -/
def repBox (K : ℕ) (M : ℕ) : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Finset.Ico (-(M : ℤ)) (K - M)

theorem mem_repBox {K M : ℕ} {n : Fin 4 → ℤ} : n ∈ repBox K M ↔ ∀ i, -(M : ℤ) ≤ n i ∧ n i < K - M := by
  simp only [repBox, Fintype.mem_piFinset, Finset.mem_Ico]

theorem card_repBox (K M : ℕ) : (repBox K M).card = K ^ 4 := by
  rw [repBox, Fintype.card_piFinset]
  simp only [Int.card_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

theorem rep_unique {K M : ℕ} {n n' d : Fin 4 → ℤ} (hn : n ∈ repBox K M) (hn' : n' ∈ repBox K M) (h : n - n' = (K : ℤ) • d) : n = n' := by
  funext i
  have h1 := mem_repBox.1 hn i
  have h2 := mem_repBox.1 hn' i
  have h3 := congrFun h i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h3
  have hd : d i = 0 := by
    by_contra hne
    have hK : (0 : ℤ) < K := by omega
    rcases lt_or_gt_of_ne hne with h4 | h4
    · nlinarith
    · nlinarith
  rw [hd, mul_zero] at h3
  omega

theorem rep_bijective {K M : ℕ} (hK : 0 < K) :
    Function.Bijective fun x : repBox K M × (Fin 4 → ℤ) => (x.1 : Fin 4 → ℤ) - (K : ℤ) • x.2 := by
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  constructor
  · rintro ⟨n, d⟩ ⟨n', d'⟩ h
    change (n : Fin 4 → ℤ) - (K : ℤ) • d = (n' : Fin 4 → ℤ) - (K : ℤ) • d' at h
    have h1 : (n : Fin 4 → ℤ) - n' = (K : ℤ) • (d - d') := by
      rw [smul_sub, sub_eq_sub_iff_add_eq_add]
      rw [sub_eq_sub_iff_add_eq_add] at h
      rw [h, add_comm]
    have h2 := rep_unique n.2 n'.2 h1
    have h3 : n = n' := Subtype.ext h2
    subst h3
    have h4 : (K : ℤ) • d = (K : ℤ) • d' := sub_right_injective h
    have h5 : d = d' := by
      funext i
      have := congrFun h4 i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact mul_left_cancel₀ hK'.ne' this
    rw [h5]
  · intro h
    refine ⟨(⟨fun i => (h i + M) % K - M, mem_repBox.2 fun i => ?_⟩, fun i => -((h i + M) / K)), ?_⟩
    · have h1 := Int.emod_nonneg (h i + M) hK'.ne'
      have h2 := Int.emod_lt_of_pos (h i + M) hK'
      constructor <;> linarith
    · funext i
      have h1 := Int.emod_add_mul_ediv (h i + M) K
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith

/-- A term of a sublattice sum is a term of the full sum. -/
theorem latTerm_fold (W : ℝ → ℝ) (K : ℕ) (hK' : (0 : ℝ) < K) (z : E4) (n d : Fin 4 → ℤ) :
    latTerm (hBasis K hK') W (per (hBasis 1 one_pos) n - z) d = latTerm (hBasis 1 one_pos) W z (n - (K : ℤ) • d) := by
  have h1 : per (hBasis 1 one_pos) (n - (K : ℤ) • d) = per (hBasis 1 one_pos) n - per (hBasis K hK') d := by
    rw [per_sub, per_hBasis K hK', per_one, per_one]
    congr 1
    ext i
    simp [Φ_apply]
    ring
  rw [latTerm, latTerm, h1]
  generalize per (hBasis K hK') d = x
  generalize per (hBasis 1 one_pos) n = y
  have h2 : x = y - z ↔ y - x = z := by
    constructor
    · intro h; rw [h]; abel
    · intro h; rw [← h]; abel
  rw [show x - (y - z) = -(y - x - z) by abel, norm_neg]
  simp only [h2]

theorem fold_tsum (u : (Fin 4 → ℤ) → ℝ) (hus : Summable u) (K M : ℕ) (hK : 0 < K) :
    ∑ n ∈ repBox K M, ∑' d : Fin 4 → ℤ, u (n - (K : ℤ) • d) = ∑' h, u h := by
  have hbij := rep_bijective (K := K) (M := M) hK
  have h1 : ∑' x : repBox K M × (Fin 4 → ℤ), u ((x.1 : Fin 4 → ℤ) - (K : ℤ) • x.2) = ∑' h, u h := (Equiv.ofBijective _ hbij).tsum_eq u
  have h2 : Summable fun x : repBox K M × (Fin 4 → ℤ) => u ((x.1 : Fin 4 → ℤ) - (K : ℤ) • x.2) := (Equiv.ofBijective _ hbij).summable_iff.2 hus
  have hinj : ∀ n : Fin 4 → ℤ, Function.Injective fun d : Fin 4 → ℤ => n - (K : ℤ) • d := by
    intro n d d' h
    have h4 : (K : ℤ) • d = (K : ℤ) • d' := sub_right_injective h
    funext i
    have := congrFun h4 i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (by exact_mod_cast hK.ne' : (K : ℤ) ≠ 0) this
  rw [h2.tsum_prod' fun n => hus.comp_injective (hinj n), tsum_fintype] at h1
  rw [← h1]
  exact (Finset.sum_coe_sort (repBox K M) fun n => ∑' d : Fin 4 → ℤ, u (n - (K : ℤ) • d)).symm

/-- The sublattice sums add up to the full sum. -/
theorem latSum_fold {W : ℝ → ℝ} (hd : LatticeDecay W) (K M : ℕ) (hK : 0 < K) (hK' : (0 : ℝ) < K) (z : E4) :
    ∑ n ∈ repBox K M, latSum W K hK' (per (hBasis 1 one_pos) n - z) = latSum W 1 one_pos z := by
  have h := fold_tsum _ (summable_abs_iff.1 (latTerm_summable (hBasis 1 one_pos) hd z)) K M hK
  rw [latSum, ← h]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [latSum]
  exact tsum_congr fun d => latTerm_fold W K hK' z n d

/-! ## Large sublattices -/

/-- The interaction of two points, zero for equal points. -/
def pairTerm (W : ℝ → ℝ) (z : E4) : ℝ := if z = 0 then 0 else W ‖z‖

theorem latSum_limit {W : ℝ → ℝ} (hd : LatticeDecay W) (z : E4) :
    Tendsto (fun k : ℕ => latSum W ((k + 1 : ℕ) : ℝ) (by positivity) z) atTop (nhds (pairTerm W z)) := by
  obtain ⟨m, hanti, hWm, -, hsum⟩ := hd
  have hm0 : ∀ r, 0 < r → 0 ≤ m r := by
    intro r hr
    have h1 : m (max r 2) ≤ m r := hanti hr (lt_of_lt_of_le hr (le_max_left _ _)) (le_max_left _ _)
    exact ((abs_nonneg _).trans (hWm _ (le_max_right _ _))).trans h1
  -- the majorant tends to zero
  have hmlim : Tendsto m atTop (nhds 0) := by
    haveI : Infinite Hnz := by
      refine Infinite.of_injective (fun k : ℕ => (⟨axisVec 0 (k + 1), axisVec_mem 0 _, fun h => ?_⟩ : Hnz)) fun a b h => ?_
      · have h1 := axisVec_norm 0 ((k : ℤ) + 1)
        rw [h, norm_zero] at h1
        push_cast at h1
        have : (0 : ℝ) < |(k : ℝ) + 1| := by positivity
        linarith
      · have h1 := congrArg (fun x : Hnz => ((x : E4) 0 : ℝ)) h
        simp [axisVec_apply] at h1
        exact h1
    refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
    · filter_upwards [Filter.eventually_gt_atTop 0] with r hr
      exact hx.trans_le (hm0 r hr)
    · obtain ⟨v, hv⟩ := ((hsum.tendsto_cofinite_zero).eventually (gt_mem_nhds hx)).exists
      have hv0 : 0 < ‖(v : E4)‖ / 4 := by have := norm_pos_iff.2 v.2.2; positivity
      filter_upwards [Filter.eventually_ge_atTop (‖(v : E4)‖ / 4)] with r hr
      exact (hanti (Set.mem_Ioi.2 hv0) (Set.mem_Ioi.2 (hv0.trans_le hr)) hr).trans_lt hv
  have hΦ2 : ∀ d : Fin 4 → ℤ, d ≠ 0 → Φ d ≠ 0 ∧ 2 ≤ ‖Φ d‖ := by
    intro d hd0
    have h1 : Φ d ≠ 0 := by
      intro h
      refine hd0 (per_injective (hBasis 1 one_pos) ?_)
      rw [per_one, h, per_one]
      ext i
      simp [Φ_apply]
    exact ⟨h1, sec1_1_H_norms_proof.1 _ (Φ_mem d) h1⟩
  set g : (Fin 4 → ℤ) → ℝ := fun d => if d = 0 then |pairTerm W z| else m (‖Φ d‖ / 4) with hg
  have hgs : Summable g := by
    let j : {d : Fin 4 → ℤ // d ≠ 0} → Hnz := fun d => ⟨Φ d, Φ_mem _, (hΦ2 d d.2).1⟩
    have hj : Function.Injective j := by
      intro a c h
      have h1 : Φ (a : Fin 4 → ℤ) = Φ c := congrArg (fun x : Hnz => (x : E4)) h
      refine Subtype.ext (per_injective (hBasis 1 one_pos) ?_)
      rw [per_one, per_one, h1]
    have h1 := hsum.comp_injective hj
    have h2 : Summable fun d : {d : Fin 4 → ℤ // d ≠ 0} => g d := by
      refine h1.congr fun d => ?_
      simp only [hg, if_neg d.2, Function.comp_apply, j]
    have h3 : Summable (Set.indicator {d : Fin 4 → ℤ | d ≠ 0} g) := summable_subtype_iff_indicator.1 h2
    refine (h3.add (summable_of_ne_finset_zero (s := {0}) (f := fun d => if d = 0 then g 0 else 0) fun d hd => ?_)).congr fun d => ?_
    · simp at hd
      simp [hd]
    · by_cases h : d = 0
      · subst h
        simp
      · simp [h]
  have hterm0 : ∀ (K : ℝ) (hK : 0 < K), latTerm (hBasis K hK) W z 0 = pairTerm W z := by
    intro K hK
    have h0 : per (hBasis K hK) 0 = 0 := by simp [per]
    rw [latTerm, pairTerm, h0, zero_sub, norm_neg]
    simp only [eq_comm]
  have hfar : ∀ (K : ℝ) (hK : 0 < K), 2 ≤ K → ‖z‖ ≤ K → ∀ d : Fin 4 → ℤ, d ≠ 0 → |latTerm (hBasis K hK) W z d| ≤ m (K * ‖Φ d‖ / 4) := by
    intro K hK hK2 hzK d hd0
    obtain ⟨-, h2⟩ := hΦ2 d hd0
    have h3 : ‖per (hBasis K hK) d‖ = K * ‖Φ d‖ := by rw [per_hBasis, norm_smul, Real.norm_of_nonneg hK.le]
    have h4 : K * ‖Φ d‖ - ‖z‖ ≤ ‖per (hBasis K hK) d - z‖ := by rw [← h3]; exact norm_sub_norm_le _ _
    have h5 : 2 * K ≤ K * ‖Φ d‖ := by nlinarith
    have hne : per (hBasis K hK) d ≠ z := by
      intro h
      rw [h, sub_self, norm_zero] at h4
      linarith
    rw [latTerm, if_neg hne]
    exact (hWm _ (by linarith)).trans (hanti (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by linarith)) (by linarith))
  have hlim0 : ∑' d : Fin 4 → ℤ, (if d = 0 then pairTerm W z else 0 : ℝ) = pairTerm W z := by
    rw [tsum_eq_single (0 : Fin 4 → ℤ) fun d hd0 => if_neg hd0]
    simp
  rw [← hlim0]
  simp only [latSum]
  refine tendsto_tsum_of_dominated_convergence hgs (fun d => ?_) ?_
  · by_cases h : d = 0
    · subst h
      simp only [hterm0, if_true]
      exact tendsto_const_nhds
    · simp only [if_neg h]
      have h1 : Tendsto (fun k : ℕ => m (((k + 1 : ℕ) : ℝ) * ‖Φ d‖ / 4)) atTop (nhds 0) := by
        refine hmlim.comp ?_
        have h2 : 0 < ‖Φ d‖ / 4 := by linarith [(hΦ2 d h).2]
        have h3 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop := (tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
        refine (h3.atTop_mul_const h2).congr fun k => ?_
        ring
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [Filter.eventually_ge_atTop (⌈‖z‖⌉₊ + 2)] with k hk
      have hk1 : ((⌈‖z‖⌉₊ + 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      have hk2 := Nat.le_ceil ‖z‖
      push_cast at hk1
      exact hfar _ (by positivity) (by push_cast; linarith [norm_nonneg z]) (by push_cast; linarith) d h
  · filter_upwards [Filter.eventually_ge_atTop (⌈‖z‖⌉₊ + 2)] with k hk d
    have hk1 : ((⌈‖z‖⌉₊ + 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    have hk2 := Nat.le_ceil ‖z‖
    push_cast at hk1
    by_cases h : d = 0
    · subst h
      rw [hterm0]
      simp [hg]
    · refine (hfar _ (by positivity) (by push_cast; linarith [norm_nonneg z]) (by push_cast; linarith) d h).trans ?_
      simp only [hg, if_neg h]
      have h2 := (hΦ2 d h).2
      refine hanti (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
      have h3 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [norm_nonneg z]
      have h4 : ‖Φ d‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖Φ d‖ := le_mul_of_one_le_left (norm_nonneg _) h3
      linarith

end D4Crystallization
