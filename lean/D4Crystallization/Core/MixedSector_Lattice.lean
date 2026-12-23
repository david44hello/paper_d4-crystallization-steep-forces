-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.MixedSector_Slab
public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.Shells

/-!
# Endpoints near deep holes of the lattice
-/

@[expose] public section
noncomputable section
namespace D4Crystallization.MixedSector

open Real MeasureTheory Filter Metric
open scoped ENNReal Classical InnerProductSpace
open _root_.D4.Cell

/-- The vector with integer coordinates `v`. -/
def toE (v : Fin 4 → ℤ) : E4 := WithLp.toLp 2 fun i => (v i : ℝ)

/-- The deep holes next to the origin. -/
def holes : Finset (Fin 4 → ℤ) := (Fintype.piFinset fun _ => Finset.Icc (-2) 2).filter fun v => ∑ i, v i ^ 2 = 2

lemma mem_holes {v : Fin 4 → ℤ} (h : ∑ i, v i ^ 2 = 2) : v ∈ holes := by
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, h⟩
  have := Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  simp only [h] at this
  rw [Finset.mem_Icc]
  constructor <;> nlinarith

lemma toE_norm_sq (v : Fin 4 → ℤ) : ‖toE v‖ ^ 2 = ((∑ i, v i ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [toE]

lemma toE_sub (v w : Fin 4 → ℤ) : toE v - toE w = toE (v - w) := by
  ext i; simp [toE]

/-- Every vector of `H` has integer coordinates. -/
lemma H_int {x : E4} (hx : x ∈ H) : ∃ w, x = toE w := by
  rcases hx with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact ⟨fun i => 2 * z i, by ext i; rw [hz i]; simp [toE]⟩
  · exact ⟨fun i => 1 + 2 * z i, by ext i; rw [hz i]; simp [toE]⟩

/-- The real inequality behind the position of the deep holes. -/
lemma hole_real {a b c e ε : ℝ} (he : 0 ≤ e) (hec : e ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 50)
    (ha : a ≤ 1 + ε) (hs : a + b + c + e ≤ 2 + ε) (hq : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = 2) :
    |a - 1| + |b - 1| + c + e ≤ 17 * ε := by
  have h1 : 2 ≤ a ^ 2 + b * (2 + ε - a) := by nlinarith
  have h2 : 7 / 10 ≤ a := by nlinarith
  have h3 : 1 - 4 * ε ≤ b := by
    by_contra! hn
    have h4 : 0 < 2 + ε - a := by linarith
    have h5 := mul_lt_mul_of_pos_right hn h4
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr ha), mul_nonneg hε (sub_nonneg.mpr h2)]
  have h6 : |a - 1| ≤ 4 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
  have h7 : |b - 1| ≤ 4 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

def sgn (t : ℝ) : ℤ := if 0 ≤ t then 1 else -1

lemma sgn_sq (t : ℝ) : sgn t ^ 2 = 1 := by unfold sgn; split <;> norm_num

lemma sgn_mul (t : ℝ) : (sgn t : ℝ) * t = |t| := by
  unfold sgn
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (not_le.mp h)]

lemma sub_sgn (t : ℝ) : |t - sgn t| = |(|t|) - 1| := by
  unfold sgn
  split_ifs with h
  · simp [abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp h), ← abs_neg]; congr 1; push_cast; ring

/-- Points at distance `√2` from the origin that are not nearer to a root are close to a deep hole. -/
lemma near_hole {z : E4} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 50) (hz : ‖z‖ ^ 2 = 2) (h1 : ∀ i, |z i| ≤ 1 + ε)
    (h2 : ∑ i, |z i| ≤ 2 + ε) : ∃ v ∈ holes, ‖z - toE v‖ ≤ 17 * ε := by
  let f : Fin 4 → ℝ := fun i => |z i|
  let σ := Tuple.sort f
  have hm : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hq : ∑ i, f (σ i) ^ 2 = 2 := by
    rw [Equiv.sum_comp σ (fun i => f i ^ 2), ← hz, EuclideanSpace.real_norm_sq_eq]
    simp [f]
  have hs : ∑ i, f (σ i) ≤ 2 + ε := by rw [Equiv.sum_comp σ f]; exact h2
  rw [Fin.sum_univ_four] at hq hs
  have key : |f (σ 3) - 1| + |f (σ 2) - 1| + f (σ 1) + f (σ 0) ≤ 17 * ε := hole_real (a := f (σ 3)) (b := f (σ 2))
    (c := f (σ 1)) (e := f (σ 0)) (abs_nonneg (z (σ 0))) (hm (show (0 : Fin 4) ≤ 1 by decide)) (hm (show (1 : Fin 4) ≤ 2 by decide))
    (hm (show (2 : Fin 4) ≤ 3 by decide)) hε hε' (h1 (σ 3)) (by linarith) (by linarith)
  let v : Fin 4 → ℤ := fun i => if i = σ 3 ∨ i = σ 2 then sgn (z i) else 0
  have v0 : v (σ 0) = 0 := by simp [v]
  have v1 : v (σ 1) = 0 := by simp [v]
  have v2 : v (σ 2) = sgn (z (σ 2)) := by simp [v]
  have v3 : v (σ 3) = sgn (z (σ 3)) := by simp [v]
  refine ⟨v, mem_holes ?_, ?_⟩
  · rw [← Equiv.sum_comp σ, Fin.sum_univ_four, v0, v1, v2, v3, sgn_sq, sgn_sq]
    norm_num
  · refine (norm_le_sum_inner (EuclideanSpace.basisFun (Fin 4) ℝ) _).trans ?_
    rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.sub_apply,
      toE, v0, v1, v2, v3, Int.cast_zero, sub_zero, sub_sgn]
    simp only [f] at key
    linarith

lemma inner_toLp (z : E4) (f : Fin 4 → ℝ) : ⟪z, WithLp.toLp 2 f⟫_ℝ = ∑ i, f i * z i := by
  simp [PiLp.inner_apply]

/-- The bounds on the coordinates that follow from the roots. -/
lemma root_bounds {z : E4} {δ : ℝ} (h : ∀ r ∈ R, ⟪z, r⟫_ℝ ≤ 2 + δ) :
    (∀ i, |z i| ≤ 1 + δ / 2) ∧ ∑ i, |z i| ≤ 2 + δ := by
  constructor
  · intro i
    have hr : WithLp.toLp 2 (fun j => if j = i then 2 * (sgn (z i) : ℝ) else 0) ∈ R := by
      rw [eq_1_3_root_shell_proof.1]
      refine Or.inl ⟨i, sgn (z i), ?_, rfl⟩
      unfold sgn
      split <;> simp
    have := h _ hr
    rw [inner_toLp] at this
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [mul_assoc, sgn_mul] at this
    linarith
  · have hr : WithLp.toLp 2 (fun j => (sgn (z j) : ℝ)) ∈ R := by
      rw [eq_1_3_root_shell_proof.1]
      refine Or.inr fun i => ?_
      simp only [sgn]
      split <;> simp
    have := h _ hr
    rw [inner_toLp] at this
    simpa only [sgn_mul] using this

/-! ## Partners -/

/-- The configuration near `p` is within `h` of the rotated lattice. -/
def Patch (Y : Finset E4) (p : E4) (O : E4 ≃ₗᵢ[ℝ] E4) (h : ℝ) : Prop :=
  (∀ v ∈ H, ‖v‖ ≤ 6 → ∃ q ∈ Y, ‖q - p - O v‖ ≤ h) ∧ ∀ q ∈ Y, ‖q - p‖ ≤ 59 / 10 → ∃ v ∈ H, ‖q - p - O v‖ ≤ h

variable {Y S : Finset E4} {p : E4} {O : E4 ≃ₗᵢ[ℝ] E4} {h : ℝ}

/-- Visible endpoints are near rotated deep holes. -/
lemma visible_hole (hP : Patch Y p O h) (h0 : 0 ≤ h) (h1 : h ≤ 1 / 100) (hp : p ∈ S) {z : E4} (hz : z ∈ visible Y S) :
    ∃ v ∈ holes, ‖z - (p + O (toE v))‖ ≤ 34 * h := by
  have h2 := sqrt_two_bounds
  have h2' := sqrt_two_mul
  let y : E4 := O.symm (z - p)
  have hy : O y = z - p := O.apply_symm_apply _
  have hn : ‖y‖ = √2 := by
    rw [← O.norm_map, hy, ← dist_eq_norm]; exact hz.1 p hp
  have hn2 : ‖y‖ ^ 2 = 2 := by rw [hn, sq, h2']
  have hr : ∀ r ∈ R, ⟪y, r⟫_ℝ ≤ 2 + 2 * h := by
    intro r hr
    obtain ⟨q, hq, hqr⟩ := hP.1 r hr.1 (by rw [hr.2]; norm_num)
    have k1 : √2 ≤ ‖z - q‖ := by rw [← dist_eq_norm]; exact hz.2 q hq
    have k2 : √2 - h ≤ ‖y - r‖ := by
      rw [← O.norm_map, map_sub, hy]
      have : z - q = (z - p - O r) - (q - p - O r) := by abel
      rw [this] at k1
      linarith [norm_sub_le (z - p - O r) (q - p - O r)]
    have k3 := norm_sub_sq_real y r
    rw [hn2, hr.2] at k3
    nlinarith [norm_nonneg (y - r)]
  obtain ⟨b1, b2⟩ := root_bounds hr
  obtain ⟨v, hv, hd⟩ := near_hole (ε := 2 * h) (by linarith) (by linarith) hn2 (fun i => (b1 i).trans (by linarith)) b2
  refine ⟨v, hv, ?_⟩
  have : z - (p + O (toE v)) = O (y - toE v) := by rw [map_sub, hy]; abel
  rw [this, O.norm_map]
  linarith

/-- From partners in `H` at distance `√2` from a point one gets a frame. -/
lemma frame_of_partner (hS : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 2 ≤ ‖s - t‖) (h1 : h ≤ 1 / 100) {q : E4 → E4}
    (hq : ∀ s ∈ S, q s ∈ H) (hd : ∀ s ∈ S, ‖s - p - O (q s)‖ ≤ h) {v : E4} (hv : ∀ s ∈ S, ‖q s - v‖ ^ 2 = 2) :
    Frame S (p + O v) (fun s => O (q s - v)) h := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs t ht hst => ?_⟩
  · have : s - (p + O v) - O (q s - v) = s - p - O (q s) := by rw [map_sub]; abel
    rw [this]; exact hd s hs
  · rw [O.norm_map, hv s hs]
  · obtain ⟨k, hk⟩ := sec1_1_H_norms_proof.2.1 _ (sec1_1_H_lattice_covolume_proof.2.1 _ (hq s hs) _ (hq t ht))
    have e1 : q s - q t = (q s - v) - (q t - v) := by abel
    have e2 := norm_sub_sq_real (q s - v) (q t - v)
    rw [← e1, hk, hv s hs, hv t ht] at e2
    have hne : k ≠ 0 := by
      rintro rfl
      have h3 : ‖q s - q t‖ = 0 := by
        have : ‖q s - q t‖ ^ 2 = 0 := by rw [hk]; simp
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      have h4 : s - t = (s - p - O (q s)) - (t - p - O (q t)) + O (q s - q t) := by rw [map_sub]; abel
      have h5 := hS s hs t ht hst
      rw [h4] at h5
      have h6 := norm_add_le ((s - p - O (q s)) - (t - p - O (q t))) (O (q s - q t))
      rw [O.norm_map, h3] at h6
      linarith [norm_sub_le (s - p - O (q s)) (t - p - O (q t)), hd s hs, hd t ht]
    have hns : ‖(q s - v) + (q t - v)‖ ^ 2 = 8 - 4 * k := by
      rw [norm_add_sq_real, hv s hs, hv t ht]; linarith
    have hk2 : k ≤ 2 := by
      have h7 : (0 : ℝ) ≤ 8 - 4 * k := by rw [← hns]; positivity
      have h8 : (k : ℝ) ≤ 2 := by linarith
      exact_mod_cast h8
    have hk' : k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl
    · left
      rw [O.inner_map_map]
      push_cast at e2
      linarith
    · right
      have h9 : ‖(q s - v) + (q t - v)‖ = 0 := by
        have : ‖(q s - v) + (q t - v)‖ ^ 2 = 0 := by rw [hns]; norm_num
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      have h10 := norm_eq_zero.mp h9
      rw [← map_neg]
      congr 1
      exact (neg_eq_of_add_eq_zero_right h10).symm

/-- Partners of the points of a label. -/
lemma exists_partner (hP : Patch Y p O h) (hS : S ⊆ Y) {x : E4} {r : ℝ} (hr : r ≤ √2) (hx : ∀ s ∈ S, dist x s = r)
    (hp : p ∈ S) : ∃ q : E4 → E4, (∀ s ∈ S, q s ∈ H) ∧ ∀ s ∈ S, ‖s - p - O (q s)‖ ≤ h := by
  have key : ∀ s ∈ S, ∃ v ∈ H, ‖s - p - O v‖ ≤ h := by
    intro s hs
    refine hP.2 s (hS hs) ?_
    have := dist_triangle s x p
    rw [dist_comm s x, hx s hs, hx p hp, dist_eq_norm] at this
    linarith [sqrt_two_bounds.2]
  choose! q hq hd using key
  exact ⟨q, hq, hd⟩

/-- A visible endpoint near a deep hole gives a frame. -/
lemma visible_frame (hY : IsPacking (Y : Set E4)) (hP : Patch Y p O h) (h0 : 0 ≤ h) (h1 : h ≤ 1 / 200)
    (hS : S ⊆ Y) (hp : p ∈ S) {z : E4} (hz : z ∈ visible Y S) {v : Fin 4 → ℤ}
    (hd : ‖z - (p + O (toE v))‖ ≤ 34 * h) : ∃ a, Frame S (p + O (toE v)) a h := by
  have h2 := sqrt_two_bounds
  obtain ⟨q, hq, hqd⟩ := exists_partner hP hS le_rfl hz.1 hp
  refine ⟨_, frame_of_partner (fun s hs t ht hst => ?_) (by linarith) hq hqd (v := toE v) fun s hs => ?_⟩
  · rw [← dist_eq_norm]; exact hY (hS hs) (hS ht) hst
  · obtain ⟨w, hw⟩ := H_int (hq s hs)
    have k0 := hz.1 s hs
    rw [dist_eq_norm] at k0
    have e : O (q s - toE v) = (z - (p + O (toE v))) - (s - p - O (q s)) - (z - s) := by rw [map_sub]; abel
    have e' : z - s = (z - (p + O (toE v))) - (s - p - O (q s)) - O (q s - toE v) := by rw [map_sub]; abel
    have k1 : ‖q s - toE v‖ ≤ 35 * h + √2 := by
      rw [← O.norm_map, e]
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_sub_le (z - (p + O (toE v))) (s - p - O (q s)), hqd s hs]
    have k2 : √2 ≤ 35 * h + ‖q s - toE v‖ := by
      rw [← O.norm_map (q s - toE v), ← k0]
      nth_rewrite 1 [e']
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_sub_le (z - (p + O (toE v))) (s - p - O (q s)), hqd s hs]
    rw [hw, toE_sub] at k1 k2 ⊢
    have k3 := toE_norm_sq (w - v)
    have k4 : (1 : ℝ) < ((∑ i, (w - v) i ^ 2 : ℤ) : ℝ) := by rw [← k3]; nlinarith [norm_nonneg (toE (w - v))]
    have k5 : ((∑ i, (w - v) i ^ 2 : ℤ) : ℝ) < 3 := by rw [← k3]; nlinarith [norm_nonneg (toE (w - v))]
    have k6 : (1 : ℤ) < ∑ i, (w - v) i ^ 2 := by exact_mod_cast k4
    have k7 : ∑ i, (w - v) i ^ 2 < (3 : ℤ) := by exact_mod_cast k5
    have k8 : ∑ i, (w - v) i ^ 2 = (2 : ℤ) := by omega
    rw [k3, k8]; norm_num

/-! ## Labels with five points -/

/-- There is no regular simplex of edge `2` with five vertices in the lattice. -/
lemma no_regular_five (q : Fin 5 → E4) (hq : ∀ i, q i ∈ H) (hd : ∀ i j, i ≠ j → ‖q i - q j‖ ^ 2 = 4) : False := by
  choose w hw using fun i => H_int (hq i)
  let M : Matrix (Fin 4) (Fin 4) ℤ := fun i => w i.succ - w 0
  have e : ∀ i j : Fin 4, (∑ k, M i k * M j k : ℤ) = if i = j then 4 else 2 := by
    intro i j
    have k1 : ⟪q i.succ - q 0, q j.succ - q 0⟫_ℝ = if i = j then 4 else 2 := by
      have a1 := hd i.succ 0 (Fin.succ_ne_zero i)
      have a2 := hd j.succ 0 (Fin.succ_ne_zero j)
      split_ifs with hij
      · subst hij; rw [real_inner_self_eq_norm_sq, a1]
      · have a3 := hd i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
        have a4 := norm_sub_sq_real (q i.succ - q 0) (q j.succ - q 0)
        rw [sub_sub_sub_cancel_right] at a4
        linarith
    have k2 : ⟪q i.succ - q 0, q j.succ - q 0⟫_ℝ = ((∑ k, M i k * M j k : ℤ) : ℝ) := by
      rw [hw, hw, hw, toE_sub, toE_sub]
      nth_rewrite 2 [toE]
      rw [inner_toLp]
      push_cast
      exact Finset.sum_congr rfl fun k _ => by simp [toE, M, mul_comm]
    rw [k2] at k1
    split_ifs at k1 ⊢ <;> exact_mod_cast k1
  have hM : M * M.transpose = Matrix.of fun i j => if i = j then (4 : ℤ) else 2 := by
    ext i j
    rw [Matrix.mul_apply]
    exact e i j
  have hdet : M.det * M.det = 80 := by
    have := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_transpose] at this
    rw [this]
    decide +kernel
  have b1 : M.det ≤ 8 := by nlinarith
  have b2 : -8 ≤ M.det := by nlinarith
  generalize M.det = d at hdet b1 b2
  interval_cases d <;> omega

end D4Crystallization.MixedSector
