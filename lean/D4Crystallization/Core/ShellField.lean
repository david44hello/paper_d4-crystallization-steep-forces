-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Core.ShellTools
public import D4Crystallization.Core.QuadraticForm
public import D4Crystallization.Core.RootGroup

/-!
# Fields of frames and the parallelogram law for their distance sums
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-- `O` assigns to every point a linear isometry such that around the points `p` of `A` the set `Z` is the lattice
`p + O_p H` up to the error `δ p` in the ball of radius `4 l`, and the isometries at the points found there agree with `O_p` up to
the root group. -/
structure FrameField (Z A : Finset E4) (O : E4 → (E4 ≃ₗᵢ[ℝ] E4)) (l : ℝ) (δ : E4 → ℝ) : Prop where
  two_le : 2 ≤ l
  subset : A ⊆ Z
  sep : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 9 / 5 ≤ ‖y - x‖
  nonneg : ∀ p ∈ A, 0 ≤ δ p
  small : ∀ p ∈ A, δ p ≤ 1 / (100 * l)
  locate : ∀ p ∈ A, ∀ v ∈ H, ‖v‖ ≤ 4 * l → ∃ z ∈ Z, ‖z - p - O p v‖ ≤ δ p ∧
    ∃ g : rootGroup, ∀ w : E4, ‖O z ((g : E4 ≃ₗᵢ[ℝ] E4) w) - O p w‖ ≤ δ p / l * ‖w‖

/-- The point of `Z` near `p + O_p v`, or `p` if there is none. -/
def loc (Z : Finset E4) (O : E4 → (E4 ≃ₗᵢ[ℝ] E4)) (p v : E4) : E4 :=
  if h : ∃ z ∈ Z, ‖z - p - O p v‖ ≤ 1 / 100 then h.choose else p

namespace FrameField

variable {Z A : Finset E4} {O : E4 → (E4 ≃ₗᵢ[ℝ] E4)} {l : ℝ} {δ : E4 → ℝ}

theorem l_pos (F : FrameField Z A O l δ) : 0 < l := by linarith [F.two_le]

theorem small' (F : FrameField Z A O l δ) {p : E4} (hp : p ∈ A) : δ p ≤ 1 / 200 := by
  refine (F.small p hp).trans ?_
  have := F.two_le
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem small_mul (F : FrameField Z A O l δ) {p : E4} (hp : p ∈ A) : δ p * l ≤ 1 / 100 := by
  have h := F.small p hp
  have hl := F.l_pos
  calc δ p * l ≤ 1 / (100 * l) * l := by gcongr
    _ = 1 / 100 := by field_simp

/-- A point of `Z` near `p + O_p v` is the point `loc`. -/
theorem loc_eq (F : FrameField Z A O l δ) {p v z : E4} (hz : z ∈ Z) (hd : ‖z - p - O p v‖ ≤ 1 / 2)
    (hex : ∃ z' ∈ Z, ‖z' - p - O p v‖ ≤ 1 / 100) : loc Z O p v = z := by
  have hs := hex.choose_spec
  have hl : loc Z O p v = hex.choose := by rw [loc, dif_pos hex]
  rw [hl]
  by_contra hne
  have h1 := F.sep _ hs.1 _ hz hne
  have h2 : ‖z - hex.choose‖ ≤ ‖z - p - O p v‖ + ‖hex.choose - p - O p v‖ := by
    have : z - hex.choose = (z - p - O p v) - (hex.choose - p - O p v) := by abel
    rw [this]
    exact norm_sub_le _ _
  linarith [hs.2]

theorem loc_spec (F : FrameField Z A O l δ) {p v : E4} (hp : p ∈ A) (hv : v ∈ H) (hn : ‖v‖ ≤ 4 * l) :
    loc Z O p v ∈ Z ∧ ‖loc Z O p v - p - O p v‖ ≤ δ p ∧
      ∃ g : rootGroup, ∀ w : E4, ‖O (loc Z O p v) ((g : E4 ≃ₗᵢ[ℝ] E4) w) - O p w‖ ≤ δ p / l * ‖w‖ := by
  obtain ⟨z, hz, hd, hg⟩ := F.locate p hp v hv hn
  have hs := F.small' hp
  have : loc Z O p v = z := F.loc_eq hz (by linarith) ⟨z, hz, by linarith⟩
  rw [this]
  exact ⟨hz, hd, hg⟩

/-- A point of `Z` within `1/2` of `p + O_p v` is `loc p v`. -/
theorem loc_unique (F : FrameField Z A O l δ) {p v z : E4} (hp : p ∈ A) (hv : v ∈ H) (hn : ‖v‖ ≤ 4 * l) (hz : z ∈ Z)
    (hd : ‖z - p - O p v‖ ≤ 1 / 2) : loc Z O p v = z := by
  obtain ⟨z', hz', hd', -⟩ := F.locate p hp v hv hn
  exact F.loc_eq hz hd ⟨z', hz', hd'.trans (by linarith [F.small' hp])⟩

theorem loc_zero (F : FrameField Z A O l δ) {p : E4} (hp : p ∈ A) : loc Z O p 0 = p := by
  refine F.loc_unique hp sec1_1_H_lattice_covolume_proof.1 (by simp; exact F.l_pos.le) (F.subset hp) (by simp)

end FrameField

theorem H_add {v w : E4} (hv : v ∈ H) (hw : w ∈ H) : v + w ∈ H := by
  have h0 := sec1_1_H_lattice_covolume_proof.1
  have hs := sec1_1_H_lattice_covolume_proof.2.1
  have : v + w = v - (0 - w) := by abel
  rw [this]
  exact hs v hv _ (hs 0 h0 w hw)

theorem H_sub {v w : E4} (hv : v ∈ H) (hw : w ∈ H) : v - w ∈ H := sec1_1_H_lattice_covolume_proof.2.1 v hv w hw

theorem rootGroup_H (g : rootGroup) {v : E4} (hv : v ∈ H) : (g : E4 ≃ₗᵢ[ℝ] E4) v ∈ H := (rootGroup_map_H g g.2 v).2 hv

instance rootGroupFintype : Fintype rootGroup := @Fintype.ofFinite _ rootGroup_finite

/-- The states: a site and an element of the root group. The step by `w` leads to the site near `p + O_p g w` and the element that
describes there the same directions. -/
def step (Z : Finset E4) (O : E4 → (E4 ≃ₗᵢ[ℝ] E4)) (l : ℝ) (w : E4) (a : E4 × rootGroup) : E4 × rootGroup :=
  (loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) w),
    if h : ∃ g : rootGroup, ∀ u : E4, ‖O (loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) w)) ((g : E4 ≃ₗᵢ[ℝ] E4) u) - O a.1 u‖ ≤ 1 / (100 * l ^ 2) * ‖u‖ then
      h.choose * a.2 else a.2)

/-- The change of the squared distance from the state `a` to the point at the lattice position `v`. -/
def exc (Z : Finset E4) (O : E4 → (E4 ≃ₗᵢ[ℝ] E4)) (v : E4) (a : E4 × rootGroup) : ℝ :=
  ‖loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) v) - a.1‖ ^ 2 - ‖v‖ ^ 2

/-- The error of the position `v` seen from the state `a`. -/
def ferr (Z : Finset E4) (O : E4 → (E4 ≃ₗᵢ[ℝ] E4)) (v : E4) (a : E4 × rootGroup) : E4 :=
  loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) v) - a.1 - O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) v)

theorem norm_sq_near {x y : E4} {e n : ℝ} (hxy : ‖x - y‖ ≤ e) (hy : ‖y‖ ≤ n) (he : 0 ≤ e) (h : 2 * n * e + e ^ 2 ≤ 1) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 1 := by
  have h1 : |‖x‖ - ‖y‖| ≤ e := (abs_norm_sub_norm_le x y).trans hxy
  have h2 : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by ring
  have h3 : ‖x‖ ≤ n + e := by linarith [(abs_le.1 h1).2]
  rw [h2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖y‖)]
  calc |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) ≤ e * (2 * n + e) :=
        mul_le_mul h1 (by linarith) (by positivity) he
    _ = 2 * n * e + e ^ 2 := by ring
    _ ≤ 1 := h

namespace FrameField

variable {Z A : Finset E4} {O : E4 → (E4 ≃ₗᵢ[ℝ] E4)} {l : ℝ} {δ : E4 → ℝ}

theorem ferr_le (F : FrameField Z A O l δ) {a : E4 × rootGroup} {v : E4} (ha : a.1 ∈ A) (hv : v ∈ H) (hn : ‖v‖ ≤ 4 * l) :
    ‖ferr Z O v a‖ ≤ δ a.1 :=
  (F.loc_spec ha (rootGroup_H a.2 hv) (by rwa [LinearIsometryEquiv.norm_map])).2.1

theorem loc_eq_ferr (a : E4 × rootGroup) (v : E4) :
    loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) v) = a.1 + O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) v) + ferr Z O v a := by
  rw [ferr]; abel

/-- The element of the root group at the end of a step. -/
theorem step_spec (F : FrameField Z A O l δ) {a : E4 × rootGroup} {w : E4} (ha : a.1 ∈ A) (hw : w ∈ H) (hn : ‖w‖ ≤ 4 * l) :
    ∀ u : E4, ‖O (step Z O l w a).1 (((step Z O l w a).2 : E4 ≃ₗᵢ[ℝ] E4) u) - O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) u)‖ ≤
      1 / (100 * l ^ 2) * ‖u‖ := by
  have hl := F.l_pos
  have hex : ∃ g : rootGroup, ∀ u : E4, ‖O (loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) w)) ((g : E4 ≃ₗᵢ[ℝ] E4) u) - O a.1 u‖ ≤
      1 / (100 * l ^ 2) * ‖u‖ := by
    obtain ⟨g, hg⟩ := (F.loc_spec ha (rootGroup_H a.2 hw) (by rwa [LinearIsometryEquiv.norm_map])).2.2
    refine ⟨g, fun u => (hg u).trans ?_⟩
    have h1 : δ a.1 / l ≤ 1 / (100 * l ^ 2) := by
      rw [div_le_iff₀ hl]
      refine (F.small _ ha).trans (le_of_eq ?_)
      field_simp
    gcongr
  intro u
  have h := hex.choose_spec ((a.2 : E4 ≃ₗᵢ[ℝ] E4) u)
  rw [LinearIsometryEquiv.norm_map] at h
  have h2 : (step Z O l w a).2 = hex.choose * a.2 := by rw [step, dif_pos hex]
  rw [h2]
  exact h

/-- A step is an injective map of the states. -/
theorem step_inj (F : FrameField Z A O l δ) {w : E4} (hw : w ∈ H) (hn : ‖w‖ ≤ 4 * l) :
    Set.InjOn (step Z O l w) ((A ×ˢ (Finset.univ : Finset rootGroup) : Finset (E4 × rootGroup)) : Set (E4 × rootGroup)) := by
  intro a ha b hb hab
  have ha1 : a.1 ∈ A := (Finset.mem_product.1 (Finset.mem_coe.1 ha)).1
  have hb1 : b.1 ∈ A := (Finset.mem_product.1 (Finset.mem_coe.1 hb)).1
  have hl := F.two_le
  have hc : ∀ u : E4, ‖O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) u) - O b.1 ((b.2 : E4 ≃ₗᵢ[ℝ] E4) u)‖ ≤ 1 / (50 * l ^ 2) * ‖u‖ := by
    intro u
    have h1 := F.step_spec ha1 hw hn u
    have h2 := F.step_spec hb1 hw hn u
    rw [hab] at h1
    set x := O (step Z O l w b).1 (((step Z O l w b).2 : E4 ≃ₗᵢ[ℝ] E4) u)
    have h3 : O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) u) - O b.1 ((b.2 : E4 ≃ₗᵢ[ℝ] E4) u) =
        (x - O b.1 ((b.2 : E4 ≃ₗᵢ[ℝ] E4) u)) - (x - O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) u)) := by abel
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    calc _ ≤ 1 / (100 * l ^ 2) * ‖u‖ + 1 / (100 * l ^ 2) * ‖u‖ := add_le_add h2 h1
      _ = 1 / (50 * l ^ 2) * ‖u‖ := by field_simp; ring
  have hsm : 1 / (50 * l ^ 2) ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hsm2 : 1 / (50 * l ^ 2) * ‖w‖ ≤ 1 / 25 := by
    calc 1 / (50 * l ^ 2) * ‖w‖ ≤ 1 / (50 * l ^ 2) * (4 * l) := by gcongr
      _ = 2 / (25 * l) := by field_simp; norm_num
      _ ≤ 1 / 25 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1 : a.1 = b.1 := by
    by_contra hne
    have hsep := F.sep _ (F.subset hb1) _ (F.subset ha1) (Ne.symm hne)
    have hx : loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) w) = loc Z O b.1 ((b.2 : E4 ≃ₗᵢ[ℝ] E4) w) := congrArg Prod.fst hab
    rw [loc_eq_ferr a w, loc_eq_ferr b w] at hx
    have h4 : a.1 - b.1 = -(O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) w) - O b.1 ((b.2 : E4 ≃ₗᵢ[ℝ] E4) w)) + (ferr Z O w b - ferr Z O w a) := by
      have h5 := sub_eq_zero.2 hx
      rw [← sub_eq_zero, ← h5]; abel
    have h6 : ‖a.1 - b.1‖ ≤ 1 / 25 + (1 / 200 + 1 / 200) := by
      rw [h4]
      refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans (add_le_add ?_ ?_)))
      · rw [norm_neg]; exact (hc w).trans hsm2
      · exact (F.ferr_le hb1 hw hn).trans (F.small' hb1)
      · exact (F.ferr_le ha1 hw hn).trans (F.small' ha1)
    linarith
  have h2 : (a.2 : E4 ≃ₗᵢ[ℝ] E4) = b.2 := by
    refine rootGroup_eq_of_near _ a.2.2 _ b.2.2 fun r hr => ?_
    have h3 := hc r
    rw [h1, ← map_sub, LinearIsometryEquiv.norm_map, hr.2] at h3
    linarith
  exact Prod.ext h1 (Subtype.ext h2)

theorem step_mem (F : FrameField Z A O l δ) {w : E4} (hw : w ∈ H) (hn : ‖w‖ ≤ 4 * l) :
    ∀ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), step Z O l w a ∈ Z ×ˢ (Finset.univ : Finset rootGroup) := by
  intro a ha
  exact Finset.mem_product.2 ⟨(F.loc_spec (Finset.mem_product.1 ha).1 (rootGroup_H a.2 hw)
    (by rwa [LinearIsometryEquiv.norm_map])).1, Finset.mem_univ _⟩

theorem exc_le_one (F : FrameField Z A O l δ) {v : E4} (hv : v ∈ H) (hn : ‖v‖ ≤ 4 * l) :
    ∀ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), |exc Z O v a| ≤ 1 := by
  intro a ha
  have ha1 := (Finset.mem_product.1 ha).1
  have h1 := F.ferr_le ha1 hv hn
  have h2 : ‖v‖ = ‖O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) v)‖ := by simp
  rw [exc, h2]
  refine norm_sq_near (e := δ a.1) (n := 4 * l) h1 (by rwa [← h2]) (F.nonneg _ ha1) ?_
  nlinarith [F.small_mul ha1, F.small' ha1, F.nonneg _ ha1]

/-- The position `w + u` seen from a state is the position `u` seen from the state after the step `w`. -/
theorem loc_step (F : FrameField Z A O l δ) {w u : E4} (hw : w ∈ H) (hu : u ∈ H) (hnw : ‖w‖ ≤ 4 * l) (hnu : ‖u‖ ≤ 4 * l)
    (hn : ‖w + u‖ ≤ 4 * l) {a : E4 × rootGroup} (ha : a.1 ∈ A) (hs : (step Z O l w a).1 ∈ A) :
    loc Z O (step Z O l w a).1 (((step Z O l w a).2 : E4 ≃ₗᵢ[ℝ] E4) u) = loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) (w + u)) := by
  have hl := F.two_le
  have hz := (F.loc_spec ha (rootGroup_H a.2 (H_add hw hu)) (by rwa [LinearIsometryEquiv.norm_map])).1
  refine F.loc_unique hs (rootGroup_H _ hu) (by rwa [LinearIsometryEquiv.norm_map]) hz ?_
  have h1 := F.step_spec ha hw hnw u
  have h2 := F.ferr_le ha (H_add hw hu) hn
  have h3 := F.ferr_le ha hw hnw
  have h4 := F.small' ha
  have h5 : 1 / (100 * l ^ 2) * ‖u‖ ≤ 1 / 50 := by
    calc 1 / (100 * l ^ 2) * ‖u‖ ≤ 1 / (100 * l ^ 2) * (4 * l) := by gcongr
      _ = 1 / (25 * l) := by field_simp; norm_num
      _ ≤ 1 / 50 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h6 : loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) (w + u)) - (step Z O l w a).1 -
      O (step Z O l w a).1 (((step Z O l w a).2 : E4 ≃ₗᵢ[ℝ] E4) u) = ferr Z O (w + u) a - ferr Z O w a -
        (O (step Z O l w a).1 (((step Z O l w a).2 : E4 ≃ₗᵢ[ℝ] E4) u) - O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) u)) := by
    have h7 : (step Z O l w a).1 = a.1 + O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) w) + ferr Z O w a := loc_eq_ferr a w
    rw [loc_eq_ferr a (w + u)]
    generalize O (step Z O l w a).1 (((step Z O l w a).2 : E4 ≃ₗᵢ[ℝ] E4) u) = x
    rw [h7, map_add, map_add]
    abel
  rw [h6]
  refine (norm_sub_le _ _).trans ?_
  have := norm_sub_le (ferr Z O (w + u) a) (ferr Z O w a)
  linarith

/-- The sums over all states of the distance changes from the position `w` to the position `w + u` and from the start to the
position `u` agree up to the number of states outside `A`. -/
theorem shift_sum (F : FrameField Z A O l δ) {w u : E4} (hw : w ∈ H) (hu : u ∈ H) (hnw : ‖w‖ ≤ 4 * l) (hnu : ‖u‖ ≤ 4 * l)
    (hn : ‖w + u‖ ≤ 4 * l) :
    |∑ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), (‖loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) (w + u)) - loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) w)‖ ^ 2 -
        ‖u‖ ^ 2) - ∑ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), exc Z O u a| ≤
      2 * (Fintype.card rootGroup * ((Z \ A).card : ℝ)) := by
  have h := sum_shift (A ×ˢ (Finset.univ : Finset rootGroup)) (Z ×ˢ (Finset.univ : Finset rootGroup)) (step Z O l w)
    (F.step_inj hw hnw) (F.step_mem hw hnw) (exc Z O u)
    (fun a => ‖loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) (w + u)) - loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) w)‖ ^ 2 - ‖u‖ ^ 2)
    (F.exc_le_one hu hnu) ?_ ?_
  · refine h.trans (le_of_eq ?_)
    have h1 : (Z ×ˢ (Finset.univ : Finset rootGroup)) \ (A ×ˢ (Finset.univ : Finset rootGroup)) =
        (Z \ A) ×ˢ (Finset.univ : Finset rootGroup) := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_univ, and_true]
    rw [h1, Finset.card_product, Finset.card_univ]
    push_cast
    ring
  · intro a ha
    have ha1 := (Finset.mem_product.1 ha).1
    have h1 := F.ferr_le ha1 hw hnw
    have h2 := F.ferr_le ha1 (H_add hw hu) hn
    have h3 : ‖u‖ = ‖O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) u)‖ := by simp
    have h4 : loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) (w + u)) - loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) w) - O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) u) =
        ferr Z O (w + u) a - ferr Z O w a := by
      rw [loc_eq_ferr a (w + u), loc_eq_ferr a w, map_add, map_add]
      abel
    rw [h3]
    refine norm_sq_near (e := 2 * δ a.1) (n := 4 * l) ?_ (by rwa [← h3]) (by linarith [F.nonneg _ ha1]) ?_
    · rw [h4]
      refine (norm_sub_le _ _).trans (by linarith)
    · nlinarith [F.small_mul ha1, F.small' ha1, F.nonneg _ ha1]
  · intro a ha hs
    have ha1 := (Finset.mem_product.1 ha).1
    have hs1 := (Finset.mem_product.1 hs).1
    rw [exc, F.loc_step hw hu hnw hnu hn ha1 hs1]
    rfl

theorem par_identity (a b c : E4) : ‖c‖ ^ 2 + ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c - a‖ ^ 2 + ‖c - b‖ ^ 2 - ‖c - a - b‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
  rw [real_inner_comm a b, real_inner_comm a c, real_inner_comm b c]
  ring

/-- The distance sums satisfy the parallelogram law up to the defects. -/
theorem parallelogram (F : FrameField Z A O l δ) {v w : E4} (hv : v ∈ H) (hw : w ∈ H) (hnv : ‖v‖ ≤ 2 * l) (hnw : ‖w‖ ≤ 2 * l) :
    |∑ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), exc Z O (v + w) a + ∑ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), exc Z O (v - w) a -
        2 * ∑ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), exc Z O v a - 2 * ∑ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), exc Z O w a| ≤
      Fintype.card rootGroup * (6 * ((Z \ A).card : ℝ) + 9 * ∑ p ∈ A, δ p ^ 2) := by
  have hl := F.two_le
  have hadd : ‖v + w‖ ≤ 4 * l := (norm_add_le _ _).trans (by linarith)
  have hsub : ‖v - w‖ ≤ 4 * l := (norm_sub_le _ _).trans (by linarith)
  have hv4 : ‖v‖ ≤ 4 * l := by linarith
  have hw4 : ‖w‖ ≤ 4 * l := by linarith
  have s1 := F.shift_sum hw (H_sub hv hw) hw4 hsub (by rwa [add_sub_cancel])
  have s2 := F.shift_sum hv hw hv4 hw4 hadd
  have s3 := F.shift_sum hw hv hw4 hv4 (by rwa [add_comm])
  rw [add_sub_cancel] at s1
  rw [add_comm w v] at s3
  set S := A ×ˢ (Finset.univ : Finset rootGroup) with hS
  set D : E4 × rootGroup → ℝ := fun a => ‖ferr Z O (v + w) a - ferr Z O v a - ferr Z O w a‖ ^ 2 with hD
  have hid : ∀ a ∈ S, exc Z O (v + w) a + (‖loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) v) - loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) w)‖ ^ 2 - ‖v - w‖ ^ 2) =
      exc Z O v a + exc Z O w a +
        (‖loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) (v + w)) - loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) v)‖ ^ 2 - ‖w‖ ^ 2) +
        (‖loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) (v + w)) - loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) w)‖ ^ 2 - ‖v‖ ^ 2) - D a := by
    intro a _
    have h1 := par_identity (loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) v) - a.1) (loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) w) - a.1)
      (loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) (v + w)) - a.1)
    have h2 : loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) (v + w)) - a.1 - (loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) v) - a.1) -
        (loc Z O a.1 ((a.2 : E4 ≃ₗᵢ[ℝ] E4) w) - a.1) = ferr Z O (v + w) a - ferr Z O v a - ferr Z O w a := by
      rw [loc_eq_ferr a (v + w), loc_eq_ferr a v, loc_eq_ferr a w, map_add, map_add]
      abel
    rw [h2, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h1
    have h3 := parallelogram_law_with_norm ℝ v w
    simp only [exc, hD]
    nlinarith [h1, h3]
  have hsum := Finset.sum_congr rfl hid
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum s1 s2 s3
  have hD0 : 0 ≤ ∑ a ∈ S, D a := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hD1 : ∑ a ∈ S, D a ≤ Fintype.card rootGroup * (9 * ∑ p ∈ A, δ p ^ 2) := by
    calc ∑ a ∈ S, D a ≤ ∑ a ∈ S, 9 * δ a.1 ^ 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha1 := (Finset.mem_product.1 ha).1
          have h1 := F.ferr_le ha1 (H_add hv hw) hadd
          have h2 := F.ferr_le ha1 hv hv4
          have h3 := F.ferr_le ha1 hw hw4
          have h4 : ‖ferr Z O (v + w) a - ferr Z O v a - ferr Z O w a‖ ≤ 3 * δ a.1 := by
            refine (norm_sub_le _ _).trans ?_
            have := norm_sub_le (ferr Z O (v + w) a) (ferr Z O v a)
            linarith
          calc D a ≤ (3 * δ a.1) ^ 2 := by
                simp only [hD]
                gcongr
            _ = 9 * δ a.1 ^ 2 := by ring
      _ = Fintype.card rootGroup * (9 * ∑ p ∈ A, δ p ^ 2) := by
          rw [hS, Finset.sum_product]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  rw [abs_le] at s1 s2 s3 ⊢
  constructor <;> nlinarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2]

/-- The distance sums do not change if the position is moved by the root group. -/
theorem sum_exc_group (γ : rootGroup) (v : E4) :
    ∑ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), exc Z O ((γ : E4 ≃ₗᵢ[ℝ] E4) v) a = ∑ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), exc Z O v a := by
  rw [Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Fintype.sum_equiv (Equiv.mulRight γ) _ _ fun g => ?_
  simp only [exc, Equiv.coe_mulRight, LinearIsometryEquiv.norm_map]
  rfl

/-- The distance sums are almost a multiple of the squared length. -/
theorem sum_exc_quadratic (F : FrameField Z A O l δ) {v : E4} (hv : v ∈ H) (hn : ‖v‖ ≤ l) :
    |∑ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), exc Z O v a -
        ‖v‖ ^ 2 / 4 * ∑ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), exc Z O (axisVec 0 1) a| ≤
      ‖v‖ ^ 2 * (Fintype.card rootGroup * (6 * ((Z \ A).card : ℝ) + 9 * ∑ p ∈ A, δ p ^ 2)) := by
  refine almost_quadratic (fun v => ∑ a ∈ A ×ˢ (Finset.univ : Finset rootGroup), exc Z O v a) _ (2 * l) ?_ ?_ ?_ ?_ ?_ v hv (by linarith)
  · have : 0 ≤ ∑ p ∈ A, δ p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  · refine Finset.sum_eq_zero fun a ha => ?_
    rw [exc, map_zero, F.loc_zero (Finset.mem_product.1 ha).1]
    simp
  · intro i u _
    obtain ⟨g, hg, hgi⟩ := rootGroup_flip i
    have := sum_exc_group (Z := Z) (A := A) (O := O) ⟨g, hg⟩ u
    rw [← this]
    simp only [hgi]
    rfl
  · intro σ u _
    obtain ⟨g, hg, hgi⟩ := rootGroup_perm σ
    have := sum_exc_group (Z := Z) (A := A) (O := O) ⟨g, hg⟩ u
    rw [← this]
    simp only [hgi]
    rfl
  · intro u hu w hw hnu hnw
    exact F.parallelogram hu hw hnu hnw

end FrameField

end D4Crystallization
