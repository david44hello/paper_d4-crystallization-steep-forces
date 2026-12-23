-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CellSupport

@[expose] public section

/-!
# Ray expansion at a nearest label

Use the reversed segment x = t c + (1−t)y. At positive t the outer
point y has the same ties on the current label. The first level or
tie is given by a minimum over an explicitly nonempty finite set.
Paper: coverage, `partition:coverage`.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace D4.Cell

structure Near (X J : Finset E) (x : E) (a : ℝ) : Prop where
  sub : J ⊆ X
  nonempty : J.Nonempty
  low : a < Real.sqrt 2
  ties : ∀ p ∈ J, dist x p = a
  outside : ∀ q ∈ X, q ∉ J → a < dist x q

variable {X J : Finset E} {c x y p q : E} {a r t b : ℝ}

lemma Near.legal_label (h : Near X J x a) : legal X J :=
  ⟨h.sub,h.nonempty,x,a,h.low,h.ties⟩

lemma Near.all_ties (h : Near X J x a) (hp : p ∈ X) (he : dist x p = a) : p ∈ J := by
  by_contra hn
  exact (h.outside p hp hn).ne he.symm

lemma nearest_of_min (hp : p ∈ X) (hl : dist x p < Real.sqrt 2)
    (hm : ∀ q ∈ X, dist x p ≤ dist x q) : ∃ J, Near X J x (dist x p) := by
  classical
  let J := X.filter fun q => dist x q = dist x p
  refine ⟨J, Finset.filter_subset _ _, ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩, hl,
    fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  intro q hq hn
  exact lt_of_le_of_ne (hm q hq) fun he => hn (Finset.mem_filter.mpr ⟨hq,he.symm⟩)

lemma nearest_exists (h : ∃ p ∈ X, dist x p < Real.sqrt 2) : ∃ J a, Near X J x a := by
  obtain ⟨p,hp,hl⟩ := h
  obtain ⟨q,hq,hm⟩ := X.exists_min_image (dist x) ⟨p,hp⟩
  obtain ⟨J,hJ⟩ := nearest_of_min hq ((hm p hp).trans_lt hl) hm
  exact ⟨J,_,hJ⟩

def gap (x p q : E) : ℝ := dist x p ^ 2 - dist x q ^ 2

lemma gap_pos (h : dist x q < dist x p) : 0 < gap x p q :=
  sub_pos.mpr (pow_lt_pow_left₀ h dist_nonneg (by decide : 2 ≠ 0))

lemma gap_nonneg (h : 0 ≤ gap x p q) : dist x q ≤ dist x p := by
  unfold gap at h
  nlinarith [dist_nonneg (x := x) (y := p),dist_nonneg (x := x) (y := q)]

lemma gap_zero (h : gap x p q = 0) : dist x p = dist x q := by
  unfold gap at h
  nlinarith [dist_nonneg (x := x) (y := p),dist_nonneg (x := x) (y := q)]

lemma gap_formula (x p q : E) :
    gap x p q = dist 0 p ^ 2 - dist 0 q ^ 2 - 2 * ⟪x,p⟫ + 2 * ⟪x,q⟫ := by
  have hp := dist_inner 0 x p
  have hq := dist_inner 0 x q
  simp only [sub_zero] at hp hq
  unfold gap
  linarith

lemma gap_combo (he : x = t • c + (1-t) • y) (p q : E) :
    gap x p q = t * gap c p q + (1-t) * gap y p q := by
  rw [he, gap_formula, gap_formula, gap_formula]
  simp only [inner_add_left, real_inner_smul_left]
  ring

lemma ray_point (x c : E) (ht : t < 1) :
    ∃ y : E, x = t • c + (1-t) • y := by
  refine ⟨(1-t)⁻¹ • (x - t • c), ?_⟩
  rw [smul_inv_smul₀ (sub_ne_zero.mpr ht.ne')]
  abel

lemma ray_dist (he : x = t • c + (1-t) • y) (ht : t < 1) :
    dist c x = (1-t)*dist c y := by
  have hv : x - c = (1-t) • (y-c) := by
    rw [he, smul_sub, sub_smul, sub_smul, one_smul, one_smul]
    abel
  rw [dist_comm,dist_eq_norm,hv,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht),
    ← dist_eq_norm,dist_comm y c]

lemma Near.level (h : Near X J x a) (hc : Centre J c r) (hne : x ≠ c) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ dist c x = (1-b) * Real.sqrt (2-r^2) := by
  have hr := pow_lt_pow_left₀ hc.small hc.nonneg (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hr
  have hrad := Real.sqrt_pos.mpr (sub_pos.mpr hr)
  have hx := dist_pos.mpr hne.symm
  obtain ⟨p,hp⟩ := h.nonempty
  have ha : 0 ≤ a := (h.ties p hp) ▸ dist_nonneg
  have ha2 := pow_lt_pow_left₀ h.low ha (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at ha2
  have hl : dist c x < Real.sqrt (2-r^2) := by
    nlinarith [pyth hc.mem hc.eqdist h.ties, Real.sq_sqrt (sub_nonneg.mpr hr.le)]
  refine ⟨1 - dist c x / Real.sqrt (2-r^2), sub_pos.mpr ((div_lt_one hrad).mpr hl),
    sub_lt_self _ (div_pos hx hrad),?_⟩
  rw [sub_sub_cancel,div_mul_cancel₀ _ hrad.ne']

lemma ray_radius (hc : Centre J c r)
    (he : x = t • c + (1-t) • y) (ht : t < 1)
    (hb : dist c x = (1-b) * Real.sqrt (2-r^2))
    (hy : ∀ s ∈ J, dist y s = dist y p) :
    (t = b → dist y p = Real.sqrt 2) ∧ (t < b → dist y p < Real.sqrt 2) := by
  have hr := pow_lt_pow_left₀ hc.small hc.nonneg (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hr
  have hrad := Real.sqrt_pos.mpr (sub_pos.mpr hr)
  have hd := (ray_dist he ht).symm.trans hb
  have hy2 := pyth hc.mem hc.eqdist hy
  have ha2 := Real.sq_sqrt (sub_nonneg.mpr hr.le)
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor
  · intro e
    subst b
    have he' := mul_left_cancel₀ (sub_pos.mpr ht).ne' hd
    nlinarith [Real.sqrt_nonneg 2, dist_nonneg (x := y) (y := p)]
  intro hl
  have hd' : dist c y < Real.sqrt (2-r^2) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ht).le
    rw [hd]
    exact mul_lt_mul_of_pos_right (sub_lt_sub_left hl 1) hrad
  have hd2 := pow_lt_pow_left₀ hd' dist_nonneg (by decide : 2 ≠ 0)
  nlinarith [Real.sqrt_nonneg 2, dist_nonneg (x := y) (y := p)]

/-- A level stop wins any simultaneous tie. Otherwise the nearest label
strictly increases at the end of the segment. -/
lemma Near.advance (h : Near X J x a) (hc : Centre J c r)
    (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) (hne : x ≠ c) :
    ∃ (t : ℝ) (y : E), 0 < t ∧ t < 1 ∧ x = t • c + (1-t) • y ∧
      (y ∈ visible X J ∨ ∃ K d, J ⊂ K ∧ Near X K y d) := by
  classical
  obtain ⟨b,hb,hbl,hbq⟩ := h.level hc hne
  obtain ⟨p,hp⟩ := h.nonempty
  have hcx : ∀ q ∈ X, q ∉ J → 0 < gap c q p := fun q hq hn =>
    gap_pos ((hc.eqdist p hp).trans_lt (hc.outside h.sub hX hq hn))
  have hxx : ∀ q ∈ X, q ∉ J → 0 < gap x q p := fun q hq hn =>
    gap_pos ((h.ties p hp).trans_lt (h.outside q hq hn))
  let cut (q : E) := gap x q p / gap c q p
  let cuts := insert b ((X \ J).image cut)
  have hcut : b ∈ cuts := Finset.mem_insert_self ..
  obtain ⟨t,ht,hmin⟩ := cuts.exists_min_image id ⟨b,hcut⟩
  have ht' : t = b ∨ ∃ q ∈ X, q ∉ J ∧ cut q = t := by
    simpa [cuts,Finset.mem_sdiff,and_assoc] using ht
  have htb : t ≤ b := hmin b hcut
  have ht1 := htb.trans_lt hbl
  have ht0 : 0 < t := by
    rcases ht' with rfl | ⟨q,hq,hn,eq⟩
    · exact hb
    rw [← eq]
    exact div_pos (hxx q hq hn) (hcx q hq hn)
  obtain ⟨y,he⟩ := ray_point x c ht1
  refine ⟨t,y,ht0,ht1,he,?_⟩
  have hy : ∀ s ∈ J, dist y s = dist y p := by
    intro s hs
    have he' := gap_combo he s p
    have hs1 : gap x s p = 0 := by rw [gap,h.ties s hs,h.ties p hp,sub_self]
    have hs2 : gap c s p = 0 := by rw [gap,hc.eqdist s hs,hc.eqdist p hp,sub_self]
    rw [hs1,hs2,mul_zero,zero_add] at he'
    exact gap_zero ((mul_eq_zero.mp he'.symm).resolve_left (sub_pos.mpr ht1).ne')
  have hm : ∀ q ∈ X, dist y p ≤ dist y q := by
    intro q hq
    by_cases hn : q ∈ J
    · exact (hy q hn).symm.le
    have hle : t ≤ cut q := hmin _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨q, Finset.mem_sdiff.mpr ⟨hq,hn⟩,rfl⟩))
    have htq := (le_div_iff₀ (hcx q hq hn)).mp hle
    apply gap_nonneg
    by_contra! hg
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr ht1) hg
    linarith [gap_combo he q p]
  obtain ⟨hsame,hbefore⟩ := ray_radius hc he ht1 hbq hy
  rcases htb.eq_or_lt with htq | htq
  · left
    exact ⟨fun s hs => (hy s hs).trans (hsame htq), fun q hq =>
      (hsame htq).symm.trans_le (hm q hq)⟩
  right
  obtain ⟨K,hK⟩ := nearest_of_min (h.sub hp) (hbefore htq) hm
  obtain ⟨q,hq,hn,eq⟩ := ht'.resolve_left htq.ne
  have hg := (div_eq_iff (hcx q hq hn).ne').mp eq
  have hyq : dist y q = dist y p := by
    apply gap_zero
    apply (mul_eq_zero.mp (show (1-t) * gap y q p = 0 by
      linarith [gap_combo he q p])).resolve_left (sub_pos.mpr ht1).ne'
  refine ⟨K,_,⟨fun s hs => hK.all_ties (h.sub hs) (hy s hs), ?_⟩,hK⟩
  exact fun hsub => hn (hsub (hK.all_ties hq hyq))


end D4.Cell
