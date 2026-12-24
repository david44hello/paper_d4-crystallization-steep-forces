-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CellCentre

@[expose] public section

/-!
# The dual bound for a strict sector

For a point x consider empty balls (z,r) of radius at most √2. A sector
representation gives a maximizer of r² − dist(z,x)². The exact gap is the
sum of three nonnegative terms. This also treats a tie at level √2.
Paper: the partition into sectors, `prop:partition`.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace D4.Cell

structure Mix (S : Finset E) (x : E) (w : E → ℝ) (t : ℝ) (z : E) : Prop where
  pos : ∀ s ∈ S, 0 < w s
  nonneg : 0 ≤ t
  total : (∑ s ∈ S, w s) + t = 1
  value : x = (∑ s ∈ S, w s • s) + t • z

structure EmptyBall (X : Finset E) (z : E) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  upper : r ≤ Real.sqrt 2
  empty : ∀ p ∈ X, r ≤ dist z p

structure Realization (X S : Finset E) (x : E) (w : E → ℝ) (t : ℝ) (z : E) (r : ℝ)
    : Prop extends Mix S x w t z where
  sub : S ⊆ X
  ball : EmptyBall X z r
  ties : ∀ p ∈ S, dist z p = r
  flat : t = 0 → r < Real.sqrt 2 ∧ ∀ p ∈ X, dist z p = r → p ∈ S
  level : 0 < t → r = Real.sqrt 2

variable {X S T : Finset E} {x y z : E} {w v : E → ℝ} {t u r a : ℝ}

lemma Mix.translated (h : Mix S x w t z) : ∑ s ∈ S, w s • (s - z) = x - z := by
  have hs : (∑ s ∈ S, w s) = 1-t := by linarith [h.total]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, sub_smul,
    one_smul, h.value]
  abel

lemma Mix.to_mixed {Y : Set E} (h : Mix S x w t z) (hz : 0 < t → z ∈ Y) :
    x ∈ mixed S Y := ⟨w,t,z,h.pos,h.nonneg,h.total,hz,h.value⟩

lemma Mix.realize (h : Mix S x w t z) (hS : legal X S)
    (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    (hz : 0 < t → z ∈ visible X S) :
    ∃ y r, Realization X S x w t y r ∧ (0 < t → y = z) := by
  rcases h.nonneg.eq_or_lt with he | hp
  · have ht := he.symm
    subst t
    obtain ⟨c,r,hc⟩ := hS.centre hX
    have em : ∀ p ∈ X, p ∉ S → r < dist c p := fun _ => hc.outside hS.1 hX
    refine ⟨c,r,⟨⟨h.pos,le_rfl,h.total,by simpa using h.value⟩,hS.1,
        ⟨hc.nonneg,hc.small.le,?_⟩,hc.eqdist,?_,by simp⟩,by simp⟩
    · intro p hpx
      by_cases hp : p ∈ S
      · exact (hc.eqdist p hp).symm.le
      exact (em p hpx hp).le
    · exact fun _ => ⟨hc.small, fun p hp e => by
        by_contra hn
        exact (em p hp hn).ne e.symm⟩
  · exact ⟨z,Real.sqrt 2,⟨h,hS.1,⟨Real.sqrt_nonneg _,le_rfl,(hz hp).2⟩,
        (hz hp).1,fun e => (hp.ne' e).elim, fun _ => rfl⟩,fun _ => rfl⟩

lemma sector_realization (hS : legal X S)
    (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) (h : x ∈ sector X S) :
    ∃ w t z r, Realization X S x w t z r := by
  obtain ⟨w,t,z,hw,ht,hs,hz,hx⟩ := h
  obtain ⟨y,r,k,_⟩ := (show Mix S x w t z from ⟨hw,ht,hs,hx⟩).realize hS hX hz
  exact ⟨w,t,y,r,k⟩

lemma Realization.gap (h : Realization X S x w t z r) (y : E) (a : ℝ) :
    (∑ s ∈ S, w s * (dist y s ^ 2 - a ^ 2)) + t * (2 - a ^ 2) + t * dist z y ^ 2 =
      (r ^ 2 - dist z x ^ 2) - (a ^ 2 - dist y x ^ 2) := by
  have hi : ∀ s ∈ S, dist y s ^ 2 - a ^ 2 =
      (r ^ 2 + dist z y ^ 2 - a ^ 2) - 2 * ⟪s-z, y-z⟫ := by
    intro s hs
    rw [dist_inner, h.ties s hs, dist_comm s y]
    ring
  have hs : (∑ s ∈ S, w s) = 1-t := by linarith [h.total]
  have hr : t * (2 - r ^ 2) = 0 := by
    rcases h.nonneg.eq_or_lt with he | hp
    · rw [← he,zero_mul]
    rw [h.level hp, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sub_self, mul_zero]
  rw [Finset.sum_congr rfl (fun s hm => congrArg (w s * ·) (hi s hm))]
  simp_rw [mul_sub (w _) (_ + _ - _), Finset.sum_sub_distrib, ← Finset.sum_mul,
    hs, mul_left_comm (w _) 2, ← Finset.mul_sum, ← real_inner_smul_left,
    ← sum_inner, h.toMix.translated, dist_inner, dist_comm x y]
  linarith

lemma Realization.control (h : Realization X S x w t z r) (hy : EmptyBall X y a) :
    0 ≤ (∑ s ∈ S, w s * (dist y s ^ 2 - a ^ 2)) ∧
    0 ≤ t * (2 - a ^ 2) ∧ 0 ≤ t * dist z y ^ 2 := by
  refine ⟨Finset.sum_nonneg fun s hs => mul_nonneg (h.pos s hs).le (sub_nonneg.mpr
    (pow_le_pow_left₀ hy.nonneg (hy.empty s (h.sub hs)) 2)), ?_, mul_nonneg h.nonneg (sq_nonneg _)⟩
  have ha := pow_le_pow_left₀ hy.nonneg hy.upper 2
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at ha
  exact mul_nonneg h.nonneg (sub_nonneg.mpr ha)

lemma Realization.maximal (h : Realization X S x w t z r) (hy : EmptyBall X y a) :
    a ^ 2 - dist y x ^ 2 ≤ r ^ 2 - dist z x ^ 2 := by
  obtain ⟨h1,h2,h3⟩ := h.control hy
  linarith [h.gap y a]

lemma Realization.equality (h : Realization X S x w t z r)
    (g : Realization X T x v u y a) :
    (∀ p ∈ S, dist y p = a) ∧ (0 < t → z = y ∧ 0 < u) := by
  have hh := g.maximal h.ball
  have he := h.gap y a
  obtain ⟨h1,h2,h3⟩ := h.control g.ball
  have hs : (∑ s ∈ S, w s * (dist y s ^ 2 - a ^ 2)) = 0 := by linarith
  have hp : ∀ s ∈ S, 0 ≤ w s * (dist y s ^ 2 - a ^ 2) := fun s h' =>
    mul_nonneg (h.pos s h').le (sub_nonneg.mpr
      (pow_le_pow_left₀ g.ball.nonneg (g.ball.empty s (h.sub h')) 2))
  constructor
  · intro p hps
    have hh' := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hs p hps
    have he' := (mul_eq_zero.mp hh').resolve_left (h.pos p hps).ne'
    nlinarith [g.ball.nonneg, dist_nonneg (x := y) (y := p)]
  intro ht
  have he' : dist z y ^ 2 = 0 :=
    (mul_eq_zero.mp (show t * dist z y ^ 2 = 0 by linarith)).resolve_left ht.ne'
  have ha : 2 - a ^ 2 = 0 :=
    (mul_eq_zero.mp (show t * (2 - a ^ 2) = 0 by linarith)).resolve_left ht.ne'
  refine ⟨dist_eq_zero.mp (by nlinarith), lt_of_le_of_ne g.nonneg ?_⟩
  intro hu
  have hl := pow_lt_pow_left₀ (g.flat hu.symm).1 g.ball.nonneg (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hl
  linarith

lemma Mix.unique_endpoint (h : Mix S x w t z) (g : Mix S x v u y)
    (hS : legal X S) (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    (ht : 0 < t) (hz : z ∈ normal S) (hy : 0 < u → y ∈ normal S) :
    z = y ∧ 0 < u := by
  have hS' : legal S S := ⟨Finset.Subset.refl _,hS.2⟩
  have hX' : (S : Set E).Pairwise fun p q => 2 ≤ dist p q := fun _ hp _ hq =>
    hX (hS.1 hp) (hS.1 hq)
  obtain ⟨z',r,k,hz'⟩ := h.realize hS' hX' fun _ => ⟨hz,fun p hp => (hz p hp).symm.le⟩
  obtain ⟨y',a,l,hy'⟩ := g.realize hS' hX' fun hu =>
    ⟨hy hu,fun p hp => (hy hu p hp).symm.le⟩
  obtain ⟨e,hu⟩ := (k.equality l).2 ht
  exact ⟨(hz' ht).symm.trans (e.trans (hy' hu)),hu⟩


end D4.Cell
