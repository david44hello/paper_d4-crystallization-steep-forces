-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CellDual

@[expose] public section

/-!
# Exact disjointness at a tie and strict sublevel containment

Even if more than five sites tie at the normal endpoint, each legal
support admits a strictly smaller equidistant radius. Thus a nonzero
nonnegative relation on one such support cannot vanish at level √2.
Paper: uniqueness and containment, `partition:unique`.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace D4.Cell

variable {X S T : Finset E} {x y z : E} {w v : E → ℝ} {t u r a : ℝ}

lemma legal.no_balance (hS : legal X S) (hz : z ∈ normal S)
    (hn : ∀ s ∈ S, 0 ≤ w s) (hp : ∃ s ∈ S, 0 < w s) :
    ∑ s ∈ S, w s • (s - z) ≠ 0 := by
  obtain ⟨_,⟨i,hi⟩,c,r,hr,hd⟩ := hS
  have hr0 : 0 ≤ r := (hd i hi) ▸ dist_nonneg
  have hdot : ∀ p ∈ S, 0 < ⟪p - z, c - z⟫ := by
    intro p h
    have he := dist_inner z p c
    rw [hz p h,dist_comm p c,hd p h] at he
    linarith [pow_lt_pow_left₀ hr hr0 (by decide : 2 ≠ 0), sq_nonneg (dist z c)]
  have hpos : 0 < ⟪∑ s ∈ S, w s • (s - z), c - z⟫ := by
    rw [sum_inner]
    simp_rw [real_inner_smul_left]
    refine Finset.sum_pos' (fun s h => mul_nonneg (hn s h) (hdot s h).le) ?_
    obtain ⟨j,hj,hjp⟩ := hp
    exact ⟨j,hj,mul_pos hjp (hdot j hj)⟩
  intro he
  rw [he,inner_zero_left] at hpos
  exact lt_irrefl _ hpos

lemma legal.normal_support (hS : legal X S) (hT : T ⊆ X)
    (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    (hz : z ∈ normal S) (hy : z ∈ normal T)
    (hw : ∀ s ∈ S, 0 < w s) (hv : ∀ s ∈ T, 0 < v s)
    (he : (∑ s ∈ S, w s • (s - z)) = (∑ s ∈ T, v s • (s - z))) :
    S ⊆ T := by
  classical
  let I := S ∪ T
  have hs : S ⊆ I := Finset.subset_union_left
  have ht : T ⊆ I := Finset.subset_union_right
  have hi : I ⊆ X := Finset.union_subset hS.1 hT
  have hz' : z ∈ normal I := fun p hp => (Finset.mem_union.mp hp).elim (hz p) (hy p)
  have hn : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → ⟪p-z,q-z⟫ ≤ 0 := by
    intro p hp q hq hpq
    have hd := dist_inner z p q
    rw [hz' p hp,hz' q hq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hd
    nlinarith [hX (hi hp) (hi hq) hpq]
  let b (s : E) := if s ∈ S then w s else 0
  let d (s : E) := if s ∈ T then v s else 0
  have hb : ∑ p ∈ I, b p • (p-z) = ∑ p ∈ S, w p • (p-z) := by
    rw [← Finset.sum_subset hs (by intro p _ hp; simp [b,hp])]
    exact Finset.sum_congr rfl fun p hp => by simp [b,hp]
  have hd : ∑ p ∈ I, d p • (p-z) = ∑ p ∈ T, v p • (p-z) := by
    rw [← Finset.sum_subset ht (by intro p _ hp; simp [d,hp])]
    exact Finset.sum_congr rfl fun p hp => by simp [d,hp]
  have hr : ∑ p ∈ I, (b p - d p) • (p-z) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hb, hd, he, sub_self]
  have h := positive_part (v := fun p => p-z) (w := fun p => b p - d p) hn hr
  have hd0 : ∀ p, 0 ≤ d p := by
    intro p
    by_cases hp : p ∈ T
    · simpa [d,hp] using (hv p hp).le
    simp [d,hp]
  rw [← Finset.sum_subset hs (by
    intro p _ hp
    simp [b,hp,max_eq_right (neg_nonpos.mpr (hd0 p))])] at h
  intro s hss
  by_contra hst
  exact hS.no_balance (w := fun p => max (b p - d p) 0) hz
    (fun _ _ => le_max_right ..) ⟨s,hss,by simpa [b,d,hss,hst] using hw s hss⟩ h

lemma Realization.subset (h : Realization X S x w t z r)
    (g : Realization X T x v u y a) (hS : legal X S)
    (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) : S ⊆ T := by
  rcases g.nonneg.eq_or_lt with hu | hu
  · exact fun p hp => (g.flat hu.symm).2 p (h.sub hp) ((h.equality g).1 p hp)
  obtain ⟨he,ht⟩ := (g.equality h).2 hu
  subst y
  have hz : z ∈ normal S := fun s hs => (h.ties s hs).trans (h.level ht)
  have hy : z ∈ normal T := fun s hs => (g.ties s hs).trans (g.level hu)
  exact hS.normal_support g.sub hX hz hy h.pos g.pos
    (h.toMix.translated.trans g.toMix.translated.symm)

lemma sector_unique (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    (hS : legal X S) (hT : legal X T) (hs : x ∈ sector X S) (ht : x ∈ sector X T) :
    S = T := by
  obtain ⟨_,_,_,_,h⟩ := sector_realization hS hX hs
  obtain ⟨_,_,_,_,g⟩ := sector_realization hT hX ht
  exact Finset.Subset.antisymm (h.subset g hS hX) (g.subset h hT hX)

lemma sector_disjoint (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    (hS : legal X S) (hT : legal X T) (hne : S ≠ T) :
    Disjoint (sector X S) (sector X T) :=
  Set.disjoint_left.mpr fun _ hs ht => hne (sector_unique hX hS hT hs ht)

lemma Realization.sublevel (h : Realization X S x w t z r) (hS : legal X S) :
    ∃ p ∈ X, dist x p < Real.sqrt 2 := by
  by_contra! hn
  have hh := h.maximal (y := x) (a := Real.sqrt 2) ⟨Real.sqrt_nonneg _,le_rfl,hn⟩
  rw [dist_self] at hh
  have hl := pow_le_pow_left₀ h.ball.nonneg h.ball.upper 2
  have hz : z = x := dist_eq_zero.mp (by nlinarith)
  have hr : r = Real.sqrt 2 := by nlinarith [h.ball.nonneg,h.ball.upper]
  have hy : z ∈ normal S := fun p hp => (h.ties p hp).trans hr
  obtain ⟨p,hp⟩ := hS.2.1
  exact hS.no_balance hy (fun s hs => (h.pos s hs).le) ⟨p,hp,h.pos p hp⟩
    (h.toMix.translated.trans (sub_eq_zero.mpr hz.symm))

lemma sector_sublevel (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    (hS : legal X S) (hs : x ∈ sector X S) : ∃ p ∈ X, dist x p < Real.sqrt 2 := by
  obtain ⟨_,_,_,_,h⟩ := sector_realization hS hX hs
  exact h.sublevel hS

lemma full_sublevel (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    (hS : legal X S) (hs : x ∈ full S) : ∃ p ∈ S, dist x p < Real.sqrt 2 := by
  have hS' : legal S S := ⟨Finset.Subset.refl _,hS.2⟩
  have hX' : (S : Set E).Pairwise fun p q => 2 ≤ dist p q := fun _ hp _ hq =>
    hX (hS.1 hp) (hS.1 hq)
  apply sector_sublevel hX' hS'
  exact mixed_mono (Y := normal S) (Z := visible S S)
    (fun z h => ⟨h,fun p hp => (h p hp).symm.le⟩) hs


end D4.Cell
