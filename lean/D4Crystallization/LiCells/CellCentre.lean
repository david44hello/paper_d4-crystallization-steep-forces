-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CellObtuse

@[expose] public section

/-! # Circumcentres of strict labels

Projection gives an equidistant point in the affine span with smaller
or equal radius. The sign lemma makes every affine coefficient positive.
Paper: strict centering, `partition:centering`.
-/

noncomputable section
open scoped RealInnerProductSpace
open EuclideanGeometry
namespace D4.Cell

variable {X S T : Finset E} {z c p q : E} {a r : ℝ}

/-- An affine expression on a finite set, with weights defined on the ambient space. -/
lemma weights_of_mem (hc : c ∈ affineSpan ℝ (S : Set E)) :
    ∃ w : E → ℝ, (∑ s ∈ S, w s) = 1 ∧ c = ∑ s ∈ S, w s • s := by
  classical
  have hc' : c ∈ affineSpan ℝ (Set.range fun s : S => (s : E)) := by
    simpa using hc
  obtain ⟨v,hv,hc''⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hc'
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hv] at hc''
  let w : E → ℝ := fun s => if h : s ∈ S then v ⟨s,h⟩ else 0
  refine ⟨w, ?_, ?_⟩
  · rw [← Finset.sum_attach, ← Finset.univ_eq_attach]
    simpa [w] using hv
  · rw [← Finset.sum_attach, ← Finset.univ_eq_attach]
    simpa [w] using hc''

lemma balanced {w : E → ℝ} (hw : (∑ s ∈ S, w s) = 1)
    (hc : c = ∑ s ∈ S, w s • s) : (∑ s ∈ S, w s • (s-c)) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul, ← hc, sub_self]

/-- Pythagoras for two equidistant points, one in the affine span. -/
lemma pyth (hc : c ∈ affineSpan ℝ (S : Set E))
    (hr : ∀ s ∈ S, dist c s = r) (hz : ∀ s ∈ S, dist z s = a) :
    a^2 = r^2 + dist c z ^ 2 := by
  obtain ⟨w,hw,hc'⟩ := weights_of_mem hc
  have hb := balanced hw hc'
  have he : (∑ s ∈ S, w s * (2 * ⟪s - c, z - c⟫)) = 0 := by
    simp_rw [mul_left_comm (w _) 2, ← Finset.mul_sum, ← real_inner_smul_left,
      ← sum_inner, hb, inner_zero_left, mul_zero]
  have hs : ∀ s ∈ S, 2 * ⟪s - c, z - c⟫ = r^2 + dist c z ^ 2 - a^2 := by
    intro s h
    rw [dist_inner, hr s h, dist_comm s z, hz s h]
  rw [Finset.sum_congr rfl (fun s h => congrArg (w s * ·) (hs s h)),
    ← Finset.sum_mul, hw, one_mul] at he
  linarith

structure Centre (S : Finset E) (c : E) (r : ℝ) : Prop where
  mem : c ∈ affineSpan ℝ (S : Set E)
  nonneg : 0 ≤ r
  small : r < Real.sqrt 2
  eqdist : ∀ p ∈ S, dist c p = r
  interior : ∃ w : E → ℝ, (∀ p ∈ S, 0 < w p) ∧ (∑ p ∈ S, w p) = 1 ∧
    c = ∑ p ∈ S, w p • p

lemma legal.centre (hS : legal X S)
    (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) :
    ∃ c r, Centre S c r := by
  obtain ⟨hs, ⟨p,hp⟩, z, a, ha, hz⟩ := hS
  have ha0 : 0 ≤ a := (hz p hp) ▸ dist_nonneg
  let U := affineSpan ℝ (S : Set E)
  have hU : (S : Set E) ⊆ U := subset_affineSpan ℝ _
  let _ : Nonempty U := ⟨⟨p,hU hp⟩⟩
  let c : E := orthogonalProjection U z
  have hc : c ∈ U := orthogonalProjection_mem z
  obtain ⟨r,hr⟩ := (exists_dist_eq_iff_exists_dist_orthogonalProjection_eq hU z).mp
    ⟨a,fun s h => (dist_comm s z).trans (hz s h)⟩
  have hd : ∀ s ∈ S, dist c s = r := fun s h => (dist_comm c s).trans (hr s h)
  have hr0 : 0 ≤ r := (hd p hp) ▸ dist_nonneg
  have hl : r < Real.sqrt 2 := lt_of_le_of_lt (by
    nlinarith [pyth (S := S) hc hd hz, sq_nonneg (dist c z)]) ha
  refine ⟨c,r,hc,hr0,hl,hd,?_⟩
  obtain ⟨w,hw,hcw⟩ := weights_of_mem (S := S) hc
  refine ⟨w,?_,hw,hcw⟩
  apply all_positive (v := fun s => s - c) _ (balanced hw hcw)
  · by_contra! hn
    have := Finset.sum_nonpos hn
    linarith
  · intro i hi j hj hij
    exact obtuse ((hd i hi).trans_lt hl) ((hd j hj).trans_lt hl) (hX (hs hi) (hs hj) hij)

lemma Centre.outside (h : Centre S c r) (hS : S ⊆ X)
    (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    (hp : p ∈ X) (hpn : p ∉ S) : r < dist c p := by
  by_contra! hn
  obtain ⟨w,hw,hm,he⟩ := h.interior
  have hs : S.Nonempty := by
    by_contra! hem
    simp [hem] at hm
  have hneg : ⟪∑ s ∈ S, w s • (s - c), p - c⟫ < 0 := by
    rw [sum_inner]
    refine Finset.sum_neg (fun s hs' => ?_) hs
    rw [real_inner_smul_left]
    exact mul_neg_of_pos_of_neg (hw s hs') (obtuse ((h.eqdist s hs').trans_lt h.small)
      (hn.trans_lt h.small) (hX (hS hs') hp (fun e => hpn (e ▸ hs'))))
  rw [balanced hm he, inner_zero_left] at hneg
  exact lt_irrefl _ hneg

lemma Centre.unique (h : Centre S c r) (hz : z ∈ affineSpan ℝ (S : Set E))
    (he : ∀ s ∈ S, dist z s = a) : c = z := by
  have h1 := pyth h.mem h.eqdist he
  have h2 := pyth hz he h.eqdist
  rw [dist_comm z c] at h2
  exact dist_eq_zero.mp (by nlinarith)

lemma Centre.radius_le (h : Centre S c r) (hz : ∀ p ∈ S, dist z p = a) : r ≤ a := by
  obtain ⟨w,_,hw,_⟩ := h.interior
  have hs : S.Nonempty := by
    by_contra! hem
    simp [hem] at hw
  obtain ⟨p,hp⟩ := hs
  have ha : 0 ≤ a := (hz p hp) ▸ dist_nonneg
  nlinarith [pyth h.mem h.eqdist hz, sq_nonneg (dist c z)]

lemma Centre.face_le (h : Centre S c r) (hT : T ⊆ S) (k : Centre T z a) : a ≤ r :=
  k.radius_le (z := c) fun p hp => h.eqdist p (hT hp)

lemma legal.normal_empty (hS : legal X S)
    (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) (hk : S.card = 5) :
    normal S = ∅ := by
  obtain ⟨c,r,h⟩ := hS.centre hX
  have ht : affineSpan ℝ (S : Set E) = ⊤ := by
    have he := (hS.indep hX).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [hk,E,finrank_euclideanSpace])
    simpa using he
  apply Set.eq_empty_of_forall_notMem
  intro z hz
  have he := h.unique (z := z) (by rw [ht]; trivial) hz
  obtain ⟨p,hp⟩ := hS.2.1
  exact h.small.ne ((h.eqdist p hp).symm.trans (by rw [he]; exact hz p hp))

lemma Centre.normal_ne (h : Centre S c r) (hz : z ∈ normal S) : z ≠ c := by
  have he := pyth h.mem h.eqdist hz
  rintro rfl
  rw [dist_self] at he
  have hlt := pow_lt_pow_left₀ h.small h.nonneg (by decide : 2 ≠ 0)
  linarith

lemma Centre.normal_opp (h : Centre S c r) (hz : z ∈ normal S) :
    c + (c-z) ∈ normal S := by
  intro p hp
  have he := pyth h.mem h.eqdist hz
  have ho := dist_inner c p z
  rw [h.eqdist p hp, dist_comm p z, hz p hp] at ho
  have h1 : ⟪p-c, z-c⟫ = 0 := by linarith
  have h2 : c + (c-z) - c = -(z-c) := by abel
  have h3 := dist_inner c p (c + (c-z))
  rw [h2, inner_neg_right, h1, h.eqdist p hp, dist_comm p] at h3
  have h4 : dist c (c + (c-z)) = dist c z := by
    rw [dist_comm, dist_eq_norm, h2, norm_neg, ← dist_eq_norm, dist_comm]
  rw [h4] at h3
  nlinarith [dist_nonneg (x := c + (c-z)) (y := p), Real.sqrt_nonneg 2]


end D4.Cell
