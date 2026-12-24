-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import D4Crystallization.Proofs.Lattice
public import D4Crystallization.Proofs.Shells

/-!
# The orthogonal maps that preserve the root shell
-/

@[expose] public section
noncomputable section
namespace D4Crystallization

open Real MeasureTheory Filter
open scoped ENNReal Classical InnerProductSpace

/-- The group of linear isometries of `ℝ⁴` that map the root shell `R` into itself. -/
def rootGroup : Subgroup (E4 ≃ₗᵢ[ℝ] E4) where
  carrier := {g | ∀ r, g r ∈ R ↔ r ∈ R}
  one_mem' := by
    intro r
    rfl
  mul_mem' := by
    intro g g' hg hg' r
    exact (hg (g' r)).trans (hg' r)
  inv_mem' := by
    intro g hg r
    change g.symm r ∈ R ↔ r ∈ R
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (hg (g.symm r)).symm

private def rootAxis (i : Fin 4) : E4 :=
  WithLp.toLp 2 (fun k => if k = i then (2 : ℝ) else 0)

private lemma rootAxis_mem (i : Fin 4) : rootAxis i ∈ R := by
  rw [eq_1_3_root_shell_proof.1]
  exact Or.inl ⟨i, 1, Or.inl rfl, by simp [rootAxis]⟩

private lemma rootAxis_decomposition (v : E4) :
    v = ∑ i : Fin 4, (v i / 2) • rootAxis i := by
  ext k
  fin_cases k <;>
    simp [rootAxis, Fin.sum_univ_four, smul_eq_mul, div_eq_mul_inv] <;>
    ring

private lemma roots_determine_isometry (g g' : E4 ≃ₗᵢ[ℝ] E4)
    (h : ∀ r ∈ R, g r = g' r) : g = g' := by
  apply DFunLike.ext
  intro v
  calc
    g v = g (∑ i : Fin 4, (v i / 2) • rootAxis i) :=
      congrArg g (rootAxis_decomposition v)
    _ = ∑ i : Fin 4, (v i / 2) • g (rootAxis i) := by
      simp only [map_sum, map_smul]
    _ = ∑ i : Fin 4, (v i / 2) • g' (rootAxis i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [h (rootAxis i) (rootAxis_mem i)]
    _ = g' (∑ i : Fin 4, (v i / 2) • rootAxis i) := by
      simp only [map_sum, map_smul]
    _ = g' v := congrArg g' (rootAxis_decomposition v).symm

private lemma finite_roots : R.Finite := by
  apply Set.finite_of_ncard_ne_zero
  rw [eq_1_3_root_shell_proof.2]
  norm_num

theorem rootGroup_finite : Finite rootGroup := by
  letI : Fintype R := finite_roots.fintype
  let ρ : rootGroup → (R → R) :=
    fun g r => ⟨g.1 r.1, (g.2 r.1).2 r.2⟩
  have hρ : Function.Injective ρ := by
    intro g g' he
    apply Subtype.ext
    apply roots_determine_isometry
    intro r hr
    exact congrArg (fun f : R → R => (f ⟨r, hr⟩ : E4)) he
  exact Finite.of_injective ρ hρ

private def rootOne : E4 :=
  WithLp.toLp 2 (fun _ => (1 : ℝ))

private lemma rootOne_mem : rootOne ∈ R := by
  rw [eq_1_3_root_shell_proof.1]
  exact Or.inr (fun _ => Or.inl rfl)

private def latticeAddSubgroup : AddSubgroup E4 where
  carrier := H
  zero_mem' := sec1_1_H_lattice_covolume_proof.1
  add_mem' := by
    intro x y hx hy
    have hny : -y ∈ H := by
      simpa only [zero_sub] using
        sec1_1_H_lattice_covolume_proof.2.1
          0 sec1_1_H_lattice_covolume_proof.1 y hy
    simpa only [sub_neg_eq_add] using
      sec1_1_H_lattice_covolume_proof.2.1 x hx (-y) hny
  neg_mem' := by
    intro x hx
    simpa only [zero_sub] using
      sec1_1_H_lattice_covolume_proof.2.1
        0 sec1_1_H_lattice_covolume_proof.1 x hx

private lemma rootGroup_maps_H (g : E4 ≃ₗᵢ[ℝ] E4) (hg : g ∈ rootGroup)
    {v : E4} (hv : v ∈ H) : g v ∈ H := by
  have ha : ∀ i : Fin 4, g (rootAxis i) ∈ latticeAddSubgroup := by
    intro i
    exact ((hg (rootAxis i)).2 (rootAxis_mem i)).1
  have hs (z : Fin 4 → ℤ) :
      g (∑ i : Fin 4, z i • rootAxis i) ∈ latticeAddSubgroup := by
    rw [map_sum]
    apply latticeAddSubgroup.sum_mem
    intro i _
    rw [map_zsmul]
    exact latticeAddSubgroup.zsmul_mem (ha i) (z i)
  rcases hv with ⟨z, hz⟩ | ⟨z, hz⟩
  · have hvz : v = ∑ i : Fin 4, z i • rootAxis i := by
      ext i
      fin_cases i <;>
        simp [Fin.sum_univ_four, rootAxis, hz, zsmul_eq_mul, mul_comm] <;>
        ring
    rw [hvz]
    exact hs z
  · have hvz : v = rootOne + ∑ i : Fin 4, z i • rootAxis i := by
      ext i
      fin_cases i <;>
        simp [Fin.sum_univ_four, rootOne, rootAxis, hz, zsmul_eq_mul, mul_comm] <;>
        ring
    rw [hvz, map_add]
    exact latticeAddSubgroup.add_mem
      (((hg rootOne).2 rootOne_mem).1) (hs z)

theorem rootGroup_map_H (g : E4 ≃ₗᵢ[ℝ] E4) (hg : g ∈ rootGroup) (v : E4) : g v ∈ H ↔ v ∈ H := by
  constructor
  · intro hv
    have hi : g.symm ∈ rootGroup := rootGroup.inv_mem hg
    simpa only [LinearIsometryEquiv.symm_apply_apply] using
      rootGroup_maps_H g.symm hi hv
  · intro hv
    exact rootGroup_maps_H g hg hv

/-- An isometry that maps `R` into itself belongs to the group. -/
theorem mem_rootGroup_of_maps (g : E4 ≃ₗᵢ[ℝ] E4) (h : ∀ r ∈ R, g r ∈ R) : g ∈ rootGroup := by
  have himg : g '' R = R := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ finite_roots
    · rintro _ ⟨r, hr, rfl⟩
      exact h r hr
    · rw [Set.ncard_image_of_injective _ g.injective]
  intro r
  refine ⟨fun hr => ?_, h r⟩
  rw [← himg] at hr
  obtain ⟨s, hs, he⟩ := hr
  rwa [← g.injective he]

private lemma R_iff (x : E4) : x ∈ R ↔ (∃ k : Fin 4, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    x = WithLp.toLp 2 (fun i => if i = k then 2 * σ else 0)) ∨ ∀ i, x i = 1 ∨ x i = -1 := by
  have h := eq_1_3_root_shell_proof.1
  constructor
  · intro hx
    rw [h] at hx
    exact hx
  · intro hx
    rw [h]
    exact hx

theorem rootGroup_flip (i : Fin 4) :
    ∃ g ∈ rootGroup, ∀ v : E4, g v = WithLp.toLp 2 fun k => if k = i then -v k else v k := by
  let g : E4 ≃ₗᵢ[ℝ] E4 := LinearIsometryEquiv.piLpCongrRight 2 fun k : Fin 4 =>
    if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  have hg : ∀ v : E4, g v = WithLp.toLp 2 fun k => if k = i then -v k else v k := by
    intro v
    ext k
    simp only [g, LinearIsometryEquiv.piLpCongrRight_apply]
    by_cases hk : k = i <;> simp [hk]
  refine ⟨g, mem_rootGroup_of_maps g fun r hr => ?_, hg⟩
  rw [R_iff] at hr ⊢
  rw [hg]
  rcases hr with ⟨k, σ, hσ, rfl⟩ | h
  · by_cases hk : k = i
    · refine Or.inl ⟨k, -σ, by rcases hσ with rfl | rfl <;> simp, ?_⟩
      ext l
      by_cases hl : l = i
      · subst hl; simp [hk]
      · have : l ≠ k := fun h => hl (h.trans hk)
        simp [hl, this]
    · refine Or.inl ⟨k, σ, hσ, ?_⟩
      ext l
      by_cases hl : l = i
      · subst hl
        have : l ≠ k := fun h => hk h.symm
        simp [this]
      · simp [hl]
  · refine Or.inr fun l => ?_
    by_cases hl : l = i
    · rcases h l with h1 | h1 <;> simp [hl, hl ▸ h1]
    · simpa [hl] using h l

theorem rootGroup_perm (σ : Equiv.Perm (Fin 4)) :
    ∃ g ∈ rootGroup, ∀ v : E4, g v = WithLp.toLp 2 fun k => v (σ k) := by
  let g : E4 ≃ₗᵢ[ℝ] E4 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm
  have hg : ∀ v : E4, g v = WithLp.toLp 2 fun k => v (σ k) := by
    intro v
    ext k
    simp [g, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Function.comp_def]
  refine ⟨g, mem_rootGroup_of_maps g fun r hr => ?_, hg⟩
  rw [R_iff] at hr ⊢
  rw [hg]
  rcases hr with ⟨k, τ, hτ, rfl⟩ | h
  · refine Or.inl ⟨σ.symm k, τ, hτ, ?_⟩
    ext l
    by_cases hl : σ l = k
    · have : l = σ.symm k := by rw [← hl, Equiv.symm_apply_apply]
      simp [hl, ← this]
    · have : l ≠ σ.symm k := fun h => hl (by rw [h, Equiv.apply_symm_apply])
      simp [hl, this]
  · exact Or.inr fun l => h (σ l)

/-- Inner products of vectors of `H` are even integers. -/
theorem H_inner_even {v w : E4} (hv : v ∈ H) (hw : w ∈ H) : ∃ k : ℤ, ⟪v, w⟫_ℝ = 2 * k := by
  obtain ⟨a, ha⟩ := sec1_1_H_norms_proof.2.1 v hv
  obtain ⟨b, hb⟩ := sec1_1_H_norms_proof.2.1 w hw
  obtain ⟨c, hc⟩ := sec1_1_H_norms_proof.2.1 (v - w) (sec1_1_H_lattice_covolume_proof.2.1 v hv w hw)
  refine ⟨(a : ℤ) + b - c, ?_⟩
  have h := norm_sub_sq_real v w
  push_cast
  linarith

theorem H_zsmul_sub {v a : E4} (hv : v ∈ H) (ha : a ∈ H) (k : ℤ) : v - (k : ℝ) • a ∈ H := by
  have h1 : (k : ℝ) • a = k • a := by rw [Int.cast_smul_eq_zsmul]
  rw [h1]
  exact latticeAddSubgroup.sub_mem hv (latticeAddSubgroup.zsmul_mem ha k)

/-- The reflection in a root belongs to the group. -/
theorem rootGroup_reflection (a : E4) (ha : a ∈ R) : ∃ g ∈ rootGroup, ∀ v : E4, g v = v - (⟪a, v⟫_ℝ / 2) • a := by
  let g : E4 ≃ₗᵢ[ℝ] E4 := ((ℝ ∙ a).reflection).trans (LinearIsometryEquiv.neg ℝ)
  have hg : ∀ v : E4, g v = v - (⟪a, v⟫_ℝ / 2) • a := by
    intro v
    simp only [g, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_neg, Submodule.reflection_singleton_apply, ha.2]
    rw [neg_sub, ← smul_assoc]
    congr 2
    simp
    ring
  refine ⟨g, mem_rootGroup_of_maps g fun r hr => ⟨?_, by rw [LinearIsometryEquiv.norm_map]; exact hr.2⟩, hg⟩
  obtain ⟨k, hk⟩ := H_inner_even ha.1 hr.1
  rw [hg, hk, mul_div_cancel_left₀ _ (two_ne_zero)]
  exact H_zsmul_sub hr.1 ha.1 k

/-- Two roots whose difference is a root are exchanged by a reflection. -/
theorem rootGroup_swap {r s : E4} (hr : r ∈ R) (hs : s ∈ R) (h : r - s ∈ R) : ∃ g ∈ rootGroup, g r = s := by
  obtain ⟨g, hg, hgv⟩ := rootGroup_reflection (r - s) h
  refine ⟨g, hg, ?_⟩
  have h1 := norm_sub_sq_real r s
  rw [h.2, hr.2, hs.2] at h1
  have h2 : ⟪r - s, r⟫_ℝ = 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hr.2, real_inner_comm]
    linarith
  rw [hgv, h2]
  simp

private lemma to_rootOne (r : E4) (hr : r ∈ R) : ∃ g ∈ rootGroup, g r = rootOne := by
  have hplus : ∀ k : Fin 4, ∃ g ∈ rootGroup, g (rootAxis k) = rootOne := by
    intro k
    refine rootGroup_swap (rootAxis_mem k) rootOne_mem ((R_iff _).2 (Or.inr fun i => ?_))
    by_cases hi : i = k <;> simp [rootAxis, rootOne, hi] <;> norm_num
  have hpm : ∀ (k : Fin 4) (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ∃ g ∈ rootGroup, g (WithLp.toLp 2 (fun i => if i = k then 2 * σ else 0)) = rootOne := by
    rintro k σ (rfl | rfl)
    · simpa [rootAxis] using hplus k
    · obtain ⟨g, hg, hgk⟩ := hplus k
      obtain ⟨f, hf, hfv⟩ := rootGroup_reflection (rootAxis k) (rootAxis_mem k)
      refine ⟨g * f, rootGroup.mul_mem hg hf, ?_⟩
      have h1 : (WithLp.toLp 2 (fun i => if i = k then 2 * (-1 : ℝ) else 0) : E4) = -rootAxis k := by
        ext i
        by_cases hi : i = k <;> simp [rootAxis, hi]
      change g (f _) = rootOne
      have h2 : ⟪rootAxis k, rootAxis k⟫_ℝ = 4 := by
        rw [real_inner_self_eq_norm_sq, (rootAxis_mem k).2]
        norm_num
      have h3 : f (-rootAxis k) = rootAxis k := by
        rw [hfv, inner_neg_right, h2]
        module
      rw [h1, h3, hgk]
  rcases (R_iff r).1 hr with ⟨k, σ, hσ, rfl⟩ | h
  · exact hpm k σ hσ
  · obtain ⟨g, hg, hgr⟩ := hpm 0 (r 0) (h 0)
    have hs : (WithLp.toLp 2 (fun i => if i = 0 then 2 * r 0 else 0) : E4) ∈ R := (R_iff _).2 (Or.inl ⟨0, r 0, h 0, rfl⟩)
    obtain ⟨f, hf, hfr⟩ := rootGroup_swap hr hs ((R_iff _).2 (Or.inr fun i => by
      by_cases hi : i = 0
      · subst hi
        rcases h 0 with h0 | h0 <;> simp [h0] <;> norm_num
      · simpa [hi] using h i))
    exact ⟨g * f, rootGroup.mul_mem hg hf, by change g (f r) = rootOne; rw [hfr, hgr]⟩

theorem rootGroup_transitive (r : E4) (hr : r ∈ R) (r' : E4) (hr' : r' ∈ R) : ∃ g ∈ rootGroup, g r = r' := by
  obtain ⟨g, hg, hgr⟩ := to_rootOne r hr
  obtain ⟨f, hf, hfr⟩ := to_rootOne r' hr'
  refine ⟨f⁻¹ * g, rootGroup.mul_mem (rootGroup.inv_mem hf) hg, ?_⟩
  change f.symm (g r) = r'
  rw [hgr, ← hfr, LinearIsometryEquiv.symm_apply_apply]

/-- The root shell as a finite set. -/
theorem R_finite : R.Finite := by
  exact finite_roots

/-- Averages over the group are averages over the 24 roots. -/
theorem rootGroup_average [Fintype rootGroup] (φ : E4 → ℝ) (r : E4) (hr : r ∈ R) :
    24 * ∑ g : rootGroup, φ ((g : E4 ≃ₗᵢ[ℝ] E4) r) = Fintype.card rootGroup * ∑ s ∈ R_finite.toFinset, φ s := by
  have h1 : ∀ g : rootGroup, ∑ s ∈ R_finite.toFinset, φ ((g : E4 ≃ₗᵢ[ℝ] E4) s) = ∑ s ∈ R_finite.toFinset, φ s := by
    intro g
    refine Finset.sum_nbij' (fun s => (g : E4 ≃ₗᵢ[ℝ] E4) s) (fun s => (g : E4 ≃ₗᵢ[ℝ] E4).symm s) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      exact R_finite.mem_toFinset.2 ((g.2 s).2 (R_finite.mem_toFinset.1 hs))
    · intro s hs
      have hs := R_finite.mem_toFinset.1 hs
      exact R_finite.mem_toFinset.2 ((g.2 _).1 (by rwa [LinearIsometryEquiv.apply_symm_apply]))
    · intro s _
      simp
    · intro s _
      simp
    · intro s _
      rfl
  have h2 : ∀ s ∈ R_finite.toFinset, ∑ g : rootGroup, φ ((g : E4 ≃ₗᵢ[ℝ] E4) s) = ∑ g : rootGroup, φ ((g : E4 ≃ₗᵢ[ℝ] E4) r) := by
    intro s hs
    obtain ⟨k, hk, hkr⟩ := rootGroup_transitive r hr s (R_finite.mem_toFinset.1 hs)
    refine Fintype.sum_equiv (Equiv.mulRight (⟨k, hk⟩ : rootGroup)) _ _ fun g => ?_
    rw [← hkr]
    rfl
  have h3 : R_finite.toFinset.card = 24 := by
    rw [← Set.ncard_eq_toFinset_card R R_finite]
    exact eq_1_3_root_shell_proof.2
  calc 24 * ∑ g : rootGroup, φ ((g : E4 ≃ₗᵢ[ℝ] E4) r)
      = ∑ _s ∈ R_finite.toFinset, ∑ g : rootGroup, φ ((g : E4 ≃ₗᵢ[ℝ] E4) r) := by rw [Finset.sum_const, h3, nsmul_eq_mul]; norm_num
    _ = ∑ s ∈ R_finite.toFinset, ∑ g : rootGroup, φ ((g : E4 ≃ₗᵢ[ℝ] E4) s) := Finset.sum_congr rfl fun s hs => (h2 s hs).symm
    _ = ∑ g : rootGroup, ∑ s ∈ R_finite.toFinset, φ ((g : E4 ≃ₗᵢ[ℝ] E4) s) := Finset.sum_comm
    _ = ∑ _g : rootGroup, ∑ s ∈ R_finite.toFinset, φ s := Finset.sum_congr rfl fun g _ => h1 g
    _ = Fintype.card rootGroup * ∑ s ∈ R_finite.toFinset, φ s := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- An isometry that maps `R` close to `R` is close to an element of the group. -/
theorem rootGroup_near : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ P : E4 ≃ₗᵢ[ℝ] E4,
    (∀ r ∈ R, ∃ r' ∈ R, ‖P r - r'‖ ≤ ε) → ∃ g ∈ rootGroup, ∀ v : E4, ‖P v - g v‖ ≤ C * ε * ‖v‖ := by
  refine ⟨1 / 10, 2, by norm_num, by norm_num, fun ε hε hε0 P hP => ?_⟩
  choose t ht hd using fun i : Fin 4 => hP (rootAxis i) (rootAxis_mem i)
  have hax : ∀ i j : Fin 4, ⟪rootAxis i, rootAxis j⟫_ℝ = if i = j then 4 else 0 := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;> simp [rootAxis, dotProduct, Fin.sum_univ_four] <;> norm_num
  have horth : ∀ i j : Fin 4, i ≠ j → ⟪t i, t j⟫_ℝ = 0 := by
    intro i j hij
    obtain ⟨k, hk⟩ := H_inner_even (ht i).1 (ht j).1
    have h1 : ⟪t i, t j⟫_ℝ = ⟪P (rootAxis i), P (rootAxis j)⟫_ℝ - ⟪P (rootAxis i) - t i, P (rootAxis j)⟫_ℝ - ⟪t i, P (rootAxis j) - t j⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [LinearIsometryEquiv.inner_map_map, hax, if_neg hij] at h1
    have h2 := abs_real_inner_le_norm (P (rootAxis i) - t i) (P (rootAxis j))
    have h3 := abs_real_inner_le_norm (t i) (P (rootAxis j) - t j)
    rw [LinearIsometryEquiv.norm_map, (rootAxis_mem j).2] at h2
    rw [(ht i).2] at h3
    have h4 : |⟪t i, t j⟫_ℝ| < 2 := by
      have := hd i
      have := hd j
      rw [abs_le] at h2 h3
      rw [h1, abs_lt]
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    rw [hk, abs_lt] at h4
    have h5 : k = 0 := by
      have h6 : (-1 : ℝ) < k := by linarith [h4.1]
      have h7 : (k : ℝ) < 1 := by linarith [h4.2]
      have h6' : -1 < k := by exact_mod_cast h6
      have h7' : k < 1 := by exact_mod_cast h7
      omega
    rw [hk, h5]
    simp
  have hon : Orthonormal ℝ fun i : Fin 4 => (1 / 2 : ℝ) • t i := by
    constructor
    · intro i
      rw [norm_smul, (ht i).2]
      norm_num
    · intro i j hij
      change ⟪(1 / 2 : ℝ) • t i, (1 / 2 : ℝ) • t j⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right, horth i j hij]
      simp
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range fun i : Fin 4 => (1 / 2 : ℝ) • t i) := by
    have h := hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
    rw [h]
  let b : OrthonormalBasis (Fin 4) ℝ E4 := OrthonormalBasis.mk hon hspan
  have hb : ∀ i, b i = (1 / 2 : ℝ) • t i := fun i => by simp [b]
  let g : E4 ≃ₗᵢ[ℝ] E4 := b.repr.symm
  have hga : ∀ i, g (rootAxis i) = t i := by
    intro i
    have h1 : rootAxis i = (2 : ℝ) • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      by_cases hk : k = i <;> simp [rootAxis, hk]
    rw [h1, map_smul]
    change (2 : ℝ) • b.repr.symm (EuclideanSpace.single i 1) = t i
    rw [b.repr_symm_single, hb, smul_smul]
    norm_num
  have hclose : ∀ v : E4, ‖P v - g v‖ ≤ 2 * ε * ‖v‖ := by
    intro v
    have h1 : P v - g v = ∑ i : Fin 4, (v i / 2) • (P (rootAxis i) - t i) := by
      conv_lhs => rw [rootAxis_decomposition v]
      simp only [map_sum, map_smul, hga, smul_sub, Finset.sum_sub_distrib]
    rw [h1]
    calc ‖∑ i : Fin 4, (v i / 2) • (P (rootAxis i) - t i)‖ ≤ ∑ i : Fin 4, ‖(v i / 2) • (P (rootAxis i) - t i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 4, ‖v‖ / 2 * ε := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        refine mul_le_mul ?_ (hd i) (norm_nonneg _) (by positivity)
        rw [norm_div, Real.norm_ofNat]
        have : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i
        linarith
      _ = 2 * ε * ‖v‖ := by simp; ring
  refine ⟨g, mem_rootGroup_of_maps g fun r hr => ?_, hclose⟩
  obtain ⟨r', hr', hrd⟩ := hP r hr
  have hint : ∃ z : Fin 4 → ℤ, ∀ i, r i = z i := by
    rcases hr.1 with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact ⟨fun i => 2 * z i, fun i => by rw [hz i]; push_cast; ring⟩
    · exact ⟨fun i => 1 + 2 * z i, fun i => by rw [hz i]; push_cast; ring⟩
  obtain ⟨z, hz⟩ := hint
  have h2g : g r + g r = ∑ i : Fin 4, z i • t i := by
    have h1 : r + r = ∑ i : Fin 4, z i • rootAxis i := by
      conv_lhs => rw [rootAxis_decomposition r]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_smul, hz i, ← Int.cast_smul_eq_zsmul ℝ]
      congr 1
      ring
    rw [← map_add, h1, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hga]
  have hmem : (g r + g r) - (r' + r') ∈ H := by
    refine latticeAddSubgroup.sub_mem ?_ (latticeAddSubgroup.add_mem hr'.1 hr'.1)
    rw [h2g]
    exact latticeAddSubgroup.sum_mem fun i _ => latticeAddSubgroup.zsmul_mem (ht i).1 (z i)
  have hn : ‖g r - r'‖ ≤ 5 * ε := by
    have h1 := hclose r
    rw [hr.2] at h1
    have h2 : g r - r' = (P r - r') - (P r - g r) := by abel
    rw [h2]
    exact (norm_sub_le _ _).trans (by linarith)
  have hzero : (g r + g r) - (r' + r') = 0 := by
    by_contra hne
    have h1 := sec1_1_H_norms_proof.1 _ hmem hne
    have h2 : (g r + g r) - (r' + r') = (2 : ℝ) • (g r - r') := by module
    rw [h2, norm_smul] at h1
    norm_num at h1
    linarith
  have heq : g r = r' := by
    have h2 : (g r + g r) - (r' + r') = (2 : ℝ) • (g r - r') := by module
    rw [h2, smul_eq_zero] at hzero
    rcases hzero with h | h
    · norm_num at h
    · exact sub_eq_zero.1 h
  rwa [heq]

theorem rootGroup_eq_of_near (g : E4 ≃ₗᵢ[ℝ] E4) (hg : g ∈ rootGroup) (g' : E4 ≃ₗᵢ[ℝ] E4) (hg' : g' ∈ rootGroup)
    (h : ∀ r ∈ R, ‖g r - g' r‖ < 2) : g = g' := by
  apply roots_determine_isometry
  intro r hr
  by_contra hne
  have hgr : g r ∈ R := (hg r).2 hr
  have hgr' : g' r ∈ R := (hg' r).2 hr
  have hH : g r - g' r ∈ H :=
    sec1_1_H_lattice_covolume_proof.2.1
      (g r) hgr.1 (g' r) hgr'.1
  have hbound : 2 ≤ ‖g r - g' r‖ :=
    sec1_1_H_norms_proof.1 _ hH (sub_ne_zero.mpr hne)
  exact (not_lt_of_ge hbound) (h r hr)

/-- Every root is `s`, `-s` or `s₁ - s₂` with `s, s₁, s₂` in the set `{-r} ∪ {s ∈ R : r + s ∈ R}`. -/
theorem root_from_star (r : E4) (hr : r ∈ R) (t : E4) (ht : t ∈ R) :
    ∃ s₁ s₂ : E4, (s₁ = 0 ∨ s₁ = -r ∨ (s₁ ∈ R ∧ r + s₁ ∈ R)) ∧ (s₂ = 0 ∨ s₂ = -r ∨ (s₂ ∈ R ∧ r + s₂ ∈ R)) ∧
      t = s₁ - s₂ := by
  obtain ⟨k, hk⟩ := H_inner_even hr.1 ht.1
  have hneg : ∀ s ∈ R, -s ∈ R := fun s hs =>
    ⟨by rw [← zero_sub]; exact sec1_1_H_lattice_covolume_proof.2.1 0 sec1_1_H_lattice_covolume_proof.1 s hs.1, by rw [norm_neg]; exact hs.2⟩
  have hcs := abs_real_inner_le_norm r t
  rw [hr.2, ht.2, hk, abs_le] at hcs
  have hk1 : -2 ≤ k := by
    have : (-2 : ℝ) ≤ k := by linarith [hcs.1]
    exact_mod_cast this
  have hk2 : k ≤ 2 := by
    have : (k : ℝ) ≤ 2 := by linarith [hcs.2]
    exact_mod_cast this
  have hadd := norm_add_sq_real r t
  have hsub := norm_sub_sq_real r t
  rw [hr.2, ht.2, hk] at hadd hsub
  have hnorm2 : ∀ x : E4, ‖x‖ ^ 2 = 4 → ‖x‖ = 2 := fun x hx => by nlinarith [norm_nonneg x]
  have haddH : r + t ∈ H := latticeAddSubgroup.add_mem hr.1 ht.1
  have hsubH : r - t ∈ H := latticeAddSubgroup.sub_mem hr.1 ht.1
  obtain rfl | rfl | rfl | rfl | rfl : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · have h1 : r + t = 0 := by
      have : ‖r + t‖ ^ 2 = 0 := by rw [hadd]; push_cast; ring
      exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)
    refine ⟨-r, 0, Or.inr (Or.inl rfl), Or.inl rfl, ?_⟩
    rw [sub_zero]
    exact (neg_eq_of_add_eq_zero_right h1).symm
  · refine ⟨t, 0, Or.inr (Or.inr ⟨ht, haddH, hnorm2 _ (by rw [hadd]; push_cast; ring)⟩), Or.inl rfl, by rw [sub_zero]⟩
  · -- orthogonal roots: transport to `r = 2 e₀`
    obtain ⟨g, hg, hgr⟩ := rootGroup_transitive (rootAxis 0) (rootAxis_mem 0) r hr
    have hrr : g.symm r = rootAxis 0 := by rw [← hgr, LinearIsometryEquiv.symm_apply_apply]
    have ht' : g.symm t ∈ R := (hg _).1 (by rwa [LinearIsometryEquiv.apply_symm_apply])
    have h0 : (g.symm t) 0 = 0 := by
      have h1 : ⟪g.symm r, g.symm t⟫_ℝ = 0 := by rw [LinearIsometryEquiv.inner_map_map, hk]; simp
      rw [hrr, EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa [rootAxis, dotProduct, Fin.sum_univ_four] using h1
    rcases (R_iff _).1 ht' with ⟨l, σ, hσ, hl⟩ | h
    · have hl0 : l ≠ 0 := by
        rintro rfl
        rw [hl] at h0
        rcases hσ with rfl | rfl <;> simp at h0
      let s : E4 := WithLp.toLp 2 fun i => if i = 0 then -1 else if i = l then -σ else 1
      have hs : s ∈ R := (R_iff _).2 (Or.inr fun i => by
        by_cases hi : i = 0
        · simp [s, hi]
        · by_cases hi' : i = l
          · rcases hσ with rfl | rfl <;> simp [s, hi', hl0]
          · simp [s, hi, hi'])
      have hs1 : rootAxis 0 + s ∈ R := (R_iff _).2 (Or.inr fun i => by
        by_cases hi : i = 0
        · simp [s, rootAxis, hi]; norm_num
        · by_cases hi' : i = l
          · rcases hσ with rfl | rfl <;> simp [s, rootAxis, hi', hl0]
          · simp [s, rootAxis, hi, hi'])
      have hts : g.symm t + s ∈ R := (R_iff _).2 (Or.inr fun i => by
        rw [hl]
        by_cases hi : i = 0
        · simp [s, hi, hl0.symm]
        · by_cases hi' : i = l
          · rcases hσ with rfl | rfl <;> simp [s, hi', hl0] <;> norm_num
          · simp [s, hi, hi'])
      have hts1 : rootAxis 0 + (g.symm t + s) ∈ R := (R_iff _).2 (Or.inr fun i => by
        rw [hl]
        by_cases hi : i = 0
        · simp [s, rootAxis, hi, hl0.symm]; norm_num
        · by_cases hi' : i = l
          · rcases hσ with rfl | rfl <;> simp [s, rootAxis, hi', hl0] <;> norm_num
          · simp [s, rootAxis, hi, hi'])
      refine ⟨g (g.symm t + s), g s, Or.inr (Or.inr ⟨(hg _).2 hts, ?_⟩), Or.inr (Or.inr ⟨(hg _).2 hs, ?_⟩), ?_⟩
      · rw [← hgr, ← map_add]
        exact (hg _).2 hts1
      · rw [← hgr, ← map_add]
        exact (hg _).2 hs1
      · rw [map_add, LinearIsometryEquiv.apply_symm_apply]
        abel
    · rcases h 0 with h1 | h1 <;> rw [h0] at h1 <;> norm_num at h1
  · refine ⟨0, -t, Or.inl rfl, Or.inr (Or.inr ⟨hneg t ht, ?_⟩), by rw [zero_sub, neg_neg]⟩
    rw [← sub_eq_add_neg]
    exact ⟨hsubH, hnorm2 _ (by rw [hsub]; push_cast; ring)⟩
  · have h1 : r - t = 0 := by
      have : ‖r - t‖ ^ 2 = 0 := by rw [hsub]; push_cast; ring
      exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)
    refine ⟨0, -r, Or.inl rfl, Or.inr (Or.inl rfl), ?_⟩
    rw [zero_sub, neg_neg]
    exact (sub_eq_zero.1 h1).symm

end D4Crystallization
