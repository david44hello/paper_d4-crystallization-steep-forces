-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SectorScale

@[expose] public section

/-!
# The two normal endpoints of a four-site cell

The orthogonal complement of the affine direction has dimension one.
The length of a normal vector is strictly positive by the radius cutoff.
Paper: the doubled pyramid, `signs:double`.
-/
noncomputable section
namespace D4.Cell
open Set Module
open scoped RealInnerProductSpace

variable {X S : Finset E} {z c : E} {r : ℝ}

abbrev normals (S : Finset E) := (vectorSpan ℝ (S : Set E))ᗮ

lemma Centre.normal_vector (h : Centre S c r) (hz : z ∈ normal S) : z - c ∈ normals S := by
  have key (p : E) (hp : p ∈ S) : ⟪p-c,z-c⟫ = 0 := by
    have d := dist_inner c p z
    rw [h.eqdist p hp,dist_comm p z,hz p hp] at d
    linarith only [d,pyth h.mem h.eqdist hz]
  have le : vectorSpan ℝ (S : Set E) ≤ (Submodule.span ℝ {z-c})ᗮ := by
    rw [vectorSpan_def,Submodule.span_le]
    rintro v ⟨p,hp,q,hq,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    change ⟪p-q,z-c⟫ = 0
    rw [← sub_sub_sub_cancel_right p q c,inner_sub_left,key p hp,key q hq,sub_self]
  exact fun u hu => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (le hu)

lemma Centre.normal_of_vector (h : Centre S c r) {v : E} (hv : v ∈ normals S)
    (n : ‖v‖^2 = 2-r^2) : c+v ∈ normal S := by
  intro p hp
  have m : p-c ∈ vectorSpan ℝ (S : Set E) :=
    vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      (mem_affineSpan ℝ hp) h.mem
  have dot : ⟪p-c,v⟫ = 0 := hv _ m
  have d := dist_inner c p (c+v)
  rw [add_sub_cancel_left,dot,h.eqdist p hp,dist_comm c (c+v),dist_eq_norm (c+v) c,
    add_sub_cancel_left,n,dist_comm p] at d
  nlinarith [dist_nonneg (x := c+v) (y := p),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_nonneg 2]

lemma four_normal_rank (hS : legal X S) (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    (h4 : S.card = 4) : finrank ℝ (normals S) = 1 := by
  have hs : finrank ℝ (vectorSpan ℝ (S : Set E)) = 3 := by
    have h := (hS.indep hX).finrank_vectorSpan (n := 3) (by simp [h4])
    have e : (range fun p : S => (p : E)) = (S : Set E) := by ext; simp
    rw [e] at h
    exact h
  have h := (vectorSpan ℝ (S : Set E)).finrank_add_finrank_orthogonal
  rw [hs, show finrank ℝ E = 4 by simp [E]] at h
  unfold normals
  omega

lemma four_normal_exists (hS : legal X S) (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    (h4 : S.card = 4) : (normal S).Nonempty := by
  have n : normals S ≠ ⊥ := by
    intro e
    have h := four_normal_rank hS hX h4
    rw [e,finrank_bot] at h
    contradiction
  obtain ⟨v,hv,ne⟩ := (normals S).ne_bot_iff.mp n
  obtain ⟨c,r,hc⟩ := hS.centre hX
  have hr := pow_lt_pow_left₀ hc.small hc.nonneg (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hr
  have vp := norm_pos_iff.mpr ne
  have p := Real.sqrt_pos.mpr (sub_pos.mpr hr)
  refine ⟨_,hc.normal_of_vector ((normals S).smul_mem (Real.sqrt (2-r^2) / ‖v‖) hv) ?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos p vp),div_mul_cancel₀ _ vp.ne',
    Real.sq_sqrt (sub_nonneg.mpr hr.le)]

lemma four_normal_pair (hS : legal X S) (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q)
    (h4 : S.card = 4) (hz : z ∈ normal S) :
    ∃ y : E, z ≠ y ∧ normal S = {z,y} := by
  obtain ⟨c,r,hc⟩ := hS.centre hX
  have ne := hc.normal_ne hz
  have vn := sub_ne_zero.mpr ne
  have eq := eq_span_singleton_of_mem_of_finrank_eq_one (four_normal_rank hS hX h4)
    (hc.normal_vector hz) vn
  refine ⟨c+(c-z),?_,?_⟩
  · intro e
    apply ne
    have h : z-c = -(z-c) := by
      calc
        z-c = c+(c-z)-c := congrArg (·-c) e
        _ = _ := by abel
    have two : (2:ℝ) • (z-c) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
    exact sub_eq_zero.mp ((smul_eq_zero.mp two).resolve_left (by norm_num))
  · ext w
    rw [mem_insert_iff,mem_singleton_iff]
    constructor
    · intro hw
      have v := hc.normal_vector hw
      rw [eq,Submodule.mem_span_singleton] at v
      obtain ⟨t,ht⟩ := v
      have hwz : ‖w-c‖^2 = ‖z-c‖^2 := by
        rw [← dist_eq_norm,← dist_eq_norm,dist_comm w c,dist_comm z c]
        linarith only [pyth hc.mem hc.eqdist hw,pyth hc.mem hc.eqdist hz]
      rw [← ht,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hwz
      have te : t^2 = 1 := mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr vn))
        (hwz.trans (one_mul _).symm)
      rcases sq_eq_one_iff.mp te with e|e
      · rw [e,one_smul] at ht
        exact Or.inl (by rw [← sub_add_cancel w c, ← ht, sub_add_cancel])
      · rw [e,neg_one_smul] at ht
        right
        rw [← sub_add_cancel w c, ← ht]
        abel
    · rintro (rfl|rfl)
      · exact hz
      · exact hc.normal_opp hz

end D4.Cell
