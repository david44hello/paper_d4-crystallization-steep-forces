-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinBlock

@[expose] public section

/-!
# Moving two orthonormal frames to canonical coordinates

Three reflections suffice. Each step fixes vectors already placed.
The alignment of the first column of the second frame works even
when its last two coordinates already vanish.
-/

noncomputable section
namespace D4.Spin
open Physical
open scoped RealInnerProductSpace Classical

structure Good (V : Frame) : Prop where
  one : ‖V.1‖ = 1
  two : ‖V.2‖ = 1
  orth : ⟪V.1,V.2⟫ = 0

structure Motion (F : E → E) : Prop where
  inner : ∀ x y, ⟪F x,F y⟫ = ⟪x,y⟫
  score : ∀ {s : ℕ} (m : ℕ) (i j : Fin (s+1)) (V W : Frame),
    pairScore m i j (onFrame F V) (onFrame F W) = pairScore m i j V W

variable {F G : E → E} {x y : E} {V W : Frame}

theorem Motion.norm (h : Motion F) (x : E) : ‖F x‖ = ‖x‖ := by
  have r := h.inner x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at r
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp r

theorem Motion.good (h : Motion F) (a : Good V) : Good (onFrame F V) :=
  ⟨(h.norm _).trans a.one,(h.norm _).trans a.two,(h.inner _ _).trans a.orth⟩

theorem Motion.comp (h : Motion F) (g : Motion G) : Motion (F ∘ G) :=
  ⟨fun x y => (h.inner _ _).trans (g.inner x y),fun m i j V W =>
    (h.score m i j (onFrame G V) (onFrame G W)).trans (g.score m i j V W)⟩

def move (x y : E) : E → E := if x = y then id else reflect (‖x-y‖⁻¹ • (x-y))

theorem normal_unit (h : x ≠ y) : ‖‖x-y‖⁻¹ • (x-y)‖ = 1 := by
  have p : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']

theorem move_motion (x y : E) : Motion (move x y) := by
  unfold move
  split
  · exact ⟨fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  · rename_i h
    exact ⟨reflect_inner (normal_unit h),fun m i j V W => pair_reflect m i j V W (normal_unit h)⟩

theorem move_self (h : ‖x‖ = ‖y‖) : move x y x = y := by
  by_cases xy : x = y
  · simp [move,xy]
  have nz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr xy)
  have t : 2*⟪x-y,x⟫ = ‖x-y‖^2 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,h,real_inner_comm y x]
    ring
  have u : 2*(‖x-y‖⁻¹ * ⟪x-y,x⟫)*‖x-y‖⁻¹ = 1 := by
    field_simp
    linarith only [t]
  rw [move,if_neg xy,reflect,real_inner_smul_left,smul_smul,u,one_smul,sub_sub_cancel]

theorem move_fix {z : E} (h : ⟪x,z⟫ = ⟪y,z⟫) : move x y z = z := by
  unfold move
  split
  · rfl
  · simp [reflect,real_inner_smul_left,inner_sub_left,h]

def e₁ := vec 1 0 0 0

def e₂ := vec 0 1 0 0

def refFrame : Frame := (e₁,e₂)

theorem e₁_unit : ‖e₁‖ = 1 := norm_of_sq (by rw [e₁,vec_sq];norm_num)

theorem e₂_unit : ‖e₂‖ = 1 := norm_of_sq (by rw [e₂,vec_sq];norm_num)

theorem first_coord (x : E) : ⟪e₁,x⟫ = x 0 := by simp [e₁,vec_inner]

theorem second_coord (x : E) : ⟪e₂,x⟫ = x 1 := by simp [e₂,vec_inner]

theorem orth_axes : ⟪e₁,e₂⟫ = 0 := by rw [first_coord];rfl

theorem reference (a : Good V) : ∃ F, Motion F ∧ onFrame F V = refFrame := by
  let T := move V.1 e₁
  have h := move_motion V.1 e₁
  have one : T V.1 = e₁ := move_self (a.one.trans e₁_unit.symm)
  have ort : ⟪T V.2,e₁⟫ = ⟪e₂,e₁⟫ := by
    rw [real_inner_comm e₁ (T V.2),real_inner_comm e₁ e₂,orth_axes,← one]
    exact (h.inner _ _).trans a.orth
  have unit : ‖T V.2‖ = ‖e₂‖ := (h.norm _).trans (a.two.trans e₂_unit.symm)
  refine ⟨move (T V.2) e₂ ∘ T,(move_motion _ _).comp h,?_⟩
  exact Prod.ext ((congrArg (move (T V.2) e₂) one).trans (move_fix ort)) (move_self unit)

theorem straighten (x : E) : ∃ G c, Motion G ∧ G e₁ = e₁ ∧ G e₂ = e₂ ∧
    G x = vec (x 0) (x 1) c 0 := by
  let c := Real.sqrt ((x 2)^2+(x 3)^2)
  let y := vec (x 0) (x 1) c 0
  have len : ‖x‖ = ‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    dsimp only [y]
    rw [← real_inner_self_eq_norm_sq x,real_inner,vec_sq]
    dsimp [c]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have one : ⟪x,e₁⟫ = ⟪y,e₁⟫ := by
    rw [real_inner_comm e₁ x,real_inner_comm e₁ y,first_coord,first_coord];rfl
  have two : ⟪x,e₂⟫ = ⟪y,e₂⟫ := by
    rw [real_inner_comm e₂ x,real_inner_comm e₂ y,second_coord,second_coord];rfl
  exact ⟨move x y,c,move_motion _ _,move_fix one,move_fix two,move_self len⟩

def model (a b c d e f g : ℝ) : Frame := (vec a b e 0,vec c d f g)

theorem canonical (h : Good V) (W : Frame) :
    ∃ T e f g, Motion T ∧ onFrame T V = refFrame ∧ onFrame T W =
      model ⟪V.1,W.1⟫ ⟪V.2,W.1⟫ ⟪V.1,W.2⟫ ⟪V.2,W.2⟫ e f g := by
  obtain ⟨F,hF,hV⟩ := reference h
  have x : F V.1 = e₁ := congrArg Prod.fst hV
  have y : F V.2 = e₂ := congrArg Prod.snd hV
  obtain ⟨G,e,hG,gx,gy,ge⟩ := straighten (F W.1)
  let T := G ∘ F
  have ht : Motion T := hG.comp hF
  have a : T V.1 = e₁ := (congrArg G x).trans gx
  have b : T V.2 = e₂ := (congrArg G y).trans gy
  refine ⟨T,e,T W.2 2,T W.2 3,ht,Prod.ext a b,?_⟩
  apply Prod.ext
  · change G (F W.1) = vec _ _ _ _
    rw [ge,← hF.inner V.1,← hF.inner V.2,x,y,first_coord,second_coord]
  · change T W.2 = vec _ _ _ _
    rw [← ht.inner V.1,← ht.inner V.2,a,b,first_coord,second_coord,vec_eta]

end D4.Spin
