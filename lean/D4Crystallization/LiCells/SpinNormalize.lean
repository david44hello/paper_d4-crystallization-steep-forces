-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinFrame

@[expose] public section

/-!
# Completing and normalizing perpendicular columns

A zero column can be filled by any perpendicular unit vector. Consequently
length restoration by nonnegative integer powers also applies to singular
frames, without a limiting argument or a hidden nonzero assumption.
-/

noncomputable section
namespace D4.Spin
open Physical
open scoped RealInnerProductSpace

variable {x y : E} {V W : Frame} {s : ℕ}

theorem complete_unit (h : ‖x‖ = 1) : ∃ y, Good (x,y) := by
  let F := move e₁ x
  have eq : F e₁ = x := move_self (e₁_unit.trans h.symm)
  have g : Good (onFrame F refFrame) :=
    (move_motion e₁ x).good ⟨e₁_unit,e₂_unit,orth_axes⟩
  change Good (F e₁,F e₂) at g
  rw [eq] at g
  exact ⟨F e₂,g⟩

theorem scaled_unit (x : E) : ∃ u, ‖u‖ = 1 ∧ ‖x‖ • u = x := by
  by_cases h : x = 0
  · exact ⟨e₁,e₁_unit,by simp [h]⟩
  have p := norm_pos_iff.mpr h
  exact ⟨‖x‖⁻¹ • x,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
      inv_mul_cancel₀ p.ne'],by rw [smul_smul,mul_inv_cancel₀ p.ne',one_smul]⟩

theorem normalize (h : ⟪V.1,V.2⟫ = 0) :
    ∃ U, Good U ∧ byCol ‖V.1‖ ‖V.2‖ U = V := by
  obtain ⟨u,a,eq⟩ := scaled_unit V.1
  obtain ⟨v,b,eq'⟩ := scaled_unit V.2
  by_cases fst : V.1 = 0
  · obtain ⟨w,hw⟩ := complete_unit b
    have right : Good (w,v) := ⟨hw.two,hw.one,(real_inner_comm v w).trans hw.orth⟩
    exact ⟨(w,v),right,Prod.ext (by simp [byCol,fst]) eq'⟩
  by_cases snd : V.2 = 0
  · obtain ⟨w,hw⟩ := complete_unit a
    exact ⟨(u,w),hw,Prod.ext eq (by simp [byCol,snd])⟩
  have g : ⟪‖V.1‖ • u,‖V.2‖ • v⟫ = 0 := by rw [eq,eq',h]
  rw [real_inner_smul_left,real_inner_smul_right] at g
  have z := (mul_eq_zero.mp ((mul_eq_zero.mp g).resolve_left
    (norm_ne_zero_iff.mpr fst))).resolve_left (norm_ne_zero_iff.mpr snd)
  exact ⟨(u,v),⟨a,b,z⟩,Prod.ext eq eq'⟩

theorem cols_orth (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪(cols x y).1,(cols x y).2⟫ = 0 := by
  simp only [cols,inner_add_left,inner_sub_right,real_inner_self_eq_norm_sq,hx,hy,
    real_inner_comm x y]
  ring

theorem cols_len₁ (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖(cols x y).1‖^2 = 2*(1+⟪x,y⟫) := by
  simp only [cols,norm_add_sq_real,hx,hy]
  ring

theorem cols_len₂ (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖(cols x y).2‖^2 = 2*(1-⟪x,y⟫) := by
  simp only [cols,norm_sub_sq_real,hx,hy]
  ring

structure Relations (a b c d e f g : ℝ) : Prop where
  gg : g^2 = 1-c^2-d^2-f^2
  ef : e*f = -a*c-b*d
  ee : e^2 = 1-a^2-b^2

theorem relations {a b c d e f g : ℝ} (h : Good (model a b c d e f g)) :
    Relations a b c d e f g := by
  have one := h.one
  have two := h.two
  have ort : ⟪vec a b e 0,vec c d f g⟫ = 0 := h.orth
  rw [vec_inner] at ort
  change a*c + b*d + e*f + 0*g = 0 at ort
  have x := vec_sq a b e 0
  have y := vec_sq c d f g
  change ‖vec a b e 0‖ = 1 at one
  change ‖vec c d f g‖ = 1 at two
  rw [one] at x
  rw [two] at y
  constructor <;> linarith only [x,y,ort]

theorem mirror_ref : mirror refFrame = refFrame := by
  simp [mirror,onFrame,refFrame,e₁,e₂,reflect_e₄]

theorem mirror_model (a b c d e f g : ℝ) :
    mirror (model a b c d e f g) = model a b c d e f (-g) := by
  simp only [mirror,onFrame,model,reflect_e₄,neg_zero]

/-- The only identity needed from a canonical coefficient expansion. -/
def OnModel (m : ℕ) (i j : Fin (s+1)) (P : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ a b c d e f g, Relations a b c d e f g →
    (rawScore m i j refFrame (model a b c d e f g) +
      rawScore m i j refFrame (model a b c d e f (-g)))/2 = P a b c d

theorem OnModel.apply {m : ℕ} {i j : Fin (s+1)} {P : ℝ → ℝ → ℝ → ℝ → ℝ}
    (p : OnModel m i j P) (h : Good V) (k : Good W) :
    pairScore m i j V W = P ⟪V.1,W.1⟫ ⟪V.2,W.1⟫ ⟪V.1,W.2⟫ ⟪V.2,W.2⟫ := by
  obtain ⟨T,e,f,g,ht,a,b⟩ := canonical h W
  have r := ht.good k
  rw [b] at r
  rw [← ht.score m i j V W,a,b,pairScore,mirror_model,mirror_ref]
  exact p _ _ _ _ e f g (relations r)

end D4.Spin
