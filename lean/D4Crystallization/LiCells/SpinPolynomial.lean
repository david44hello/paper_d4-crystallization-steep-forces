-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinNormalize

@[expose] public section

/-!
# Physical evaluation of a canonical frame polynomial

In each monomial the four omitted powers of the lengths are even and
nonnegative. Recording the witnesses p,q,r,t as natural numbers avoids
unchecked integer division and permits zero columns throughout.
-/

noncomputable section
namespace D4.Spin
open Physical
open scoped RealInnerProductSpace

variable {s m : ℕ} {i j : Fin (s+1)} {V W : Frame}

structure Term where
  coeff : ℝ
  u : ℕ
  v : ℕ
  w : ℕ
  z : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  t : ℕ

def Term.Valid (T : Term) (m : ℕ) (i j : Fin (s+1)) : Prop :=
  m+(s-i.val) = T.u+T.w+2*T.p ∧ m+i.val = T.v+T.z+2*T.q ∧
  m+(s-j.val) = T.u+T.v+2*T.r ∧ m+j.val = T.w+T.z+2*T.t

def Term.top (T : Term) (a b c d : ℝ) : ℝ :=
  T.coeff * a^T.u * b^T.v * c^T.w * d^T.z

def Term.restore (T : Term) (a b c d A B C D : ℝ) : ℝ :=
  T.top a b c d * A^T.p * B^T.q * C^T.r * D^T.t

theorem Term.scaling {T : Term} (h : T.Valid m i j) (a b c d A B C D : ℝ) :
    T.restore (A*C*a) (B*C*b) (A*D*c) (B*D*d) (A^2) (B^2) (C^2) (D^2) =
    colScale m i A B * colScale m j C D * T.top a b c d := by
  obtain ⟨one,two,three,four⟩ := h
  simp only [restore,top,colScale,one,two,three,four,mul_pow,pow_add,pow_mul]
  ring

abbrev Terms := List Term

def top (P : Terms) (a b c d : ℝ) : ℝ := (P.map fun T => T.top a b c d).sum

def restore (P : Terms) (a b c d A B C D : ℝ) : ℝ :=
  (P.map fun T => T.restore a b c d A B C D).sum

def crossed (P : Terms) (u v a b c d : ℝ) : ℝ :=
  restore P (a+b+c+d) (a+b-c-d) (a-b+c-d) (a-b-c+d)
    (2*(1+u)) (2*(1-u)) (2*(1+v)) (2*(1-v))

theorem scaling {P : Terms} (h : ∀ T ∈ P, T.Valid m i j) (a b c d A B C D : ℝ) :
    restore P (A*C*a) (B*C*b) (A*D*c) (B*D*d) (A^2) (B^2) (C^2) (D^2) =
    colScale m i A B * colScale m j C D * top P a b c d := by
  induction P with
  | nil => simp [restore,top]
  | cons T tail ih =>
    have ht := h T (by simp)
    have hr := ih fun r hr => h r (by simp [hr])
    simpa only [restore,top,List.map_cons,List.sum_cons,mul_add,Term.scaling ht]
      using congrArg (fun x => colScale m i A B * colScale m j C D * T.top a b c d + x) hr

structure Checked (m : ℕ) (i j : Fin (s+1)) (P : Terms) : Prop where
  degree : ∀ T ∈ P, T.Valid m i j
  identity : OnModel m i j (top P)

def value (P : Terms) (V W : Frame) : ℝ :=
  restore P ⟪V.1,W.1⟫ ⟪V.2,W.1⟫ ⟪V.1,W.2⟫ ⟪V.2,W.2⟫
    (‖V.1‖^2) (‖V.2‖^2) (‖W.1‖^2) (‖W.2‖^2)

theorem Checked.value_eq {P : Terms} (p : Checked m i j P)
    (h : ⟪V.1,V.2⟫ = 0) (g : ⟪W.1,W.2⟫ = 0) :
    value P V W = pairScore m i j V W := by
  obtain ⟨X,hX,x⟩ := normalize h
  obtain ⟨Y,hY,y⟩ := normalize g
  have a (s t : ℝ) (u v : E) : ⟪s • u,t • v⟫ = s*t*⟪u,v⟫ := by
    rw [real_inner_smul_left,real_inner_smul_right,mul_assoc]
  have b (s : ℝ) (u : E) (z : ‖u‖ = 1) : ‖s • u‖^2 = s^2 := by
    rw [norm_smul,z,mul_one,Real.norm_eq_abs,sq_abs]
  rw [← x,← y,pair_scale,p.identity.apply hX hY]
  simp only [value,byCol,a,b _ _ hX.one,b _ _ hX.two,b _ _ hY.one,b _ _ hY.two]
  exact scaling p.degree _ _ _ _ _ _ _ _

theorem value_crossed (P : Terms) {x y z w : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    value P (cols x y) (cols z w) =
      crossed P ⟪x,y⟫ ⟪z,w⟫ ⟪x,z⟫ ⟪x,w⟫ ⟪y,z⟫ ⟪y,w⟫ := by
  rw [value,cols_len₁ hx hy,cols_len₂ hx hy,cols_len₁ hz hw,cols_len₂ hz hw,crossed]
  simp only [cols,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  congr 1 <;> ring

theorem Checked.crossed_eq {P : Terms} (p : Checked m i j P) {x y z w : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    crossed P ⟪x,y⟫ ⟪z,w⟫ ⟪x,z⟫ ⟪x,w⟫ ⟪y,z⟫ ⟪y,w⟫ =
      pairScore m i j (cols x y) (cols z w) := by
  rw [← value_crossed P hx hy hz hw]
  exact p.value_eq (cols_orth hx hy) (cols_orth hz hw)

end D4.Spin
