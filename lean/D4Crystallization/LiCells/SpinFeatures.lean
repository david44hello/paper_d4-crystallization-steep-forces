-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinQuaternion

@[expose] public section

/-!
# Spinor forms on two real columns

Degree parameters are s and m. They correspond to l = s+m, L = 2m+s.
The column degrees are m+(s-k) and m+k. Each form's coefficient vector
is the unique vector representing it, without a regularity assumption on
the two columns.
-/

noncomputable section
namespace D4.Spin
open Physical Finset
open scoped ComplexConjugate RealInnerProductSpace

abbrev Frame := E × E

def onFrame (F : E → E) (V : Frame) : Frame := (F V.1, F V.2)

variable {s : ℕ}

def form (m : ℕ) (k : Fin (s+1)) (V : Frame) (x : Arg) : ℂ :=
  let a := act (q V.1) x.2
  let b := act (q V.2) x.2
  (det a b)^m * ((lin x.1 a)^(s-k.val) * (lin x.1 b)^k.val)

theorem hasAct₁ (a : Col) : Has 0 1 (fun x => (act a x.2).1) :=
  (Has.b₁.scale a.1).add (Has.b₂.scale a.2)

theorem hasAct₂ (a : Col) : Has 0 1 (fun x => (act a x.2).2) :=
  (Has.b₁.scale (-conj a.2)).add (Has.b₂.scale (conj a.1))

theorem hasDet (a b : Col) : Has 0 2 (fun x => det (act a x.2) (act b x.2)) :=
  ((hasAct₁ a).mul (hasAct₂ b)).sub ((hasAct₁ b).mul (hasAct₂ a))

theorem hasLin (a : Col) : Has 1 1 (fun x => lin x.1 (act a x.2)) :=
  (Has.z₁.mul (hasAct₁ a)).add (Has.z₂.mul (hasAct₂ a))

theorem hasForm (m : ℕ) (k : Fin (s+1)) (V : Frame) : Has s (2*m+s) (form m k V) := by
  have eq : s-k.val+k.val = s := by omega
  unfold form
  simpa only [zero_mul,one_mul,eq,zero_add] using
    ((hasDet (q V.1) (q V.2)).pow m).mul
      (((hasLin (q V.1)).pow (s-k.val)).mul ((hasLin (q V.2)).pow k.val))

def feature (m : ℕ) (k : Fin (s+1)) (V : Frame) : Coef s (2*m+s) :=
  Classical.choose (hasForm m k V)

theorem feature_ev (m : ℕ) (k : Fin (s+1)) (V : Frame) (x : Arg) :
    ev (feature m k V) x = form m k V x :=
  (Classical.choose_spec (hasForm m k V) x).symm

theorem form_rotate (m : ℕ) (k : Fin (s+1)) (V : Frame) (x : Arg)
    {F : E → E} {a b : Col} (ha : nrm a = 1)
    (h : ∀ y, q (F y) = mulQ a (mulQ (q y) b)) :
    form m k (onFrame F V) x = form m k V (act (tr a) x.1, act b x.2) := by
  simp only [form,onFrame,h,act_mulQ,det_act,ha,one_mul,lin_act a]

theorem score_rotate (m : ℕ) (i j : Fin (s+1)) (V W : Frame)
    {F : E → E} {a b : Col} (ha : nrm a = 1) (hb : nrm b = 1)
    (h : ∀ y, q (F y) = mulQ a (mulQ (q y) b)) :
    score (feature m i (onFrame F V)) (feature m j (onFrame F W)) =
    score (feature m i V) (feature m j W) := by
  unfold score
  rw [(unitary ((nrm_tr _).trans ha) hb).tensor_eq
    (a:=feature m i (onFrame F V)) (b:=feature m j (onFrame F W))
    (c:=feature m i V) (d:=feature m j W)
    (fun x => by rw [feature_ev,feature_ev,form_rotate _ _ _ _ ha h])
    (fun x => by rw [feature_ev,feature_ev,form_rotate _ _ _ _ ha h])]

theorem act_scale (a : ℝ) (y : E) (b : Col) :
    act (q (a • y)) b = ((a:ℂ)*(act (q y) b).1,(a:ℂ)*(act (q y) b).2) := by
  rw [q_scale]
  apply Prod.ext <;> simp only [act,map_mul,Complex.conj_ofReal] <;> ring

def byCol (a b : ℝ) (V : Frame) : Frame := (a • V.1,b • V.2)

def colScale (m : ℕ) (k : Fin (s+1)) (a b : ℝ) : ℝ :=
  a^(m+(s-k.val))*b^(m+k.val)

theorem form_scale (m : ℕ) (k : Fin (s+1)) (V : Frame) (a b : ℝ) (x : Arg) :
    form m k (byCol a b V) x = (colScale m k a b : ℂ)*form m k V x := by
  let u := act (q V.1) x.2
  let v := act (q V.2) x.2
  have hd : det ((a:ℂ)*u.1,(a:ℂ)*u.2) ((b:ℂ)*v.1,(b:ℂ)*v.2) =
      (a:ℂ)*b*det u v := by simp only [det];ring
  have hl (r : ℝ) (w : Col) : lin x.1 ((r:ℂ)*w.1,(r:ℂ)*w.2) =
      (r:ℂ)*lin x.1 w := by simp only [lin];ring
  simp only [form,byCol,act_scale]
  rw [hd,hl,hl]
  simp only [colScale,mul_pow,Complex.ofReal_mul,Complex.ofReal_pow,pow_add]
  ring

theorem feature_scale (m : ℕ) (k : Fin (s+1)) (V : Frame) (a b : ℝ) :
    feature m k (byCol a b V) = fun r => (colScale m k a b : ℂ)*feature m k V r := by
  apply unique
  intro x
  rw [feature_ev,form_scale,← feature_ev]
  simp only [ev,mul_sum,mul_assoc]

def cols (x y : E) : Frame := (x+y,x-y)

theorem feature_swap {m : ℕ} {k : Fin (s+1)} (even : Even (m+k.val)) (x y : E) :
    feature m k (cols y x) = feature m k (cols x y) := by
  have eq : cols y x = byCol 1 (-1) (cols x y) := by
    simp [cols,byCol,add_comm]
  rw [eq,feature_scale]
  simp [colScale,even.neg_one_pow]

end D4.Spin
