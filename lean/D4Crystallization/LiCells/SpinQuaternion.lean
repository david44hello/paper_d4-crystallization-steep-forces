-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinGram

@[expose] public section

/-!
# Quaternion actions on the two spinor columns

The complex pair (a,b) represents the matrix with rows (a,b) and
(-conj b,conj a). Its action is `act`. The real embedding `q` below uses
the entrywise conjugate of Q in the pair-kernel formula.
-/

noncomputable section
namespace D4.Spin
open Physical
open scoped ComplexConjugate RealInnerProductSpace

def mulQ (a b : Col) : Col :=
  (a.1*b.1 - a.2*conj b.2,a.1*b.2 + a.2*conj b.1)

def act (a b : Col) : Col :=
  (a.1*b.1 + a.2*b.2, -conj a.2*b.1 + conj a.1*b.2)

def adj (a : Col) : Col := (conj a.1,-a.2)

def tr (a : Col) : Col := (a.1,-conj a.2)

def nrm (a : Col) : ℂ := a.1*conj a.1+a.2*conj a.2

def det (a b : Col) : ℂ := a.1*b.2 - b.1*a.2

def lin (a b : Col) : ℂ := a.1*b.1 + a.2*b.2

def q (x : E) : Col := (⟨x 0,-x 1⟩,⟨x 2,-x 3⟩)

theorem mulQ_assoc (a b c : Col) :
    mulQ (mulQ a b) c = mulQ a (mulQ b c) := by
  apply Prod.ext <;> simp only [mulQ,map_add,map_sub,map_mul,starRingEnd_self_apply] <;> ring

theorem mulQ_adj (a b : Col) : adj (mulQ a b) = mulQ (adj b) (adj a) := by
  apply Prod.ext <;> simp only [mulQ,adj,map_sub,map_mul,map_neg,
    starRingEnd_self_apply] <;> ring

theorem act_mulQ (a b c : Col) : act (mulQ a b) c = act a (act b c) := by
  apply Prod.ext <;> simp only [act,mulQ,map_add,map_sub,map_mul,starRingEnd_self_apply] <;> ring

theorem lin_act (a b c : Col) : lin c (act a b) = lin (act (tr a) c) b := by
  simp only [lin,act,tr,map_neg,starRingEnd_self_apply]
  ring

theorem det_act (a b c : Col) : det (act a b) (act a c) = nrm a * det b c := by
  simp only [act,det,nrm]
  ring

theorem nrm_adj (a : Col) : nrm (adj a) = nrm a := by
  simp only [nrm,adj,map_neg,starRingEnd_self_apply]; ring

theorem nrm_tr (a : Col) : nrm (tr a) = nrm a := by
  simp only [nrm,tr,map_neg,starRingEnd_self_apply]; ring

theorem nrm_mulQ (a b : Col) : nrm (mulQ a b) = nrm a*nrm b := by
  simp only [nrm,mulQ,map_add,map_sub,map_mul,starRingEnd_self_apply]; ring

theorem mulQ_self {a : Col} (h : nrm a = 1) : mulQ a (adj a) = (1,0) := by
  rw [← h]
  apply Prod.ext <;> simp only [nrm,mulQ,adj,map_neg,starRingEnd_self_apply] <;> ring

theorem mulQ_unit {a : Col} (h : nrm a = 1) : mulQ (adj a) a = (1,0) := by
  rw [← h]
  apply Prod.ext <;> simp only [nrm,mulQ,adj] <;> ring

theorem act_inverse {a : Col} (h : nrm a = 1) (x : Col) :
    act a (act (adj a) x) = x := by
  rw [← act_mulQ,mulQ_self h]
  simp [act]

theorem herm_act (a x y : Col) : herm (act (adj a) x) y = herm x (act a y) := by
  simp only [herm,act,adj,map_add,map_mul,map_neg,starRingEnd_self_apply]
  ring

theorem unitary {a b : Col} (ha : nrm a = 1) (hb : nrm b = 1) :
    Unitary (fun x => (act a x.1,act b x.2))
      (fun x => (act (adj a) x.1,act (adj b) x.2)) where
  inv x := by simp only [act_inverse ha,act_inverse hb]
  adj₁ x y := herm_act _ _ _
  adj₂ x y := herm_act _ _ _
  z₁ := (Has.z₁.scale a.1).add (Has.z₂.scale a.2)
  z₂ := (Has.z₁.scale (-conj a.2)).add (Has.z₂.scale (conj a.1))
  b₁ := (Has.b₁.scale b.1).add (Has.b₂.scale b.2)
  b₂ := (Has.b₁.scale (-conj b.2)).add (Has.b₂.scale (conj b.1))

theorem real_inner (x y : E) :
    ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3 := by
  rw [← Zonal.xy_real, Zonal.xy,Fin.sum_univ_four]
  simp only [Zonal.raw]

theorem nrm_q (x : E) : nrm (q x) = (‖x‖^2 : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, real_inner]
  apply Complex.ext <;> simp [q,nrm] <;> ring

theorem q_unit {x : E} (h : ‖x‖ = 1) : nrm (q x) = 1 := by rw [nrm_q,h];norm_num

theorem q_add (x y : E) : q (x+y) = q x + q y := by
  apply Prod.ext <;> apply Complex.ext <;> simp [q] <;> ring

theorem q_scale (a : ℝ) (x : E) :
    q (a • x) = ((a:ℂ)*(q x).1,(a:ℂ)*(q x).2) := by
  apply Prod.ext <;> apply Complex.ext <;> simp [q]

theorem q_neg (x : E) : q (-x) = -q x := by
  apply Prod.ext <;> apply Complex.ext <;> simp [q]

theorem q_dag (x y : E) :
    mulQ (q x) (adj (q y)) + mulQ (q y) (adj (q x)) =
      (((2*⟪x,y⟫:ℝ):ℂ),0) := by
  rw [real_inner]
  apply Prod.ext <;> apply Complex.ext <;> simp [q,mulQ,adj] <;> ring

end D4.Spin
