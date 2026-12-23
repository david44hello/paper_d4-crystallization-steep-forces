-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinFeatures

@[expose] public section

/-!
# Reflection-invariant pair scores

The product of two real reflections acts by left and right multiplication
by unit quaternions. Averaging with the reflection in the fourth coordinate
makes the score invariant under each single reflection as well.
-/

noncomputable section
namespace D4.Spin
open Physical
open scoped ComplexConjugate RealInnerProductSpace

def vec (a b c d : ℝ) : E := WithLp.toLp 2 ![a,b,c,d]

theorem vec_inner (x : E) (a b c d : ℝ) : ⟪vec a b c d,x⟫ =
    a*x 0 + b*x 1 + c*x 2 + d*x 3 := by rw [real_inner];rfl

theorem vec_sq (a b c d : ℝ) :
    ‖vec a b c d‖^2 = a^2 + b^2 + c^2 + d^2 := by
  rw [← real_inner_self_eq_norm_sq,vec_inner]
  simp only [pow_two]
  rfl

theorem vec_eta (x : E) : vec (x 0) (x 1) (x 2) (x 3) = x := by
  ext i
  fin_cases i <;> rfl

theorem norm_of_sq {x : E} (h : ‖x‖^2 = 1) : ‖x‖ = 1 := by nlinarith [norm_nonneg x]

def reflect (u x : E) : E := x - (2*⟪u,x⟫) • u

theorem reflect_inner {u : E} (hu : ‖u‖ = 1) (x y : E) :
    ⟪reflect u x,reflect u y⟫ = ⟪x,y⟫ := by
  simp only [reflect,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hu,real_inner_comm x u]
  ring

theorem reflect_twice {u : E} (hu : ‖u‖ = 1) (x : E) : reflect u (reflect u x) = x := by
  have h : 2*⟪u,reflect u x⟫ = -(2*⟪u,x⟫) := by
    rw [reflect,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
    ring
  rw [reflect,h,neg_smul,sub_neg_eq_add,reflect,sub_add_cancel]

theorem reflect_scale (u x : E) (a : ℝ) : reflect u (a • x) = a • reflect u x := by
  rw [reflect,reflect,real_inner_smul_right,smul_sub,smul_smul]
  congr 2
  ring

theorem reflect_add (u x y : E) : reflect u (x+y) = reflect u x + reflect u y := by
  simp only [reflect,inner_add_right,mul_add,add_smul]
  abel

theorem reflect_sub (u x y : E) : reflect u (x-y) = reflect u x - reflect u y := by
  simp only [reflect,inner_sub_right,mul_sub,sub_smul]
  abel

theorem q_reflect {u : E} (hu : ‖u‖ = 1) (x : E) :
    q (reflect u x) = -mulQ (mulQ (q u) (adj (q x))) (q u) := by
  have dist (a b c : Col) : mulQ (a+b) c = mulQ a c + mulQ b c := by
    apply Prod.ext <;> simp only [mulQ,Prod.fst_add,Prod.snd_add] <;> ring
  have r := congrArg (fun z => mulQ z (q u)) (q_dag u x)
  change mulQ _ (q u) = mulQ _ (q u) at r
  rw [dist,mulQ_assoc (q x),mulQ_unit (q_unit hu)] at r
  have rr (a : Col) : mulQ a (1,0) = a := by simp [mulQ]
  have ll (a : ℝ) : mulQ ((a:ℂ),0) (q u) = q (a • u) := by simp [mulQ,q_scale]
  rw [rr,ll] at r
  rw [reflect,sub_eq_add_neg,q_add,q_neg,← r]
  abel

theorem q_rotate {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (x : E) :
    q (reflect u (reflect v x)) =
      mulQ (mulQ (q u) (adj (q v))) (mulQ (q x) (mulQ (adj (q v)) (q u))) := by
  have negadj (a : Col) : adj (-a) = -adj a := by simp [adj]
  have negmul (a b : Col) : mulQ a (-b) = -mulQ a b := by
    apply Prod.ext <;> simp only [mulQ,Prod.fst_neg,Prod.snd_neg,map_neg] <;> ring
  have negmul' (a b : Col) : mulQ (-a) b = -mulQ a b := by
    apply Prod.ext <;> simp only [mulQ,Prod.fst_neg,Prod.snd_neg] <;> ring
  have invol (a : Col) : adj (adj a) = a := by simp [adj]
  rw [q_reflect hu,q_reflect hv,negadj,negmul,negmul',neg_neg]
  simp only [mulQ_adj,invol,mulQ_assoc]

def e₄ := vec 0 0 0 1

theorem e₄_unit : ‖e₄‖ = 1 := norm_of_sq (by rw [e₄,vec_sq];norm_num)

theorem reflect_e₄ (a b c d : ℝ) : reflect e₄ (vec a b c d) = vec a b c (-d) := by
  rw [reflect,e₄,vec_inner]
  ext i
  fin_cases i <;> simp [vec] ;ring

variable {s : ℕ}

def rawScore (m : ℕ) (i j : Fin (s+1)) (V W : Frame) :=
  score (feature m i V) (feature m j W)

def mirror := onFrame (reflect e₄)

def pairScore (m : ℕ) (i j : Fin (s+1)) (V W : Frame) :=
  (rawScore m i j V W + rawScore m i j (mirror V) (mirror W))/2

theorem raw_rotate (m : ℕ) (i j : Fin (s+1)) (V W : Frame)
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    rawScore m i j (onFrame (reflect u) (onFrame (reflect v) V))
      (onFrame (reflect u) (onFrame (reflect v) W)) = rawScore m i j V W := by
  have s₁ : nrm (mulQ (q u) (adj (q v))) = 1 := by
    rw [nrm_mulQ,nrm_adj,q_unit hu,q_unit hv,one_mul]
  have s₂ : nrm (mulQ (adj (q v)) (q u)) = 1 := by
    rw [nrm_mulQ,nrm_adj,q_unit hu,q_unit hv,one_mul]
  exact score_rotate m i j V W (F:=fun x => reflect u (reflect v x)) s₁ s₂ (q_rotate hu hv)

theorem pair_reflect (m : ℕ) (i j : Fin (s+1)) (V W : Frame)
    {u : E} (hu : ‖u‖ = 1) :
    pairScore m i j (onFrame (reflect u) V) (onFrame (reflect u) W) = pairScore m i j V W := by
  have h := raw_rotate m i j (mirror V) (mirror W) hu e₄_unit
  have inv (X : Frame) : onFrame (reflect e₄) (mirror X) = X := by
    simp only [mirror,onFrame,reflect_twice e₄_unit]
  rw [inv,inv] at h
  rw [pairScore,h,pairScore,mirror,raw_rotate _ _ _ _ _ e₄_unit hu,
    add_comm]

theorem pair_symm (m : ℕ) (i j : Fin (s+1)) (V W : Frame) :
    pairScore m i j V W = pairScore m j i W V := by
  unfold pairScore rawScore
  rw [score_symm (feature m i V),score_symm (feature m i (mirror V))]

theorem mirror_scale (a b : ℝ) (V : Frame) : mirror (byCol a b V) = byCol a b (mirror V) := by
  simp only [mirror,onFrame,byCol,reflect_scale]

theorem pair_scale (m : ℕ) (i j : Fin (s+1)) (V W : Frame) (a b c d : ℝ) :
    pairScore m i j (byCol a b V) (byCol c d W) =
      colScale m i a b * colScale m j c d * pairScore m i j V W := by
  simp only [pairScore,rawScore,mirror_scale,feature_scale,score_scale]
  ring

end D4.Spin
