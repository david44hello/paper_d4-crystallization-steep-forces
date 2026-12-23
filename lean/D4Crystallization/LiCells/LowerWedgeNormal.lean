-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerWedgeFrame

@[expose] public section

/-! The normal endpoint test and the strict fan through an edge.
Paper: three sites, `cells:wedge` and `signs:low`. -/
noncomputable section
namespace D4.Cell
open MeasureTheory Metric Real Set Lower
open scoped Classical RealInnerProductSpace

variable {S : Finset E} {p q u c : E} {h r : ℝ}

namespace WedgeFrame
variable (f : WedgeFrame S p q u c h r)

theorem normalData {v : E} (hv : v ∈ normal S) :
    f.x (v-c) = 0 ∧ f.y (v-c) = 0 ∧ ‖f.z (v-c)‖ = height r := by
  have zc : dist v c ^ 2 = 2-r^2 := by
    have i := pyth f.T.centre.mem f.T.centre.eqdist hv
    rw [sq_sqrt (by norm_num),dist_comm c v] at i
    linarith
  have ax : f.x (v-p) = h := f.e.bisect ((hv _ f.T.left).trans (hv _ f.T.right).symm)
  have x : f.x (v-c) = 0 := by
    rw [show v-c=v-p-(c-p) by abel,f.xsub,ax,f.centreX,sub_self]
  rw [dist_eq_norm, f.norm, x] at zc
  have vp := hv p f.T.left
  have b := congrArg (fun d : ℝ => d^2) vp
  change dist v p ^ 2 = (√2)^2 at b
  rw [dist_eq_norm, show v-p=v-c+(c-p) by abel, f.norm, f.xadd, f.yadd, f.zadd,
    x, f.centreX, f.centreY, f.centreZ,add_zero,sq_sqrt (by norm_num)] at b
  have y : f.y (v-c) = 0 := by
    apply mul_left_cancel₀ f.face.ne'
    nlinarith only [b,zc,show footHeight h r ^ 2 = r^2-h^2 from sq_sqrt f.faceSq.le]
  refine ⟨x,y,(sq_eq_sq₀ (norm_nonneg _) f.rise.le).mp ?_⟩
  rw [height, sq_sqrt f.normalSq.le]
  rw [y] at zc
  linarith

theorem normalIntro {v : E} (a : f.x v = 0) (b : f.y v = 0) (d : ‖f.z v‖ = height r) :
    v + c ∈ normal S := by
  have e : dist (v+c) c ^ 2 = 2-r^2 := by
    rw [dist_eq_norm, add_sub_cancel_right, f.norm,a,b,d,height,sq_sqrt f.normalSq.le]
    ring
  have x : f.x (v+c-p) = h := by
    rw [add_sub_assoc,f.xadd,a,f.centreX,zero_add]
  have dp : dist (v+c) p = √2 := by
    apply (sq_eq_sq₀ dist_nonneg (sqrt_nonneg _)).mp
    rw [dist_eq_norm, f.norm, x, add_sub_assoc, f.yadd, f.zadd,b,f.centreY,f.centreZ,
      add_zero,zero_add,d,footHeight,sq_sqrt f.faceSq.le,height,sq_sqrt f.normalSq.le,
      sq_sqrt (by norm_num)]
    ring
  refine f.T.normalExt dp ?_ e
  apply (sq_eq_sq₀ dist_nonneg (sqrt_nonneg _)).mp
  have a' := f.e.first (v+c)
  change f.e.a.axial (v+c-p) = h at x
  rw [dp,sq_sqrt (by norm_num),x] at a'
  rw [f.e.second,x,sq_sqrt (by norm_num)]
  linarith

end WedgeFrame

def fan (S : Finset E) (p q c : E) : Set E :=
  {x | ∃ (a b s t : ℝ) (z : E), 0 < a ∧ 0 < b ∧ 0 < s ∧ 0 ≤ t ∧
    a+b+s+t = 1 ∧ (0 < t → z ∈ normal S) ∧
    x = a • p + b • q + s • c + t • z}

theorem fanSwap : fan S p q c = fan S q p c := by
  ext x
  constructor <;> rintro ⟨a,b,s,t,z,ha,hb,hs,ht,k,hz,e⟩ <;>
    exact ⟨b,a,s,t,z,hb,ha,hs,ht,by linarith,hz,by rw [e,add_comm (a • _) (b • _)]⟩

namespace Triangle
variable (T : Triangle S p q u c r)
include T
theorem fanFull : fan S p q c ⊆ full S := by
  rintro x ⟨a,b,s,t,z,ha,hb,hs,ht,k,hz,e⟩
  obtain ⟨w,hw,hw1,hw2⟩ := T.centre.interior
  let m := fun v : E => s*w v + (if v=p then a else 0) + (if v=q then b else 0)
  have mp : m p = s*w p + a := by simp [m,T.pq]
  have mq : m q = s*w q + b := by simp [m,T.pq.symm]
  have mu : m u = s*w u := by simp [m,T.pu.symm,T.qu.symm]
  refine ⟨m,t,z,?_,ht,?_,hz,?_⟩
  · intro v hv
    have ww := mul_pos hs (hw v hv)
    dsimp only [m]
    split <;> split <;> linarith
  · rw [T.sum] at hw1
    rw [T.sum,mp,mq,mu]
    nlinarith only [k,congrArg (fun i => s*i) hw1]
  · rw [T.sum] at hw2
    rw [T.sum,mp,mq,mu,e,hw2]
    module

theorem fanTest {x : E} (hx : x ∈ fan S p q c) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ v ∈ S,
      ⟪v-c,x-c⟫ = a*⟪v-c,p-c⟫ + b*⟪v-c,q-c⟫ := by
  obtain ⟨a,b,s,t,z,ha,hb,hs,ht,k,hz,e⟩ := hx
  refine ⟨a,b,ha,hb,?_⟩
  intro v hv
  have eq : x-c = a • (p-c) + b • (q-c) + t • (z-c) := by
    rw [e, show s = 1-a-b-t by linarith]
    module
  rw [eq,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right]
  rcases ht.eq_or_lt with k'|k'
  · rw [← k', zero_mul, add_zero]
  rw [T.normalPerp (hz k') hv, mul_zero,add_zero]

theorem fanDisjoint : Disjoint (fan S p q c) (fan S p u c) := by
  apply Set.disjoint_left.mpr
  intro x h1 h2
  obtain ⟨a,b,_,hb,h₁⟩ := T.fanTest h1
  obtain ⟨d,e,_,he,h₂⟩ := T.turn.fanTest h2
  rcases le_total d a with ha|ha
  · have h := (h₁ u T.other).symm.trans (h₂ u T.other)
    rw [real_inner_self_eq_norm_sq] at h
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) T.turn.swap.neg.le,
      mul_neg_of_pos_of_neg hb T.next.swap.neg,mul_nonneg he.le (sq_nonneg ‖u-c‖)]
  · have h := (h₁ q T.right).symm.trans (h₂ q T.right)
    rw [real_inner_self_eq_norm_sq] at h
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) T.swap.neg.le,
      mul_neg_of_pos_of_neg he T.next.neg,mul_nonneg hb.le (sq_nonneg ‖q-c‖)]

end Triangle
end D4.Cell
