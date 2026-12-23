-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerWedgeBody

@[expose] public section

/-!
At p one of the two incident wedges contains the tangent ray. Removing a
maximal multiple of the centre weights on the other two sites suffices.
The residual weight on p need not have either sign.
Paper: three sites, `cells:wedge` and `signs:low`.
-/
noncomputable section
namespace D4.Cell
open MeasureTheory Metric Real Set Lower
open scoped Classical

variable {S : Finset E} {p q u c : E} {h r : ℝ}

def vertexRay (S : Finset E) (p q c : E) : Set E :=
  {v | ∃ (l b m t : ℝ) (z : E), 0 < l ∧ 0 ≤ b ∧ 0 < m ∧ 0 ≤ t ∧ t ≤ m ∧
    (0 < t → z ∈ normal S) ∧ l • v = b • (q-p) + m • (c-p) + t • (z-c)}

namespace Triangle
variable (T : Triangle S p q u c r)
include T
theorem ray {w d : E → ℝ} {l t : ℝ} {v z : E}
    (hl : 0 < l) (hw : ∀ s ∈ S, 0 < w s) (ht : 0 ≤ t)
    (hs : (∑ s ∈ S, w s) + t = 1) (hz : 0 < t → z ∈ normal S)
    (h : p+l • v = (∑ s ∈ S, w s • s) + t • z)
    (hd : ∀ s ∈ S, 0 < d s) (hd' : (∑ s ∈ S, d s) = 1)
    (hc : c = ∑ s ∈ S, d s • s)
    (hu : w u / d u ≤ w q / d q) : v ∈ vertexRay S p q c := by
  let s := w u / d u
  have sp : 0 < s := div_pos (hw u T.other) (hd u T.other)
  have bs : 0 ≤ w q - s*d q := sub_nonneg.mpr ((le_div_iff₀ (hd q T.right)).mp hu)
  have su : s*d u = w u := div_mul_cancel₀ _ (hd u T.other).ne'
  refine ⟨l,w q-s*d q,s+t,t,z,hl,bs,add_pos_of_pos_of_nonneg sp ht,ht,le_add_of_nonneg_left sp.le,hz,?_⟩
  rw [T.sum] at hs h hd' hc
  rw [show l • v = p+l • v-p by abel,h,hc,show w p = 1-w q-w u-t by linarith,
    show d p = 1-d q-d u by linarith,← su]
  module

theorem splitRay : tangent S p ⊆ vertexRay S p q c ∪ vertexRay S p u c := by
  rintro v ⟨l,hl,w,t,z,hw,ht,hs,hz,h⟩
  obtain ⟨d,hd,hd',hc⟩ := T.centre.interior
  rcases le_total (w u / d u) (w q / d q) with a|a
  · exact Or.inl (T.ray hl hw ht hs hz h hd hd' hc a)
  exact Or.inr (T.turn.ray hl hw ht hs hz h hd hd' hc a)

end Triangle

namespace WedgeFrame
variable (f : WedgeFrame S p q u c h r)

theorem rayCoords {v : E} (hv : v ∈ vertexRay S p q c) :
    0 ≤ f.x v ∧ 0 ≤ f.y v ∧ f.y v ≤ slope h r * f.x v ∧
    ‖f.z v‖ ≤ height r * (f.y v / footHeight h r) := by
  obtain ⟨l,b,m,t,z,hl,hb,hm,ht,htm,hz,e⟩ := hv
  have a := congrArg f.x e
  have d := congrArg f.y e
  have j := congrArg (fun v => ‖f.z v‖) e
  rw [f.xmul,f.xadd,f.xadd,f.xmul,f.xmul,f.xmul,f.edgeX,f.centreX] at a
  rw [f.ymul,f.yadd,f.yadd,f.ymul,f.ymul,f.ymul,f.edgeY,f.centreY,mul_zero,zero_add] at d
  rw [f.zmul,f.zadd,f.zadd,f.zmul,f.zmul,f.zmul,f.edgeZ,f.centreZ,smul_zero,smul_zero,
      zero_add,zero_add,norm_smul,norm_smul,Real.norm_of_nonneg hl.le,Real.norm_of_nonneg ht] at j
  have a' : l*f.x v = b*(2*h) + m*h ∧ l*f.y v = m*footHeight h r ∧
      l*‖f.z v‖ = t * height r := by
    rcases ht.eq_or_lt with he|he
    · rw [← he] at a d j ⊢
      simpa using And.intro a (And.intro d j)
    obtain ⟨ax,ay,az⟩ := f.normalData (hz he)
    rw [ax,mul_zero,add_zero] at a
    rw [ay,mul_zero,add_zero] at d
    rw [az] at j
    exact ⟨a,d,j⟩
  obtain ⟨x,y,n⟩ := a'
  have xp : 0 ≤ f.x v := nonneg_of_mul_nonneg_right (x.symm ▸
    add_nonneg (mul_nonneg hb (mul_nonneg two_pos.le f.e.pos.le)) (mul_nonneg hm.le f.e.pos.le)) hl
  have yp : 0 ≤ f.y v := nonneg_of_mul_nonneg_right (y.symm ▸ mul_nonneg hm.le f.face.le) hl
  refine ⟨xp,yp,?_,?_⟩
  · unfold slope
    rw [div_mul_eq_mul_div, le_div_iff₀ f.e.pos]
    apply (mul_le_mul_iff_right₀ hl).mp
    rw [← mul_assoc, y, mul_left_comm l, x]
    nlinarith only [mul_nonneg (mul_nonneg f.face.le hb) f.e.pos.le]
  · rw [← mul_div_assoc,le_div_iff₀ f.face]
    apply (mul_le_mul_iff_right₀ hl).mp
    rw [← mul_assoc,n,mul_left_comm l,y]
    nlinarith only [mul_nonneg (mul_nonneg f.rise.le f.face.le) (sub_nonneg.mpr htm)]

end WedgeFrame
end D4.Cell
