-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerTriangle

@[expose] public section

/-! A measure-preserving frame for the edge, its circumcentre and the normal plane.
Paper: three sites, `cells:wedge` and `signs:low`. -/
noncomputable section
namespace D4.Cell
open MeasureTheory Metric Real Set Lower
open scoped Classical

def footHeight (h r : ℝ) := √(r^2-h^2)
def tilt (h r : ℝ) := footHeight h r / height h
def slope (h r : ℝ) := footHeight h r / h

structure WedgeFrame (S : Finset E) (p q u c : E) (h r : ℝ) where
  T : Triangle S p q u c r
  e : EdgeFrame p q h
  b : Axis 2
  cY : b.axial (e.a.across (c-p)) = footHeight h r
  cZ : b.across (e.a.across (c-p)) = 0

namespace WedgeFrame
variable {S : Finset E} {p q u c : E} {h r : ℝ}

theorem make (T : Triangle S p q u c r) (d : dist p q = 2*h) :
    Nonempty (WedgeFrame S p q u c h r) := by
  obtain ⟨e⟩ := T.sideFrame d
  have a := e.bisect ((T.centre.eqdist _ T.left).trans (T.centre.eqdist _ T.right).symm)
  have n := e.first c
  rw [T.centre.eqdist p T.left,a] at n
  have b : ‖e.a.across (c-p)‖ = footHeight h r := by
    rw [footHeight, show r^2-h^2 = ‖e.a.across (c-p)‖^2 by linarith, sqrt_sq (norm_nonneg _)]
  obtain ⟨v,hv,kv⟩ := Axis.existsAlong (n:=2) (e.a.across (c-p))
  exact ⟨T,e,v,hv.trans b,kv⟩

variable (f : WedgeFrame S p q u c h r)

def x (v : E) := f.e.a.axial v
def y (v : E) := f.b.axial (f.e.a.across v)
def z (v : E) := f.b.across (f.e.a.across v)
def chart (v : E) : Coordinates := (f.x v,f.y v,f.z v)
def bodyChart (v : E) : Coordinates := (f.y (v-p),f.x (v-p),f.z (v-p))

theorem chartPreserving : MeasurePreserving f.chart :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod f.b.chartPreserving).comp
    f.e.a.chartPreserving

theorem bodyPreserving : MeasurePreserving f.bodyChart := by
  have a : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (ℝ × ℝ) × Plane ≃ᵐ Coordinates) := volume_preserving_prodAssoc
  have b : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) := Measure.measurePreserving_swap
  exact a.comp ((b.prod (MeasurePreserving.id (volume : Measure Plane))).comp
    (a.symm.comp (f.chartPreserving.comp (measurePreserving_sub_right volume p))))

theorem norm (v : E) : ‖v‖^2 = f.x v ^ 2 + f.y v ^ 2 + ‖f.z v‖^2 := by
  rw [f.e.a.normEq,f.b.normEq,← add_assoc]
  rfl

theorem congr {v w : E} (a : f.x v = f.x w) (b : f.y v = f.y w)
    (d : f.z v = f.z w) : v = w := f.e.a.congr a (f.b.congr b d)

theorem coordinates (a b : ℝ) (d : Plane) : ∃ v, f.x v = a ∧ f.y v = b ∧ f.z v = d := by
  obtain ⟨w,hw,kw⟩ := f.b.coordinates b d
  obtain ⟨v,hv,kv⟩ := f.e.a.coordinates a w
  exact ⟨v,hv,by rwa [y,kv],by rwa [z,kv]⟩

theorem edgeX : f.x (q-p) = 2*h := f.e.ax
theorem edgeY : f.y (q-p) = 0 := by rw [y,f.e.tr,f.b.axial_zero]
theorem edgeZ : f.z (q-p) = 0 := by rw [z,f.e.tr,f.b.across_zero]
theorem centreX : f.x (c-p) = h :=
  f.e.bisect ((f.T.centre.eqdist _ f.T.left).trans (f.T.centre.eqdist _ f.T.right).symm)
theorem centreY : f.y (c-p) = footHeight h r := f.cY
theorem centreZ : f.z (c-p) = 0 := f.cZ

theorem xadd (v w : E) : f.x (v+w) = f.x v + f.x w := f.e.a.axial_add _ _
theorem yadd (v w : E) : f.y (v+w) = f.y v + f.y w := by rw [y,f.e.a.across_add,f.b.axial_add]; rfl
theorem zadd (v w : E) : f.z (v+w) = f.z v + f.z w := by rw [z,f.e.a.across_add,f.b.across_add]; rfl
theorem xsub (v w : E) : f.x (v-w) = f.x v - f.x w := f.e.a.axial_sub _ _
theorem xmul (t : ℝ) (v : E) : f.x (t • v) = t * f.x v := f.e.a.axial_smul _ _
theorem ymul (t : ℝ) (v : E) : f.y (t • v) = t * f.y v := by rw [y,f.e.a.across_smul,f.b.axial_smul]; rfl
theorem zmul (t : ℝ) (v : E) : f.z (t • v) = t • f.z v := by rw [z,f.e.a.across_smul,f.b.across_smul]; rfl

include f
theorem gap : h < r := f.T.short f.e.sep

theorem faceSq : 0 < r^2-h^2 := by nlinarith only [f.gap,f.e.pos]

theorem normalSq : 0 < 2-r^2 := by
  nlinarith only [f.T.centre.small,f.T.centre.nonneg,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem face : 0 < footHeight h r := sqrt_pos.mpr f.faceSq
theorem rise : 0 < height r := sqrt_pos.mpr f.normalSq
theorem leaning : 0 < tilt h r := div_pos f.face f.e.hp
theorem upright : tilt h r ≤ 1 :=
  (div_le_one f.e.hp).mpr (sqrt_le_sqrt (by linarith only [f.normalSq]))

theorem sectionEq (s : ℝ) : (s / tilt h r)^2 - s^2 = (height r * (s/footHeight h r))^2 := by
  have q := f.face
  have hp := f.e.hp
  unfold tilt
  rw [div_div_eq_mul_div, mul_pow,div_pow,div_pow,mul_pow]
  have t : height h ^ 2 = 2-h^2 := sq_sqrt f.e.hsq.le
  have u : height r ^ 2 = 2-r^2 := sq_sqrt f.normalSq.le
  have v : footHeight h r ^ 2 = r^2-h^2 := sq_sqrt f.faceSq.le
  rw [t,u]
  field_simp
  rw [v]
  ring

end WedgeFrame
end D4.Cell
