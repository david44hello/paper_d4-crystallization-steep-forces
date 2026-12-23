-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ConePolar
public import D4Crystallization.LiCells.SimplexVolume
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section

/-! Volume-preserving charts for a vertex and an edge of a simplex.
Paper: the vertex and edge fractions of a flag simplex, `cells:flag`. -/
noncomputable section
namespace D4.Cell.Cone
open MeasureTheory Standard Gram Real Set Deformation
open scoped Classical RealInnerProductSpace

abbrev Frame := AffineBasis (Option (Fin 4)) ℝ E

def toV (x : E) : ℝ × Tet := (-x 0, x 1, x 2, x 3)
def toE (x : E) : (ℝ × Tri) × ℝ := ((-(x 0+x 1), x 2, x 3), x 1)
def fromV (p : ℝ × Tet) : E := WithLp.toLp 2 ![-p.1,p.2.1,p.2.2.1,p.2.2.2]
def fromE (p : (ℝ × Tri) × ℝ) : E := WithLp.toLp 2 ![-(p.1.1+p.2),p.2,p.1.2.1,p.1.2.2]

lemma backV (x : E) : fromV (toV x) = x := by
  ext i
  fin_cases i <;> simp [fromV,toV]

lemma backE (x : E) : fromE (toE x) = x := by
  ext i
  fin_cases i <;> simp [fromE,toE]

lemma continuous_fromV : Continuous fromV := by
  rw [show fromV = (fun p => WithLp.toLp 2 ![-p.1,p.2.1,p.2.2.1,p.2.2.2]) from rfl]
  refine (PiLp.continuous_toLp _ _).comp (continuous_pi ?_)
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma continuous_fromE : Continuous fromE := by
  rw [show fromE = (fun p => WithLp.toLp 2 ![-(p.1.1+p.2),p.2,p.1.2.1,p.1.2.2]) from rfl]
  refine (PiLp.continuous_toLp _ _).comp (continuous_pi ?_)
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem toV_preserving : MeasurePreserving toV := by
  have n : MeasurePreserving (fun x : ℝ => -x) := Measure.measurePreserving_neg volume
  exact (n.prod (MeasurePreserving.id (volume : Measure Tet))).comp chartPreserving

theorem toE_preserving : MeasurePreserving toE := by
  have n : MeasurePreserving (fun x : ℝ => -x) := Measure.measurePreserving_neg volume
  have p : MeasurePreserving (fun x : ℝ × ℝ => (-(x.1+x.2),x.2)) :=
    (n.prod (MeasurePreserving.id volume)).comp (measurePreserving_add_prod volume volume)
  have l : MeasurePreserving (fun x : ℝ × ℝ × Tri => ((x.1,x.2.1),x.2.2)) :=
    volume_preserving_prodAssoc.symm MeasurableEquiv.prodAssoc
  have a : MeasurePreserving (fun x : (ℝ × ℝ) × Tri => (x.1.1,x.1.2,x.2)) :=
    volume_preserving_prodAssoc
  have sw : MeasurePreserving (fun x : ℝ × ℝ × Tri => (x.1,x.2.2,x.2.1)) :=
    (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  have r : MeasurePreserving (fun x : ℝ × Tri × ℝ => ((x.1,x.2.1),x.2.2)) :=
    volume_preserving_prodAssoc.symm MeasurableEquiv.prodAssoc
  exact r.comp (sw.comp (a.comp ((p.prod (MeasurePreserving.id volume)).comp
    (l.comp chartPreserving))))

variable (B : Frame)
lemma ray_surj : Function.Surjective (rayMap B) := by
  intro y
  refine ⟨WithLp.toLp 2 (fun i => ⟪y,inward B (some i)⟫),?_⟩
  rw [rayApply]
  exact rays B y

lemma ray_coord (x : E) (i : Fin 4) :
    coefficient B (some i) (rayMap B x) = x i := by
  rw [rayApply,← inward_eq,inner_sum]
  simp [real_inner_smul_right,inward_diff]

lemma ray_origin (x : E) :
    coefficient B none (rayMap B x) = -(x 0 + x 1 + x 2 + x 3) := by
  have t := sum_zero B (rayMap B x)
  rw [Fintype.sum_option,Fin.sum_univ_four] at t
  simp only [ray_coord] at t
  linarith

end D4.Cell.Cone
