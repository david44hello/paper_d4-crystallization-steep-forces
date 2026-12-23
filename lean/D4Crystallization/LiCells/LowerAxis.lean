-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerFubini
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic.Module

@[expose] public section

/-! A Euclidean axis and its transverse coordinates preserve volume.
Paper: three sites, `cells:wedge` and `signs:low`. -/
noncomputable section
namespace D4.Lower
open MeasureTheory Real Metric Submodule
open scoped RealInnerProductSpace

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

structure Axis (n : ℕ) where
  iso : Vec (n+1) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Vec n)

namespace Axis
variable {n : ℕ} (a : Axis n)

def axial (x : Vec (n+1)) := (a.iso x).fst
def across (x : Vec (n+1)) := (a.iso x).snd
def chart (x : Vec (n+1)) := (a.axial x,a.across x)
def atPoint (p x : Vec (n+1)) := a.chart (x-p)

theorem normEq (x : Vec (n+1)) :
    ‖x‖^2 = (a.axial x)^2 + ‖a.across x‖^2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (a.iso x)
  rw [a.iso.norm_map,Real.norm_eq_abs,sq_abs] at h
  exact h

theorem congr {x y : Vec (n+1)} (h : a.axial x = a.axial y)
    (k : a.across x = a.across y) : x = y := by
  have e : WithLp.ofLp (a.iso x) = WithLp.ofLp (a.iso y) := Prod.ext h k
  exact a.iso.injective (congrArg (WithLp.toLp 2) e)

theorem coordinates (s : ℝ) (z : Vec n) :
    ∃ x, a.axial x = s ∧ a.across x = z := by
  refine ⟨a.iso.symm (WithLp.toLp 2 (s,z)), ?_, ?_⟩ <;>
    simp [axial,across]

theorem chartPreserving : MeasurePreserving a.chart := by
  exact (WithLp.volume_preserving_ofLp ℝ (Vec n)).comp a.iso.measurePreserving

theorem atPreserving (p : Vec (n+1)) : MeasurePreserving (a.atPoint p) := by
  exact a.chartPreserving.comp (measurePreserving_sub_right volume p)

theorem axialCont : Continuous a.axial := by unfold axial; fun_prop

theorem acrossCont : Continuous a.across := by unfold across; fun_prop

theorem axial_zero : a.axial 0 = 0 := by simp [axial]
theorem axial_add (x y : Vec (n+1)) : a.axial (x+y) = a.axial x + a.axial y := by simp [axial]
theorem axial_sub (x y : Vec (n+1)) : a.axial (x-y) = a.axial x - a.axial y := by simp [axial]
theorem axial_smul (r : ℝ) (x : Vec (n+1)) :
    a.axial (r • x) = r * a.axial x := by simp [axial]

theorem across_zero : a.across 0 = 0 := by simp [across]
theorem across_add (x y : Vec (n+1)) : a.across (x+y) = a.across x + a.across y := by simp [across]
theorem across_sub (x y : Vec (n+1)) : a.across (x-y) = a.across x - a.across y := by simp [across]
theorem across_smul (r : ℝ) (x : Vec (n+1)) :
    a.across (r • x) = r • a.across x := by simp [across]

theorem existsAlong (v : Vec (n+1)) :
    ∃ a : Axis n, a.axial v = ‖v‖ ∧ a.across v = 0 := by
  let b := (OrthonormalBasis.singleton (Fin 1) ℝ).prod (EuclideanSpace.basisFun (Fin n) ℝ)
  let e : (Fin 1 ⊕ Fin n) ≃ Fin (n+1) := Fintype.equivFinOfCardEq (by simp [Nat.add_comm])
  let f := (b.reindex e).repr.symm
  let z : WithLp 2 (ℝ × Vec n) := WithLp.toLp 2 (‖v‖,0)
  have h : ‖f v‖ = ‖z‖ := by
    rw [f.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [z]
  let R := reflection (ℝ ∙ (f v - z))ᗮ
  have eq : (f.trans R) v = z := reflection_sub h
  refine ⟨⟨f.trans R⟩, ?_, ?_⟩
  · change ((f.trans R) v).fst = ‖v‖
    rw [eq]
    rfl
  · change ((f.trans R) v).snd = 0
    rw [eq]
    rfl

attribute [simp] axial_zero axial_add axial_sub axial_smul across_zero across_add across_sub across_smul

end Axis
end D4.Lower
