-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerAxis
public import D4Crystallization.LiCells.LowerConeModel
public import D4Crystallization.LiCells.LowerSingleton
public import D4Crystallization.LiCells.SectorScale

@[expose] public section

/-! Edge coordinates and their normal endpoints.
Paper: three sites, `cells:wedge` and `signs:low`. -/
noncomputable section
namespace D4.Cell
open MeasureTheory Metric Real Set Lower
open scoped Classical

structure EdgeFrame (p q : E) (h : ℝ) where
  a : Axis 3
  ax : a.axial (q-p) = 2*h
  tr : a.across (q-p) = 0
  lo : 1 ≤ h
  hi : h < √2

namespace EdgeFrame
variable {p q : E} {h : ℝ}

theorem make (hh : 1 ≤ h) (h' : h < √2) (d : dist p q = 2*h) :
    Nonempty (EdgeFrame p q h) := by
  obtain ⟨a,s,z⟩ := Axis.existsAlong (n:=3) (q-p)
  exact ⟨a, s.trans ((dist_eq_norm (E:=E) (a:=q) (b:=p)).symm.trans ((dist_comm q p).trans d)), z, hh, h'⟩

variable (f : EdgeFrame p q h)

theorem first (x : E) :
    dist x p ^ 2 = f.a.axial (x-p) ^ 2 + ‖f.a.across (x-p)‖ ^ 2 := by
  rw [dist_eq_norm, f.a.normEq]

theorem second (x : E) :
    dist x q ^ 2 = (f.a.axial (x-p) - 2*h) ^ 2 + ‖f.a.across (x-p)‖ ^ 2 := by
  rw [dist_eq_norm, show x-q = x-p-(q-p) by abel, f.a.normEq, f.a.axial_sub,
    f.a.across_sub, f.ax, f.tr, sub_zero]

include f
theorem pos : 0 < h := zero_lt_one.trans_le f.lo

theorem hsq : 0 < 2-h^2 := by
  nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), f.pos, f.hi]

theorem hp : 0 < height h := sqrt_pos.mpr f.hsq

theorem sep : dist p q = 2*h := by
  have e := f.second p
  simp at e
  nlinarith only [e,dist_nonneg (x:=p) (y:=q), f.pos]

theorem ne : p ≠ q := dist_pos.mp (f.sep.symm ▸ mul_pos two_pos f.pos)

theorem short : dist p q < R := by
  rw [f.sep, R]
  nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 8), f.hsq, sqrt_nonneg 8]

theorem pay : Physical.edgeWeight {p,q} = credit h := by
  have rt : R = 2*√2 := by
    unfold R
    nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 8), sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      sqrt_nonneg 8, sqrt_nonneg 2]
  rw [Physical.edgeWeight_pair f.ne, Physical.weight, max_eq_right (sub_nonneg.mpr f.short.le),
    rt, f.sep]
  rfl

theorem bisect {x : E} (d : dist x p = dist x q) : f.a.axial (x-p) = h := by
  have e := f.second x
  rw [← d, f.first] at e
  apply mul_left_cancel₀ f.pos.ne'
  nlinarith only [e]

theorem normalData {z : E} (hz : z ∈ normal {p,q}) :
    f.a.axial (z-p) = h ∧ ‖f.a.across (z-p)‖ = height h := by
  have dp := hz p (by simp)
  have ax := f.bisect (dp.trans (hz q (by simp)).symm)
  refine ⟨ax, ?_⟩
  have e := f.first z
  rw [dp, sq_sqrt (by norm_num), ax] at e
  apply (sq_eq_sq₀ (norm_nonneg _) f.hp.le).mp
  rw [height, sq_sqrt f.hsq.le]
  linarith

theorem makeNormal {z : E} (ax : f.a.axial (z-p) = h) (tr : ‖f.a.across (z-p)‖ = height h) :
    z ∈ normal {p,q} := by
  intro x hx
  apply (sq_eq_sq₀ dist_nonneg (sqrt_nonneg _)).mp
  rw [sq_sqrt (by norm_num)]
  rcases Finset.mem_insert.mp hx with rfl|hx
  · rw [f.first, ax, tr, height, sq_sqrt f.hsq.le]
    ring
  · obtain rfl := Finset.mem_singleton.mp hx
    rw [f.second, ax, tr, height, sq_sqrt f.hsq.le]
    ring

theorem midCoord :
    f.a.axial (mid {p,q} - p) = h ∧ f.a.across (mid {p,q} - p) = 0 := by
  have eq : mid {p,q} - p = (1/2:ℝ) • (q-p) := by
    rw [mid_pair f.ne, midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [eq, f.a.axial_smul, f.a.across_smul, f.ax, f.tr, smul_zero]
  exact ⟨by ring,rfl⟩

end EdgeFrame
end D4.Cell
