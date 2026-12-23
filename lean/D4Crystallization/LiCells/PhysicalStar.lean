-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.AngularBase
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# From finite packings to unit directions and normalized radii

The support of a star is the set of other sites at distance strictly less than
√8. The formula for the count below sums over all other sites, assigning weight
zero at the rim and beyond. The rescaled support has unchanged directions.
-/

noncomputable section
namespace D4
namespace Physical

open Finset
open scoped RealInnerProductSpace Classical

abbrev E := EuclideanSpace ℝ (Fin 4)

def support (s : Finset E) (o : E) := (s.erase o).filter fun x => dist x o < R

def inward (o x : E) : ℝ := (R-dist x o)/(R-2)

def direction (o x : E) : E := (dist x o)⁻¹ • (x-o)

def cosine (o x y : E) : ℝ := ⟪direction o x, direction o y⟫

def weight (d : ℝ) := (max 0 (R-d)/(R-2))^3

def count (s : Finset E) (o : E) := ∑ x ∈ s.erase o, weight (dist x o)

variable {s : Finset E} {x y o : E}

theorem mem_support : x ∈ support s o ↔ (x ≠ o ∧ x ∈ s) ∧ dist x o < R := by
  simp only [support,mem_filter,mem_erase]

theorem support_sub : support s o ⊆ s := fun _ h => (mem_support.mp h).1.2

theorem weight_zero {d : ℝ} (h : R ≤ d) : weight d = 0 := by
  simp [weight, max_eq_left (sub_nonpos.mpr h)]

theorem weight_pos {d : ℝ} (h : d < R) : 0 < weight d := by
  unfold weight
  exact pow_pos (div_pos (lt_of_lt_of_le (sub_pos.mpr h) (le_max_right _ _))
    (by linarith only [radLow])) _

theorem weight_contact : weight 2 = 1 := by
  have g : 0 < R-2 := by linarith only [radLow]
  rw [weight, max_eq_right g.le, div_self g.ne', one_pow]

theorem count_eq_mass (s : Finset E) (o : E) :
    count s o = mass (support s o) (inward o) := by
  unfold count mass support
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split
  · rename_i h
    rw [weight, max_eq_right (sub_nonneg.mpr h.le)]
    rfl
  · rename_i h
    exact weight_zero (le_of_not_gt h)

theorem rad_inward (o x : E) : rad (inward o x) = dist x o := by
  have h : 0 < R-2 := by linarith only [radLow]
  unfold rad inward
  field_simp
  ring

theorem inward_one : inward o x = 1 ↔ dist x o = 2 := by
  have h : 0 < R-2 := by linarith only [radLow]
  rw [inward, div_eq_iff h.ne', one_mul]
  constructor <;> intro e <;> linarith

theorem direction_unit (h : x ≠ o) : ‖direction o x‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (dist_pos.mpr h)),
    ← dist_eq_norm, inv_mul_cancel₀ (dist_pos.mpr h).ne']

theorem direction_restore (h : x ≠ o) : dist x o • direction o x = x-o := by
  rw [direction, smul_smul, mul_inv_cancel₀ (dist_pos.mpr h).ne', one_smul]

theorem cosine_symm (o x y : E) : cosine o x y = cosine o y x :=
  real_inner_comm _ _

theorem sep_iff {a b : ℝ} {u v : E} (ha : 0 < a) (hb : 0 < b)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    2 ≤ dist (a • u) (b • v) ↔ ⟪u,v⟫ ≤ cap a b := by
  rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 2) dist_nonneg,
    dist_eq_norm, norm_sub_sq_real, norm_smul, norm_smul, hu, hv, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb, real_inner_smul_left,
    real_inner_smul_right, cap, le_div_iff₀ (by positivity)]
  constructor <;> intro e <;> linarith only [e]

theorem feasible (hs : (s : Set E).Pairwise (fun x y => 2 ≤ dist x y)) (ho : o ∈ s) :
    Feasible (support s o) (cosine o) (inward o) := by
  have h : 0 < R-2 := by linarith only [radLow]
  constructor
  · exact fun _ hx => div_pos (sub_pos.mpr (mem_support.mp hx).2) h
  · intro x hx
    have z := hs (show x ∈ (s : Set E) from support_sub hx) ho (mem_support.mp hx).1.1
    rw [inward, div_le_iff₀ h, one_mul]
    linarith only [z]
  · intro x hx y hy xy
    have a := (mem_support.mp hx).1.1
    have b := (mem_support.mp hy).1.1
    rw [rad_inward, rad_inward]
    apply (sep_iff (dist_pos.mpr a) (dist_pos.mpr b) (direction_unit a)
      (direction_unit b)).mp
    rw [direction_restore a, direction_restore b, dist_sub_right]
    exact hs (support_sub hx) (support_sub hy) xy

theorem all_unit (s : Finset E) (o : E) : ∀ x ∈ support s o, ‖direction o x‖ = 1 :=
  fun _ hx => direction_unit (mem_support.mp hx).1.1

/-- A regularity predicate on directions can use any fixed reference shell. -/
def regularDirections (L : Set E) (s : Finset E) (o : E) : Prop :=
  ∃ F : E ≃ₗᵢ[ℝ] E, ∀ v, ‖v‖ = 2 →
    ((∃ x ∈ support s o, (2 : ℝ) • direction o x = F v) ↔ v ∈ L)

theorem regular_lift {L : Set E} (hc : ∀ x ∈ support s o, inward o x = 1)
    (h : regularDirections L s o) :
    ∃ F : E ≃ₗᵢ[ℝ] E, ∀ v, ‖v‖ = 2 → (o + F v ∈ s ↔ v ∈ L) := by
  obtain ⟨F,hF⟩ := h
  refine ⟨F,fun v hv => ?_⟩
  rw [← hF v hv]
  constructor
  · intro hs
    have d : dist (o + F v) o = 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, F.norm_map, hv]
    have ne : o + F v ≠ o := dist_pos.mp (by linarith only [d])
    refine ⟨o + F v, mem_support.mpr ⟨⟨ne,hs⟩,by linarith only [d,radLow]⟩, ?_⟩
    simpa only [d,add_sub_cancel_left] using direction_restore ne
  · rintro ⟨x,hx,e⟩
    have d := inward_one.mp (hc x hx)
    rw [← e, ← d, direction_restore (mem_support.mp hx).1.1, add_sub_cancel]
    exact support_sub hx

end Physical
end D4
