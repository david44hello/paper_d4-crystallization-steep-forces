-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.WedgeSplit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# The volume fraction of a dihedral angle

The discrepancy from arccos divided by 2π is bounded. Replacing the second
unit normal by its opposite negates this discrepancy. Reflecting the first
normal about the second one doubles the discrepancy for acute angles and
right angles. Iteration forces its absolute value to vanish.
Paper: angle fractions of a simplex, used in `cells:flag` and `cells:contact`.
-/

noncomputable section
namespace D4.Cell.Gram
open MeasureTheory Metric Set Real
open scoped Classical RealInnerProductSpace

variable {u v : E}

def defect (u v : E) : ℝ := turn u v - arccos ⟪u,v⟫ / (2*π)

lemma unit_ne (hu : ‖u‖ = 1) : u ≠ 0 :=
  norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)

lemma turn_nonneg (u v : E) : 0 ≤ turn u v :=
  div_nonneg measureReal_nonneg measureReal_nonneg

lemma defect_bound (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : |defect u v| ≤ 1 := by
  have t := turn_compl (unit_ne hu) (unit_ne hv)
  have lo : 0 ≤ arccos ⟪u,v⟫ / (2*π) := div_nonneg (arccos_nonneg _) (by positivity)
  have hi : arccos ⟪u,v⟫ / (2*π) ≤ 1/2 :=
    (div_le_iff₀ (by positivity : 0 < 2*π)).mpr (by linarith [arccos_le_pi ⟪u,v⟫])
  unfold defect
  rw [abs_le]
  constructor <;> linarith only [turn_nonneg u v,turn_nonneg u (-v), t, hi, lo]

lemma defect_neg (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : defect u (-v) = -defect u v := by
  have t := turn_compl (unit_ne hu) (unit_ne hv)
  rw [defect,defect,inner_neg_right,arccos_neg,
    show turn u (-v) = 1/2 - turn u v by linarith]
  field_simp
  ring

lemma defect_double (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : 0 ≤ ⟪u,v⟫) :
    ∃ w : E, ‖w‖ = 1 ∧ defect u w = 2 * defect u v := by
  let w := (2 * ⟪u,v⟫) • v - u
  have hw : ‖w‖ = 1 := by
    have s : ‖w‖^2 = 1^2 := by
      rw [← real_inner_self_eq_norm_sq]
      unfold w
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_self_eq_norm_sq,hu,hv,real_inner_comm v u,norm_smul,Real.norm_eq_abs]
      rw [mul_one,sq_abs]
      ring
    nlinarith [norm_nonneg w]
  have eq : ⟪w,v⟫ = ⟪u,v⟫ := by
    unfold w
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv]
    ring
  have d : dist u v = dist w v := by
    have a : dist u v ^ 2 = dist w v ^ 2 := by
      rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,eq,hw,hu]
    simpa only [Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt a
  have dt : turn u w = 2 * turn u v := by
    rw [turn_split (show 0 ≤ 2 * ⟪u,v⟫ by positivity) (unit_ne hv)
      (show u+w = _ by unfold w; abel),turn_symm v,← turn_flip (hu.trans hw.symm) d,two_mul]
  have a : arccos ⟪u,w⟫ = 2 * arccos ⟪u,v⟫ := by
    have le : ⟪u,v⟫ ≤ 1 := by nlinarith [norm_sub_sq_real u v,sq_nonneg ‖u-v‖]
    apply arccos_eq_of_eq_cos (mul_nonneg zero_le_two (arccos_nonneg _))
      (by linarith only [arccos_le_pi_div_two.mpr h])
    rw [Real.cos_two_mul, cos_arccos (by linarith) le]
    unfold w
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
    ring
  exact ⟨w,hw,by rw [defect, defect, dt,a]; ring⟩

lemma grow (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ w : E, ‖w‖ = 1 ∧ |defect u w| = 2 * |defect u v| := by
  rcases le_total 0 ⟪u,v⟫ with h|h
  · obtain ⟨w,hw,d⟩ := defect_double hu hv h
    exact ⟨w,hw,by rw [d,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]⟩
  · obtain ⟨w,hw,d⟩ := defect_double hu ((norm_neg v).trans hv)
      (by rw [inner_neg_right]; exact neg_nonneg.mpr h)
    exact ⟨w,hw,by rw [d,defect_neg hu hv,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]⟩

theorem turn_angle (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    turn u v = arccos ⟪u,v⟫ / (2*π) := by
  apply sub_eq_zero.mp
  change defect u v = 0
  by_contra bad
  have p := abs_pos.mpr bad
  have amplify (n : ℕ) : ∃ w : E, ‖w‖ = 1 ∧ (2:ℝ)^n * |defect u v| = |defect u w| := by
    induction n with
    | zero => exact ⟨v,hv,by simp⟩
    | succ n ih =>
      obtain ⟨a,ha,e⟩ := ih
      obtain ⟨w,hw,d⟩ := grow hu ha
      exact ⟨w,hw,by rw [d,← e,pow_succ]; ring⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / |defect u v|) (by norm_num : (1:ℝ)<2)
  obtain ⟨w,hw,eq⟩ := amplify n
  exact ((div_lt_iff₀ p).mp hn).not_ge (eq.trans_le (defect_bound hu hw))

end D4.Cell.Gram
