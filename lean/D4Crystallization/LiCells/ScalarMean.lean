-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ScalarKernel

@[expose] public section

/-! The probability integral on the parameter square has density 2u.
Continuity on the closed square suffices for every order comparison.
Paper: the angular average, `cells:ranges`.
-/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Real Set
set_option maxHeartbeats 800000

abbrev unit : Set ℝ := Icc 0 1
abbrev square : Set (ℝ × ℝ) := unit ×ˢ unit

def Reg (f : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) square

def mean (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, 2*u*(∫ v in (0:ℝ)..1, f u v)

variable {f g : ℝ → ℝ → ℝ} {u : ℝ}

namespace Reg

theorem const (k : ℝ) : Reg (fun _ _ => k) := continuousOn_const

theorem add (hf : Reg f) (hg : Reg g) : Reg (fun u v => f u v + g u v) :=
  ContinuousOn.add hf hg

theorem sub (hf : Reg f) (hg : Reg g) : Reg (fun u v => f u v - g u v) :=
  ContinuousOn.sub hf hg

theorem mul (hf : Reg f) (hg : Reg g) : Reg (fun u v => f u v * g u v) :=
  ContinuousOn.mul hf hg

theorem cmul (k : ℝ) (hf : Reg f) : Reg (fun u v => k * f u v) :=
  (const k).mul hf

theorem pow (hf : Reg f) (n : ℕ) : Reg (fun u v => (f u v)^n) :=
  ContinuousOn.pow hf n

theorem sum {ι : Type} {t : Finset ι} {a : ι → ℝ → ℝ → ℝ}
    (h : ∀ i ∈ t, Reg (a i)) : Reg (fun u v => ∑ i ∈ t, a i u v) :=
  continuousOn_finsetSum t (fun i hi => h i hi)

theorem row (hf : Reg f) (hu : u ∈ unit) : ContinuousOn (f u) unit := by
  have k : ContinuousOn (fun v : ℝ => (u,v)) unit := by fun_prop
  exact ContinuousOn.comp (g:=fun p : ℝ × ℝ => f p.1 p.2) hf k (fun _ hv => ⟨hu,hv⟩)

theorem col (hf : Reg f) (hu : u ∈ unit) : ContinuousOn (fun v => f v u) unit := by
  have k : ContinuousOn (fun v : ℝ => (v,u)) unit := by fun_prop
  exact ContinuousOn.comp (g:=fun p : ℝ × ℝ => f p.1 p.2) hf k (fun _ hv => ⟨hv,hu⟩)

theorem inner (hf : Reg f) (hu : u ∈ unit) :
    IntervalIntegrable (f u) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact hf.row hu

theorem continuous_integral (hf : Reg f) :
    ContinuousOn (fun t => ∫ v in (0:ℝ)..1, f t v) unit := by
  have k : IsCompact square := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := k.exists_bound_of_continuousOn hf
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine continuousOn_of_dominated (bound:=fun _ => B) ?_ ?_ ?_ ?_
  · intro t ht
    exact ((hf.row ht).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro t ht
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun v hv =>
      hB (t,v) ⟨ht,Ioc_subset_Icc_self hv⟩
  · exact integrableOn_const (measure_Ioc_lt_top.ne)
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun v hv =>
      hf.col (Ioc_subset_Icc_self hv)

theorem outer (hf : Reg f) :
    IntervalIntegrable (fun u => 2*u*(∫ v in (0:ℝ)..1, f u v)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact (continuousOn_const.mul continuousOn_id).mul hf.continuous_integral

end Reg

theorem mean_mono (hf : Reg f) (hg : Reg g)
    (h : ∀ u ∈ unit, ∀ v ∈ unit, f u v ≤ g u v) : mean f ≤ mean g := by
  refine intervalIntegral.integral_mono_on zero_le_one hf.outer hg.outer fun u hu => ?_
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on zero_le_one (hf.inner hu) (hg.inner hu) (h u hu))
    (mul_nonneg (by norm_num) hu.1)

theorem mean_add (hf : Reg f) (hg : Reg g) :
    mean (fun u v => f u v + g u v) = mean f + mean g := by
  unfold mean
  rw [← intervalIntegral.integral_add hf.outer hg.outer]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro u hu
  dsimp only
  rw [intervalIntegral.integral_add (hf.inner hu) (hg.inner hu),mul_add]

theorem mean_sub (hf : Reg f) (hg : Reg g) :
    mean (fun u v => f u v - g u v) = mean f - mean g := by
  unfold mean
  rw [← intervalIntegral.integral_sub hf.outer hg.outer]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro u hu
  dsimp only
  rw [intervalIntegral.integral_sub (hf.inner hu) (hg.inner hu),mul_sub]

theorem mean_cmul (k : ℝ) (f : ℝ → ℝ → ℝ) :
    mean (fun u v => k * f u v) = k * mean f := by
  unfold mean
  simp_rw [intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  ring

theorem mean_const (k : ℝ) : mean (fun _ _ => k) = k := by
  unfold mean
  simp only [intervalIntegral.integral_const,sub_zero,one_smul,
    intervalIntegral.integral_mul_const]
  have e : (∫ x in (0:ℝ)..1, x) = 1/2 := by simp
  rw [intervalIntegral.integral_const_mul 2 (fun x : ℝ => x),e]
  ring

theorem mean_sum {ι : Type} {t : Finset ι} {a : ι → ℝ → ℝ → ℝ}
    (h : ∀ i ∈ t, Reg (a i)) :
    mean (fun u v => ∑ i ∈ t, a i u v) = ∑ i ∈ t, mean (a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mean_const]
  | @insert i t hi ih =>
    have ht : ∀ j ∈ t, Reg (a j) := fun j hj => h j (by simp [hj])
    simp_rw [Finset.sum_insert hi]
    rw [mean_add (h i (by simp)) (Reg.sum ht),ih ht]

end D4.Cell.Flag
