-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ConeRadial
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! Polar coordinates over a simplex by Fubini and a linear scaling.
Paper: the vertex and edge fractions of a flag simplex, `cells:flag`. -/
noncomputable section
namespace D4.Cell.Cone
open MeasureTheory Real Standard Set
open scoped ENNReal Pointwise Classical

lemma cut_iff {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    r^2 * q < 1 ↔ r < 1/√q := by
  rw [lt_div_iff₀ (sqrt_pos.mpr hq)]
  have e : (r*√q)^2 = r^2*q := by rw [mul_pow,sq_sqrt hq.le]
  have p := mul_pos hr (sqrt_pos.mpr hq)
  constructor <;> intro h <;> nlinarith

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]

theorem polar {T K : Set X} (tm : MeasurableSet T) (sub : T ⊆ K)
    (ck : IsCompact K) (kn : K.Nonempty)
    {q : X → ℝ} (cq : Continuous q) (hq : ∀ x ∈ K, 0 < q x)
    {w : ℝ × X → ℝ} (cw : Continuous w)
    {G : ℝ × X → ℝ} (gi : Integrable G)
    (neg : ∀ r : ℝ, r ≤ 0 → ∀ x, G (r,x) = 0)
    (ok : ∀ r : ℝ, 0 < r → ∀ x, G (r,r • x) =
      if x ∈ T ∧ r^2*q x < 1 then w (r,x) else 0) :
    (∫ p, G p) =
    ∫ x in T, ∫ r in (0:ℝ)..(1/√(q x)), r ^ Module.finrank ℝ X * w (r,x) := by
  let n := Module.finrank ℝ X
  let H := fun (r : ℝ) x => if r^2 * q x < 1 then r^n * w (r,x) else 0
  have hi : Integrable (Function.uncurry H)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict T)) := by
    let A := {p : ℝ × X | p.1^2 * q p.2 < 1}
    have hm : MeasurableSet A := (isOpen_lt (by fun_prop) continuous_const).measurableSet
    have e : Function.uncurry H =
        A.indicator (fun p : ℝ × X => p.1 ^ n * w p) := by
      ext p
      rfl
    obtain ⟨z,hz,low⟩ := ck.exists_isMinOn kn cq.continuousOn
    rw [e,Measure.prod_restrict,integrable_indicator_iff hm,IntegrableOn,
      Measure.restrict_restrict hm]
    have cc : Continuous (fun p : ℝ × X => p.1 ^ n * w p) := by fun_prop
    apply (cc.continuousOn.integrableOn_compact
      (isCompact_Icc (a:=0) (b:=1/√(q z)) |>.prod ck)).mono_set
    intro p hp
    have r : 0 < p.1 := hp.2.1
    have m := sub hp.2.2
    have a : p.1^2 * q z < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (low m) (sq_nonneg _)) hp.1
    exact ⟨⟨r.le, ((cut_iff r (hq _ hz)).mp a).le⟩,m⟩
  rw [Measure.volume_eq_prod,integral_prod G gi]
  have section_eq (r : ℝ) (hr : 0 < r) :
      (∫ x, G (r,x)) = ∫ x in T, H r x := by
    have g := Measure.integral_comp_smul_of_nonneg volume (fun x => G (r,x)) r (hR:=hr.le)
    rw [smul_eq_mul] at g
    rw [← mul_inv_cancel_left₀ (show r^n ≠ 0 by positivity) (∫ x, G (r,x)),← g,
      ← integral_const_mul,← integral_indicator tm]
    apply integral_congr_ae
    filter_upwards with x
    simp only [ok r hr x,indicator,H]
    split_ifs <;> simp_all
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioi 0)
    (f:=fun r => ∫ x, G (r,x)) (fun r hr => by
      simp [neg r (le_of_not_gt hr)]),setIntegral_congr_fun measurableSet_Ioi
      (show EqOn (fun r => ∫ x, G (r,x)) (fun r => ∫ x in T, H r x) (Ioi 0)
        from fun r hr => section_eq r hr),integral_integral_swap hi]
  apply setIntegral_congr_fun tm
  intro x hx
  have hxq := hq x (sub hx)
  have pos : 0 ≤ 1/√(q x) := by positivity
  dsimp only
  rw [intervalIntegral.integral_of_le pos,← setIntegral_congr_set Ioo_ae_eq_Ioc,
    show Ioo 0 (1/√(q x)) = Ioi 0 ∩ Iio (1/√(q x)) by rfl,
    ← setIntegral_indicator (s:=Ioi 0) (t:=Iio (1/√(q x))) measurableSet_Iio]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  simp only [H,cut_iff hr hxq,indicator,mem_Iio,n]
end

end D4.Cell.Cone
