-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ConeForm
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! Iterated Lebesgue integration on a simplex along the nested faces.
Paper: the score of a flag simplex, `cells:flag` and `signs:flag`. -/
noncomputable section
namespace D4.Cell.Cone
open MeasureTheory Standard Real Set
open scoped Classical

lemma cut_integral {X : Type} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    {r : ℝ} (hr : 0 ≤ r) {S : ℝ → Set X} (m : ∀ t, MeasurableSet (S t))
    {T : Set (ℝ × X)} (mt : MeasurableSet T)
    (defn : ∀ x y, (x,y) ∈ T ↔ x ∈ Ioo 0 r ∧ y ∈ S (r-x))
    {f : ℝ × X → ℝ} (hf : IntegrableOn f T) :
    (∫ x in T, f x) = ∫ x in (0:ℝ)..r, ∫ y in S (r-x), f (x,y) := by
  rw [← integral_indicator mt,Measure.volume_eq_prod,integral_prod _ ((integrable_indicator_iff mt).mpr hf),
    intervalIntegral.integral_of_le hr,← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioo 0 r
  · rw [indicator_of_mem hx]
    dsimp only
    rw [← integral_indicator (m (r-x))]
    simp [indicator,defn,hx]
  · simp [indicator,defn,hx]

lemma reverse_scale (f : ℝ → ℝ) (s : ℝ) :
    (∫ x in (0:ℝ)..s, f x) = ∫ u in (0:ℝ)..1, s * f (s-s*u) := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.mul_integral_comp_sub_mul]
  simp

lemma triangle_integral {s : ℝ} (hs : 0 ≤ s) {f : Tri → ℝ} (hf : Continuous f) :
    (∫ p in triangle s, f p) =
      ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, s^2*u * f (s-s*u,s*u-s*u*v) := by
  have ig : IntegrableOn f (triangle s) := by
    apply (hf.continuousOn.integrableOn_compact
      (isCompact_Icc (a:=(0:ℝ)) (b:=s) |>.prod (isCompact_Icc (a:=(0:ℝ)) (b:=s)))).mono_set
    rintro ⟨x,y⟩ ⟨⟨a,b⟩,c,d⟩
    exact ⟨⟨a.le,b.le⟩,c.le,by linarith⟩
  rw [cut_integral hs (S:=fun t => Ioo 0 t) (fun _ => measurableSet_Ioo)
    (triangleOpen _).measurableSet (fun _ _ => Iff.rfl) ig,reverse_scale]
  refine intervalIntegral.integral_congr ?_
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  have p := mul_nonneg hs hu.1
  dsimp only
  rw [sub_sub_cancel, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le p,reverse_scale,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  ring

lemma tetrahedron_integral {f : Tet → ℝ} (hf : Continuous f) :
    (∫ p in T₃, f p) =
      ∫ z in (0:ℝ)..1, ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
        z^2*u * f (1-z,z-z*u,z*u-z*u*v) := by
  have ig : IntegrableOn f T₃ := by
    have c := isCompact_Icc (a:=(0:ℝ)) (b:=1)
    apply (hf.continuousOn.integrableOn_compact (c.prod (c.prod c))).mono_set
    rintro ⟨x,y,z⟩ ⟨⟨a,b⟩,⟨d,e⟩,g,h⟩
    exact ⟨⟨a.le,b.le⟩,⟨d.le,by linarith⟩,g.le,by linarith⟩
  rw [cut_integral zero_le_one (S:=triangle) (fun t => (triangleOpen t).measurableSet)
    (tetrahedronOpen _).measurableSet (fun _ _ => Iff.rfl) ig,reverse_scale]
  refine intervalIntegral.integral_congr ?_
  intro z hz
  rw [uIcc_of_le zero_le_one] at hz
  dsimp only
  rw [one_mul,sub_sub_cancel,one_mul]
  exact triangle_integral hz.1 (f:=fun y => f (1-z,y)) (hf.comp (continuous_const.prodMk continuous_id))

lemma rotate_integral {F : ℝ → ℝ → ℝ → ℝ}
    (c : Continuous (fun p : Tet => F p.1 p.2.1 p.2.2)) :
    (∫ z in (0:ℝ)..1, ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, F z u v) =
      ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, ∫ z in (0:ℝ)..1, F z u v := by
  let M := volume.restrict (Ioc (0:ℝ) 1)
  let G := fun z : ℝ => fun p : Tri => F z p.1 p.2
  have h : Integrable (Function.uncurry G) (M.prod (M.prod M)) := by
    unfold M
    rw [Measure.prod_restrict,Measure.prod_restrict,← Measure.volume_eq_prod,← Measure.volume_eq_prod]
    have ck := isCompact_Icc (a:=(0:ℝ)) (b:=1)
    exact (c.continuousOn.integrableOn_compact (ck.prod (ck.prod ck))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  have hi (z : ℝ) : Integrable (G z) (M.prod M) := by
    unfold M
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    have ck := isCompact_Icc (a:=(0:ℝ)) (b:=1)
    have cg : Continuous (G z) := c.comp (continuous_const.prodMk continuous_id)
    exact (cg.continuousOn.integrableOn_compact (ck.prod ck)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine Eq.trans ?_ ((integral_integral_swap h).trans (integral_prod _ h.integral_prod_right))
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => (integral_prod _ (hi z)).symm)

end D4.Cell.Cone
