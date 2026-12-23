-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ConePolar

@[expose] public section

/-! Unit-ball sections for a vertex and edge in simplex coordinates.
Paper: the vertex and edge fractions of a flag simplex, `cells:flag`. -/
noncomputable section
namespace D4.Cell.Cone
open MeasureTheory Standard Real Set
open scoped Classical ENNReal

local instance triHaar : Measure.IsAddHaarMeasure (volume : Measure Tri) := by
  rw [Measure.volume_eq_prod]
  infer_instance
local instance tetHaar : Measure.IsAddHaarMeasure (volume : Measure Tet) := by
  rw [Measure.volume_eq_prod]
  infer_instance

theorem vertex_volume {q : Tet → ℝ} (cq : Continuous q) (pos : ∀ x, 0 < q x)
    {A : Set (ℝ × Tet)} (ma : MeasurableSet A) (fa : volume A < ∞)
    (neg : ∀ r : ℝ, r ≤ 0 → ∀ x, (r,x) ∉ A)
    (ok : ∀ r : ℝ, 0 < r → ∀ x : Tet, (r,r • x) ∈ A ↔ x ∈ T₃ ∧ r^2*q x < 1) :
    volume.real A = 1/4 * ∫ x in T₃, 1 / q x ^ 2 := by
  let K := Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
  have sub : T₃ ⊆ K := by
    rintro ⟨s,t,u⟩ ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩
    exact ⟨⟨a.le,b.le⟩,⟨c.le,by linarith⟩,e.le,by linarith⟩
  have ne : K.Nonempty := ⟨(0,0,0),by simp [K]⟩
  have ck : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have ig : Integrable (A.indicator (1 : ℝ × Tet → ℝ)) :=
    (integrable_indicator_iff ma).mpr (integrableOn_const fa.ne)
  rw [← integral_indicator_one (μ:=volume) ma,polar (w:=fun _ => 1)
    (tetrahedronOpen 1).measurableSet sub ck ne cq (fun x _ => pos x) continuous_const ig,
    ← integral_const_mul]
  · apply setIntegral_congr_fun (tetrahedronOpen _).measurableSet
    intro x _
    simp only [Module.finrank_prod,Module.finrank_self,mul_one]
    exact vertexRadial (pos x)
  · intro r hr x
    exact indicator_of_notMem (neg _ hr x) _
  · intro r hr x
    simp only [indicator,ok r hr x,Pi.one_apply]

lemma interval_width (r shift d : ℝ) (hd : 0 < d) :
    volume.real {t : ℝ | (d*t+shift)^2 < r} =
      if 0 < r then 2*√r/d else 0 := by
  split
  · rename_i hr
    have eq : {t : ℝ | (d*t+shift)^2 < r} =
        Ioo ((-√r-shift)/d) ((√r-shift)/d) := by
      ext t
      simp only [mem_ofPred_eq,mem_Ioo,div_lt_iff₀ hd,lt_div_iff₀ hd]
      have h : (d*t+shift)^2 < r ↔ |d*t+shift| < √r := by
        rw [← sq_lt_sq₀ (abs_nonneg _) (sqrt_nonneg _),sq_abs,sq_sqrt hr.le]
      rw [h,abs_lt]
      constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
    rw [eq,volume_real_Ioo_of_le (by gcongr; linarith [sqrt_nonneg r])]
    ring
  · rename_i h
    have eq : {t : ℝ | (d*t+shift)^2 < r} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun t e => h ((sq_nonneg _).trans_lt e)
    rw [eq,measureReal_empty]

theorem edge_volume {q : Tri → ℝ} (cq : Continuous q) (pos : ∀ x, 0 < q x)
    {d : ℝ} (hd : 0 < d)
    {A : Set ((ℝ × Tri) × ℝ)} (ma : MeasurableSet A) (fa : volume A < ∞)
    (neg : ∀ r : ℝ, r ≤ 0 → ∀ x t, ((r,x),t) ∉ A)
    (ok : ∀ r : ℝ, 0 < r → ∀ x : Tri, ∃ shift : ℝ, ∀ t : ℝ,
      ((r,r • x),t) ∈ A ↔ x ∈ T₂ ∧ (d*t+shift)^2 < 1-r^2*q x) :
    volume.real A = π/8/d * ∫ x in T₂, 1 / (√(q x)) ^ 3 := by
  let K := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have sub : T₂ ⊆ K := by
    rintro ⟨s,t⟩ ⟨⟨a,b⟩,c,e⟩
    exact ⟨⟨a.le,b.le⟩,c.le,by linarith⟩
  have ne : K.Nonempty := ⟨(0,0),by simp [K]⟩
  have ck : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let F := A.indicator (1 : (ℝ × Tri) × ℝ → ℝ)
  have ig : Integrable F ((volume : Measure (ℝ × Tri)).prod volume) :=
    (integrable_indicator_iff ma).mpr (integrableOn_const fa.ne)
  let G := fun p : ℝ × Tri => ∫ t, F (p,t)
  let w := fun p : ℝ × Tri => 2 * √(1 - p.1^2 * q p.2) / d
  have c : Continuous w := by unfold w; fun_prop
  have eq : volume.real A = ∫ p, G p := by
    rw [← integral_indicator_one (μ:=volume) ma]
    exact integral_prod F ig
  rw [eq,polar (triangleOpen 1).measurableSet sub ck ne cq (fun x _ => pos x) c
    ig.integral_prod_left, ← integral_const_mul]
  · apply setIntegral_congr_fun (triangleOpen _).measurableSet
    intro x _
    dsimp only
    simp only [Tri,Module.finrank_prod,Module.finrank_self,w,
      ← mul_div_assoc,intervalIntegral.integral_div]
    rw [show (1:ℕ)+1 = 2 by decide,edgeRadial (pos x)]
    ring
  · intro r hr x
    simp [F,neg _ hr]
  · intro r hr x
    obtain ⟨s,hs⟩ := ok r hr x
    have m : MeasurableSet (Prod.mk (r,r • x) ⁻¹' A) :=
      (measurable_const.prodMk measurable_id) ma
    have eq : G (r,r • x) = volume.real (Prod.mk (r,r • x) ⁻¹' A) := by
      rw [← integral_indicator_one m]
      rfl
    change G (r,r • x) = _
    rw [eq]
    by_cases a : x ∈ T₂
    · rw [show Prod.mk (r,r • x) ⁻¹' A = {t : ℝ | (d*t+s)^2 < 1-r^2*q x}
          from Set.ext fun t => (hs t).trans (and_iff_right a),interval_width _ _ _ hd]
      simp only [a,true_and,sub_pos,w]
    · rw [show Prod.mk (r,r • x) ⁻¹' A = ∅ from
          eq_empty_iff_forall_notMem.mpr fun t h => a ((hs t).mp h).1,measureReal_empty]
      simp [a]


end D4.Cell.Cone
