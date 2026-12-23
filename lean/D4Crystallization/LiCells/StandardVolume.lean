-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerFubini

@[expose] public section

/-! Volume of the open standard simplex by cutting one coordinate at a time.
Paper: simplex facts used for the score `eq:score` and the splits of `signs:split`. -/
noncomputable section
namespace D4.Cell.Standard
open MeasureTheory Set Real intervalIntegral
open D4.Lower
open scoped ENNReal

def triangle (t : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Ioo 0 t ∧ x.2 ∈ Ioo 0 (t - x.1)}

def tetrahedron (t : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | x.1 ∈ Ioo 0 t ∧ x.2 ∈ triangle (t-x.1)}

def simplex (t : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | x.1 ∈ Ioo 0 t ∧ x.2 ∈ tetrahedron (t-x.1)}

theorem triangleOpen (t : ℝ) : IsOpen (triangle t) := by
  exact (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_const.sub continuous_fst)))

theorem tetrahedronOpen (t : ℝ) : IsOpen (tetrahedron t) := by
  have a : Continuous (fun x : ℝ × ℝ × ℝ => x.2.1) := by fun_prop
  have b : Continuous (fun x : ℝ × ℝ × ℝ => x.2.2) := by fun_prop
  have c : Continuous (fun x : ℝ × ℝ × ℝ => t-x.1) := by fun_prop
  exact (isOpen_Ioo.preimage continuous_fst).inter
    (((isOpen_lt continuous_const a).inter (isOpen_lt a c)).inter
      ((isOpen_lt continuous_const b).inter (isOpen_lt b (c.sub a))))

theorem simplexOpen (t : ℝ) : IsOpen (simplex t) := by
  have a : Continuous (fun x : ℝ × ℝ × ℝ × ℝ => x.2.1) := by fun_prop
  have b : Continuous (fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.1) := by fun_prop
  have c : Continuous (fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.2) := by fun_prop
  have d : Continuous (fun x : ℝ × ℝ × ℝ × ℝ => t-x.1) := by fun_prop
  exact (isOpen_Ioo.preimage continuous_fst).inter
    (((isOpen_lt continuous_const a).inter (isOpen_lt a d)).inter
      (((isOpen_lt continuous_const b).inter (isOpen_lt b (d.sub a))).inter
        ((isOpen_lt continuous_const c).inter (isOpen_lt c ((d.sub a).sub b)))))

theorem triangleFinite (t : ℝ) : volume (triangle t) < ∞ := by
  apply lt_of_le_of_lt (measure_mono (t:=Icc (0:ℝ) t ×ˢ Icc (0:ℝ) t) ?_)
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  rintro ⟨s,r⟩ ⟨⟨a,b⟩,c,d⟩
  exact ⟨⟨a.le,b.le⟩,c.le,by linarith⟩

theorem tetrahedronFinite (t : ℝ) : volume (tetrahedron t) < ∞ := by
  apply lt_of_le_of_lt (measure_mono (t:=Icc (0:ℝ) t ×ˢ (Icc (0:ℝ) t ×ˢ Icc (0:ℝ) t)) ?_)
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measure_lt_top
  rintro ⟨s,r,q⟩ ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩
  exact ⟨⟨a.le,b.le⟩,⟨c.le,by linarith⟩,e.le,by linarith⟩

theorem triangleVol {t : ℝ} (ht : 0 ≤ t) : volume.real (triangle t) = t^2/2 := by
  have k : volume.real (triangle t) = ∫ s in (0:ℝ)..t, t-s := by
    refine slices (triangleOpen t).measurableSet ht (fun _ h => Ioo_subset_Icc_self h.1) ?_
    intro s hs
    have e : Prod.mk s ⁻¹' triangle t = Ioo 0 (t-s) := by
      ext y
      simp [triangle,hs.1,hs.2]
    rw [e,volume_real_Ioo_of_le (sub_nonneg.mpr hs.2.le),sub_zero,volume_Ioo]
    exact ⟨ENNReal.ofReal_lt_top,rfl⟩
  have d : ∀ s : ℝ, HasDerivAt (fun s => -(t-s)^2/2) (t-s) s := by
    intro s
    convert ((((hasDerivAt_id' s).const_sub t).pow 2).neg.div_const 2) using 1 <;> try rfl
    ring
  rw [k,integral_eq_sub_of_hasDerivAt (fun s _ => d s)
    ((by fun_prop : Continuous (fun s => t-s)).intervalIntegrable _ _)]
  ring

theorem tetrahedronVol {t : ℝ} (ht : 0 ≤ t) : volume.real (tetrahedron t) = t^3/6 := by
  have k : volume.real (tetrahedron t) = ∫ s in (0:ℝ)..t, (t-s)^2/2 := by
    refine slices (tetrahedronOpen t).measurableSet ht (fun _ h => Ioo_subset_Icc_self h.1) ?_
    intro s hs
    have e : Prod.mk s ⁻¹' tetrahedron t = triangle (t-s) := by
      ext y
      simp [tetrahedron,hs.1,hs.2]
    rw [e]
    exact ⟨triangleFinite _,triangleVol (sub_nonneg.mpr hs.2.le)⟩
  have d : ∀ s : ℝ, HasDerivAt (fun s => -(t-s)^3/6) ((t-s)^2/2) s := by
    intro s
    convert ((((hasDerivAt_id' s).const_sub t).pow 3).neg.div_const 6) using 1 <;> try rfl
    ring
  rw [k,integral_eq_sub_of_hasDerivAt (fun s _ => d s)
    ((by fun_prop : Continuous (fun s => (t-s)^2/2)).intervalIntegrable _ _)]
  ring

theorem simplexVol {t : ℝ} (ht : 0 ≤ t) : volume.real (simplex t) = t^4/24 := by
  have k : volume.real (simplex t) = ∫ s in (0:ℝ)..t, (t-s)^3/6 := by
    refine slices (simplexOpen t).measurableSet ht (fun _ h => Ioo_subset_Icc_self h.1) ?_
    intro s hs
    have e : Prod.mk s ⁻¹' simplex t = tetrahedron (t-s) := by
      ext y
      simp [simplex,hs.1,hs.2]
    rw [e]
    exact ⟨tetrahedronFinite _,tetrahedronVol (sub_nonneg.mpr hs.2.le)⟩
  have d : ∀ s : ℝ, HasDerivAt (fun s => -(t-s)^4/24) ((t-s)^3/6) s := by
    intro s
    convert ((((hasDerivAt_id' s).const_sub t).pow 4).neg.div_const 24) using 1 <;> try rfl
    ring
  rw [k,integral_eq_sub_of_hasDerivAt (fun s _ => d s)
    ((by fun_prop : Continuous (fun s => (t-s)^3/6)).intervalIntegrable _ _)]
  ring

end D4.Cell.Standard
