-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.GramAverage
public import D4Crystallization.LiCells.CellCongruence

@[expose] public section

/-!
# Splitting an angular wedge in a four-ball

A wedge consists of positive directions for one form and negative
directions for the other. Reflection or negation preserves fractions.
The common wall is null and the two open halves are disjoint.
Paper: angle fractions of a simplex, used in `cells:flag` and `cells:contact`.
-/
noncomputable section
namespace D4.Cell.Gram
open MeasureTheory Metric Set
open scoped Classical RealInnerProductSpace

variable {u v w : E}

def wedge (u v : E) : Set E := {x | 0 < ⟪u,x⟫ ∧ ⟪v,x⟫ < 0}

def turn (u v : E) : ℝ := fraction (wedge u v)

theorem nonwall (hu : u ≠ 0) : ∀ᵐ x ∂volume, ⟪u,x⟫ ≠ 0 := by
  let f := (innerSL ℝ u).toLinearMap
  have h : LinearMap.ker f ≠ ⊤ := by
    intro hs
    have m : u ∈ LinearMap.ker f := hs.symm ▸ Submodule.mem_top
    exact (inner_self_ne_zero (𝕜 := ℝ)).mpr hu (LinearMap.mem_ker.mp m)
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ h)
  exact fun x hx => LinearMap.mem_ker.mpr (not_ne_iff.mp hx)

theorem wedge_measurable (u v : E) : MeasurableSet (wedge u v) :=
  (by
    change MeasurableSet ({x : E | 0 < ⟪u,x⟫} ∩ {x : E | ⟪v,x⟫ < 0})
    exact ((isOpen_lt continuous_const (continuous_const.inner continuous_id)).inter
      (isOpen_lt (continuous_const.inner continuous_id) continuous_const)).measurableSet)

theorem fraction_parts {K A C : Set E} (h : K =ᵐ[volume] (A ∪ C : Set E))
    (d : Disjoint A C) (m : MeasurableSet C) : fraction K = fraction A + fraction C := by
  have f (Y : Set E) : volume (Y ∩ unit) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne
  change volume.real (K ∩ unit) / _ = volume.real (A ∩ unit) / _ + volume.real (C ∩ unit) / _
  have e : (K ∩ unit : Set E) =ᵐ[volume] ((A ∪ C) ∩ unit : Set E) := ae_eq_set_inter h (ae_eq_refl unit)
  rw [measureReal_congr e,union_inter_distrib_right,
    measureReal_union (d.mono inter_subset_left inter_subset_left)
      (m.inter (show MeasurableSet unit from measurableSet_closedBall)) (f A) (f C),add_div]

theorem turn_symm (u v : E) : turn u v = turn v u := by
  have e : ((LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) ⁻¹' wedge u v) = wedge v u := by
    ext x
    change (0 < ⟪u,-x⟫ ∧ ⟪v,-x⟫ < 0) ↔ (0 < ⟪v,x⟫ ∧ ⟪u,x⟫ < 0)
    rw [inner_neg_right,inner_neg_right,neg_pos,neg_lt_zero,and_comm]
  rw [turn,turn,← fraction_preimage (LinearIsometryEquiv.neg ℝ),e]

theorem turn_flip (hu : ‖u‖ = ‖w‖) (hv : dist u v = dist w v) : turn u v = turn w v := by
  obtain ⟨f,hf,fix⟩ := flip_points u w
  have o := fix 0 (by simpa only [dist_zero_right] using hu)
  let g := f.linearIsometryEquiv
  have a (x : E) : g x = f x := by
    simpa only [vsub_eq_sub,o,sub_zero] using f.map_vsub x 0
  have e : g ⁻¹' wedge w v = wedge u v := by
    ext x
    change (0 < ⟪w,g x⟫ ∧ ⟪v,g x⟫ < 0) ↔ _
    have e₁ : g u = w := (a _).trans hf
    have e₂ : g v = v := (a _).trans (fix v hv)
    rw [← e₁,← e₂, g.inner_map_map,g.inner_map_map,e₂]
    rfl
  rw [turn,turn,← fraction_preimage g (wedge w v),e]

theorem turn_half (hu : u ≠ 0) : turn u (-u) = 1/2 := by
  have h : (Set.univ : Set E) =ᵐ[volume] (wedge u (-u) ∪ wedge (-u) u : Set E) := by
    filter_upwards [nonwall hu] with x hx
    apply propext
    change x ∈ (Set.univ : Set E) ↔ x ∈ wedge u (-u) ∪ wedge (-u) u
    simp only [Set.mem_univ,Set.mem_union,wedge,Set.mem_ofPred_eq,inner_neg_left,
      neg_lt_zero,neg_pos,and_self,true_iff]
    exact hx.symm.lt_or_gt
  have d : Disjoint (wedge u (-u)) (wedge (-u) u) :=
    Set.disjoint_left.mpr fun _ a b => a.1.not_gt b.2
  have t : fraction (Set.univ : Set E) = 1 := by
    unfold fraction
    rw [univ_inter]
    exact div_self unit_pos.ne'
  have a := fraction_parts h d (wedge_measurable _ _)
  change fraction Set.univ = turn u (-u) + turn (-u) u at a
  rw [t, turn_symm (-u)] at a
  linarith

theorem turn_compl (hu : u ≠ 0) (hv : v ≠ 0) : turn u v + turn u (-v) = 1/2 := by
  have h : wedge u (-u) =ᵐ[volume] (wedge u v ∪ wedge u (-v) : Set E) := by
    filter_upwards [nonwall hv] with x hx
    apply propext
    change x ∈ wedge u (-u) ↔ x ∈ wedge u v ∪ wedge u (-v)
    simp only [Set.mem_union,wedge,Set.mem_ofPred_eq,inner_neg_left,neg_lt_zero,and_self,
      ← and_or_left]
    exact ⟨fun a => ⟨a,hx.lt_or_gt⟩,And.left⟩
  have d : Disjoint (wedge u v) (wedge u (-v)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have p := hy.2
    rw [inner_neg_left,neg_lt_zero] at p
    exact p.not_gt hx.2
  exact (fraction_parts h d (wedge_measurable _ _)).symm.trans (turn_half hu)

theorem turn_split {c : ℝ} (hc : 0 ≤ c) (hv : v ≠ 0) (e : u + w = c • v) :
    turn u w = turn u v + turn v w := by
  have h : wedge u w =ᵐ[volume] (wedge u v ∪ wedge v w : Set E) := by
    filter_upwards [nonwall hv] with x hx
    have eq : ⟪u,x⟫ + ⟪w,x⟫ = c * ⟪v,x⟫ := by rw [← inner_add_left,e,real_inner_smul_left]
    apply propext
    change x ∈ wedge u w ↔ x ∈ wedge u v ∪ wedge v w
    simp only [Set.mem_union,wedge,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu,hw⟩
      exact hx.lt_or_gt.imp (fun a => ⟨hu,a⟩) (fun a => ⟨a,hw⟩)
    · rintro (⟨hu,hv⟩|⟨hv,hw⟩)
      · exact ⟨hu,by linarith only [eq,hu,mul_nonpos_of_nonneg_of_nonpos hc hv.le]⟩
      · exact ⟨by linarith only [eq,hw,mul_nonneg hc hv.le],hw⟩
  exact fraction_parts h (Set.disjoint_left.mpr fun _ a b => b.1.not_gt a.2)
    (wedge_measurable _ _)

end D4.Cell.Gram
