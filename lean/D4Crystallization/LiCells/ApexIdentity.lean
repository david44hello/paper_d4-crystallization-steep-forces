-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ApexCone

@[expose] public section

/-! An orthogonal set of k halfspace normals cuts the unit ball by 2⁻ᵏ.
The four-dimensional specialization fixes the Plackett endpoint.
Paper: angle fractions of a simplex, used in `cells:flag` and `cells:contact`.
-/
noncomputable section
namespace D4.Cell.Gram
open MeasureTheory Metric Set Real
open scoped Classical RealInnerProductSpace
variable {I : Type*} (v : I → E)

lemma orthant_measurable (J : Finset I) : MeasurableSet (orthant v J) := by
  have e : orthant v J = ⋂ i ∈ J, {x | 0 < ⟪v i,x⟫} := by
    ext x
    simp [orthant]
  rw [e]
  exact MeasurableSet.biInter J.countable_toSet fun i _ =>
    (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet

variable (u : E) {J : Finset I} (hu : u ≠ 0) (h : ∀ j ∈ J, ⟪u,v j⟫ = 0)
include hu h in
lemma cut_half :
    fraction (orthant v J ∩ {x | 0 < ⟪u,x⟫}) = fraction (orthant v J) / 2 := by
  let A := orthant v J ∩ {x | 0 < ⟪u,x⟫}
  let C := orthant v J ∩ {x | ⟪u,x⟫ < 0}
  have e : orthant v J =ᵐ[volume] (A ∪ C : Set E) := by
    filter_upwards [nonwall hu] with x hx
    apply propext
    change x ∈ orthant v J ↔ x ∈ A ∪ C
    simp only [A,C,Set.mem_union,Set.mem_inter_iff,Set.mem_ofPred_eq,← and_or_left]
    exact ⟨fun hx' => ⟨hx',hx.symm.lt_or_gt⟩,And.left⟩
  obtain ⟨f,flip,fix⟩ := flip_points u (-u)
  have o := fix 0 (by simp)
  let g := f.linearIsometryEquiv
  have a (x : E) : g x = f x := by
    simpa only [vsub_eq_sub,o,sub_zero] using f.map_vsub x 0
  have b : g u = -u := (a u).trans flip
  have c (j : I) (hj : j ∈ J) : g (v j) = v j := by
    rw [a]
    apply fix
    suffices eq : dist u (v j)^2 = dist (-u) (v j)^2 by
      simpa only [sqrt_sq dist_nonneg] using congrArg sqrt eq
    simp only [dist_eq_norm,norm_sub_sq_real,norm_neg,inner_neg_left,h j hj,neg_zero]
  have d : g ⁻¹' C = A := by
    ext x
    have m : g x ∈ orthant v J ↔ x ∈ orthant v J := by
      have eh (i : I) (hi : i ∈ J) : ⟪v i,g x⟫ = ⟪v i,x⟫ := by
        simpa only [c i hi] using g.inner_map_map (v i) x
      exact ⟨fun hp i hi => (eh i hi) ▸ hp i hi,fun hp i hi => (eh i hi).symm ▸ hp i hi⟩
    have t := g.inner_map_map u x
    rw [b,inner_neg_left] at t
    change g x ∈ orthant v J ∧ ⟪u,g x⟫ < 0 ↔ x ∈ orthant v J ∧ 0 < ⟪u,x⟫
    rw [m,← t,neg_pos]
  have parts := fraction_parts e (Set.disjoint_left.mpr fun x ha hc => (show 0 < ⟪u,x⟫ from ha.2).not_gt hc.2)
    ((orthant_measurable v J).inter (isOpen_lt (continuous_const.inner continuous_id)
      continuous_const).measurableSet)
  have equal := fraction_preimage g C
  rw [d] at equal
  change fraction A = _
  linarith only [parts,equal]

theorem orthogonal_fraction (hv : Orthonormal ℝ v) (K : Finset I) :
    fraction (orthant v K) = 1 / 2^K.card := by
  induction K using Finset.induction_on with
  | empty =>
    have e : orthant v ∅ = Set.univ := by ext x; simp [orthant]
    rw [e, fraction, Set.univ_inter]
    simpa [unit] using div_self unit_pos.ne'
  | @insert i J hi ih =>
    have h (j : I) (hj : j ∈ J) : ⟪v i,v j⟫ = 0 :=
      hv.2 (fun eq => hi (eq.symm ▸ hj))
    have e : orthant v (insert i J) = orthant v J ∩ {x | 0 < ⟪v i,x⟫} := by
      ext x
      simp [orthant,and_comm]
    rw [e,cut_half v (v i) (unit_ne (hv.1 i)) h,ih,Finset.card_insert_of_notMem hi,
      pow_succ]
    ring

theorem phi_identity : phi (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1/16 := by
  let v : Fin 4 → E := fun i => EuclideanSpace.single i 1
  have h : Orthonormal ℝ v := EuclideanSpace.orthonormal_single
  rw [phi_gram (Matrix.gram_eq_one_iff_orthonormal.mpr h),orthogonal_fraction v h]
  norm_num

end D4.Cell.Gram
