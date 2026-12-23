-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.OpenSimplex
public import D4Crystallization.LiCells.AngleLimit

@[expose] public section

/-!
# Tangent cones of full simplices

At any point with nonnegative coordinates, only those coordinates that
vanish there constrain a short inward step.  No closed-simplex convention
or neglect of ties is needed for this set equality.
Paper: simplex facts used for the score `eq:score` and the splits of `signs:split`.
-/

noncomputable section
namespace D4.Cell.Gram
open MeasureTheory Metric Set Filter Deformation
open scoped Classical Topology

variable {I : Type*} [Fintype I] (B : AffineBasis I ℝ E)

/-- The intersection of the inward halfspaces for a set of facets. -/
def region (J : Finset I) : Set E :=
  {v | ∀ i ∈ J, 0 < coefficient B i v}

/-- The fraction of the unit ball occupied by a cone. -/
def fraction (K : Set E) : ℝ :=
  volume.real (K ∩ closedBall 0 1) / volume.real (closedBall (0:E) 1)

theorem simplex_iff (x : E) :
    x ∈ openSimplex B ↔ ∀ i, 0 < B.coord i x := by
  constructor
  · rintro ⟨w,hp,hs,rfl⟩ i
    rw [← Finset.univ.affineCombination_eq_linear_combination B w hs,
      B.coord_apply_combination_of_mem (Finset.mem_univ i) hs]
    exact hp i
  · exact fun h => ⟨fun i => B.coord i x,h,B.sum_coord_apply_eq_one x,
      (B.linear_combination_coord_eq_self x).symm⟩

omit [Fintype I] in
lemma step (i : I) (p v : E) (r : ℝ) :
    B.coord i (p + r • v) = B.coord i p + r * coefficient B i v := by
  have h := (B.coord i).linearMap_vsub (p+r • v) p
  rw [vsub_eq_sub,vsub_eq_sub,add_sub_cancel_left,map_smul, smul_eq_mul] at h
  exact (sub_eq_iff_eq_add'.mp h.symm)

theorem cone_eq (p : E) (J : Finset I)
    (zero : ∀ i ∈ J, B.coord i p = 0)
    (pos : ∀ i, i ∉ J → 0 < B.coord i p) :
    coneAt (openSimplex B) p = region B J := by
  ext v
  constructor
  · rintro ⟨r,hr,h⟩ i hi
    have hp := (simplex_iff B _).mp h i
    rw [step,zero i hi,zero_add] at hp
    exact pos_of_mul_pos_right hp hr.le
  · intro hv
    have all : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, 0 < B.coord i p + r * coefficient B i v := by
      apply eventually_all.mpr
      intro i
      by_cases hi : i ∈ J
      · rw [zero i hi]
        refine Eventually.mono (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0) ?_
        intro r hr
        rw [zero_add]
        exact mul_pos (mem_Ioi.mp hr) (hv i hi)
      · have t : Tendsto (fun r : ℝ => B.coord i p + r * coefficient B i v)
            (𝓝[>] 0) (𝓝 (B.coord i p)) := by
          have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
          simpa only [zero_mul,add_zero] using
            (h0.mul_const
              (coefficient B i v)).const_add (B.coord i p)
        exact t.eventually (lt_mem_nhds (pos i hi))
    obtain ⟨r,h,hr⟩ := (all.and self_mem_nhdsWithin).exists
    refine ⟨r,hr,(simplex_iff B _).mpr ?_⟩
    exact fun i => by rw [step]; exact h i

theorem vertex (i : I) :
    angleAt (openSimplex B) (B i) = fraction (region B (Finset.univ.erase i)) := by
  unfold angleAt fraction
  rw [cone_eq B (B i) (Finset.univ.erase i) (by
      intro j hj
      exact B.coord_apply_ne (Finset.mem_erase.mp hj).1) (by
      intro j hj
      simp at hj
      simp [hj])]

theorem edge (i j : I) :
    angleAt (openSimplex B) (midpoint ℝ (B i) (B j)) =
      fraction (region B ((Finset.univ.erase i).erase j)) := by
  have m (k : I) : B.coord k (midpoint ℝ (B i) (B j)) =
      (B.coord k (B i)+B.coord k (B j))/2 := by
    rw [AffineMap.map_midpoint,midpoint_eq_smul_add,invOf_eq_inv,smul_eq_mul]
    ring
  unfold angleAt fraction
  rw [cone_eq B _ ((Finset.univ.erase i).erase j) (by
      intro k hk
      obtain ⟨a,b⟩ := Finset.mem_erase.mp hk
      rw [m,B.coord_apply_ne a,B.coord_apply_ne (Finset.mem_erase.mp b).1]
      norm_num) (by
      intro k hk
      simp only [Finset.mem_erase,Finset.mem_univ,and_true] at hk
      rw [m,AffineBasis.coord_apply,AffineBasis.coord_apply]
      split_ifs <;> norm_num
      exact hk ⟨by assumption, by assumption⟩)]

omit [Fintype I] in
theorem region_measurable (J : Finset I) : MeasurableSet (region B J) := by
  have e : region B J = ⋂ i ∈ J, {v | 0 < coefficient B i v} := by
    ext v
    simp [region]
  rw [e]
  exact MeasurableSet.biInter J.countable_toSet fun i _ =>
    (isOpen_lt continuous_const (coefficient B i).continuous).measurableSet

theorem sum_zero (v : E) : ∑ i, coefficient B i v = 0 := by
  simp_rw [coeff_eq,Finset.sum_sub_distrib,AffineBasis.sum_coord_apply_eq_one,sub_self]

theorem ae_nonzero [Nontrivial I] : ∀ᵐ v ∂volume, ∀ i, coefficient B i v ≠ 0 := by
  rw [ae_all_iff]
  intro i
  obtain ⟨j,ne⟩ := exists_ne i
  have proper : LinearMap.ker (coefficient B i).toLinearMap ≠ ⊤ := by
    intro h
    have m : B i - B j ∈ LinearMap.ker (coefficient B i).toLinearMap :=
      h.symm ▸ Submodule.mem_top
    have e : coefficient B i (B i - B j) = 0 := LinearMap.mem_ker.mp m
    rw [map_sub, coeff_eq, coeff_eq, B.coord_apply_eq, B.coord_apply_ne ne.symm] at e
    linarith
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ proper)
  exact fun v hv => LinearMap.mem_ker.mpr (not_ne_iff.mp hv)

end D4.Cell.Gram
