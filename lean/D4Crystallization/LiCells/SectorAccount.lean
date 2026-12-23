-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.AngleSum
public import D4Crystallization.LiCells.FinitePatch

@[expose] public section

/-!
# G1. A geometric account for each finite packing in dimension four

The account is an actual finite construction. Volumes are those of the strict
sectors. Vertex and edge terms use their directional balls. Labelled angles
transfer to their full shapes with exactly the same nonnegative multiplier
as their volume. No lower bound on the visible fraction is required.
Paper: angle fractions and the finite volume bound, `prop:account`.
-/

noncomputable section
namespace D4.Cell
open MeasureTheory Metric Set
open scoped Classical ENNReal

variable {X S : Finset E}

theorem edges_mono (h : S ⊆ X) : Physical.edges S ⊆ Physical.edges X := by
  intro e he
  obtain ⟨s,k,d⟩ := Physical.mem_edges.mp he
  exact Physical.mem_edges.mpr ⟨s.trans h,k,d⟩

theorem sector_volume_sum (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) :
    (∑ S ∈ labels X, volume.real (sector X S)) =
      volume.real (Window4.region (X : Set E) (Real.sqrt 2)) := by
  have hfin (S) (hs : S ∈ labels X) : volume (sector X S) ≠ ∞ :=
    measure_ne_top_of_subset (sector_subset_full _ _) (full_finite (mem_labels.mp hs) hX)
  rw [← measureReal_biUnion_finset (sectors_pairwise hX) (fun _ _ => sector_measurable _ _) hfin,
    sectors_eq hX]
  apply measureReal_congr
  exact ae_eq_set_biUnion X.finite_toSet.countable
    (t := fun p => ball p (Real.sqrt 2)) (t' := fun p => closedBall p (Real.sqrt 2))
    (fun p _ => ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume p _).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne)

theorem charge_factor (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) (hS : legal X S) :
    (∑ p ∈ X, charge X S p) = share S (visible X S) * ∑ p ∈ S, angle S p := by
  rw [← Finset.sum_subset hS.1 (f := charge X S) (by intro p _ hn; simp [charge,hn]),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [charge,if_pos hp,sector_angle hS hX (base_site hp)]

theorem credit_factor (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) (hS : legal X S) :
    (∑ e ∈ Physical.edges X, Physical.edgeWeight e * credit X S e) =
      share S (visible X S) * ∑ e ∈ Physical.edges S, Physical.edgeWeight e * angle S (mid e) := by
  rw [← Finset.sum_subset (edges_mono hS.1)
    (f := fun e => Physical.edgeWeight e * credit X S e)
    (by intro e _ hn; simp [credit,hn]),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [credit,if_pos he,sector_angle hS hX (base_mid he),mul_left_comm]

theorem score_factor (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) (hS : legal X S) :
    share S (visible X S) * fullScore S =
      volume.real (sector X S) - 12 * (∑ p ∈ X, charge X S p) +
        (1/3) * (∑ e ∈ Physical.edges X, Physical.edgeWeight e * credit X S e) := by
  rw [fullScore,sector_volume hS hX,charge_factor hX hS,credit_factor hX hS]
  ring

def account (X : Finset E) (hX : (X : Set E).Pairwise fun p q => 2 ≤ dist p q) :
    Account E (Finset E) (Finset E) where
  sites := X
  edges := Physical.edges X
  cells := labels X
  endpoint := Physical.endpoint
  weight := Physical.edgeWeight
  B := Physical.count X
  vol := fun S => volume.real (sector X S)
  angle := charge X
  link := credit X
  theta := fun S => share S (visible X S)
  score := fullScore
  whole := volume.real (Window4.region (X : Set E) (Real.sqrt 2))
  uncovered := 0
  cover := by rw [add_zero,sector_volume_sum hX]
  outside := le_rfl
  multiplicity := Physical.multiplicity X
  stars := Physical.stars X
  vertices := fun _ h => charge_sum hX h
  tube := fun e _ => credit_sum hX e
  posWeight := Physical.posWeight X
  angularFraction := fun _ _ => share_nonneg _ _
  factor := fun _ h => score_factor hX (mem_labels.mp h)

/-- There are no remaining incidence or sector hypotheses in this deduction. -/
theorem signedAccounts (signs : FullSigns) : Window4.SignedAccounts := by
  intro X hX
  refine ⟨Finset E,Finset E,account X hX,rfl,rfl,?_,fun _ _ => rfl⟩
  intro S hs
  have hS := mem_labels.mp hs
  exact signs S (fun _ hp _ hq => hX (hS.1 hp) (hS.1 hq)) ⟨Finset.Subset.refl _,hS.2⟩

theorem finiteDeficit (signs : FullSigns) : Window4.FiniteDeficit :=
  Window4.deficitOfAccounts (signedAccounts signs)

end D4.Cell
