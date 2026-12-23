-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
public import D4Crystallization.LiCells.Window

@[expose] public section

/-!
# From a finite enlarged volume to uniform ball-window bounds in dimension four

Use closed balls throughout. The only geometric hypothesis of the transfer is
`FiniteEnlargement`, quantified over finite packings. Its deduction from a
signed geometric account is separate. No periodicity or saturation is assumed.
Paper: the window bound `eq:window` of `sec:intro`, used in `sec:window`.
-/

noncomputable section
namespace D4
namespace Window4

open MeasureTheory Metric Filter Real

abbrev E := EuclideanSpace ℝ (Fin 4)

/-- The centres of a unit-ball packing. -/
def Packing (X : Set E) : Prop := X.Pairwise fun x y => 2 ≤ dist x y

/-- Union of closed balls of a given radius about the centres. -/
def region (X : Set E) (r : ℝ) : Set E := ⋃ x ∈ X, closedBall x r

def covered (X : Set E) (y : E) (t : ℝ) : ℝ :=
  volume.real (closedBall y t ∩ region X 1)

def fraction (X : Set E) (y : E) (t : ℝ) : ℝ :=
  covered X y t / volume.real (closedBall y t)

/-- Number of centres, as a real, in a closed window. -/
def count (X : Set E) (y : E) (t : ℝ) : ℝ :=
  (X ∩ closedBall y t).ncard

def centreRatio (X : Set E) (y : E) (t : ℝ) : ℝ :=
  count X y t / volume.real (closedBall y t)

/-- The needed finite inequality, with no limit or boundary claim in its statement. -/
def FiniteEnlargement : Prop :=
  ∀ s : Finset E, Packing (s : Set E) →
    8 * (s.card : ℝ) ≤ volume.real (region (s : Set E) (√2))

/-- The ambient measure uses the standard Euclidean basis and length. -/
theorem ballVolume (y : E) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (closedBall y t) = π ^ 2 / 2 * t ^ 4 := by
  have dim : Module.finrank ℝ E = 2 * 2 := by simp [E]
  rw [measureReal_def, InnerProductSpace.volume_closedBall_of_dim_even dim y,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht,
    ENNReal.toReal_ofReal (by positivity), dim]
  norm_num [Nat.factorial]
  ring

/-- A finite net of radius two in the selected centres already contains all of them. -/
theorem finiteSelection {X : Set E} (h : Packing X) (y : E) (r : ℝ) :
    (X ∩ closedBall y r).Finite := by
  have ht : TotallyBounded (X ∩ closedBall y r) :=
    TotallyBounded.subset Set.inter_subset_right (isCompact_closedBall y r).totallyBounded
  obtain ⟨s, hs, fs, net⟩ := Metric.finite_approx_of_totallyBounded ht 2 (by norm_num)
  apply fs.subset
  intro x hx
  obtain ⟨z, hz, hz'⟩ := Set.mem_iUnion₂.mp (net hx)
  have eq : x = z := by
    by_contra ne
    exact (not_lt.mpr (h hx.1 (hs hz).1 ne)) (mem_ball.mp hz')
  exact eq.symm ▸ hz

/-- A radius-a ball about a selected centre stays in the enlarged window. -/
theorem regionSubset (X : Set E) (y : E) (r a : ℝ) :
    region (X ∩ closedBall y r) a ⊆ closedBall y (r + a) := by
  intro z hz
  obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
  apply mem_closedBall.mpr
  linarith only [dist_triangle z x y, mem_closedBall.mp hx.2, mem_closedBall.mp hzx]

/-- Even boundary contacts are retained by the crop at radius t + 1. -/
theorem crop (X : Set E) (y : E) (t : ℝ) :
    closedBall y t ∩ region X 1 =
      closedBall y t ∩ region (X ∩ closedBall y (t + 1)) 1 := by
  ext z
  constructor
  · rintro ⟨hzy, hz⟩
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
    refine ⟨hzy, Set.mem_iUnion₂.mpr ⟨x, ⟨hx, mem_closedBall.mpr ?_⟩, hzx⟩⟩
    linarith only [dist_triangle x z y, dist_comm x z, mem_closedBall.mp hzx, mem_closedBall.mp hzy]
  · rintro ⟨hzy, hz⟩
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
    exact ⟨hzy, Set.mem_iUnion₂.mpr ⟨x, hx.1, hzx⟩⟩

theorem countBound (law : FiniteEnlargement) {X : Set E} (h : Packing X)
    (y : E) {r : ℝ} (hr : 0 ≤ r) :
    8 * count X y r ≤ π ^ 2 / 2 * (r + √2) ^ 4 := by
  have f := finiteSelection h y r
  have sel : Packing (f.toFinset : Set E) := by
    rw [f.coe_toFinset]
    exact Set.Pairwise.mono Set.inter_subset_left h
  have l := law f.toFinset sel
  rw [f.coe_toFinset] at l
  rw [count, Set.ncard_eq_toFinset_card _ f, ← ballVolume y (by positivity : 0 ≤ r + √2)]
  exact l.trans (measureReal_mono (regionSubset X y r (√2)) measure_closedBall_lt_top.ne)

/-- No assumption on measure-zero pair intersections is needed for this inequality. -/
theorem coveredBound {X : Set E} (h : Packing X) (y : E) (t : ℝ) :
    covered X y t ≤ π ^ 2 / 2 * count X y (t + 1) := by
  have f := finiteSelection h y (t + 1)
  have fin : volume (region (X ∩ closedBall y (t + 1)) 1) ≠ ⊤ :=
    measure_ne_top_of_subset (regionSubset X y (t + 1) 1) measure_closedBall_lt_top.ne
  rw [covered, crop X y t, count, Set.ncard_eq_toFinset_card _ f]
  refine (measureReal_mono Set.inter_subset_right fin).trans ?_
  have u := measureReal_biUnion_finset_le (μ := volume) f.toFinset (fun x => closedBall x 1)
  change volume.real (region (f.toFinset : Set E) 1) ≤ _ at u
  rw [f.coe_toFinset] at u
  simp only [ballVolume _ zero_le_one, one_pow, mul_one, Finset.sum_const, nsmul_eq_mul] at u
  exact u.trans_eq (mul_comm _ _)

/-- For any charge per centre, keep the exact additive enlargement of the radius. -/
theorem ratio {q c m d t : ℝ} (ht : 0 < t) (hc : 0 ≤ c)
    (charge : q ≤ c * m) (enlarged : 8 * m ≤ π ^ 2 / 2 * (t + d) ^ 4) :
    q / (π ^ 2 / 2 * t ^ 4) ≤ c / 8 * (1 + d / t) ^ 4 := by
  apply (div_le_iff₀ (by positivity : 0 < π ^ 2 / 2 * t ^ 4)).mpr
  calc
    q ≤ c / 8 * (π ^ 2 / 2 * (t + d) ^ 4) := by
      linarith only [charge, mul_le_mul_of_nonneg_left enlarged hc]
    _ = _ := by field_simp

/-- The sharp finite window estimate, for every positive radius and every centre. -/
theorem finiteWindow (law : FiniteEnlargement) {X : Set E} (h : Packing X)
    (y : E) {t : ℝ} (ht : 0 < t) :
    fraction X y t ≤ π ^ 2 / 16 * (1 + (1 + √2) / t) ^ 4 := by
  have c := countBound law h y (by positivity : 0 ≤ t + 1)
  rw [add_assoc] at c
  rw [fraction, ballVolume y ht.le, ← @Window.sharp (π ^ 2 / 2) π rfl]
  exact ratio ht (by positivity) (coveredBound h y t) c

theorem finiteCentres (law : FiniteEnlargement) {X : Set E} (h : Packing X)
    (y : E) {t : ℝ} (ht : 0 < t) :
    centreRatio X y t ≤ 1 / 8 * (1 + √2 / t) ^ 4 := by
  rw [centreRatio, ballVolume y ht.le]
  exact ratio ht (by norm_num) (le_of_eq (one_mul _).symm) (countBound law h y ht.le)


end Window4
end D4
