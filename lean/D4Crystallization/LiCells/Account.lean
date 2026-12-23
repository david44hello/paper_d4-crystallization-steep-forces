-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! Exact incidence bookkeeping for any finite cell partition or translation
    quotient. For a periodic quotient the two endpoints of an edge can have
    the same site orbit. The endpoint multiplicities then include a two.
Paper: angle fractions and the finite volume bound, `prop:account`.
-/
noncomputable section
namespace D4
open Finset

structure Account (Site Edge Cell : Type*) where
  sites : Finset Site
  edges : Finset Edge
  cells : Finset Cell
  endpoint : Site → Edge → ℕ
  weight : Edge → ℝ
  B : Site → ℝ
  vol : Cell → ℝ
  angle : Cell → Site → ℝ
  link : Cell → Edge → ℝ
  theta : Cell → ℝ
  score : Cell → ℝ
  whole : ℝ
  uncovered : ℝ
  cover : (∑ c ∈ cells, vol c) + uncovered = whole
  outside : 0 ≤ uncovered
  multiplicity : ∀ e ∈ edges, (∑ v ∈ sites, (endpoint v e : ℝ)) = 2
  stars : ∀ v ∈ sites, B v = ∑ e ∈ edges, (endpoint v e : ℝ) * weight e
  vertices : ∀ v ∈ sites, (∑ c ∈ cells, angle c v) = 1
  tube : ∀ e ∈ edges, (∑ c ∈ cells, link c e) ≤ 1
  posWeight : ∀ e ∈ edges, 0 < weight e
  angularFraction : ∀ c ∈ cells, 0 ≤ theta c
  factor : ∀ c ∈ cells, theta c * score c =
    vol c - 12*(∑ v ∈ sites, angle c v) +
      (1/3)*(∑ e ∈ edges, weight e * link c e)

namespace Account
variable {V E C : Type*} (A : Account V E C)
def missing (e : E) := 1 - ∑ c ∈ A.cells, A.link c e
def cellSum := ∑ c ∈ A.cells, A.theta c * A.score c
def linkSum := ∑ e ∈ A.edges, A.weight e * A.missing e
def starSum (N : ℝ) := ∑ v ∈ A.sites, (N-A.B v)

theorem twice : (∑ v ∈ A.sites, A.B v) = 2*∑ e ∈ A.edges, A.weight e := by
  calc
    _ = ∑ v ∈ A.sites, ∑ e ∈ A.edges, (A.endpoint v e:ℝ) * A.weight e :=
      sum_congr rfl A.stars
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun e he => ?_
      rw [← sum_mul, A.multiplicity e he]

theorem vertexSum :
    (∑ c ∈ A.cells, ∑ v ∈ A.sites, A.angle c v) = (A.sites.card:ℝ) := by
  rw [sum_comm]
  calc
    _ = ∑ _v ∈ A.sites, (1:ℝ) := sum_congr rfl A.vertices
    _ = _ := by simp

theorem tubeSum :
    (∑ c ∈ A.cells, ∑ e ∈ A.edges, A.weight e * A.link c e) =
        (∑ e ∈ A.edges, A.weight e) - A.linkSum := by
  rw [sum_comm, linkSum, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_sum, missing]
  ring

/-- Finite and periodic slack identity for any proposed count N. -/
theorem identity (N : ℝ) :
    A.whole - (12-N/6)*A.sites.card =
      A.cellSum + A.uncovered + A.linkSum/3 + A.starSum N/6 := by
  have sc : A.cellSum = ∑ c ∈ A.cells, (A.vol c -
      12*(∑ v ∈ A.sites, A.angle c v) +
      (1/3)*(∑ e ∈ A.edges, A.weight e * A.link c e)) :=
    sum_congr rfl A.factor
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, A.vertexSum, A.tubeSum] at sc
  rw [starSum, sum_sub_distrib, sum_const, nsmul_eq_mul, A.twice]
  linarith only [A.cover, sc]

theorem cellNonneg (signs : ∀ c ∈ A.cells, 0 ≤ A.score c) :
    0 ≤ A.cellSum := sum_nonneg fun c hc =>
  mul_nonneg (A.angularFraction c hc) (signs c hc)

theorem linkNonneg : 0 ≤ A.linkSum := sum_nonneg fun e he =>
  mul_nonneg (A.posWeight e he).le (sub_nonneg.mpr (A.tube e he))

theorem starNonneg {N : ℝ} (bound : ∀ v ∈ A.sites, A.B v ≤ N) :
    0 ≤ A.starSum N := sum_nonneg fun v hv => sub_nonneg.mpr (bound v hv)

theorem estimate (N : ℝ) (signs : ∀ c ∈ A.cells, 0 ≤ A.score c)
    (bound : ∀ v ∈ A.sites, A.B v ≤ N) :
    (12-N/6)*A.sites.card ≤ A.whole := by
  linarith only [A.identity N,A.outside,A.linkNonneg,A.cellNonneg signs,A.starNonneg bound]

theorem periodic (signs : ∀ c ∈ A.cells, 0 ≤ A.score c)
    (bound : ∀ v ∈ A.sites, A.B v ≤ 24)
    (sharp : A.whole = 8*A.sites.card) :
    A.uncovered = 0 ∧
    (∀ v ∈ A.sites, A.B v = 24) ∧
    (∀ e ∈ A.edges, A.missing e = 0) ∧
    (∀ c ∈ A.cells, 0 < A.theta c → A.score c = 0) := by
  have all : A.uncovered = 0 ∧ A.starSum 24 = 0 ∧ A.linkSum = 0 ∧ A.cellSum = 0 := by
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [A.identity 24,sharp,A.outside,A.linkNonneg,
      A.cellNonneg signs,A.starNonneg bound]
  obtain ⟨out,stars,edges,cells⟩ := all
  refine ⟨out,?_,?_,?_⟩
  · intro v hv
    have h : 24-A.B v ≤ A.starSum 24 :=
      single_le_sum (fun w hw => sub_nonneg.mpr (bound w hw)) hv
    linarith only [stars,h,bound v hv]
  · intro e he
    have h : A.weight e * A.missing e ≤ A.linkSum := single_le_sum
      (fun j hj => mul_nonneg (A.posWeight j hj).le (sub_nonneg.mpr (A.tube j hj))) he
    have x : 0 ≤ A.missing e := sub_nonneg.mpr (A.tube e he)
    exact le_antisymm (nonpos_of_mul_nonpos_right (h.trans edges.le) (A.posWeight e he)) x
  · intro c hc pos
    have h : A.theta c * A.score c ≤ A.cellSum := single_le_sum
      (fun j hj => mul_nonneg (A.angularFraction j hj) (signs j hj)) hc
    exact le_antisymm (nonpos_of_mul_nonpos_right (h.trans cells.le) pos) (signs c hc)

end Account

end D4
