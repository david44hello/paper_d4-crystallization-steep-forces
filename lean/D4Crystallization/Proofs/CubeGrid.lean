-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

/-! # A deterministic cube construction in the two parity classes

In a closed cube anchored at zero, the even and odd coordinate counts
are either equal or differ by one. Convexity of the fourth power gives
at least the mean lattice count without averaging shifts. -/

public section
noncomputable section
namespace D4Crystallization
open Real Finset
open scoped Classical


private def parityPoint (p k : ℕ) (v : Fin 4 → Fin k) : E4 :=
  WithLp.toLp 2 fun i => (p : ℝ) + 2 * ((v i).val : ℝ)

private theorem parity_injective (p k : ℕ) : Function.Injective (parityPoint p k) := by
  intro x y h
  funext i
  apply Fin.ext
  have hv := congrArg (fun u : E4 => u i) h
  change (p:ℝ) + 2 * ((x i).val : ℝ) = (p:ℝ) + 2 * ((y i).val : ℝ) at hv
  exact_mod_cast (show ((x i).val : ℝ) = (y i).val by linarith)

private def grid (p k : ℕ) : Finset E4 := univ.image (parityPoint p k)

private theorem grid_card (p k : ℕ) : (grid p k).card = k ^ 4 := by
  rw [grid, card_image_of_injective _ (parity_injective p k)]
  simp

private theorem grid_disjoint (k m : ℕ) : Disjoint (grid 0 k) (grid 1 m) := by
  rw [disjoint_left]
  intro v hv hw
  obtain ⟨x, _, rfl⟩ := mem_image.mp hv
  obtain ⟨y, _, hy⟩ := mem_image.mp hw
  have h := congrArg (fun z : E4 => z 0) hy
  change ((1:ℕ):ℝ) + 2 * ((y 0).val:ℝ) = ((0:ℕ):ℝ) + 2 * ((x 0).val:ℝ) at h
  have hc : 1 + 2 * (y 0).val = 0 + 2 * (x 0).val := by exact_mod_cast h
  omega

private theorem grid_mem {p k : ℕ} {L : ℝ} (hp : p = 0 ∨ p = 1)
    (hk : (p:ℝ) + 2 * k ≤ L + 2) {v : E4} (hv : v ∈ grid p k) :
    v ∈ H ∧ ∀ i, 0 ≤ v i ∧ v i ≤ L := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hv
  constructor
  · rcases hp with rfl | rfl
    · left
      refine ⟨fun i => (x i).val, fun i => ?_⟩
      change ((0:ℕ):ℝ) + 2 * ((x i).val:ℝ) = _
      simp
    · right
      refine ⟨fun i => (x i).val, fun i => ?_⟩
      change ((1:ℕ):ℝ) + 2 * ((x i).val:ℝ) = _
      simp
  · intro i
    have hx : ((x i).val:ℝ) + 1 ≤ k := by exact_mod_cast (x i).isLt
    change 0 ≤ (p:ℝ) + 2 * ((x i).val:ℝ) ∧ (p:ℝ) + 2 * ((x i).val:ℝ) ≤ L
    exact ⟨by positivity, by linarith⟩

private theorem grid_sizes {L : ℝ} (hL : 0 ≤ L) :
    ∃ k m : ℕ, 2*(k:ℝ) ≤ L+2 ∧ 1+2*(m:ℝ) ≤ L+2 ∧
      L^4 ≤ 8 * ((k:ℝ)^4 + (m:ℝ)^4) := by
  let a := ⌊L/2⌋₊
  have ha : (a : ℝ) ≤ L / 2 := Nat.floor_le (by positivity)
  have hb : L / 2 < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  by_cases h : L ≤ 2*(a:ℝ)+1
  · refine ⟨a+1, a, ?_, ?_, ?_⟩
    · push_cast; linarith
    · linarith
    · push_cast
      have h4 := pow_le_pow_left₀ hL h 4
      nlinarith only [h4, sq_nonneg (2*(a:ℝ)+1)]
  · refine ⟨a+1, a+1, ?_, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · push_cast
      have h4 := pow_le_pow_left₀ hL (show L ≤ 2*((a:ℝ)+1) by linarith) 4
      linarith only [h4]

/-- There are at least `N` points in the anchored packing-scale cube. -/
theorem cube_selection (N : ℕ) {L : ℝ} (hL : 0 ≤ L) (hvol : L^4 = 8*N) :
    ∃ S : Finset E4, S.card = N ∧ (S : Set E4) ⊆ H ∧ ∀ v ∈ S, ∀ i, 0 ≤ v i ∧ v i ≤ L := by
  obtain ⟨k,m,hk,hm,hkm⟩ := grid_sizes hL
  have hc : N ≤ (grid 0 k ∪ grid 1 m).card := by
    rw [card_union_of_disjoint (grid_disjoint k m), grid_card, grid_card]
    exact_mod_cast (show (N : ℝ) ≤ (k:ℝ)^4 + (m:ℝ)^4 by linarith)
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hc
  have hall : ∀ v ∈ S, v ∈ H ∧ ∀ i, 0 ≤ v i ∧ v i ≤ L := by
    intro v hv
    rcases mem_union.mp (hS hv) with h | h
    · exact grid_mem (.inl rfl) (by simpa using hk) h
    · exact grid_mem (.inr rfl) (by simpa using hm) h
  exact ⟨S,hcard,fun v hv => (hall v hv).1,fun v hv => (hall v hv).2⟩

end D4Crystallization

