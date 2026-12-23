-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerBand
public import D4Crystallization.LiCells.SimplexVolume
public import D4Crystallization.LiCells.ApexCone
public import D4Crystallization.LiCells.LowerCone
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
A flag chain on a four-site base `S`: every nonempty face `T ⊆ S` gets
its circumcenter `c T` and circumradius `r T`. Every legal separated
base has one (`chain_of`). Also two counting facts used when averaging
over the flags: the facets of `S` are the sets `S.erase x`, and an edge
has circumradius half its length.
Paper: flags and the function phi, `signs:flags` (`signs:phi`).
-/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Real Set Metric Finset
open scoped Classical

variable {S T : Finset E} {A M Z x : E} {r : ℝ}

/-- Centres and radii for the nested nonempty labels. -/
structure Chain (S : Finset E) where
  size : S.card = 4
  packed : (S : Set E).Pairwise fun i j => 2 ≤ dist i j
  c : Finset E → E
  r : Finset E → ℝ
  centre : ∀ T ⊆ S, T.Nonempty → Centre T (c T) (r T)

theorem chain_of (h : legal S S) (pack : (S : Set E).Pairwise fun i j => 2 ≤ dist i j)
    (n : S.card = 4) : Nonempty (Chain S) := by
  have sel : ∀ T : Finset E, ∃ c r, T ⊆ S → T.Nonempty → Centre T c r := by
    intro T
    by_cases e : T ⊆ S ∧ T.Nonempty
    · obtain ⟨c,r,g⟩ := (h.face e.1 e.2).centre pack
      exact ⟨c,r,fun _ _ => g⟩
    exact ⟨0,0,fun a b => (e ⟨a,b⟩).elim⟩
  choose c r hc using sel
  exact ⟨⟨n,pack,c,r,hc⟩⟩

variable (C : Chain S)

theorem Chain.whole : Centre S (C.c S) (C.r S) :=
  C.centre S (Finset.Subset.refl _) (Finset.card_pos.mp (by rw [C.size]; decide))

theorem facets {k : ℕ} (h : S.card = k + 1) (f : Finset E → ℝ) :
    (∑ T ∈ S.powersetCard k, f T) = ∑ x ∈ S, f (S.erase x) := by
  symm
  apply Finset.sum_bij (fun x _ => S.erase x)
  · intro x hx
    exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _, by
      rw [Finset.card_erase_of_mem hx,h,Nat.add_sub_cancel]⟩
  · intro i hi j _ e
    by_contra ne
    have m := Finset.mem_erase.mpr ⟨ne,hi⟩
    rw [← e] at m
    exact Finset.notMem_erase _ _ m
  · intro T hT
    obtain ⟨sub,hk⟩ := Finset.mem_powersetCard.mp hT
    have u : (S \ T).card = 1 := by
      rw [Finset.card_sdiff_of_subset sub,h,hk,Nat.add_sub_cancel_left]
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp u
    obtain ⟨s,m⟩ := Finset.mem_sdiff.mp (hx.symm ▸ Finset.mem_singleton_self x : x ∈ S \ T)
    refine ⟨x,s,Eq.symm (Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨sub,m⟩) ?_)⟩
    rw [Finset.card_erase_of_mem s,h,hk,Nat.add_sub_cancel]
  · intros; rfl

theorem pair_radius {A B Z : E} (h : Centre {A,B} Z r) :
    dist A B = 2*r := by
  let L := affineSpan ℝ (({A,B} : Finset E) : Set E)
  have hA : A ∈ L := mem_affineSpan ℝ (show A ∈ (({A,B} : Finset E) : Set E) by simp)
  have hB : B ∈ L := mem_affineSpan ℝ (show B ∈ (({A,B} : Finset E) : Set E) by simp)
  have e : Z = midpoint ℝ A B := by
    refine h.unique (L.convex.midpoint_mem hA hB) (a := (2:ℝ)⁻¹ * dist A B) ?_
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [dist_midpoint_left,dist_midpoint_right]
  have j := h.eqdist A (by simp)
  rw [e,dist_midpoint_left,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)] at j
  linarith

end D4.Cell.Flag
