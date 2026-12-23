-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import D4Crystallization.Defs
public import Mathlib.Algebra.Module.ZLattice.Summable

/-! # Absolute convergence on the packing lattice by injection into the integral grid -/

public section
noncomputable section
namespace D4Crystallization

/-- Summability in dimension four for any subset of the packing lattice. -/
theorem summable_H_subset {S : Set E4} (hS : S ⊆ H) {s : ℝ} (hs : 4 < s) :
    Summable (fun v : S => ‖(v : E4)‖ ^ (-s)) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let L := Submodule.span ℤ (Set.range b)
  have hL : ∀ v : S, (v : E4) ∈ L := by
    intro v
    rw [show L = Submodule.span ℤ (Set.range b) from rfl, b.mem_span_iff_repr_mem ℤ]
    intro i
    change ∃ n : ℤ, algebraMap ℤ ℝ n = b.repr v i
    change ∃ n : ℤ, (n:ℝ) = (v : E4) i
    rcases hS v.property with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact ⟨2 * z i, by rw [hz]; push_cast; rfl⟩
    · exact ⟨1 + 2 * z i, by rw [hz]; push_cast; rfl⟩
  let incl : S → L := fun v => ⟨v.val, hL v⟩
  have hinj : Function.Injective incl := fun _ _ h => Subtype.ext (congrArg (fun z : L => z.val) h)
  have hr : Module.finrank ℤ L = 4 := by
    rw [ZLattice.rank ℝ L]
    simp
  have hneg : -s < -(Module.finrank ℤ L : ℝ) := by rw [hr]; norm_num; linarith
  have hl : Summable (fun z : L => ‖z‖ ^ (-s)) := ZLattice.summable_norm_rpow L (-s) hneg
  have hs' := hl.comp_injective hinj
  exact hs'.congr (fun v => by rfl)

end D4Crystallization

