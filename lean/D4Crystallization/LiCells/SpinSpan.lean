-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinBern
public import D4Crystallization.LiCells.SpinOutside

@[expose] public section

/-!
# Affine parametrizations of closed rational subintervals
-/

namespace D4.Six.Box

def base (c d : ℕ) : Span := ⟨-1,(c:ℚ)/d⟩

noncomputable section

structure Hit (I : Span) (x u : ℝ) : Prop where
  ordered : (I.lo:ℝ) ≤ I.hi
  lower : 0 ≤ u
  upper : u ≤ 1
  point : x = blend I.lo I.hi u

variable {I : Span} {x u : ℝ}

theorem Hit.has (h : Hit I x u) : I.has x := by
  rw [h.point,Span.has,blend]
  constructor
  · linarith only [mul_nonneg h.lower (sub_nonneg.mpr h.ordered)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h.upper) (sub_nonneg.mpr h.ordered)]

theorem Hit.left (h : Hit I x u) (a : u ≤ 1/2) : Hit I.left x (2*u) := by
  have k := h.ordered
  constructor
  · simp only [Span.left,Span.mid]
    push_cast
    linarith
  · linarith only [h.lower]
  · linarith only [a]
  · rw [h.point]
    simp only [Span.left,Span.mid,blend]
    push_cast
    ring

theorem Hit.right (h : Hit I x u) (a : 1/2 ≤ u) : Hit I.right x (2*u-1) := by
  have k := h.ordered
  constructor
  · simp only [Span.right,Span.mid]
    push_cast
    linarith
  · linarith only [a]
  · linarith only [h.upper]
  · rw [h.point]
    simp only [Span.right,Span.mid,blend]
    push_cast
    ring

theorem base_hit (c d : ℕ) (lo : -1 ≤ x) (hi : x ≤ (c:ℝ)/d) :
    ∃ u, Hit (base c d) x u ∧ x = blend (-1) ((c:ℝ)/d) u := by
  have pos : 0 < 1+(c:ℝ)/d := by positivity
  let u := (x+1)/(1+(c:ℝ)/d)
  have a : x = blend (-1) ((c:ℝ)/d) u := by
    dsimp [u,blend]
    field_simp
    ring
  refine ⟨u,⟨?_,?_,?_,?_⟩,a⟩
  · simp only [base]
    push_cast
    linarith
  · exact div_nonneg (by linarith) pos.le
  · exact (div_le_iff₀ pos).mpr (by linarith)
  · simpa [base] using a

end
end D4.Six.Box
