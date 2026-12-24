-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.BernTree
public import D4Crystallization.LiCells.SpinSpan

@[expose] public section

/-! Soundness of the integer geometry tests. Strict exclusion leaves
the boundary of the nonnegative determinant inside the domain. -/
namespace D4.BernBlock
open Six.Box

def Edge.span (I : Edge) (d : ℕ) : Span := ⟨(I.lo:ℚ)/d, (I.hi:ℚ)/d⟩

namespace Edge

theorem span_twice (I : Edge) {d : ℕ} (hd : 0 < d) : I.twice.span (2*d) = I.span d := by
  have h : (d:ℚ) ≠ 0 := by positivity
  simp only [twice,span]
  push_cast
  congr 1 <;> field_simp

theorem span_left (I : Edge) {d : ℕ} (hd : 0 < d) : I.left.span (2*d) = (I.span d).left := by
  have h : (d:ℚ) ≠ 0 := by positivity
  simp only [left,span,Span.left,Span.mid]
  push_cast
  congr 1 <;> field_simp

theorem span_right (I : Edge) {d : ℕ} (hd : 0 < d) : I.right.span (2*d) = (I.span d).right := by
  have h : (d:ℚ) ≠ 0 := by positivity
  simp only [right,span,Span.right,Span.mid]
  push_cast
  congr 1 <;> field_simp

end Edge

private theorem below_sound {d : ℕ} {h u v : ℤ} (hd : 0 < d) (bad : below d h u v = true) :
    Six.Box.below ((h:ℚ)/d) ((u:ℚ)/d) ((v:ℚ)/d) = true := by
  simp only [below, Six.Box.below, decide_eq_true_eq] at *
  obtain ⟨a,b,c⟩ := bad
  have hD : (0:ℚ) < d := by exact_mod_cast hd
  have a' : (0:ℚ) < u+v := by exact_mod_cast a
  have b' : (0:ℚ) < (u:ℚ)*v-h*d := by exact_mod_cast b
  have c' : ((d:ℚ)*d-u*u)*(d*d-v*v) < (u*v-h*d)*(u*v-h*d) := by exact_mod_cast c
  refine ⟨?_,?_,?_⟩
  · rw [← add_div]
    exact div_pos a' hD
  · field_simp
    linarith only [b']
  · field_simp
    linarith only [c']

private theorem discardOne_sound {d : ℕ} {I J K : Edge} (hd : 0 < d)
    (bad : discardOne d I J K = true) :
    dropFirst (I.span d) (J.span d) (K.span d) = true := by
  simp only [discardOne,dropFirst,Edge.span,Bool.or_eq_true] at *
  rcases bad with left|right
  · exact Or.inl (below_sound hd left)
  · right
    simpa only [Int.cast_neg, neg_div] using below_sound hd right

theorem discard_sound {d : ℕ} {I J K : Edge} (hd : 0 < d)
    (bad : discard d I J K = true) :
    outside (I.span d) (J.span d) (K.span d) = true := by
  simp only [discard,outside,Bool.or_eq_true] at *
  exact bad.imp (Or.imp (discardOne_sound hd) (discardOne_sound hd)) (discardOne_sound hd)

end D4.BernBlock
