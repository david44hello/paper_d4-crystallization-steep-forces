-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PolyBi
public import D4Crystallization.LiCells.PolyUniSound

@[expose] public section

/-! Soundness of the bivariate Bernstein checker: an accepted rectangle
gives a nonnegative polynomial on it.
Paper: the sign checks of `cells:checks`.
-/

noncomputable section
namespace D4.Cell.Flag.Bi
open D4.Credit.Triple Form
variable {a b c u : ℝ} {w : ℕ}

theorem layer_pos {l r : Form} (hl : 0 ≤ val a b c l) (hr : 0 ≤ val a b c r)
    {co : List Form} (hc : ∀ t ∈ co, 0 ≤ val a b c t) : 0 ≤ val a b c (layer l r co) := by
  induction co with
  | nil => simpa [layer] using (val_nat (a:=a) (b:=b) (c:=c) 0).symm.le
  | cons k ks ih =>
    rw [layer]
    split
    · exact hc k (by simp)
    rw [val_add,val_mul,val_pow,val_mul]
    exact add_nonneg (mul_nonneg (hc k (by simp)) (pow_nonneg hl _))
      (mul_nonneg hr (ih (fun t ht => hc t (by simp [ht]))))

theorem Seg.pos {t : Form} {s : Seg} (ht : val a b c t = u)
    (ha : (s.lo:ℝ) ≤ s.scale * u) (hb : (s.scale:ℝ) * u ≤ s.hi) :
    0 ≤ val a b c (s.left t) ∧ 0 ≤ val a b c (s.right t) := by
  unfold left right
  simp only [val_sub,val_mul,ht]
  simp [val,hb,ha]

theorem Rect.nonneg {piece : Rect} {f : Form} (h : piece.ok f w = true)
    (ha : (piece.a.lo:ℝ) ≤ piece.a.scale * a) (hb : (piece.a.scale:ℝ) * a ≤ piece.a.hi)
    (hc : (piece.b.lo:ℝ) ≤ piece.b.scale * b) (hd : (piece.b.scale:ℝ) * b ≤ piece.b.hi) :
    0 ≤ val a b c f := by
  simp only [Rect.ok,Bool.and_eq_true] at h
  rw [(valid w f).unique (valid w piece.poly) h.2,Rect.poly,val_mul,val]
  have hx := Seg.pos (val_x (a:=a) (b:=b) (c:=c)) ha hb
  have hy := Seg.pos (val_y (a:=a) (b:=b) (c:=c)) hc hd
  refine mul_nonneg (by positivity) (layer_pos hy.1 hy.2 ?_)
  intro t ht
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
  refine layer_pos hx.1 hx.2 ?_
  intro f hf
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
  rw [val]
  positivity

end D4.Cell.Flag.Bi
