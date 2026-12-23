-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinModel

@[expose] public section

/-!
# Sparse integer polynomials for the canonical recurrence

Exponent comparison is used only to collect like terms. The correctness
proof uses the complete exponent tuple whenever coefficients are merged.
It is independent of ordering, bit widths, nonzero coefficients and
uniqueness of the input records.
-/

namespace D4.Spin.Sparse

structure Exp where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  z : ℕ
  deriving DecidableEq, Repr

def Exp.plus (i j : Exp) : Exp := ⟨i.a+j.a,i.b+j.b,i.c+j.c,i.d+j.d,i.z+j.z⟩

abbrev Item := Exp × ℤ
abbrev Poly := List Item

def push (xs : Poly) (u : Item) : Poly :=
  if u.2 = 0 then xs else
  match xs with
  | [] => [u]
  | v::tail =>
    if u.1 = v.1 then
      if u.2+v.2 = 0 then tail else (u.1,u.2+v.2)::tail
    else u::xs

def collect (xs : Poly) : Poly := (xs.foldl push []).reverse

def var (i : Exp) : Poly := [(i,1)]

def one : Poly := var ⟨0,0,0,0,0⟩

noncomputable section

def apply (f : Exp → ℂ) (p : Poly) : ℂ :=
  (p.map fun u => (u.2:ℂ)*f u.1).sum

theorem empty (f : Exp → ℂ) : apply f [] = 0 := rfl

theorem head (f : Exp → ℂ) (u : Item) (p : Poly) :
    apply f (u::p) = u.2*f u.1 + apply f p := by simp only [apply,List.map_cons,List.sum_cons]

theorem eval_push (f : Exp → ℂ) (p : Poly) (u : Item) :
    apply f (push p u) = u.2*f u.1 + apply f p := by
  unfold push
  split
  · rename_i h
    simp [h]
  · cases p with
    | nil => rw [head]
    | cons v p =>
      dsimp only
      split
      · rename_i eq
        split
        · rename_i zero
          have k : (u.2:ℂ)+v.2 = 0 := by exact_mod_cast zero
          rw [head,eq]
          linear_combination -f v.1 * k
        · simp only [head,eq,Int.cast_add]
          ring
      · rw [head]

theorem eval_fold (f : Exp → ℂ) (p q : Poly) :
    apply f (p.foldl push q) = apply f p + apply f q := by
  induction p generalizing q with
  | nil => simp [empty]
  | cons x p ih =>
    rw [List.foldl_cons,ih,eval_push,head]
    ring

theorem eval_collect (f : Exp → ℂ) (p : Poly) : apply f (collect p) = apply f p := by
  have r (q : Poly) : apply f q.reverse = apply f q := by simp [apply]
  rw [collect,r,eval_fold,empty,add_zero]

def mono (x : Coord) (z : ℂ) (i : Exp) := x.a^i.a * x.b^i.b * x.c^i.c * x.d^i.d * z^i.z

def eval (x : Coord) (z : ℂ) (p : Poly) := apply (mono x z) p

variable (x : Coord) (z : ℂ)

theorem mono_plus (i j : Exp) : mono x z (i.plus j) = mono x z i * mono x z j := by
  simp only [mono,Exp.plus,pow_add]
  ring

theorem eval_cons (u : Item) (p : Poly) :
    eval x z (u::p) = u.2 * mono x z u.1 + eval x z p := head _ _ _

theorem eval_zero : eval x z [] = 0 := rfl

theorem eval_var (i : Exp) : eval x z (var i) = mono x z i := by
  simp [var,eval_cons,eval_zero]

theorem eval_one : eval x z one = 1 := by simp [one,eval_var,mono]

end
end D4.Spin.Sparse
