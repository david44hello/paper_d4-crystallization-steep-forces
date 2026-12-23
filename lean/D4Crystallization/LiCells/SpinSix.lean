-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinSparse

@[expose] public section

/-!
# Sparse integer polynomials for the six physical cosines

Exponent comparison is used only to collect like terms. The correctness
proof uses the complete exponent tuple whenever coefficients are merged.
It is independent of ordering, bit widths, nonzero coefficients and
uniqueness of the input records.
-/

namespace D4.Six

structure Exp where
  u : ℕ
  v : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Repr

def Exp.key (i : Exp) : ℕ := (((((i.u*32+i.v)*32+i.a)*32+i.b)*32+i.c)*32+i.d)

def Exp.plus (i j : Exp) : Exp := ⟨i.u+j.u,i.v+j.v,i.a+j.a,i.b+j.b,i.c+j.c,i.d+j.d⟩

abbrev Item := Exp × ℤ
abbrev Poly := List Item

def before (i j : Item) := decide (i.1.key ≤ j.1.key)

def push (xs : Poly) (u : Item) : Poly :=
  if u.2 = 0 then xs else
  match xs with
  | [] => [u]
  | v::tail =>
    if u.1 = v.1 then
      if u.2+v.2 = 0 then tail else (u.1,u.2+v.2)::tail
    else u::xs

def collect (xs : Poly) : Poly := (xs.foldl push []).reverse

def plus (p q : Poly) : Poly := collect (List.merge p q before)

def sort (p : Poly) : Poly := collect (p.mergeSort before)

def scale (k : ℤ) (p : Poly) : Poly :=
  if k=0 then [] else p.map fun u => (u.1,k*u.2)

def bump (i : Exp) (p : Poly) : Poly := p.map fun u => (i.plus u.1,u.2)

def mul (p q : Poly) : Poly :=
  p.foldl (fun r u => plus r (scale u.2 (bump u.1 q))) []

def var (i : Exp) : Poly := [(i,1)]

def one : Poly := var ⟨0,0,0,0,0,0⟩

def pow (p : Poly) : ℕ → Poly
  | 0 => one
  | n+1 => mul p (pow p n)

def X0 := var ⟨1,0,0,0,0,0⟩
def X1 := var ⟨0,1,0,0,0,0⟩
def X2 := var ⟨0,0,1,0,0,0⟩
def X3 := var ⟨0,0,0,1,0,0⟩
def X4 := var ⟨0,0,0,0,1,0⟩
def X5 := var ⟨0,0,0,0,0,1⟩

def relabel (f : Exp → Exp) (p : Poly) : Poly :=
  p.map fun x => (f x.1,x.2)

def combine : ℕ → List Poly → Poly
  | 0, ps => ps.foldl plus []
  | _+1, [] => []
  | _+1, [p] => p
  | n+1, p::q::ps =>
    let xs := p::q::ps
    let k := xs.length / 2
    plus (combine n (xs.take k)) (combine n (xs.drop k))

def addAll (ps : List Poly) := combine 20 ps

noncomputable section

def apply (f : Exp → ℝ) (p : Poly) : ℝ :=
  (p.map fun u => (u.2:ℝ)*f u.1).sum

theorem empty (f : Exp → ℝ) : apply f [] = 0 := rfl

theorem head (f : Exp → ℝ) (u : Item) (p : Poly) :
    apply f (u::p) = u.2*f u.1 + apply f p := by simp only [apply,List.map_cons,List.sum_cons]

theorem eval_push (f : Exp → ℝ) (p : Poly) (u : Item) :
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
          have k : (u.2:ℝ)+v.2 = 0 := by exact_mod_cast zero
          rw [head,eq]
          linear_combination -f v.1 * k
        · simp only [head,eq,Int.cast_add]
          ring
      · rw [head]

theorem eval_fold (f : Exp → ℝ) (p q : Poly) :
    apply f (p.foldl push q) = apply f p + apply f q := by
  induction p generalizing q with
  | nil => simp [empty]
  | cons x p ih =>
    rw [List.foldl_cons,ih,eval_push,head]
    ring

theorem eval_collect (f : Exp → ℝ) (p : Poly) : apply f (collect p) = apply f p := by
  have r (q : Poly) : apply f q.reverse = apply f q := by simp [apply]
  rw [collect,r,eval_fold,empty,add_zero]

theorem eval_sort (f : Exp → ℝ) (p : Poly) : apply f (sort p) = apply f p := by
  rw [sort,eval_collect]
  exact ((List.mergeSort_perm p before).map _).sum_eq

theorem apply_plus (f : Exp → ℝ) (p q : Poly) :
    apply f (plus p q) = apply f p + apply f q := by
  rw [plus,eval_collect]
  have r : apply f (List.merge p q before) = apply f (p++q) :=
    ((List.merge_perm_append before).map _).sum_eq
  rw [r]
  simp [apply]

theorem eval_scale (f : Exp → ℝ) (k : ℤ) (p : Poly) :
    apply f (scale k p) = k*apply f p := by
  unfold scale
  split
  · rename_i h
    simp [empty,h]
  · induction p with
    | nil => simp [empty]
    | cons u p ih =>
      rw [List.map_cons,head,head,ih]
      simp only [Int.cast_mul]
      ring

theorem apply_relabel (f g : Exp → ℝ) (r : Exp → Exp) (h : ∀ e, f (r e) = g e) (p : Poly) :
    apply f (relabel r p) = apply g p := by
  simp [apply,relabel,List.map_map,Function.comp_def,h]

theorem apply_combine (f : Exp → ℝ) (n : ℕ) (ps : List Poly) :
    apply f (combine n ps) = (ps.map (apply f)).sum := by
  induction n generalizing ps with
  | zero =>
    have h (s : Poly) : apply f (ps.foldl plus s) = apply f s + (ps.map (apply f)).sum := by
      induction ps generalizing s with
      | nil => simp
      | cons p ps ih => rw [List.foldl_cons,ih,apply_plus,List.map_cons,List.sum_cons,add_assoc]
    rw [combine,h,empty,zero_add]
  | succ n ih =>
    match ps with
    | [] => rfl
    | [p] => simp [combine]
    | p::q::ps =>
      rw [combine]
      rw [apply_plus,ih,ih,← List.sum_append,← List.map_append,List.take_append_drop]

theorem apply_all (f : Exp → ℝ) (ps : List Poly) :
    apply f (addAll ps) = (ps.map (apply f)).sum :=
  apply_combine f _ _

variable (u v a b c d : ℝ)

def mono (i : Exp) := u^i.u * v^i.v * a^i.a * b^i.b * c^i.c * d^i.d

def eval (p : Poly) := apply (mono u v a b c d) p

theorem mono_plus (i j : Exp) : mono u v a b c d (i.plus j) = mono u v a b c d i * mono u v a b c d j := by
  simp only [mono,Exp.plus,pow_add]
  ring

theorem eval_bump (i : Exp) (p : Poly) :
    eval u v a b c d (bump i p) = mono u v a b c d i * eval u v a b c d p := by
  unfold eval bump
  induction p with
  | nil => simp [empty]
  | cons y p ih =>
    rw [List.map_cons,head,head,ih]
    simp only [mono_plus]
    ring

theorem eval_add (p q : Poly) : eval u v a b c d (plus p q) = eval u v a b c d p + eval u v a b c d q :=
  apply_plus _ _ _

theorem eval_num (k : ℤ) (p : Poly) : eval u v a b c d (scale k p) = k * eval u v a b c d p :=
  eval_scale _ _ _

theorem eval_cons (y : Item) (p : Poly) :
    eval u v a b c d (y::p) = y.2 * mono u v a b c d y.1 + eval u v a b c d p := head _ _ _

theorem eval_zero : eval u v a b c d [] = 0 := rfl

theorem eval_prod (p q : Poly) : eval u v a b c d (mul p q) = eval u v a b c d p * eval u v a b c d q := by
  have r (t : Poly) :
      eval u v a b c d (p.foldl (fun acc u => plus acc (scale u.2 (bump u.1 q))) t) =
      eval u v a b c d t + eval u v a b c d p * eval u v a b c d q := by
    induction p generalizing t with
    | nil => simp [eval_zero]
    | cons y p ih =>
      rw [List.foldl_cons,ih,eval_add,eval_num,eval_bump,eval_cons]
      ring
  rw [mul,r,eval_zero,zero_add]

theorem eval_var (i : Exp) : eval u v a b c d (var i) = mono u v a b c d i := by
  simp [var,eval_cons,eval_zero]

theorem eval_one : eval u v a b c d one = 1 := by simp [one,eval_var,mono]

theorem eval_pow (p : Poly) (n : ℕ) :
    eval u v a b c d (pow p n) = eval u v a b c d p ^ n := by
  induction n with
  | zero => simp [pow,eval_one]
  | succ n ih => rw [pow,eval_prod,ih,pow_succ']

theorem eval_relabel (u' v' a' b' c' d' : ℝ) (r : Exp → Exp)
    (h : ∀ e, mono u v a b c d (r e) = mono u' v' a' b' c' d' e) (p : Poly) :
    eval u v a b c d (relabel r p) = eval u' v' a' b' c' d' p :=
  apply_relabel _ _ r h p

theorem eval_all (ps : List Poly) : eval u v a b c d (addAll ps) =
    (ps.map (eval u v a b c d)).sum := apply_all _ _

theorem eval_X0 : eval u v a b c d X0 = u := by simp [X0,eval_var,mono]
theorem eval_X1 : eval u v a b c d X1 = v := by simp [X1,eval_var,mono]
theorem eval_X2 : eval u v a b c d X2 = a := by simp [X2,eval_var,mono]
theorem eval_X3 : eval u v a b c d X3 = b := by simp [X3,eval_var,mono]
theorem eval_X4 : eval u v a b c d X4 = c := by simp [X4,eval_var,mono]
theorem eval_X5 : eval u v a b c d X5 = d := by simp [X5,eval_var,mono]

end
end D4.Six
