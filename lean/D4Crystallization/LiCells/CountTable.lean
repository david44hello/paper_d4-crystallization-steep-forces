-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountDominance

@[expose] public section

/-! A finite integer Gram verifier. Tables use lower-triangular order.
    A second table gives an integer square factor on a common scale.
    The exact remainder is tested for row dominance. -/
namespace D4
namespace Table
open Finset

def idx (i j : ℕ) := i*(i+1)/2+j

def get (m : Array ℤ) (i j : ℕ) := m[idx (max i j) (min i j)]?.getD 0

def root (z : Array ℤ) (i j : ℕ) :=
  if j ≤ i then z[idx i j]?.getD 0 else 0

def isum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => isum f n + f n

def dot (z : Array ℤ) (i j : ℕ) :=
  isum (fun k => root z i k * root z j k) (min i j+1)

def err (c : ℕ) (m z : Array ℤ) (i j : ℕ) := c * get m i j - dot z i j

def row (n c : ℕ) (m z : Array ℤ) (i : ℕ) :=
  isum (fun j => if i = j then err c m z i j else -|err c m z i j|) n

def ok (n c : ℕ) (m z : Array ℤ) : Bool :=
  decide (0 < c) && decide (m.size = n*(n+1)/2) && decide (m.size = z.size) &&
    (List.range n).all (fun i => decide (0 ≤ row n c m z i))

noncomputable section

def value (d : ℝ) (m : Array ℤ) (i j : ℕ) := (get m i j:ℝ)/d

lemma get_symm (m : Array ℤ) (i j : ℕ) : get m i j = get m j i := by
  rw [get,get,max_comm i j,min_comm i j]

lemma dot_symm (m : Array ℤ) (i j : ℕ) : dot m i j = dot m j i := by
  unfold dot
  rw [min_comm i j]
  simp only [mul_comm (root m i _)]

lemma err_symm (c : ℕ) (m z : Array ℤ) (i j : ℕ) :
    err c m z i j = err c m z j i := by
  rw [err,err,get_symm m i j,dot_symm z i j]

lemma isumReal (f : ℕ → ℤ) (n : ℕ) : (isum f n:ℝ) = ∑ i ∈ range n, (f i:ℝ) := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum,Int.cast_add,ih,sum_range_succ]

lemma dotReal (z : Array ℤ) {i j n : ℕ} (a : i ∈ range n) (b : j ∈ range n) :
    (dot z i j:ℝ) = ∑ k ∈ range n, (root z i k:ℝ) * (root z j k:ℝ) := by
  rw [dot,isumReal]
  simp only [Int.cast_mul]
  have u := mem_range.mp a
  have v := mem_range.mp b
  refine sum_subset (range_mono (show min i j+1 ≤ n by omega)) ?_
  intro k _ hk
  have x : i < k ∨ j < k := by
    rw [mem_range] at hk
    omega
  rcases x with t|t
  · simp [root,not_le.mpr t]
  · simp [root,not_le.mpr t]

lemma rowReal (n c : ℕ) (m z : Array ℤ) (i : ℕ) :
    (row n c m z i:ℝ) =
      ∑ j ∈ range n, Dominance.charge (fun a b => (err c m z a b:ℝ)) i j := by
  rw [row,isumReal]
  refine sum_congr rfl fun j _ => ?_
  by_cases eq : i = j <;> simp [Dominance.charge,eq]

lemma residual {n c : ℕ} {m z : Array ℤ} (h : ok n c m z = true) :
    Zonal.PSD (range n) (fun a b => (err c m z a b:ℝ)) := by
  refine Dominance.psd (fun i _ j _ => by rw [err_symm c m z i j]) ?_
  intro i hi
  simp only [ok,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  rw [← rowReal]
  exact_mod_cast h.2 i (List.mem_range.mpr (mem_range.mp hi))

theorem check {n c : ℕ} {m z : Array ℤ} (h : ok n c m z = true)
    {d : ℝ} (hd : 0 < d) : Zonal.PSD (range n) (value d m) := by
  have p : 0 < c := by
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.1
  have q : (0:ℝ) < c := by exact_mod_cast p
  apply Dominance.scaled (mul_pos q hd)
    (Zonal.PSD.factor (range n) (fun i j => (root z i j:ℝ))) (residual h)
  intro i hi j hj
  rw [← dotReal z hi hj,err,value]
  push_cast
  field_simp
  ring

end
end Table
end D4
