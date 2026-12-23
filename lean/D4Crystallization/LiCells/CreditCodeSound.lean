-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CreditCode
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! No carries can conceal a difference between two polynomials when
the sum of their coefficient one-norms is less than the radix. -/
noncomputable section
namespace D4.Credit.Triple
open Finset
set_option maxHeartbeats 700000
abbrev Terms := List (Degree × ℤ)

def read {R : Type} [Ring R] (p : Terms) (f : Degree → R) : R :=
  (p.map fun t => (t.2 : R) * f t.1).sum

def mass (p : Terms) : ℕ := (p.map fun t => t.2.natAbs).sum

def digit (p : Terms) (j : ℕ) : ℤ :=
  (p.map fun t => if t.1.key = j then t.2 else 0).sum

lemma digit_bound (p : Terms) (j : ℕ) : (digit p j).natAbs ≤ mass p := by
  induction p with
  | nil => simp [digit,mass]
  | cons t p ih =>
    change (digit p j).natAbs ≤ mass p at ih
    simp only [digit,mass,List.map_cons,List.sum_cons]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (by split <;> simp) ih)

lemma read_key {R : Type} [Ring R] (f : ℕ → R) (p : Terms)
    (h : ∀ t ∈ p, t.1.key < 4913) :
    read p (fun d => f d.key) = ∑ j ∈ range 4913, (digit p j : R) * f j := by
  induction p with
  | nil => simp [digit,read]
  | cons t p ih =>
    have ht := h t (by simp)
    have hp := ih (fun u hu => h _ (by simp [hu]))
    have g (j : ℕ) : digit (t :: p) j = (if t.1.key = j then t.2 else 0) + digit p j :=
      by simp [digit]
    simp only [g,Int.cast_add,add_mul,sum_add_distrib,← hp]
    simp [read,ite_mul,ht]

theorem radix_unique (B : ℤ) (b : 0 < B) (n : ℕ) (v : ℕ → ℤ)
    (small : ∀ i < n, (v i).natAbs < B.natAbs)
    (eq : ∑ i ∈ range n, v i * B^i = 0) : ∀ i < n, v i = 0 := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ'] at eq
    simp only [pow_zero,mul_one,pow_succ,← mul_assoc,← sum_mul] at eq
    have hd : B ∣ v 0 := by
      refine ⟨-(∑ i ∈ range n, v (i+1) * B^i),?_⟩
      linarith only [eq]
    have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (small 0 (by omega))
    rw [h0,add_zero] at eq
    have tail := ih (fun i => v (i+1)) (fun i hi => small _ (by omega))
      ((mul_eq_zero.mp eq).resolve_right b.ne')
    rintro (_|i) hi
    · exact h0
    · exact tail i (by omega)

def Degree.le (d e : Degree) : Prop := d.x ≤ e.x ∧ d.y ≤ e.y ∧ d.z ≤ e.z

def Degree.value (x y z : ℝ) (d : Degree) : ℝ := x^d.x * y^d.y * z^d.z
def unkey (j : ℕ) : Degree := ⟨j%17,j/17%17,j/289⟩
def sizeFits (p : Terms) (a : Code) := ∀ t ∈ p, t.1.le a.deg

lemma slots_fit {a : Code} {p : Terms} (h : sizeFits p a) (g : a.deg.ok = true) :
    ∀ t ∈ p, t.1.key < 4913 ∧ unkey t.1.key = t.1 := by
  intro t ht
  have u := h _ ht
  simp only [Degree.le] at u
  simp only [Degree.ok,Bool.and_eq_true,Nat.ble_eq] at g
  rcases t with ⟨⟨x,y,z⟩,c⟩
  change x ≤ a.deg.x ∧ y ≤ a.deg.y ∧ z ≤ a.deg.z at u
  change x + 17*(y + 17*z) < 4913 ∧ unkey (x + 17*(y + 17*z)) = ⟨x,y,z⟩
  simp only [unkey,Degree.mk.injEq]
  omega

def Good (w : ℕ) (x y z : ℝ) (a : Code) (r : ℝ) : Prop :=
  ∃ p : Terms, sizeFits p a ∧ mass p ≤ a.size ∧
    read p (fun d => ((2:ℤ)^w)^d.key) = a.diff ∧ read p (Degree.value x y z) = r

lemma read_value {x y z : ℝ} {a : Code} {p : Terms}
    (h : sizeFits p a) (g : a.deg.ok = true) :
    read p (Degree.value x y z) =
      ∑ j ∈ range 4913, (digit p j : ℝ) * Degree.value x y z (unkey j) := by
  rw [← read_key (fun j => Degree.value x y z (unkey j)) p
    (fun t ht => (slots_fit h g t ht).1)]
  unfold read
  congr 1
  refine List.map_congr_left fun t ht => ?_
  dsimp only
  rw [(slots_fit h g t ht).2]

theorem Good.unique {w : ℕ} {x y z r s : ℝ} {a b : Code}
    (A : Good w x y z a r) (B : Good w x y z b s) (h : Code.same w a b = true) : r = s := by
  simp only [Code.same,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,small⟩,eq⟩ := h
  obtain ⟨p,dp,mp,ep,rfl⟩ := A
  obtain ⟨q,dq,mq,eq',rfl⟩ := B
  have same : a.diff = b.diff := by
    change (a.plus:ℤ) - a.minus = (b.plus:ℤ) - b.minus
    change a.plus + b.minus = b.plus + a.minus at eq
    omega
  rw [read_key (fun j => ((2:ℤ)^w)^j) p (fun t ht => (slots_fit dp ha t ht).1)] at ep
  rw [read_key (fun j => ((2:ℤ)^w)^j) q (fun t ht => (slots_fit dq hb t ht).1)] at eq'
  have u : ∀ i, (digit p i - digit q i).natAbs < ((2:ℤ)^w).natAbs := by
    intro i
    apply lt_of_le_of_lt (Int.natAbs_sub_le _ _)
    apply lt_of_le_of_lt (Nat.add_le_add ((digit_bound p i).trans mp) ((digit_bound q i).trans mq))
    simpa [Int.natAbs_pow,Nat.shiftLeft_eq] using small
  simp only [Int.cast_id] at ep eq'
  have E := radix_unique ((2:ℤ)^w) (pow_pos (by decide) _) 4913
    (fun i => digit p i - digit q i) (fun i _ => u i)
    (by simp only [sub_mul,sum_sub_distrib,ep,eq',same,sub_self])
  rw [read_value dp ha,read_value dq hb]
  refine sum_congr rfl fun j hj => ?_
  rw [sub_eq_zero.mp (E j (mem_range.mp hj))]

end D4.Credit.Triple
