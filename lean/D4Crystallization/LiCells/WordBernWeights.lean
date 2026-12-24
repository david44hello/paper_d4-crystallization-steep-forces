-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.WordBernCalc
public import D4Crystallization.LiCells.CountQSound
public import D4Crystallization.LiCells.SpinRows
public import D4Crystallization.LiCells.BernProof
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! The checked integer transform evaluates an affine Bernstein basis.
The proof includes the degenerate endpoints of the unit cube. -/
noncomputable section
namespace D4.Credit.Triple.Bridge
open D4.BernBlock D4.Six.Box Finset
set_option maxHeartbeats 1200000

lemma impulse (z : ℝ) (n i : ℕ) :
    bern z n (fun j => if i = j then 1 else 0) =
      (n.choose i : ℝ) * (1-z)^(n-i) * z^i := by
  induction n generalizing i with
  | zero =>
    cases i <;> simp [bern]
  | succ n ih =>
    rw [bern, ih]
    cases i with
    | zero =>
      simp only [Nat.zero_ne_add_one,if_false,Six.Box.const,Nat.choose_zero_right,
        Nat.cast_one,Nat.sub_zero,pow_zero,pow_succ]
      ring
    | succ i =>
      simp only [Nat.succ.injEq,ih,Nat.choose_succ_succ,Nat.cast_add,
        Nat.add_sub_add_right,pow_succ z i]
      by_cases h : i < n
      · rw [show n-i = n-(i+1)+1 by omega,pow_succ]
        ring
      · rw [Nat.choose_eq_zero_of_lt (show n < i+1 by omega)]
        push_cast
        ring

lemma binom_eq {i : ℕ} (hi : i < 17) : binom i = Nat.choose 16 i := by
  interval_cases i <;> decide +kernel

variable {w d : ℕ} {x y z t : ℝ} {I : Edge}

lemma one_ok (n : ℕ) : Good w x y z (one n) (n:ℝ) := by
  have h := Q.fixed_good (w:=w) (x:=x) (y:=y) (z:=z) (n:ℤ)
  rw [Int.cast_natCast] at h
  exact h

lemma power_ok {s : Code} {v : ℝ} (p : Good w x y z s v) (n : ℕ) :
    Good w x y z (power s n) (v^n) := by
  induction n with
  | zero =>
    simpa only [power,pow_zero,Nat.cast_one] using (one_ok (w:=w) (x:=x) (y:=y) (z:=z) 1)
  | succ n ih =>
    rw [pow_succ']
    exact p.mul ih

lemma factor_ok (hd : 0 < d) (D : Degree)
    (h : Hit (I.span d) (D.value x y z) t) {i : ℕ} (hi : i < 17) :
    Good w x y z (factor w d I D i) ((I.len : ℝ)^16 * weights t i) := by
  have v := Good.mono (w:=w) (x:=x) (y:=y) (z:=z) D (d:ℤ)
  rw [Int.cast_natCast] at v
  have hl := (Good.const I.hi).add v.neg
  have hr := v.add (Good.const I.lo).neg
  have u := h.point
  simp only [Edge.span,blend] at u
  push_cast at u
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have l : (I.hi:ℝ) + -(d * D.value x y z) = (I.len : ℝ)*(1-t) := by
    rw [u,Edge.len,Int.cast_sub]
    field_simp
    ring
  have r : (d:ℝ) * D.value x y z + -(I.lo:ℝ) = (I.len:ℝ)*t := by
    rw [u,Edge.len,Int.cast_sub]
    field_simp
    ring
  rw [l] at hl
  rw [r] at hr
  have p := (one_ok (binom i)).mul ((power_ok hl (16-i)).mul (power_ok hr i))
  rw [binom_eq hi,mul_pow,mul_pow,mul_mul_mul_comm ((I.len:ℝ)^(16-i)) _,
    ← pow_add, Nat.sub_add_cancel (by omega : i ≤ 16)] at p
  rw [factor,binom_eq hi,weights,impulse]
  convert p using 1 <;> try rfl
  ring

lemma fold_ok {f g : ℕ → Code} {F G : ℕ → ℝ} (n : ℕ)
    (a : ∀ i < n, Good w x y z (f i) (F i)) (b : ∀ i < n, Good w x y z (g i) (G i)) :
    Good w x y z (fold f g n) (∑ i ∈ range n, F i * G i) := by
  induction n with
  | zero =>
    rw [fold,Finset.sum_range_zero]
    exact Good.zero
  | succ n ih =>
    rw [sum_range_succ,fold]
    exact (ih (fun i hi => a i (by omega)) (fun i hi => b i (by omega))).add
      ((a n (by omega)).mul (b n (by omega)))

lemma fold_bern (hd : 0 < d) (D : Degree) (h : Hit (I.span d) (D.value x y z) t)
    {g : ℕ → Code} {G : ℕ → ℝ} {c : ℝ} (b : ∀ i < 17, Good w x y z (g i) (c*G i)) :
    Good w x y z (fold (factor w d I D) g 17) ((I.len : ℝ)^16 * c * bern t 16 G) := by
  have e := fold_ok 17 (fun _ hi => factor_ok hd D h hi) b
  rw [← linear_eq,linear,mul_sum]
  convert e using 1
  refine sum_congr rfl fun i _ => ?_
  ring

end D4.Credit.Triple.Bridge
