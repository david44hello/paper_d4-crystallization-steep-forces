-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.BernFaces
public import D4Crystallization.LiCells.BernAxis
public import D4Crystallization.LiCells.SpinBern

@[expose] public section

/-! Soundness of midpoint subdivision with floors. Every coefficient
is an integer lower bound on a scaled deficit, with a common offset.
A lower bound of zero on both children suffices for the parent. -/
noncomputable section
namespace D4.BernBlock
open Six.Box

def atLane (w q d : ℕ) : ℝ := (digit w q d : ℝ) - 2^w

def coeff (w q : ℕ) (a : Axis) (i j k : ℕ) : ℝ := atLane w q (a.index i j k)

def total (w q : ℕ) (a : Axis) (x y z : ℝ) : ℝ :=
  bern x 16 fun i => bern y 16 fun j => bern z 16 fun k => coeff w q a i j k

theorem mono {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {n : ℕ} {f g : ℕ → ℝ}
    (h : ∀ i ≤ n, f i ≤ g i) : bern x n f ≤ bern x n g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [bern,bern]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (ih fun i hi => h i (by omega)) (sub_nonneg.mpr hx')
    · exact mul_le_mul_of_nonneg_left (ih fun i hi => h (i+1) (by omega)) hx

theorem nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {n : ℕ} {f : ℕ → ℝ}
    (h : ∀ i ≤ n, 0 ≤ f i) : 0 ≤ bern x n f := by
  rw [← Six.Box.const x n 0]
  exact mono hx hx' h

theorem good_total {w q : ℕ} {a : Axis} {x y z : ℝ} (ok : good w q = true)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    0 ≤ total w q a x y z := by
  refine nonneg hx hx' fun i hi => nonneg hy hy' fun j hj => nonneg hz hz' fun k hk => ?_
  rw [coeff, atLane]
  exact sub_nonneg.mpr (by exact_mod_cast good_digit ok (a.index_lt (by omega : i < 17)
    (by omega : j < 17) (by omega : k < 17)))

private theorem floor_mid (a b : ℕ) (o : ℝ) :
    (((a+b)/2:ℕ):ℝ) - o ≤ (1-1/2)*(a-o) + (1/2)*(b-o) := by
  have e : (((a+b)/2:ℕ):ℝ)*2 ≤ (a:ℝ)+b := by exact_mod_cast Nat.div_mul_le_self (a+b) 2
  linarith only [e]

private theorem stage_lower {s g j : ℕ} (w q : ℕ) (hg : g < 4913/(s*17)) (hj : j < s)
    (n r : ℕ) (h : n+r < 17) :
    (lane (width w) (stage w s q n) (line s g j r) : ℝ) - 2^w ≤
      bern (1/2) n (fun i => atLane w q (line s g j (r+i))) := by
  induction n generalizing r with
  | zero =>
    rw [stage,lowMask_digit w q (line_lt hg hj (by omega : r < 17)),bern,Nat.add_zero]
    exact le_rfl
  | succ n ih =>
    rw [stage_step w s q n (line_lt hg hj (by omega : r < 17)),bern]
    have e : s + line s g j r = line s g j (r+1) := by
      simp only [line,Nat.mul_succ]
      omega
    rw [e]
    refine (floor_mid _ _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left (ih r (by omega)) (by norm_num)) ?_)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (r+1) (by omega)

def parent (right : Bool) (x : ℝ) := bif right then (1+x)/2 else x/2

private theorem split_line {s g j : ℕ} (w q : ℕ) (hg : g < 4913/(s*17)) (hj : j < s)
    (right : Bool) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    bern x 16 (fun i => atLane w (half w s q right) (line s g j i)) ≤
      bern (parent right x) 16 (fun i => atLane w q (line s g j i)) := by
  cases right
  · simp only [parent, cond_false]
    rw [← left_split]
    refine mono hx hx' fun i hi => ?_
    rw [atLane, digit_half w q false hg hj (by omega : i < 17)]
    simpa only [Nat.zero_add,cond_false] using stage_lower w q hg hj i 0 (by omega)
  · simp only [parent, cond_true]
    rw [← right_split]
    refine mono hx hx' fun i hi => ?_
    rw [atLane, digit_half w q true hg hj (by omega : i < 17)]
    exact stage_lower w q hg hj (16-i) i (by omega)

theorem split_row (a : Axis) (w q : ℕ) {j k : ℕ} (hj : j < 17) (hk : k < 17)
    (right : Bool) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    bern x 16 (fun i => coeff w (half w a.stride q right) a i j k) ≤
      bern (parent right x) 16 (fun i => coeff w q a i j k) := by
  cases a
  · have e : ∀ i, Axis.x.index i j k = line 1 (j+17*k) 0 i := by
      intro i; simp only [Axis.index,line]; omega
    simp only [coeff,Axis.stride,e]
    exact split_line w q (by omega) (by decide) right hx hx'
  · have e : ∀ i, Axis.y.index i j k = line 17 j k i := by
      intro i; simp only [Axis.index,line]; omega
    simp only [coeff,Axis.stride,e]
    exact split_line w q (by omega) hk right hx hx'
  · have e : ∀ i, Axis.z.index i j k = line 289 0 (j+17*k) i := by
      intro i; simp only [Axis.index,line]; omega
    simp only [coeff,Axis.stride,e]
    exact split_line w q (by decide) (by omega) right hx hx'

theorem cycle_total (w q : ℕ) (a : Axis) (x y z : ℝ) :
    total w q a x y z = total w q a.next y z x := by
  rw [total, total, commute]
  apply Six.Box.congr
  intro j _
  rw [commute]
  simp only [coeff,Axis.cycle]

theorem split_total (a : Axis) (w q : ℕ) (right : Bool)
    {x y z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    total w (half w a.stride q right) a.next y z x ≤ total w q a (parent right x) y z := by
  rw [cycle_total w q a]
  refine mono hy hy' fun j hj => mono hz hz' fun k hk => ?_
  simp only [coeff,Axis.cycle]
  exact split_row a w q (by omega : j < 17) (by omega : k < 17) right hx hx'

end D4.BernBlock
