-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PolyExpr
public import D4Crystallization.LiCells.CountQSound

@[expose] public section

/-! Soundness of the polynomial syntax: `Form.val` evaluates a form at real
points, and the checked arithmetic of `PolyExpr` agrees with it.
Paper: the sign checks of `cells:checks`.
-/

noncomputable section
namespace D4.Cell.Flag.Form
open D4.Credit.Triple Finset
variable {a b c : ℝ}

def val (a b c : ℝ) : Form → ℝ
  | x => a
  | y => b
  | z => c
  | scalar n d => (n:ℝ)/(↑d+1)
  | plus p q => val a b c p + val a b c q
  | times p q => val a b c p * val a b c q
  | minus p q => val a b c p - val a b c q
  | opp p => -val a b c p
  | power p k => val a b c p ^ k

theorem valid (w : ℕ) (p : Form) :
    (code w p).Valid w a b c (val a b c p) := by
  induction p with
  | x => exact Q.x_valid
  | y => exact Q.y_valid
  | z => exact Q.z_valid
  | scalar n d =>
    rw [code,val,← Nat.cast_succ]
    exact Q.const_valid n (Nat.succ_pos _)
  | plus _ _ ih jh => exact ih.add jh
  | minus _ _ ih jh => exact ih.sub jh
  | times _ _ ih jh => exact ih.mul jh
  | opp _ ih => exact ih.neg
  | power _ k ih => exact ih.pow k

@[simp] theorem val_x : val a b c x = a := rfl
@[simp] theorem val_y : val a b c y = b := rfl
@[simp] theorem val_nat (n : ℕ) :
    val a b c (OfNat.ofNat n) = (n:ℝ) := by
  change (↑(↑n : ℤ):ℝ)/((↑(0:ℕ):ℝ)+1) = _
  simp

@[simp] theorem val_frac (n : ℤ) {d : ℕ} (hd : 0 < d) :
    val a b c (frac n d) = (n:ℝ)/↑d := by
  rw [frac,val,← Nat.cast_succ,show (d-1).succ = d by omega]

@[simp] theorem val_add (p q : Form) :
    val a b c (p+q) = val a b c p + val a b c q := rfl
@[simp] theorem val_sub (p q : Form) :
    val a b c (p-q) = val a b c p - val a b c q := rfl
@[simp] theorem val_mul (p q : Form) :
    val a b c (p*q) = val a b c p * val a b c q := rfl
@[simp] theorem val_pow (p : Form) (k : ℕ) :
    val a b c (p^k) = val a b c p ^ k := rfl
@[simp] theorem val_total (f : ℕ → Form) (n : ℕ) :
    val a b c (total f n) = ∑ i ∈ range n, val a b c (f i) := by
  induction n with
  | zero => simpa [total] using (val_nat (a:=a) (b:=b) (c:=c) 0)
  | succ n h => rw [total,val_add,h,sum_range_succ]

end D4.Cell.Flag.Form
