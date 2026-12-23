-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.BernBlock

@[expose] public section

/-! Lane extraction and carry exclusion for packed midpoint arithmetic. -/
namespace D4.BernBlock

def lane (b q i : Nat) := q / 2^(b*i) % 2^b

theorem lane_and (b p q i : Nat) :
    lane b (p &&& q) i = lane b p i &&& lane b q i := by
  rw [lane, Nat.and_div_two_pow, Nat.and_mod_two_pow]
  rfl

theorem lane_or (b p q i : Nat) :
    lane b (p ||| q) i = lane b p i ||| lane b q i := by
  rw [lane, Nat.or_div_two_pow, Nat.or_mod_two_pow]
  rfl

theorem lane_shr (b q i j : Nat) :
    lane b (q >>> (b*j)) i = lane b q (j+i) := by
  rw [lane, lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_add, Nat.pow_add]

theorem lane_shl (b q i j : Nat) :
    lane b (q <<< (b*j)) (j+i) = lane b q i := by
  rw [lane, lane, Nat.shiftLeft_eq, Nat.mul_add, Nat.pow_add,
    Nat.mul_comm q, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]

theorem lane_shl_low {b q i j : Nat} (h : i < j) :
    lane b (q <<< (b*j)) i = 0 := by
  rw [lane, Nat.shiftLeft_eq, show j = i+(1+(j-i-1)) by omega, Nat.mul_add b i,
    Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm q, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm q, Nat.mul_assoc,
    Nat.mul_mod_right]

theorem lane_lt (b q i : Nat) : lane b q i < 2^b := Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem prefix_add_lt {b p q : Nat} (h : ∀ i, lane b p i + lane b q i < 2^b) (n : Nat) :
    p % 2^(b*n) + q % 2^(b*n) < 2^(b*n) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mod_mul, Nat.mod_mul (x:=q)]
    have hh := Nat.mul_le_mul_left (2^(b*n)) (h n)
    rw [Nat.mul_succ, Nat.mul_add] at hh
    unfold lane at hh
    omega

theorem lane_add {b p q : Nat} (h : ∀ i, lane b p i + lane b q i < 2^b) (i : Nat) :
    lane b (p+q) i = lane b p i + lane b q i := by
  rw [lane, Nat.add_div (Nat.two_pow_pos _), if_neg (Nat.not_le.mpr (prefix_add_lt h i)),
    Nat.add_zero, Nat.add_mod]
  exact Nat.mod_eq_of_lt (h i)

private theorem runs_zero (b pat : Nat) : runs b 0 pat = 0 := by
  simp [runs, Nat.shiftLeft_eq]

theorem runs_succ {b : Nat} (hb : 0 < b) (n pat : Nat) :
    runs b (n+1) pat = pat + 2^b * runs b n pat := by
  have h : 1 < 2^b := Nat.one_lt_two_pow (by omega)
  have aux : ∀ m : Nat, (2^b - 1) * ((2^(b*m)-1) / (2^b-1)) = 2^(b*m)-1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have e : 2^(b*(k+1))-1 = (2^b-1) * (1 + 2^b * ((2^(b*k)-1) / (2^b-1))) := by
        rw [Nat.mul_add (2^b-1), Nat.mul_one, Nat.mul_left_comm (2^b-1), ih,
          Nat.mul_succ, Nat.pow_add, Nat.mul_sub, Nat.mul_one, Nat.mul_comm (2^(b*k))]
        have zz : 2^b ≤ 2^b*2^(b*k) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
        omega
      rw [e, Nat.mul_div_cancel_left _ (by omega : 0 < 2^b-1)]
  have e : 2^(b*(n+1))-1 = (2^b-1) * (1 + 2^b * ((2^(b*n)-1) / (2^b-1))) := by
    rw [Nat.mul_add (2^b-1), Nat.mul_one, Nat.mul_left_comm (2^b-1), aux n,
      Nat.mul_succ, Nat.pow_add, Nat.mul_sub, Nat.mul_one, Nat.mul_comm (2^(b*n))]
    have zz : 2^b ≤ 2^b*2^(b*n) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  simp only [runs, Nat.shiftLeft_eq, Nat.one_mul]
  rw [e, Nat.mul_div_cancel_left _ (by omega : 0 < 2^b-1), Nat.add_mul, Nat.one_mul, Nat.mul_assoc]

theorem lane_runs {b pat : Nat} (hb : 0 < b) (hp : pat < 2^b) (n i : Nat) :
    lane b (runs b n pat) i = if i < n then pat else 0 := by
  induction n generalizing i with
  | zero => simp [runs_zero, lane]
  | succ n ih =>
    rw [runs_succ hb]
    cases i with
    | zero => simp [lane, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
    | succ i =>
      rw [lane, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(b*i)), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hp, Nat.zero_add]
      simp only [Nat.succ_lt_succ_iff]
      exact ih i

end D4.BernBlock
