-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.BernLanes

@[expose] public section

/-! The upper bit of every lane is cleared before addition. Each new
value is the floor of the midpoint and never exceeds the exact average. -/
namespace D4.BernBlock

def digit (w q i : Nat) := q / 2^(width w*i) % 2^(w+1)

theorem width_pos (w : Nat) : 0 < width w := Nat.zero_lt_succ _

theorem digit_mod (w q i : Nat) : digit w q i = lane (width w) q i % 2^(w+1) := by
  unfold digit lane
  rw [show 2^(width w) = 2^(w+1)*2 by rw [width, Nat.pow_succ], Nat.mod_mul_right_mod]

theorem lowMask_lane (w i : Nat) :
    lane (width w) (lowMask w) i = if i < 4913 then 2^(w+1)-1 else 0 := by
  simp only [lowMask, Nat.shiftLeft_eq, Nat.one_mul]
  apply lane_runs (width_pos _)
  rw [width, Nat.pow_succ 2 (w+1)]
  have := Nat.two_pow_pos (w+1)
  omega

theorem stage_bound (w s q n i : Nat) : lane (width w) (stage w s q n) i < 2^(w+1) := by
  have h : ∀ v, lane (width w) (v &&& lowMask w) i < 2^(w+1) := by
    intro v
    rw [lane_and, lowMask_lane]
    apply Nat.lt_of_le_of_lt Nat.and_le_right
    have := Nat.two_pow_pos (w+1)
    split <;> omega
  cases n <;> exact h _

theorem lowMask_digit (w q : Nat) {i : Nat} (hi : i < 4913) :
    lane (width w) (q &&& lowMask w) i = digit w q i := by
  rw [lane_and, lowMask_lane, if_pos hi, Nat.and_two_pow_sub_one_eq_mod, digit_mod]

theorem digit_shr (w q i : Nat) : digit w (q >>> 1) i = lane (width w) q i / 2 := by
  rw [digit, Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.div_div_eq_div_mul,
    Nat.mul_comm 2, ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self, Nat.mul_comm 2]
  unfold lane width
  rw [Nat.pow_succ 2 (w+1)]

theorem stage_step (w s q n : Nat) {i : Nat} (hi : i < 4913) :
    lane (width w) (stage w s q (n+1)) i =
      (lane (width w) (stage w s q n) i + lane (width w) (stage w s q n) (s+i)) / 2 := by
  let a := stage w s q n
  have h : ∀ j, lane (width w) a j + lane (width w) (a >>> (width w*s)) j < 2^(width w) := by
    intro j
    rw [lane_shr, show 2^(width w) = 2^(w+1)*2 by rw [width, Nat.pow_succ]]
    have h₁ := stage_bound w s q n j
    have h₂ := stage_bound w s q n (s+j)
    unfold a
    omega
  rw [stage, lowMask_digit _ _ hi, digit_shr, lane_add h, lane_shr]

theorem signMask_lane (w : Nat) {i : Nat} (hi : i < 4913) :
    lane (width w) (signMask w) i = 2^w := by
  simp only [signMask, Nat.shiftLeft_eq, Nat.one_mul]
  have h : 2^w < 2^(width w) := Nat.pow_lt_pow_right (by decide) (by unfold width; omega)
  rw [lane_runs (width_pos _) h, if_pos hi]

theorem good_digit {w q : Nat} (h : good w q = true) {i : Nat} (hi : i < 4913) :
    2^w ≤ digit w q i := by
  have h' : q &&& signMask w = signMask w := Nat.beq_eq.mp h
  have e := congrArg (fun p => lane (width w) p i) h'
  rw [lane_and,signMask_lane _ hi] at e
  have hb : 2^w < 2^(w+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have m := congrArg (fun p => p % 2^(w+1)) e
  rw [Nat.and_mod_two_pow, Nat.mod_eq_of_lt hb, ← digit_mod] at m
  exact Nat.le_trans (Nat.le_of_eq m.symm) Nat.and_le_left

end D4.BernBlock
