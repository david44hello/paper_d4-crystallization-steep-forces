-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountQ
public import D4Crystallization.LiCells.CreditCodeOps

@[expose] public section

namespace D4.Credit.Triple.Q

def Valid (p : Q) (w : ℕ) (x y z v : ℝ) : Prop :=
  0 < p.d ∧ Good w x y z p.a (↑p.d * v)

variable {w d : ℕ} {x y z u v : ℝ} {a : Code} {p r : Q}

theorem stretch_good (k : ℕ) (h : Good w x y z a v) :
    Good w x y z (stretch k a) ((↑k : ℝ)*v) := by
  have e := (Good.const (w:=w) (x:=x) (y:=y) (z:=z) k).mul h
  rw [Int.cast_natCast] at e
  have f : (Code.mono w ⟨0,0,0⟩ (Int.ofNat k)).times a = stretch k a := by
    change (⟨(k <<< (w*0)) * a.plus + 0 * a.minus,
        (k <<< (w*0)) * a.minus + 0*a.plus,k*a.size,
        ⟨0+a.deg.x,0+a.deg.y,0+a.deg.z⟩⟩ : Code) = _
    simp [stretch]
  rwa [← f]

theorem fixed_good (n : ℤ) : Good w x y z (fixed n) (↑n) := by
  have a : fixed n = Code.mono w ⟨0,0,0⟩ n := by
    cases n <;> simp [fixed,Code.mono,Code.positive,Code.negative,Degree.key]
  rw [a]
  exact Good.const n

theorem ofGood (hd : 0 < d) (h : Good w x y z a v) :
    Valid ⟨a,d⟩ w x y z (v / d) := by
  refine ⟨hd,?_⟩
  change Good w x y z a ((d:ℝ) * (v/d))
  rwa [mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]

theorem const_valid (n : ℤ) (hd : 0 < d) :
    (const n d).Valid w x y z (n / (d : ℝ)) :=
  ofGood hd (fixed_good n)

theorem num_valid (n : ℕ) : (num n).Valid w x y z (↑n) := by
  have e := const_valid (w:=w) (x:=x) (y:=y) (z:=z) (n:ℤ) (Nat.zero_lt_one)
  rw [Int.cast_natCast,Nat.cast_one,div_one] at e
  exact e

theorem zero_valid : (0:Q).Valid w x y z 0 := by
  change (num 0).Valid w x y z 0
  simpa using (num_valid (w:=w) (x:=x) (y:=y) (z:=z) 0)

theorem one_valid : (1:Q).Valid w x y z 1 := by
  change (num 1).Valid w x y z 1
  simpa using (num_valid (w:=w) (x:=x) (y:=y) (z:=z) 1)

theorem x_valid : (X w).Valid w x y z x := by
  refine ⟨Nat.zero_lt_one,?_⟩
  have t := Good.mono (w:=w) (x:=x) (y:=y) (z:=z) ⟨1,0,0⟩ 1
  simp only [Degree.value,pow_zero,pow_one,Int.cast_one,mul_one,one_mul] at t
  change Good w x y z _ ((↑(1:ℕ) : ℝ)*x)
  rwa [Nat.cast_one,one_mul]

theorem y_valid : (Y w).Valid w x y z y := by
  refine ⟨Nat.zero_lt_one,?_⟩
  have t := Good.mono (w:=w) (x:=x) (y:=y) (z:=z) ⟨0,1,0⟩ 1
  simp only [Degree.value,pow_zero,pow_one,Int.cast_one,mul_one,one_mul] at t
  change Good w x y z _ ((↑(1:ℕ) : ℝ)*y)
  rwa [Nat.cast_one,one_mul]

theorem z_valid : (Z w).Valid w x y z z := by
  refine ⟨Nat.zero_lt_one,?_⟩
  have t := Good.mono (w:=w) (x:=x) (y:=y) (z:=z) ⟨0,0,1⟩ 1
  simp only [Degree.value,pow_zero,pow_one,Int.cast_one,mul_one,one_mul] at t
  change Good w x y z _ ((↑(1:ℕ) : ℝ)*z)
  rwa [Nat.cast_one,one_mul]

namespace Valid
theorem same_den (h : p.Valid w x y z u) (hd : p.d ∣ d) :
    Good w x y z (stretch (d / p.d) p.a) (↑d * u) := by
  have t := stretch_good (d / p.d) h.2
  rw [← mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel hd] at t
  exact t

theorem add (a : p.Valid w x y z u) (b : r.Valid w x y z v) :
    (p+r).Valid w x y z (u+v) := by
  refine ⟨Nat.lcm_pos a.1 b.1,?_⟩
  rw [mul_add]
  exact (a.same_den (Nat.dvd_lcm_left _ _)).add (b.same_den (Nat.dvd_lcm_right _ _))

theorem neg (a : p.Valid w x y z u) : (-p).Valid w x y z (-u) := by
  refine ⟨a.1,?_⟩
  rw [mul_neg]
  exact a.2.neg

theorem sub (a : p.Valid w x y z u) (b : r.Valid w x y z v) :
    (p-r).Valid w x y z (u-v) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

theorem mul (a : p.Valid w x y z u) (b : r.Valid w x y z v) :
    (p*r).Valid w x y z (u*v) := by
  refine ⟨Nat.mul_pos a.1 b.1,?_⟩
  change Good w x y z _ (↑(p.d * r.d) * (u*v))
  rw [Nat.cast_mul,mul_mul_mul_comm]
  exact a.2.mul b.2

theorem scale (a : p.Valid w x y z u) (k : ℕ) :
    (Q.scale k p).Valid w x y z ((↑k:ℝ)*u) := by
  refine ⟨a.1,?_⟩
  rw [mul_left_comm]
  exact stretch_good k a.2

theorem div (a : p.Valid w x y z u) (hd : 0 < d) :
    (p / d).Valid w x y z (u / d) := by
  refine ⟨Nat.mul_pos a.1 hd,?_⟩
  change Good w x y z p.a (↑(p.d*d) * (u/d))
  rw [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]
  exact a.2

theorem pow (a : p.Valid w x y z u) (k : ℕ) :
    (p^k).Valid w x y z (u^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one_valid
  | succ k h => rw [pow_succ]; exact h.mul a

theorem unique (a : p.Valid w x y z u) (b : r.Valid w x y z v)
    (ok : same w p r = true) : u = v := by
  have eq := (a.same_den (Nat.dvd_lcm_left _ _)).unique (b.same_den (Nat.dvd_lcm_right _ _)) ok
  exact mul_left_cancel₀ (by exact_mod_cast (Nat.lcm_pos a.1 b.1).ne') eq

end Valid

open Finset
theorem sum_valid {f : ℕ → Q} {g : ℕ → ℝ} (n : ℕ)
    (h : ∀ i, (f i).Valid w x y z (g i)) :
    (sum f n).Valid w x y z (∑ i ∈ range n, g i) := by
  induction n with
  | zero => simpa [sum] using (zero_valid (w:=w) (x:=x) (y:=y) (z:=z))
  | succ n ih => rw [sum_range_succ]; exact ih.add (h n)

end D4.Credit.Triple.Q
