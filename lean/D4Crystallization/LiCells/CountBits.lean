-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.CountTilt

@[expose] public section

/-! Binary interpolation for the whole-support triple sign. At the
    false corner the radial weight is one. All eight endpoint cases
    use the same three cosines. The extra slack is only required to
    have nonnegative expectation. -/
noncomputable section
namespace D4
namespace Bits

def avg (w : ℝ) (f : Bool → ℝ) := w*f false + (1-w)*f true

def rect (w z : ℝ) (f : Bool → Bool → ℝ) := avg w (fun i => avg z (f i))

def box (w z v : ℝ) (f : Bool → Bool → Bool → ℝ) :=
  avg w (fun i => rect z v (f i))

def flag (a : Bool) : ℝ := if a then 1 else 0

lemma avgLe {w x : ℝ} {f : Bool → ℝ} (a : 0 ≤ w) (b : w ≤ 1)
    (h : ∀ i, f i ≤ x) : avg w f ≤ x := by
  unfold avg
  linarith only [mul_le_mul_of_nonneg_left (h false) a,
    mul_le_mul_of_nonneg_left (h true) (sub_nonneg.mpr b)]

lemma boxLe {w z v x : ℝ} {f : Bool → Bool → Bool → ℝ}
    (a : 0 ≤ w) (b : w ≤ 1) (c : 0 ≤ z) (d : z ≤ 1) (e : 0 ≤ v) (g : v ≤ 1)
    (h : ∀ i j k, f i j k ≤ x) : box w z v f ≤ x :=
  avgLe a b fun i => avgLe c d fun j => avgLe e g (h i j)

lemma add (w z v : ℝ) (f g : Bool → Bool → Bool → ℝ) :
    box w z v (fun i j k => f i j k + g i j k) = box w z v f + box w z v g := by
  simp only [box,rect,avg,mul_add]
  ring

lemma rotate (w z v : ℝ) (f : Bool → Bool → Bool → ℝ) :
    box w z v (fun i j k => f j k i) = box z v w f := by
  unfold box rect avg
  ring

lemma rotate₂ (w z v : ℝ) (f : Bool → Bool → Bool → ℝ) :
    box w z v (fun i j k => f k i j) = box v w z f := by
  rw [rotate w z v (fun a b c => f b c a),rotate z v w f]

lemma completion (w z v r : ℝ) :
    box w z v (fun i j k => 22*(21+flag i+flag j+flag k)*r) =
      22*(24-w-z-v)*r := by
  simp [box,rect,avg,flag]
  ring

def cross (t : ℝ) : Bool → Bool → ℝ
  | false,false => 1/2-t
  | true,false | false,true => (Tilt.high/4-t)/3
  | true,true => (3/4-t)/9

lemma pay (z v t : ℝ) : rect z v (cross t) = Tilt.pay z v t := by
  simp [rect,avg,cross,Tilt.pay]
  ring

structure Pivot where
  overlap : ℝ
  leg : Bool → Bool → Bool → ℝ
  price : Bool → Bool → ℝ
  square : Bool → ℝ
  t : ℝ

def trial (p : Pivot) (i j k : Bool) :=
  22*((1-flag i)*p.overlap + p.leg i j k) + p.price j k +
    (1+p.t)*p.square i*cross p.t j k

def expected (p : Pivot) (w z v : ℝ) :=
  22*(w*p.overlap + box w z v p.leg) + rect z v p.price

lemma trialEq (p : Pivot) (w z v : ℝ) :
    box w z v (trial p) =
      expected p w z v + (1+p.t)*avg w p.square*Tilt.pay z v p.t := by
  rw [← pay]
  simp only [box,rect,avg,trial,expected,flag,Bool.false_eq_true,if_false,if_true]
  ring

structure Legal (p : Pivot) (b e : ℝ) : Prop where
  lower : -1 ≤ p.t
  upper : p.t ≤ cap (rad b) (rad e)
  square : ∀ i, 0 ≤ p.square i

lemma cube {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) : 0 ≤ x^3 ∧ x^3 ≤ 1 :=
  ⟨pow_nonneg a _,pow_le_one₀ a b⟩

lemma trialLe {p : Pivot} {x y z : ℝ}
    (a : 0 ≤ x) (b : x ≤ 1) (c : 0 ≤ y) (d : y ≤ 1) (e : 0 ≤ z) (g : z ≤ 1)
    (h : Legal p y z) :
    expected p (x^3) (y^3) (z^3) ≤ box (x^3) (y^3) (z^3) (trial p) := by
  rw [trialEq]
  apply le_add_of_nonneg_right
  have s : 0 ≤ avg (x^3) p.square := add_nonneg
    (mul_nonneg (cube a b).1 (h.square false))
    (mul_nonneg (sub_nonneg.mpr (cube a b).2) (h.square true))
  exact mul_nonneg (mul_nonneg (by linarith only [h.lower]) s)
    (Tilt.paid c d e g h.upper)

def raw (p q r : Pivot) (face : ℝ) (i j k : Bool) :=
  trial p i j k + trial q j k i + trial r k i j + 22*(21+flag i+flag j+flag k)*face

lemma sumEq (p q r : Pivot) (face w z v : ℝ) :
    box w z v (raw p q r face) =
      box w z v (trial p) + box z v w (trial q) + box v w z (trial r) +
      22*(24-w-z-v)*face := by
  unfold raw
  rw [add,add,add,rotate w z v (trial q),rotate₂ w z v (trial r),completion]

theorem transfer {p q r : Pivot} {x y z face cost : ℝ}
    (a : 0 ≤ x) (b : x ≤ 1) (c : 0 ≤ y) (d : y ≤ 1) (e : 0 ≤ z) (g : z ≤ 1)
    (hp : Legal p y z) (hq : Legal q z x) (hr : Legal r x y)
    (signs : ∀ i j k, raw p q r face i j k ≤ cost) :
    expected p (x^3) (y^3) (z^3) + expected q (y^3) (z^3) (x^3) +
      expected r (z^3) (x^3) (y^3) + 22*(24-x^3-y^3-z^3)*face ≤ cost := by
  have t := boxLe (cube a b).1 (cube a b).2 (cube c d).1 (cube c d).2
    (cube e g).1 (cube e g).2 signs
  rw [sumEq] at t
  linarith only [t,trialLe a b c d e g hp,trialLe c d e g a b hq,trialLe e g a b c d hr]

end Bits
end D4
