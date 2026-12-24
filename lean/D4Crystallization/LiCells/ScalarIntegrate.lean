-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.ScalarAverages
public import D4Crystallization.LiCells.ScalarScore
public import D4Crystallization.LiCells.ScalarMain

@[expose] public section

/-! Averaging the contact derivative error, the reference integral
and the five coefficients of the edge envelope.
Paper: averages of polynomials, `cells:moments`.
-/
noncomputable section
namespace D4.Cell.Flag
open MeasureTheory Real Set
set_option maxHeartbeats 1000000

theorem mean_mix (b c d : ℝ) : mean (mix b c d) = b/2+c/3+d/6 := by
  have h := mean_pow_mix b c d 1
  norm_num [avgPower,Finset.sum_range_succ,momentR,Poly.numerator,
    Poly.denominator,Nat.choose] at h
  rw [h]
  ring

theorem q_mix (b c d : ℝ) :
    q b c d = mix ((1+2*M b)/3) ((1+X c)/2) (1-2*R d/5) := by
  funext u v
  unfold q mix along M X R
  ring

theorem mean_q (p : List ℤ) (b c d : ℝ) :
    mean (fun u v => value p (q b c d u v)) = avg p (M b) (X c) (R d) := by
  rw [q_mix,mean_value]

theorem mean_G (s b c d : ℝ) :
    mean (fun u v => G s (q b c d u v)) = averageG s (M b) (X c) (R d) := by
  let reg := Reg.q b c d
  have p := reg.value Poly.G0
  have q₁ := Reg.cmul s (reg.value Poly.G1)
  have q₂ := Reg.cmul (s^2) (reg.value Poly.G2)
  have q₃ := Reg.cmul (s^3) (reg.value Poly.G3)
  have q₄ := Reg.cmul (s^4) (reg.value Poly.G4)
  unfold G g averageG
  rw [mean_add (((p.add q₁).add q₂).add q₃) q₄,
    mean_add ((p.add q₁).add q₂) q₃,mean_add (p.add q₁) q₂,mean_add p q₁]
  simp_rw [mean_cmul,mean_q]

theorem reg_G (s b c d : ℝ) : Reg (fun u v => G s (q b c d u v)) := by
  let reg := Reg.q b c d
  exact ((((reg.value Poly.G0).add (Reg.cmul s (reg.value Poly.G1))).add
    (Reg.cmul (s^2) (reg.value Poly.G2))).add
    (Reg.cmul (s^3) (reg.value Poly.G3))).add (Reg.cmul (s^4) (reg.value Poly.G4))

def refQ := q (4/3) (3/2) 2
def errorMix (b c d : ℝ) := mix (2*M b/3) (X c/2) (2*R d/5)

theorem errorMix_bound {a b c d u v : ℝ} (h : Fits a b c d)
    (hu : u ∈ unit) (hv : v ∈ unit) :
    |q b c d u v - refQ u v| ≤ errorMix b c d u v := by
  have hm : 0 ≤ M b := by unfold M; linarith only [h.blo]
  have ht : 0 ≤ X c := by unfold X; linarith only [h.clo]
  have hr : 0 ≤ R d := by unfold R; linarith only [h.dhi]
  have u' : 0 ≤ 1-u^2 := by nlinarith [hu.1,hu.2]
  have v' : 0 ≤ 1-v^2 := by nlinarith [hv.1,hv.2]
  let A := 2*M b/3*(1-u^2) + u^2*(X c/2*(1-v^2))
  let B := u^2*(2*R d/5*v^2)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have sub : q b c d u v - refQ u v = A-B := by
    unfold A B refQ q M X R
    ring
  have add : errorMix b c d u v = A+B := by
    unfold A B errorMix mix along
    ring
  rw [sub,add,abs_le]
  constructor <;> linarith only [hA,hB]

def correction (s b c d u v : ℝ) :=
  P (q b c d u v) - P (refQ u v) + s * G s (q b c d u v) -
    (1/1250) * errorMix b c d u v

theorem reg_correction (s b c d : ℝ) : Reg (correction s b c d) :=
  ((((Reg.q b c d).value Poly.P9).sub ((Reg.q _ _ _).value Poly.P9)).add
    (Reg.cmul s (reg_G s b c d))).sub (Reg.cmul (1/1250) (reg_mix _ _ _))

theorem mean_correction (s b c d : ℝ) :
    mean (correction s b c d) = estimate s (M b) (X c) (R d) := by
  have p := (Reg.q b c d).value Poly.P9
  have q₀ := (Reg.q (4/3) (3/2) 2).value Poly.P9
  have g₁ := Reg.cmul s (reg_G s b c d)
  have e := Reg.cmul (1/1250) (reg_mix (2*M b/3) (X c/2) (2*R d/5))
  unfold correction P refQ errorMix estimate
  rw [mean_sub ((p.sub q₀).add g₁) e,mean_add (p.sub q₀) g₁,mean_sub p q₀,
    mean_cmul,mean_cmul,mean_q,mean_q,mean_G,mean_mix]
  rw [show M (4/3) = 0 by norm_num [M],show X (3/2) = 0 by norm_num [X],
    show R 2 = 0 by norm_num [R]]
  ring

end D4.Cell.Flag
