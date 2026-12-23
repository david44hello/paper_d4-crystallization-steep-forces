-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.LowerEdges
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
Integrals of ball slices. A common cosine substitution gives the double cone
vertex angle and the wedge vertex angle using the same antiderivative.
Paper: the ball sections of the lower cells, `cells:sections` (`cells:cap`, `cells:disc`).
-/
noncomputable section
namespace D4.Lower
open Real intervalIntegral Set

def arcTail (x : ℝ) : ℝ :=
  (3*x - cos x*sin x*(5-2*cos x^2))/8

def rib (s : ℝ) : ℝ := √(1-s^2)
def cap (k s : ℝ) : ℝ := min (k*s) (rib s)
def primitive (s p : ℝ) : ℝ := (1-s^2)*p - p^3/3

theorem arcTailDerivative (x : ℝ) : HasDerivAt arcTail (sin x^4) x := by
  have h := ((hasDerivAt_id' x).const_mul 3).sub
    (((hasDerivAt_cos x).mul (hasDerivAt_sin x)).mul
      ((((hasDerivAt_cos x).pow 2).const_mul 2).const_sub 5))
  convert h.div_const 8 using 1 <;> try rfl
  simp only [Pi.pow_apply, Pi.mul_apply]
  linear_combination ((-2*cos x^2+8*sin x^2+3)/8) * (sin_sq_add_cos_sq x)

theorem fourthIntegral (t : ℝ) :
    (∫ x in (0:ℝ)..t, sin x^4) = arcTail t := by
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => arcTailDerivative x)
    ((continuous_sin.pow 4).intervalIntegrable _ _)]
  simp [arcTail]

theorem ribIntegral {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) :
    (∫ s in cos t..1, (rib s)^3) = arcTail t := by
  have h := integral_comp_mul_deriv (a:=0) (b:=t) (f:=cos) (f':=fun x => -sin x)
    (g:=fun x => (rib x)^3) (fun x _ => hasDerivAt_cos x) continuous_sin.neg.continuousOn
    (by unfold rib; fun_prop)
  rw [cos_zero] at h
  conv_rhs at h => rw [integral_symm]
  have eq : (∫ x in (0:ℝ)..t, ((fun y => (rib y)^3) ∘ cos) x * -sin x) =
      ∫ x in (0:ℝ)..t, -(sin x^4) := by
    apply integral_congr
    rw [uIcc_of_le ht]
    intro x hx
    have hx' := sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans ht')
    change (rib (cos x))^3 * -sin x = -(sin x^4)
    rw [rib, ← sin_sq, sqrt_sq hx']
    ring
  rw [eq, integral_neg, fourthIntegral] at h
  exact (neg_inj.mp h).symm

theorem cubicIntegral (a b t : ℝ) :
    (∫ s in (0:ℝ)..t, a*s + b*s^3) = a*t^2/2+b*t^4/4 := by
  have h : ∀ s : ℝ, HasDerivAt (fun r => a*r^2/2+b*r^4/4) (a*s+b*s^3) s := by
    intro s
    convert ((((hasDerivAt_id' s).pow 2).const_mul a).div_const 2).add
      ((((hasDerivAt_id' s).pow 4).const_mul b).div_const 4) using 1 <;> try rfl
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((by fun_prop : Continuous (fun s : ℝ => a*s+b*s^3)).intervalIntegrable _ _)]
  ring

theorem ribSq {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : rib s ^ 2 = 1-s^2 := by
  exact sq_sqrt (by nlinarith)

theorem capLow {k s : ℝ} (hs : 0 ≤ s) (h : s ≤ cos (arctan k)) :
    cap k s = k*s := by
  have l : s ≤ 1 := h.trans (cos_le_one _)
  have t : s^2 ≤ 1/(1+k^2) := by rw [← cos_sq_arctan]; gcongr
  have eq := (le_div_iff₀ (by positivity : 0 < 1+k^2)).mp t
  have r : 0 ≤ rib s := sqrt_nonneg _
  apply min_eq_left
  nlinarith only [eq, r, ribSq hs l]

theorem capHigh {k s : ℝ} (hk : 0 ≤ k) (h : cos (arctan k) ≤ s) (hs : s ≤ 1) :
    cap k s = rib s := by
  have s0 := (cos_arctan_pos k).le.trans h
  have t : 1/(1+k^2) ≤ s^2 := by rw [← cos_sq_arctan]; exact pow_le_pow_left₀ (cos_arctan_pos k).le h 2
  have eq := (div_le_iff₀ (by positivity : 0 < 1+k^2)).mp t
  have r : 0 ≤ rib s := sqrt_nonneg _
  apply min_eq_right
  nlinarith only [eq, r, ribSq s0 hs, mul_nonneg hk s0]

theorem splitCap {k : ℝ} (hk : 0 ≤ k) (f : ℝ → ℝ) (hf : Continuous f) (a b c : ℝ)
    (lo : ∀ s, 0 ≤ s → s ≤ cos (arctan k) → f s = a*s + b*s^3)
    (hi : ∀ s, cos (arctan k) ≤ s → s ≤ 1 → f s = c * (rib s)^3) :
    (∫ s in (0:ℝ)..1, f s) =
      a*cos (arctan k)^2/2+b*cos (arctan k)^4/4+c*arcTail (arctan k) := by
  let t := arctan k
  have t0 : 0 ≤ t := arctan_nonneg.mpr hk
  have t1 : t ≤ π := by linarith only [arctan_lt_pi_div_two k, pi_pos, show t = arctan k by rfl]
  have e₁ : (∫ s in (0:ℝ)..cos t, f s) = ∫ s in (0:ℝ)..cos t, a*s+b*s^3 := by
    apply integral_congr
    rw [uIcc_of_le (cos_arctan_pos k).le]
    exact fun s hs => lo s hs.1 hs.2
  have e₂ : (∫ s in cos t..1, f s) = ∫ s in cos t..1, c*(rib s)^3 := by
    apply integral_congr
    rw [uIcc_of_le (cos_le_one t)]
    exact fun s hs => hi s hs.1 hs.2
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 (cos t))
    (hf.intervalIntegrable (cos t) 1), e₁, e₂, cubicIntegral, integral_const_mul, ribIntegral t0 t1]

theorem tailAt (k : ℝ) :
    arcTail (arctan k) = (3*arctan k - k/(1+k^2)*(5-2/(1+k^2)))/8 := by
  unfold arcTail
  rw [mul_comm (cos _) (sin _), twoTrig, cos_sq_arctan]
  ring

theorem lineIntegral {k : ℝ} (hk : 0 ≤ k) :
    (∫ s in (0:ℝ)..1, primitive s (cap k s)) = arctan k / 4 := by
  have a := splitCap hk (fun s => primitive s (cap k s))
    (by unfold primitive cap rib; fun_prop) k (-k-k^3/3) (2/3)
    (fun s hs hs' => by rw [capLow hs hs', primitive]; ring)
    (fun s hs hs' => by
      have e := ribSq ((cos_arctan_pos k).le.trans hs) hs'
      rw [capHigh hk hs hs', primitive, ← e]
      ring)
  rw [a, tailAt, show cos (arctan k)^4 = (cos (arctan k)^2)^2 by ring, cos_sq_arctan]
  field_simp
  ring

theorem coneIntegral {k : ℝ} (hk : 0 ≤ k) :
    (∫ s in (0:ℝ)..1, (cap k s)^3) = 3/8*(arctan k - k/(1+k^2)) := by
  have a := splitCap hk (fun s => (cap k s)^3)
    (by unfold cap rib; fun_prop) 0 (k^3) 1
    (fun s hs hs' => by rw [capLow hs hs']; ring)
    (fun s hs hs' => by rw [capHigh hk hs hs', one_mul])
  rw [a, tailAt, show cos (arctan k)^4 = (cos (arctan k)^2)^2 by ring, cos_sq_arctan]
  field_simp
  ring

theorem hemiIntegral : (∫ s in (0:ℝ)..1, (rib s)^3) = 3*π/16 := by
  have a := ribIntegral (t:=π/2) (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [cos_pi_div_two, arcTail, cos_pi_div_two] at a
  rw [a]
  ring

end D4.Lower
