-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.BernStage

@[expose] public section

/-! A face mask repeats a single run of s lanes in every block of
17s lanes. The masks in collect extract the two boundaries of each
de Casteljau triangle, with neither boundary reversed. -/
namespace D4.BernBlock

theorem lane_group (b q block g j : Nat) (hj : j < block) :
    lane b q (block*g+j) = lane b (lane (b*block) q g) j := by
  have p : 2^(b*block) = 2^(b*j) * (2^b * 2^(b*(block-j-1))) := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.add_assoc]
    have h : b*j+b = b*(j+1) := (Nat.mul_succ b j).symm
    rw [h, ← Nat.mul_add, show j+1+(block-j-1) = block by omega]
  unfold lane
  rw [Nat.mul_add b (block*g), ← Nat.mul_assoc, Nat.pow_add, ← Nat.div_div_eq_div_mul, p,
      Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private theorem runs_full {b : Nat} (hb : 0 < b) (n : Nat) :
    runs b n (2^b - 1) = 2^(b*n) - 1 := by
  induction n with
  | zero => simp [runs,Nat.shiftLeft_eq]
  | succ n ih =>
    rw [runs_succ hb, ih, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(b*n)),
      Nat.mul_sub, Nat.mul_one]
    have h := Nat.two_pow_pos b
    have h' : 2^b ≤ 2^b*2^(b*n) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega

private theorem lane_interval {b s : Nat} (hb : 0 < b) (d : Nat) :
    lane b (2^(b*s)-1) d = if d < s then 2^b-1 else 0 := by
  rw [← runs_full hb]
  exact lane_runs hb (by have := Nat.two_pow_pos b; omega) s d

def line (s g j r : Nat) := s*17*g + (s*r+j)

theorem line_lt {s g j r : Nat} (hg : g < 4913/(s*17)) (hj : j < s) (hr : r < 17) :
    line s g j r < 4913 := by
  have h := Nat.mul_le_mul_left (s*17) hg
  have l := Nat.mul_div_le 4913 (s*17)
  have t := Nat.mul_le_mul_left s hr
  rw [Nat.mul_succ] at h t
  unfold line
  omega

private theorem lane_field {s g j r : Nat} (w : Nat)
    (hg : g < 4913/(s*17)) (hj : j < s) (hr : r < 17) {i : Nat} (hi : i < 17) :
    lane (width w) (face w s <<< (width w * (s*i))) (line s g j r) =
      if r = i then 2^(width w) - 1 else 0 := by
  let b := width w
  have hs : 0 < s := Nat.zero_lt_of_lt hj
  have hb := width_pos w
  have ho : s*r+j < s*17 := by
    have h := Nat.mul_le_mul_left s hr
    rw [Nat.mul_succ] at h
    omega
  have e : face w s <<< (b*(s*i)) =
      runs (b*(s*17)) (4913/(s*17)) ((2^(b*s)-1) <<< (b*(s*i))) := by
    simp only [face,runs,b,Nat.shiftLeft_eq,Nat.one_mul,Nat.mul_assoc]
  have hpat : (2^(b*s)-1) <<< (b*(s*i)) < 2^(b*(s*17)) := by
    rw [Nat.shiftLeft_eq]
    have h : b*s+b*(s*i) ≤ b*(s*17) := by
      have t := Nat.mul_le_mul_left s hi
      rw [Nat.mul_succ] at t
      rw [Nat.add_comm, ← Nat.mul_add]
      exact Nat.mul_le_mul_left b t
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by have := Nat.two_pow_pos (b*s); omega) (Nat.two_pow_pos _)
  change lane b (face w s <<< (b*(s*i))) (s*17*g+(s*r+j)) = _
  rw [e, lane_group _ _ _ _ _ ho, lane_runs (Nat.mul_pos hb (Nat.mul_pos hs (by decide))) hpat, if_pos hg]
  by_cases h : r < i
  · have hr' : s*r+j < s*i := by
      have t := Nat.mul_le_mul_left s h
      rw [Nat.mul_succ] at t
      omega
    rw [lane_shl_low hr', if_neg (by omega : r ≠ i)]
  have he : s*r+j = s*i + (s*(r-i)+j) := by
    rw [← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' (by omega : i ≤ r)]
  rw [he, lane_shl, lane_interval hb]
  by_cases eq : r = i
  · subst r
    simp [hj]
  · have hh := Nat.le_mul_of_pos_right s (by omega : 0 < r-i)
    rw [if_neg (by omega : ¬ s*(r-i)+j < s), if_neg eq]

private theorem lane_collect {s g j r : Nat} (w q : Nat) (right : Bool)
    (hg : g < 4913/(s*17)) (hj : j < s) (hr : r < 17) (n : Nat) (hn : n ≤ 17) :
    lane (width w) (collect w s q right n) (line s g j r) =
      if r < n then
        lane (width w) (stage w s q (bif right then 16-r else r))
          (line s g j (bif right then r else 0))
      else 0 := by
  induction n with
  | zero => simp [collect, lane]
  | succ i ih =>
    rw [collect, lane_or, ih (by omega), lane_and, lane_field w hg hj hr (show i < 17 from hn)]
    by_cases he : r = i
    · subst r
      rw [if_pos rfl, if_neg (Nat.lt_irrefl _), Nat.zero_or, if_pos (Nat.lt_succ_self _),
        Nat.and_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (lane_lt _ _ _)]
      cases right
      · change lane (width w) (stage w s q i <<< (width w*(s*i))) (line s g j i) = _
        rw [show line s g j i = s*i + line s g j 0 by simp only [line,Nat.mul_zero]; omega, lane_shl]
        rfl
      · rfl
    · rw [if_neg he, Nat.zero_and, Nat.or_zero]
      simp only [show r < i+1 ↔ r < i by omega]

theorem digit_half {s g j r : Nat} (w q : Nat) (right : Bool)
    (hg : g < 4913/(s*17)) (hj : j < s) (hr : r < 17) :
    digit w (half w s q right) (line s g j r) =
      lane (width w) (stage w s q (bif right then 16-r else r))
        (line s g j (bif right then r else 0)) := by
  rw [digit_mod, half, lane_collect w q right hg hj hr 17 (Nat.le_refl _), if_pos hr,
    Nat.mod_eq_of_lt (stage_bound _ _ _ _ _)]

end D4.BernBlock
