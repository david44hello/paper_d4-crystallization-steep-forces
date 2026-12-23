-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinSix

@[expose] public section

/-!
# Bernstein evaluation on a closed interval

The recursive definition encodes the binomial weights. It includes
both endpoints. Splitting uses de Casteljau at one half and introducing
one more linear factor uses the product rule in coefficient form.
-/

noncomputable section
namespace D4.Six.Box

def bern (z : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => (1-z)*bern z n f + z*bern z n (fun i => f (i+1))

variable (z : ℝ) (n : ℕ)

theorem step (f : ℕ → ℝ) :
    bern z (n+1) f = (1-z)*bern z n f + z*bern z n (fun i => f (i+1)) := by
  rw [bern]

theorem congr (f g : ℕ → ℝ) (e : ∀ i ≤ n, f i = g i) :
    bern z n f = bern z n g := by
  induction n generalizing f g with
  | zero => exact e 0 le_rfl
  | succ n ih =>
    rw [bern,bern,ih f g (fun i hi => e _ (by omega)),
      ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i hi => e _ (by omega))]

theorem const (r : ℝ) : bern z n (fun _ => r) = r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bern,ih]
    ring

theorem plus (f g : ℕ → ℝ) :
    bern z n (fun i => f i + g i) = bern z n f + bern z n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [bern,step z n,step z n,ih,ih]
    ring

theorem mul (r : ℝ) (f : ℕ → ℝ) :
    bern z n (fun i => r*f i) = r*bern z n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [bern,step z n,ih,ih]
    ring

theorem commute (y : ℝ) (m : ℕ) (f : ℕ → ℕ → ℝ) :
    bern z n (fun i => bern y m (f i)) = bern y m (fun j => bern z n (fun i => f i j)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [bern,ih,ih]
    simp only [step z n,plus y m,mul y m]

def blend (l r z : ℝ) := (1-z)*l+z*r

theorem left_split (f : ℕ → ℝ) :
    bern z n (fun i => bern (1/2) i f) = bern (z/2) n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [bern,ih,step (z/2) n]
    simp only [step (1/2),plus z n,mul z n,ih]
    ring

theorem reverse (f : ℕ → ℝ) :
    bern z n (fun i => f (n-i)) = bern (1-z) n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [bern,step (1-z) n]
    have eq : bern z n (fun i => f (n+1-i)) =
        bern z n (fun i => f (n-i+1)) :=
      congr _ _ _ _ fun i hi => by rw [show n+1-i=n-i+1 by omega]
    rw [eq,ih (fun i => f (i+1))]
    simp only [Nat.add_sub_add_right,ih]
    ring

theorem right_split (f : ℕ → ℝ) :
    bern z n (fun i => bern (1/2) (n-i) (fun j => f (i+j))) = bern ((1+z)/2) n f := by
  have r := reverse z n (fun i => bern (1/2) i (fun j => f (n-j)))
  rw [left_split,reverse ((1-z)/2),show 1-(1-z)/2=(1+z)/2 by ring] at r
  refine Eq.trans ?_ r
  apply congr
  intro i hi
  have b := reverse (1/2) (n-i) (fun j => f (i+j))
  rw [show (1:ℝ)-(1/2)=1/2 by norm_num] at b
  rw [← b]
  exact congr _ _ _ _ fun j hj => by rw [show i+(n-i-j)=n-j by omega]

end D4.Six.Box
