-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.SpinPolynomial

@[expose] public section

/-!
# Triangular coefficient tables as physical Gram kernels

Keys are l,m,i,j with l=m+s, i≥j and both m+i and m+j even.
Only a lower triangle is needed. Exchanging the two pairs transposes
the cosine table, including the order of its two middle cross entries.
-/

noncomputable section
namespace D4.Spin
open Physical Finset Zonal
open scoped RealInnerProductSpace

abbrev Table := ℕ → ℕ → ℕ → ℕ → Terms

def Table.Pass (P : Table) (N : ℕ) : Prop :=
  ∀ {s m : ℕ} (i j : Fin (s+1)), 2*m+s ≤ N → Even (m+i.val) → Even (m+j.val) → j ≤ i →
    Checked m i j (P (m+s) m i.val j.val)

variable {s m N : ℕ} {P : Table} {i j : Fin (s+1)}

def entry (P : Table) (m : ℕ) (i j : Fin (s+1)) (u v a b c d : ℝ) : ℝ :=
  if j ≤ i then crossed (P (m+s) m i.val j.val) u v a b c d
  else crossed (P (m+s) m j.val i.val) v u a c b d

theorem Table.Pass.entry_eq (pass : Table.Pass P N)
    (bound : 2*m+s ≤ N) (left : Even (m+i.val)) (right : Even (m+j.val))
    {x y z w : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    entry P m i j ⟪x,y⟫ ⟪z,w⟫ ⟪x,z⟫ ⟪x,w⟫ ⟪y,z⟫ ⟪y,w⟫ =
      pairScore m i j (cols x y) (cols z w) := by
  unfold entry
  split
  · rename_i h
    exact (pass i j bound left right h).crossed_eq hx hy hz hw
  · rename_i h
    rw [pair_symm, real_inner_comm z x, real_inner_comm z y, real_inner_comm w x, real_inner_comm w y]
    exact (pass j i bound right left (le_of_not_ge h)).crossed_eq hz hw hx hy

variable {ι α β κ : Type*}

/-- The tested endpoint labels and weights can vary by observation.
For a marked singleton one may assign the same site to both endpoints. -/
def tableBlock (P : Table) (B : Block ι α) (t : κ → κ → ℝ)
    (a b : ι → κ) (x y : ι) : ℝ :=
  ∑ u ∈ B.J, ∑ v ∈ B.J, B.M u v * (B.w x u * B.w y v *
    entry P B.m (B.k x u) (B.k y v) (t (a x) (b x)) (t (a y) (b y))
      (t (a x) (a y)) (t (a x) (b y)) (t (b x) (a y)) (t (b x) (b y)))

def Block.Range (B : Block ι α) (S : Finset ι) (N : ℕ) : Prop :=
  2*B.m+B.s ≤ N ∧ ∀ x ∈ S, ∀ i ∈ B.J, Even (B.m + (B.k x i).val)

variable {B : Block ι α} {S : Finset ι} {U : Finset κ} {t : κ → κ → ℝ}
  {a b : ι → κ}

theorem tableBlock_eq (pass : Table.Pass P N) (range : B.Range S N)
    {u : κ → E} (points : ∀ i ∈ U, ‖u i‖ = 1)
    (left : ∀ i ∈ S, a i ∈ U) (right : ∀ i ∈ S, b i ∈ U)
    {x y : ι} (hx : x ∈ S) (hy : y ∈ S) :
    tableBlock P B (fun i j => ⟪u i,u j⟫) a b x y =
    block B.m B.J B.M B.k (fun i => cols (u (a i)) (u (b i))) B.w x y := by
  unfold tableBlock block
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [pass.entry_eq range.1 (range.2 x hx i hi) (range.2 y hy j hj) (points _ (left x hx))
    (points _ (right x hx)) (points _ (left y hy)) (points _ (right y hy))]

theorem tableBlock_pos (pass : Table.Pass P N) (range : B.Range S N)
    (psd : PSD B.J B.M) (h : Realized U t)
    (left : ∀ i ∈ S, a i ∈ U) (right : ∀ i ∈ S, b i ∈ U) :
    PSD S (tableBlock P B t a b) := by
  obtain ⟨u,points,rfl⟩ := h
  intro c
  refine (block_pos B.m psd B.k (fun i => cols (u (a i)) (u (b i))) B.w S c).trans
    (le_of_eq ?_)
  exact sum_congr rfl fun _ hx => sum_congr rfl fun _ hy => by
    rw [tableBlock_eq pass range points left right hx hy]

end D4.Spin
