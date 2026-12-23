-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PolyExpr

@[expose] public section

/-! Rational scalar data. All coefficient lists are in ascending powers
with the common denominator 10^9.
Paper: the polynomials of `cells:data` (`cells:table1`, `cells:table2`).
-/
namespace D4.Cell.Flag.Poly
open Form

def B5 : List Int := [1996757371,-5881424652,10477724564,-12098329221,7966171489,-2213187893]
def B8 : List Int := [1999968163,-5997475618,11929982877,-19224868193,25485485713,-26076615626,18584289123,-7979808116,1529032017]
def W5 : List Int := [1000000000,-1121348973,1083754507,-918558174,550106300,-154694820]
def P9 : List Int := [0,-83231381222,413660271675,-1253059216529,2509538629517,-3398908817293,3087013294024,-1803668801803,613205676731,-92239422360]
def G0 : List Int := [9144211277,-43092902952,80921050002,-68930578584,22319297928]
def G1 : List Int := [4041351202,-10305256698,7692092712,-1703249424]
def G2 : List Int := [-1068930984,3291973920,-2002722048]
def G3 : List Int := [11567744,-56308896]
def G4 : List Int := [7827712]

def natF (n : Nat) := scalar n 0

def coef (p : List Int) (i : Nat) : Form :=
  frac ((p[i]?).getD 0) 1000000000

def series (p : List Int) (t : Form) :=
  total (fun i => coef p i * t^i) p.length

def slope (p : List Int) (t : Form) :=
  total (fun i => coef p i * natF i * t^(i-1)) p.length

def a8 (t : Form) :=
  total (fun i => coef B8 i * t^i * frac 1 (2*i+5)) B8.length

def g (s q : Form) : Form :=
  series G0 q + s*series G1 q + s^2*series G2 q + s^3*series G3 q + s^4*series G4 q

def pl := frac 31415926 10000000
def ph := frac 31415927 10000000
def eps := frac 1 1250
def h := frac 414214 1000000

def testW := 1-(1+x)*(1+h*x)^3*series W5 (x*(2+x))
def testWpos := series W5 x
def testB5pos := series B5 x
def testB5 := 2-(1+x)^3*series B5 x
def testB8pos := series B8 x
def testB8 := 2-(1+x)^3*series B8 x
def testB8hi := (1+x)^3*(series B8 x+frac 1 25000)-2

/- Clear the positive denominators p₋ and p₊ before comparison. -/
def testH0 :=
  (72*a8 (x^2) - ph^2*(slope P9 (x^2)-eps))*x^5*(4*pl) - 3*ph^2
def testH1 :=
  (pl^2*(slope P9 (x^2)+eps) - 72*(a8 (x^2)+frac 1 125000))*x^5*(4*ph) + 3*pl^2

def pick : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | i+1, j+1 => pick i j + pick i (j+1)

def numerator : Nat → Nat
  | 0 => 1
  | j+1 => numerator j * (2*j+2)

def denominator (n : Nat) : Nat → Nat
  | 0 => n+1
  | j+1 => denominator n j * (n+2*j+3)

def moment (n j : Nat) : Form :=
  frac (numerator j) (denominator n j)

def vertex5 (s q : Form) :=
  total (fun n => coef B5 n * total (fun i =>
    natF (pick n i) * frac 1 (i+1) * s^i * q^(n-i) * moment (2*(n-i)+2) (i+1))
    (n+1)) B5.length

def testG := g x y
def testEdge :=
  let q := x^2
  let s := q*(1-y^2)
  ph*(1-s)^3*series W5 s - y^3*(ph + s*x^3*(2*ph^2*g s q - 144*vertex5 s q))

end D4.Cell.Flag.Poly
