-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public import D4Crystallization.LiCells.PolyTables

@[expose] public section

/-! Coefficients in the edge variable s. The other variables x,y,z
are the normalized M,X,r.
Paper: the polynomials of `cells:data` (`cells:table1`, `cells:table2`).
-/
namespace D4.Cell.Flag.Poly
open Form

def L : Form :=
  (frac (510303599) 1000000000)
    + (frac (10289937) 125000000)*z
    - (frac (368444373) 1000000000)*y
    - (frac (421155131) 500000000)*x
    + (frac (13910919) 1000000000)*z^2
    - (frac (4323643) 1000000000)*y*z
    + (frac (165768747) 500000000)*y^2
    - (frac (36968003) 1000000000)*x*z
    + (frac (292616511) 1000000000)*x*y
    + (frac (857696233) 1000000000)*x^2
    + (frac (13821809) 1000000000)*z^3
    - (frac (3298449) 125000000)*y*z^2
    + (frac (626721) 250000000)*y^2*z
    - (frac (39267123) 200000000)*y^3
    - (frac (3541743) 200000000)*x*z^2
    - (frac (2885011) 1000000000)*x*y*z
    - (frac (24567249) 200000000)*x*y^2
    - (frac (36651779) 1000000000)*x^2*z
    + (frac (75827863) 1000000000)*x^2*y
    - (frac (52558957) 100000000)*x^3

def U : Form :=
  (frac (29432491) 500000000)
    + (frac (2319271) 1000000000)*z
    - (frac (40953839) 1000000000)*y
    + (frac (12578347) 1000000000)*z^2
    + (frac (9109491) 200000000)*y*z
    - (frac (7358767) 500000000)*y^2
    - (frac (13647579) 1000000000)*z^3
    - (frac (11085269) 1000000000)*y*z^2
    - (frac (58160711) 1000000000)*y^2*z
    + (frac (26847853) 1000000000)*y^3

def priceA : Form :=
  2*((frac (10838067) 200000000)*2*x*(1-x)+(frac (21326883) 500000000)*x^2)

def priceB : Form :=
  2*x*(1-x)*((frac (9819621) 1000000000)*(1-y)^2 + (frac (7335619) 250000000)*2*y*(1-y)) +
  x^2*((frac (97097627) 1000000000)*(1-y)^2+(frac (4990291) 125000000)*2*y*(1-y)+(frac (46645173) 1000000000)*y^2)

def priceC : Form :=
  y^2*((frac (3571487) 1000000000)*2*z*(1-z)+(frac (5994503) 1000000000)*z^2)

def baseB (m : Form) := (1+2*m)*frac 1 3
def baseC (t : Form) := (1+t)*frac 1 2
def baseD (r : Form) := 1 - 2*r*frac 1 5

def avgPower (b c d : Form) (n : Nat) :=
  total (fun i => natF (pick n i) * b^i * (2*moment (2*(n-i)+1) i) *
    total (fun j =>
      natF (pick (n-i) j) * c^j * d^(n-i-j) * moment (2*(n-i-j)) j)
      (n-i+1)) (n+1)

def avg (p : List Int) (m t r : Form) :=
  total (fun n => coef p n * avgPower (baseB m) (baseC t) (baseD r) n) p.length

def B := 1 + baseB x
def C := 1 + baseC y
def D := 1 + baseD z
def tilt := (3*D-4)*frac 1 120
def dip := -((2-D)*(5*D-8))*frac 1 80
def err := eps*(x*frac 1 3+y*frac 1 6+z*frac 1 15)
def c0 :=
  avg P9 x y z - avg P9 0 0 0 - err - dip - tilt*(x+y) + L*(2-B)*x -
  U*((2*(2-C)+C*x)*x-2*(2-C)*y) -
  priceB*(4*y-(3+y)*x) - priceC*(5*(1-z)-(5-z)*y)
def c1 :=
  avg G0 x y z - tilt - L*(2*(2-B)) - U*(2*(2-C)+C*x) - priceA*(3*x)
def c2 := avg G1 x y z - L*B + priceA*(2+4*x)
def c3 := avg G2 x y z - priceA*(2+x)
def c4 := avg G3 x y z
def c5 := avg G4 x y z

def d0 := c0
def d1 := c0 + frac 1 5*c1
def d2 := c0 + frac 2 5*c1 + frac 1 10*c2
def d3 := c0 + frac 3 5*c1 + frac 3 10*c2 + frac 1 10*c3
def d4 := c0 + frac 4 5*c1 + frac 3 5*c2 + frac 2 5*c3 + frac 1 5*c4
def d5 := c0 + c1 + c2 + c3 + c4 + c5

end D4.Cell.Flag.Poly
