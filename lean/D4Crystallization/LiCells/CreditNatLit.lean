-- From https://github.com/Felpix-Studios/sphere-packing (Li, The sphere packing problem in dimension 4), Apache License 2.0.
-- Changes: imports, module header, Lean 4.35.
module

public meta import Lean.Elab.Term

@[expose] public section

/-! This literal elaborator reads proposed nonnegative integers in base
2^512. It creates data only, with no proof obligation discharged here. -/
namespace D4.Credit.Triple
open Lean Elab Term

private meta def fromLimbs (s : String) : Option Nat := do
  let mut n := 0
  for t in s.splitOn ":" do
    let some a := t.toNat? | none
    guard (a < 2^512)
    n := (n <<< 512) + a
  return n

elab "creditNat% " s:str : term => do
  let some n := fromLimbs s.getString | throwError "invalid unsigned limb"
  return mkRawNatLit n

elab "creditList% " s:str : term => do
  let some ns := (s.getString.splitOn " ").mapM fromLimbs | throwError "invalid unsigned words"
  Meta.mkListLit (mkConst ``Nat) (ns.map mkRawNatLit)
end D4.Credit.Triple
