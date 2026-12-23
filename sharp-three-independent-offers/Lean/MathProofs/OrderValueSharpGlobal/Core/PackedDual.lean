import MathProofs.OrderValueSharpGlobal.Core.DualTree
namespace SharpIntervals
open OrderValueDyadic

def scan : ℕ → List Char → Option (DualCert × List Char)
  | 0, _ => none
  | _+1, [] => none
  | n+1, c::cs =>
    if c == 'O' then some (.old, cs)
    else if c == 'R' then some (.stronger, cs)
    else if c == 'S' then some (.analytic, cs)
    else if c == 'U' then some (.dual, cs)
    else
      let axis := c.toNat - '0'.toNat
      if c.toNat < '0'.toNat then none else
      if h : axis < 8 then do
        let (a, rest) ← scan n cs
        let (b, tail) ← scan n rest
        return (.split ⟨axis,h⟩ a b,tail)
      else none

def packedChecks (R : Region) (s : String) : Bool :=
  match scan 65 s.toList with
  | some (t,[]) => dualChecks R t
  | _ => false

theorem packedChecks_cover {R : Region} {s : String} (h : packedChecks R s = true) :
    DualCoverBox R := by
  unfold packedChecks at h
  split at h
  · exact dualChecks_cover h
  · contradiction

#print axioms packedChecks_cover
end SharpIntervals
