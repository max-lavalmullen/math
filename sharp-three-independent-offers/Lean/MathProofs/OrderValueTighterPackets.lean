import MathProofs.OrderValueTighterGeometry
import MathProofs.OrderValueDyadicPackets
namespace OrderValueDyadic

def tightPacketAt (n m : ℤ) (r : Region) := { c : Cert // tightChecks n m r c = true }

def tightJoin {n m : ℤ} (r : Region) (i : Fin 8)
    (lhs : tightPacketAt n m (cutBox r i).1) (rhs : tightPacketAt n m (cutBox r i).2) :
    tightPacketAt n m r :=
  ⟨.branch i lhs.val rhs.val, by simp only [tightChecks, Bool.and_eq_true]; exact ⟨lhs.property, rhs.property⟩⟩

#print axioms tightJoin
end OrderValueDyadic
