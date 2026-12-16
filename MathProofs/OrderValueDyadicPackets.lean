import MathProofs.OrderValueDyadic
namespace OrderValueDyadic

def packetAt (n m : ℤ) (r : Region) := { c : Cert // checks n m r c = true }

def join {n m : ℤ} (r : Region) (i : Fin 8)
    (lhs : packetAt n m (cutBox r i).1) (rhs : packetAt n m (cutBox r i).2) :
    packetAt n m r :=
  ⟨.branch i lhs.val rhs.val, by simp only [checks, Bool.and_eq_true]; exact ⟨lhs.property, rhs.property⟩⟩

def unit : Region := fun _ => ⟨0,S⟩

#print axioms join
end OrderValueDyadic
