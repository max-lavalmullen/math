import MathProofs.OrderValueTighterPackets
import MathProofs.OrderValueDyadicAttach
namespace OrderValueDyadic

def tightJoinAt {n m : ℤ} (r : Region) (i : Fin 8) {l b : Region}
    (hl : l = (cutBox r i).1) (hb : b = (cutBox r i).2)
    (lhs : tightPacketAt n m l) (rhs : tightPacketAt n m b) : tightPacketAt n m r :=
  tightJoin r i (hl ▸ lhs) (hb ▸ rhs)

def tightRelocate {n m : ℤ} {a b : Region} (h : a=b) (p : tightPacketAt n m a) :
    tightPacketAt n m b := h ▸ p
end OrderValueDyadic
