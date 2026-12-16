import MathProofs.OrderValueDyadicPackets
namespace OrderValueDyadic
deriving instance DecidableEq for IB
def joinAt {n m : ℤ} (r : Region) (i : Fin 8) {l b : Region}
    (hl : l = (cutBox r i).1) (hb : b = (cutBox r i).2)
    (lhs : packetAt n m l) (rhs : packetAt n m b) : packetAt n m r :=
  join r i (hl ▸ lhs) (hb ▸ rhs)

def relocate {n m : ℤ} {a b : Region} (h : a=b) (p : packetAt n m a) : packetAt n m b :=
  h ▸ p

end OrderValueDyadic
