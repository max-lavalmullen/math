import MathProofs.SequentialDyadicFastDarboux
import MathProofs.SequentialDyadicLattice64Literal

namespace MathProofs.SequentialRobustLearning
open DyadicBox
def signedForecast (eval : DyadicBox → Option DyadicBox) (B W U Z : DyadicBox) : Option DyadicBox :=
  if 0 ≤ Z.lo then fastForecast eval B W U Z
  else if Z.hi ≤ 0 then (fastForecast eval B W U Z.neg).map DyadicBox.neg
  else do
    let l ← fastForecast eval B W U Z.neg.clampNonneg
    let r ← fastForecast eval B W U Z.clampNonneg
    pure (l.neg.hull r)


def shiftedStateCellCore (eval : DyadicBox → Option DyadicBox) (A B W U Z : DyadicBox) :
    Option DyadicBox := do
  let p ← signedForecast eval B W U (Z.add (A.mul U))
  let q ← signedForecast eval B W U (Z.neg.add (A.mul U))
  let f ← fastPhi eval Z
  let h := ratio 1 2
  pure ((((integer 2).mul U).mul f).mul (((h.sub p).squareBox).add ((h.sub q).squareBox)))


def shiftStateCell (eval : DyadicBox → Option DyadicBox) (A B W : DyadicBox) (n m j k : ℕ) :=
  shiftedStateCellCore eval A B W (uniformCellBox 1 n j) (uniformCellBox 6 m k)


def shiftStateRow (eval : DyadicBox → Option DyadicBox) (A B W : DyadicBox) (n m j : ℕ) :=
  sumBoxes (shiftStateCell eval A B W n m j) (List.range m)

end MathProofs.SequentialRobustLearning
