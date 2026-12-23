import MathProofs.OrderValueTighterRow
namespace OrderValueDyadic
def tightMargin (N M : ℤ) (b ka kx ky kz kp ku kv : IB) : ℤ :=
  let one : IB := ⟨S,S⟩
  let a := mul b ka
  let ba := mul b (add one (neg ka))
  let cb := add one (neg b)
  let ca := add one (neg a)
  let x := mul a kx
  let y := mul a ky
  let z := mul a kz
  let xs := mul a (add one (neg kx))
  let ys := maxZero (add b (neg y))
  let zs := maxZero (add b (neg z))
  let xr := mul ka kx
  let p := add x (mul kp (minBox (minBox xs cb) (mul xr cb)))
  let u := add y (mul ku (minBox (minBox ys ca) (mul ky ca)))
  let v := add z (mul kv (minBox (minBox zs ba) (mul kz ba)))
  let j₁ := tighterRow a p one b u v xs cb xr kp
  let j₂ := tighterRow b u one a p z ys ca ky ku
  let j₃ := tighterRow one v b a x y zs ba kz kv
  M * (j₁.2+j₂.2+j₃.2) - N * (j₁.1+j₂.1+j₃.1)

def tightChecks (n m : ℤ) (b : Region) : Cert → Bool
  | .leaf => decide (0 ≤ tightMargin n m (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7))
  | .branch i l r => tightChecks n m (cutBox b i).1 l && tightChecks n m (cutBox b i).2 r

end OrderValueDyadic
