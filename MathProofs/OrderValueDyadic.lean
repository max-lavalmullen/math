import Mathlib.Tactic

namespace OrderValueDyadic
def S : ℤ := 1099511627776

def up (n d : ℤ) : ℤ := -((-n)/d)

lemma floor_bounds (x d : ℤ) (hd : 0<d) : (x/d)*d ≤ x ∧ x < (x/d+1)*d :=
  ⟨Int.ediv_mul_le _ hd.ne', Int.lt_ediv_add_one_mul_self _ hd⟩

lemma up_bounds (x d : ℤ) (hd : 0<d) : x≤up x d*d ∧ (up x d-1)*d<x := by
  have h := floor_bounds (-x) d hd
  unfold up
  constructor <;> nlinarith only [h.1,h.2]

structure IB where
  lo : ℤ
  hi : ℤ

def add (a b : IB) : IB := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : IB) : IB := ⟨-a.hi,-a.lo⟩
def minBox (a b : IB) : IB := ⟨min a.lo b.lo,min a.hi b.hi⟩
def maxZero (a : IB) : IB := ⟨max 0 a.lo,max 0 a.hi⟩
def mul (a b : IB) : IB :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)) / S,
    up (max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))) S⟩
def cappedRatioHigh (n d : ℤ) : ℤ :=
  if 0<d then min S (up (n*S) d) else S

def upperRow (μ cap level lowerMean w z capspace gap rat k : IB) : ℤ × ℤ :=
  let s := cappedRatioHigh capspace.hi gap.lo
  let supSlope := (mul k (minBox rat ⟨s,s⟩)).hi
  let δ := maxZero (add lowerMean (neg (mul (add w z) ⟨S/2,S/2⟩)))
  let midpoint := add level δ
  let excess := maxZero (add μ (neg cap))
  let width := min (max (-(add w (neg z)).lo) (add w (neg z)).hi) lowerMean.hi
  let j := up (width * min supSlope (cappedRatioHigh excess.hi δ.lo)) S
  let h := max midpoint.lo (max μ.lo (midpoint.lo + max 0 (excess.lo-up (δ.hi*supSlope) S)))
  (j,h)

def margin (N M : ℤ) (b ka kx ky kz kp ku kv : IB) : ℤ :=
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
  let j₁ := upperRow a p one b u v xs cb xr kp
  let j₂ := upperRow b u one a p z ys ca ky ku
  let j₃ := upperRow one v b a x y zs ba kz kv
  M * (j₁.2+j₂.2+j₃.2) - N * (j₁.1+j₂.1+j₃.1)

abbrev Region := Fin 8 → IB
inductive Cert
  | leaf
  | branch (axis : Fin 8) (left right : Cert)

def cutBox (r : Region) (i : Fin 8) : Region × Region :=
  let box := r i
  let m := (box.lo+box.hi)/2
  (Function.update r i ⟨box.lo,m⟩, Function.update r i ⟨m,box.hi⟩)

def checks (n m : ℤ) (b : Region) : Cert → Bool
  | .leaf => decide (0 ≤ margin n m (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7))
  | .branch i l r => checks n m (cutBox b i).1 l && checks n m (cutBox b i).2 r

#print axioms floor_bounds
#print axioms up_bounds
end OrderValueDyadic
