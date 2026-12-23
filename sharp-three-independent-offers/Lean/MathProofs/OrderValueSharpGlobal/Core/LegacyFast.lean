import MathProofs.OrderValueSharpGlobal.Core.FullFastPacked
namespace OrderValueDyadic

/-- The common nonnegative case needs only the two extreme products. The
fallback also covers arbitrary endpoint pairs, including reversed intervals. -/
def legacyMul (a b : IB) : IB :=
  if 0 ≤ a.lo && a.lo ≤ a.hi && 0 ≤ b.lo && b.lo ≤ b.hi then
    ⟨(a.lo*b.lo)/S,OrderValueDyadic.up (a.hi*b.hi) S⟩
  else mul a b

theorem legacyMul_eq (a b : IB) : legacyMul a b = mul a b := by
  unfold legacyMul
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨a0,aa⟩,b0⟩,bb⟩ := h
    have ah := a0.trans aa
    have bh := b0.trans bb
    have l₁ := mul_le_mul_of_nonneg_left bb a0
    have l₂ := mul_le_mul_of_nonneg_right aa b0
    have l₃ := mul_le_mul_of_nonneg_left bb ah
    have h₁ := mul_le_mul_of_nonneg_right aa bh
    simp only [mul,min_eq_left l₁,min_eq_left l₃,min_eq_left l₂,
      max_eq_right l₁,max_eq_right l₃,max_eq_right h₁]
  · rfl

#print axioms legacyMul_eq
def legacyHalf (a : IB) : IB :=
  if a.lo ≤ a.hi then ⟨a.lo/2,OrderValueDyadic.up a.hi 2⟩ else mul a ⟨S/2,S/2⟩

theorem legacyHalf_eq (a : IB) : legacyHalf a = mul a ⟨S/2,S/2⟩ := by
  unfold legacyHalf
  split
  · rename_i h
    have r : (⟨S/2,S/2⟩ : IB) = ⟨549755813888,549755813888⟩ := rfl
    rw [r]
    unfold mul
    dsimp only
    have H := mul_le_mul_of_nonneg_right h (by decide : (0 : ℤ) ≤ 549755813888)
    rw [min_self,min_self,min_eq_left H,max_self,max_self,max_eq_right H]
    have E : S = 549755813888*2 := rfl
    rw [E]
    congr 1
    · rw [Int.mul_comm a.lo]
      exact (Int.mul_ediv_mul_of_pos a.lo 2 (by decide)).symm
    · unfold OrderValueDyadic.up
      rw [Int.mul_comm a.hi,←Int.mul_neg]
      rw [Int.mul_ediv_mul_of_pos _ _ (by decide : (0 : ℤ) < 549755813888)]
  · rfl

#print axioms legacyHalf_eq

end OrderValueDyadic


namespace OrderValueDyadic
def tightRowCore (μ cap lvl mean w z space gap rat k : IB) : ℤ × ℤ :=
  let c := cappedRatioHigh space.hi gap.lo
  let U := (mul k (minBox rat ⟨c,c⟩)).hi
  let δ := maxZero (add mean (neg (mul (add w z) ⟨S/2,S/2⟩)))
  let E := maxZero (add μ (neg cap))
  let midpoint := add lvl δ
  let width := min (max (-(add w (neg z)).lo) (add w (neg z)).hi) mean.hi
  let gain := up (width * min U (cappedRatioHigh E.hi δ.lo)) S
  let stop := max midpoint.lo (max μ.lo (midpoint.lo + max 0 (E.lo-up (δ.hi*U) S)))
  (min gain (tighterJ μ cap mean w z), max stop (lvl.lo + E.lo + δ.lo * max 0 (S-U) / S))

theorem tightRowCore_eq (μ cap lvl mean w z space gap rat k : IB) :
    tightRowCore μ cap lvl mean w z space gap rat k = tighterRow μ cap lvl mean w z space gap rat k := rfl

def tightRowFast (μ cap lvl mean w z space gap rat k : IB) : ℤ × ℤ :=
  let c := cappedRatioHigh space.hi gap.lo
  let U := (legacyMul k (minBox rat ⟨c,c⟩)).hi
  let δ := maxZero (add mean (neg (legacyHalf (add w z))))
  let E := maxZero (add μ (neg cap))
  let midpoint := add lvl δ
  let width := min (max (-(add w (neg z)).lo) (add w (neg z)).hi) mean.hi
  let gain := up (width * min U (cappedRatioHigh E.hi δ.lo)) S
  let stop := max midpoint.lo (max μ.lo (midpoint.lo + max 0 (E.lo-up (δ.hi*U) S)))
  (min gain (tighterJ μ cap mean w z), max stop (lvl.lo + E.lo + δ.lo * max 0 (S-U) / S))

theorem tightRowFast_eq (μ cap lvl mean w z space gap rat k : IB) :
    tightRowFast μ cap lvl mean w z space gap rat k = tighterRow μ cap lvl mean w z space gap rat k := by
  rw [←tightRowCore_eq]
  simp only [tightRowFast,tightRowCore,legacyMul_eq,legacyHalf_eq]
def legacyMargin (N M : ℤ) (b ka kx ky kz kp ku kv : IB) : ℤ :=
  let one : IB := ⟨S,S⟩
  let a := legacyMul b ka
  let ba := legacyMul b (add one (neg ka))
  let cb := add one (neg b)
  let ca := add one (neg a)
  let x := legacyMul a kx
  let y := legacyMul a ky
  let z := legacyMul a kz
  let xs := legacyMul a (add one (neg kx))
  let ys := maxZero (add b (neg y))
  let zs := maxZero (add b (neg z))
  let xr := legacyMul ka kx
  let p := add x (legacyMul kp (minBox (minBox xs cb) (legacyMul xr cb)))
  let u := add y (legacyMul ku (minBox (minBox ys ca) (legacyMul ky ca)))
  let v := add z (legacyMul kv (minBox (minBox zs ba) (legacyMul kz ba)))
  let j₁ := tightRowFast a p one b u v xs cb xr kp
  let j₂ := tightRowFast b u one a p z ys ca ky ku
  let j₃ := tightRowFast one v b a x y zs ba kz kv
  M * (j₁.2+j₂.2+j₃.2) - N * (j₁.1+j₂.1+j₃.1)

theorem legacyMargin_eq (N M : ℤ) (b ka kx ky kz kp ku kv : IB) :
    legacyMargin N M b ka kx ky kz kp ku kv = tightMargin N M b ka kx ky kz kp ku kv := by
  simp only [legacyMargin,tightMargin,legacyMul_eq,tightRowFast_eq]

#print axioms legacyMargin_eq
end OrderValueDyadic

namespace SharpIntervals
open OrderValueDyadic
def fasterChecks (R : Region) : DualCert → Bool
  | .old => decide (0 ≤ legacyMargin 10000000000 1769950275 (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) (R 6) (R 7))
  | .stronger => strongLeafFast (capsSharp R)
  | .analytic => analyticLeaf (capsSharp R)
  | .dual => dualLeafFast (capsSharp R)
  | .split i l r => fasterChecks (cutBox R i).1 l && fasterChecks (cutBox R i).2 r

theorem fasterChecks_eq (R : Region) (t : DualCert) : fasterChecks R t = dualChecks R t := by
  induction t generalizing R <;> simp_all only [fasterChecks, dualChecks, dualLeafFast_eq,strongLeafFast_eq, legacyMargin_eq]

def packedFaster (R : Region) (s : String) : Bool :=
  match scan 65 s.toList with
  | some (t,[]) => fasterChecks R t
  | _ => false

theorem packedFaster_cover {R : Region} {s : String} (h : packedFaster R s = true) : DualCoverBox R := by
  apply packedChecks_cover (s:=s)
  simpa only [packedFaster,packedChecks,fasterChecks_eq] using h

#print axioms packedFaster_cover
end SharpIntervals
