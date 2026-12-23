import MathProofs.OrderValueSharpGlobal.Core.HybridPolicy
namespace SharpIntervals
open OrderValue OrderValueDyadic OrderValueBox
noncomputable section


/-- A proof interface for any sound row enclosure, independent of how the
numerical certificate was computed. -/
def RowCertified (raw : Raw) : Prop :=
  let b := raw.b
  let ka := raw.ka
  let kx := raw.kx
  let ky := raw.ky
  let kz := raw.kz
  let kp := raw.kp
  let ku := raw.ku
  let kv := raw.kv
  ∀ {q1 q2 q3 r1 r2 r3 J1 J2 J3 H1 H2 H3 H R : ℝ},
    H1+H2+H3=3*H → 12*(R-H)≤J1+J2+J3 →
    let a := b*ka
    let ba := b*(1-ka)
    let cb := 1-b
    let ca := 1-a
    let x := a*kx
    let y := a*ky
    let z := a*kz
    let xs := a*(1-kx)
    let ys := max 0 (b-y)
    let zs := max 0 (b-z)
    let xr := ka*kx
    let p := x+kp*min (min xs cb) (xr*cb)
    let u := y+ku*min (min ys ca) (ky*ca)
    let v := z+kv*min (min zs ba) (kz*ba)
    RowHyp a p 1 b u v xs cb xr kp q1 r1 J1 H1 →
    RowHyp b u 1 a p z ys ca ky ku q2 r2 J2 H2 →
    RowHyp 1 v b a x y zs ba kz kv q3 r3 J3 H3 →
    12*(R-H)-((1769950275:ℝ)/10000000000)*(3*H)≤0
def FlexibleCovered (r : Raw) : Prop := GeneralCovered r ∨ RowCertified r
def FlexibleCoverBox (R : Region) : Prop := ∀ r : Raw, In R (rawPoint r) → FlexibleCovered r

theorem general_to_flexible {R : Region} (h : GeneralCoverBox R) : FlexibleCoverBox R :=
  fun r hr => Or.inl (h r hr)

theorem hybrid_to_flexible {R : Region} (h : HybridCoverBox R) : FlexibleCoverBox R := by
  intro r hr
  rcases h r hr with H | ⟨C,M,I,K⟩
  · exact Or.inl H
  · apply Or.inr
    dsimp only [RowCertified]
    intro q1 q2 q3 r1 r2 r3 J1 J2 J3 H1 H2 H3 H R hH hJ
    exact hybridCheck_row_bound I.b I.ka I.kx I.ky I.kz I.kp I.ku I.kv K hH hJ
#print axioms hybrid_to_flexible

theorem flexible_join {R : Region} {i : Fin 8}
    (L : FlexibleCoverBox (cutBox R i).1) (H : FlexibleCoverBox (cutBox R i).2) : FlexibleCoverBox R := by
  intro r hr
  rcases half_cover hr i with left | right
  · exact L r left
  · exact H r right

theorem flexible_cover_to_unit (h : FlexibleCoverBox unit) : ∀ r : Raw, RawUnit r → FlexibleCovered r := by
  intro r hu
  apply h r
  intro i
  have hOne : (scaled S : ℝ) = 1 := by norm_num [scaled,S]
  have U (x : ℝ) (hx : x ∈ Set.Icc 0 1) : DH ⟨0,S⟩ x := by
    simpa only [DH,OrderValueBox.Holds,realBox,scaled_zero,Rat.cast_zero,hOne] using hx
  fin_cases i
  · exact U _ hu.b
  · exact U _ hu.ka
  · exact U _ hu.kx
  · exact U _ hu.ky
  · exact U _ hu.kz
  · exact U _ hu.kp
  · exact U _ hu.ku
  · exact U _ hu.kv

#print axioms general_to_flexible
#print axioms flexible_cover_to_unit
end
end SharpIntervals
