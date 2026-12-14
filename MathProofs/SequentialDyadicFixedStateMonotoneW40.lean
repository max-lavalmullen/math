import MathProofs.SequentialFixedStateMonotoneW40
import MathProofs.SequentialDyadicFixedStateCurvatureW39

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1800000

def dyadicNormWeightW40 (K V : DyadicBox) : Option DyadicBox :=
  let kv := K.mul V
  let vv := V.squareBox
  let D := (kv.add vv).add (integer 1)
  let D3 := D.squareBox.mul D
  if D3.lo ≤ 0 then none else
    let Q := ((K.mul vv).add K).add ((integer 4).mul V)
    let P := (V.mul (kv.add (integer 2))).mul Q
    some (P.divPos D3)

theorem dyadicNormWeight_sound_w40 {K V F : DyadicBox} {k v : ℝ}
    (hk : K.Holds k) (hv : V.Holds v) (h : dyadicNormWeightW40 K V = some F) :
    F.Holds (fixedNormWeightW40 k v) := by
  unfold dyadicNormWeightW40 at h
  dsimp only at h
  split at h
  · contradiction
  rename_i hD
  rw [←Option.some.inj h]
  have hkv := holds_mul hk hv
  have hvv := holds_squareBox hv
  have hD' := holds_add (holds_add hkv hvv) (holds_integer 1)
  have hD3 := holds_mul (holds_squareBox hD') hD'
  have hQ := holds_add (holds_add (holds_mul hk hvv) hk) (holds_mul (holds_integer 4) hv)
  have hN := holds_mul (holds_mul hv (holds_add hkv (holds_integer 2))) hQ
  have HH := holds_divPos hN hD3 (lt_of_not_ge hD)
  unfold fixedNormWeightW40
  convert HH using 1 <;> push_cast <;> ring

def dyadicNormPrimeW40 (K V : DyadicBox) : DyadicBox :=
  let k2 := K.squareBox
  let k3 := k2.mul K
  let m1 := (((integer (-2)).mul k2).mul V).add (k3.sub ((integer 18).mul K))
  let m2 := (m1.mul V).sub (integer 32)
  let m3 := (m2.mul V).sub k3
  let m4 := (m3.mul V).add ((integer 16).sub ((integer 2).mul k2))
  (m4.mul V).add ((integer 2).mul K)

theorem dyadicNormPrime_sound_w40 {K V : DyadicBox} {k v : ℝ}
    (hk : K.Holds k) (hv : V.Holds v) :
    (dyadicNormPrimeW40 K V).Holds (fixedNormPrimeNumeratorW40 k v) := by
  have h2 := holds_squareBox hk
  have h3 := holds_mul h2 hk
  have h1 := holds_add (holds_mul (holds_mul (holds_integer (-2)) h2) hv)
    (holds_sub h3 (holds_mul (holds_integer 18) hk))
  have h2' := holds_sub (holds_mul h1 hv) (holds_integer 32)
  have h3' := holds_sub (holds_mul h2' hv) h3
  have h4' := holds_add (holds_mul h3' hv) (holds_sub (holds_integer 16) (holds_mul (holds_integer 2) h2))
  have h := holds_add (holds_mul h4' hv) (holds_mul (holds_integer 2) hk)
  unfold fixedNormPrimeNumeratorW40
  convert h using 1 <;> push_cast <;> ring

private theorem lower_nonneg_w40 {D : DyadicBox} (h : 0 ≤ D.lo) : 0 ≤ D.lower :=
  div_nonneg (by exact_mod_cast h) scaleR_pos.le

private theorem upper_nonpos_w40 {D : DyadicBox} (h : D.hi ≤ 0) : D.upper ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) scaleR_pos.le

def dyadicTightNormW40 (K V : DyadicBox) : Option DyadicBox :=
  if V.lo < 0 then dyadicNormWeightW40 K V else
    let N := dyadicNormPrimeW40 K V
    if 0 ≤ N.lo then do
      let L ← dyadicNormWeightW40 K (point V.lo)
      let R ← dyadicNormWeightW40 K (point V.hi)
      some ⟨L.lo,R.hi⟩
    else if N.hi ≤ 0 then do
      let L ← dyadicNormWeightW40 K (point V.hi)
      let R ← dyadicNormWeightW40 K (point V.lo)
      some ⟨L.lo,R.hi⟩
    else dyadicNormWeightW40 K V

theorem dyadicTightNorm_sound_w40 {K V F : DyadicBox} {k v : ℝ}
    (hK : K.Holds k) (hV : V.Holds v) (hk : 0 ≤ k)
    (h : dyadicTightNormW40 K V = some F) :
    F.Holds (fixedNormWeightW40 k v) := by
  unfold dyadicTightNormW40 at h
  split at h
  · exact dyadicNormWeight_sound_w40 hK hV h
  rename_i hvl
  let N := dyadicNormPrimeW40 K V
  have hvL := lower_nonneg_w40 (le_of_not_gt hvl)
  have hvLR := hV.1.trans hV.2
  have hvMem : v ∈ Icc V.lower V.upper := ⟨hV.1,hV.2⟩
  have hmemL : V.lower ∈ Icc V.lower V.upper := ⟨le_rfl,hvLR⟩
  have hmemR : V.upper ∈ Icc V.lower V.upper := ⟨hvLR,le_rfl⟩
  dsimp only at h
  split at h
  · rename_i hn
    have hn' : 0 ≤ N.lo := hn
    have hm := fixedNorm_monotone_w40 hk hvL (fun x hx ↦
      (lower_nonneg_w40 hn').trans (dyadicNormPrime_sound_w40 hK hx).1)
    cases hL : dyadicNormWeightW40 K (point V.lo) with
    | none => simp [hL] at h
    | some L =>
      cases hR : dyadicNormWeightW40 K (point V.hi) with
      | none => simp [hL,hR] at h
      | some R =>
        simp only [hL,hR,Option.bind_some] at h
        rw [←Option.some.inj h]
        exact ⟨(dyadicNormWeight_sound_w40 hK (holds_point V.lo) hL).1.trans
             (hm hmemL hvMem hV.1),
          (hm hvMem hmemR hV.2).trans (dyadicNormWeight_sound_w40 hK (holds_point V.hi) hR).2⟩
  split at h
  · rename_i hn
    have hn' : N.hi ≤ 0 := hn
    have hm := fixedNorm_antitone_w40 hk hvL (fun x hx ↦
      (dyadicNormPrime_sound_w40 hK hx).2.trans (upper_nonpos_w40 hn'))
    cases hL : dyadicNormWeightW40 K (point V.hi) with
    | none => simp [hL] at h
    | some L =>
      cases hR : dyadicNormWeightW40 K (point V.lo) with
      | none => simp [hL,hR] at h
      | some R =>
        simp only [hL,hR,Option.bind_some] at h
        rw [←Option.some.inj h]
        exact ⟨(dyadicNormWeight_sound_w40 hK (holds_point V.hi) hL).1.trans
             (hm hvMem hmemR hV.2),
          (hm hmemL hvMem hV.1).trans (dyadicNormWeight_sound_w40 hK (holds_point V.lo) hR).2⟩
  · exact dyadicNormWeight_sound_w40 hK hV h

#print axioms dyadicTightNorm_sound_w40
end MathProofs.SequentialRobustLearning
