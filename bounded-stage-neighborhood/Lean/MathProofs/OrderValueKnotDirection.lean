import MathProofs.OrderValueFiniteDirection
import MathProofs.OrderValueClusterDecomposition
namespace OrderValue
open Finset
noncomputable section

structure KnotBundle (n:ℕ) where
  w:Fin 3→Fin n→ℝ
  x:Fin 3→Fin n→ℝ
  z:Fin 3→ℝ

structure KnotLabels (n:ℕ) where
  A:Fin n→Option (Fin 1)
  B:Fin n→Option (Fin 2)
  C:Fin n→Option (Fin 1)

def knotBundleStage {n:ℕ}(X:KnotBundle n)(i:Fin 3)(t:ℝ):ℝ:=
  X.z i+∑ j,X.w i j*max (X.x i j) t

def knotDirection {n:ℕ}(X:KnotBundle n)(L:KnotLabels n)(s e:ℝ):FDirection n:=
  fun k=>match k with
  | .inl (i,j) => (![normalWeight (X.w 0) L.A 0,
    normalWeight (X.w 1) L.B 0,normalWeight (X.w 1) L.B 1,normalWeight (X.w 2) L.C 0,
    normalShift (X.x 0) L.A (fun _=>0) e 0,
    normalShift (X.x 1) L.B ![jLo s,jHi s] e 0,
    normalShift (X.x 1) L.B ![jLo s,jHi s] e 1,
    normalShift (X.x 2) L.C (fun _=>1) e 0,
    offRate (X.w 0) L.A e,offRate (X.w 1) L.B e,offRate (X.w 2) L.C e,
    X.x 0,X.x 1,X.x 2]:Fin 14→Fin n→ℝ) i j
  | .inr i=>(![(X.z 0-jLo s)/e,
     (labelledMass (X.w 1) L.B 1/(labelledMass (X.w 1) L.B 0+labelledMass (X.w 1) L.B 1)-jQ s)/e,
     X.z 1/e,X.z 2/e]:Fin 4→ℝ) i

structure KnotGood {n:ℕ}(X:KnotBundle n)(L:KnotLabels n)(s K e M:ℝ):Prop where
  wp:∀ i j,0≤X.w i j
  wm:∀ i,∑ j,X.w i j=1
  xp:∀ i j,0≤X.x i j
  xK:∀ i j,X.x i j≤K
  zp:∀ i,0≤X.z i
  massA:|labelledMass (X.w 0) L.A 0-1|≤M*e
  massBL:|labelledMass (X.w 1) L.B 0-(1-jQ s)|≤M*e
  massBH:|labelledMass (X.w 1) L.B 1-jQ s|≤M*e
  massC:|labelledMass (X.w 2) L.C 0-1|≤M*e
  shiftA:∀ j,L.A j=some 0→|X.x 0 j|≤M*e
  shiftBL:∀ j,L.B j=some 0→|X.x 1 j-jLo s|≤M*e
  shiftBH:∀ j,L.B j=some 1→|X.x 1 j-jHi s|≤M*e
  shiftC:∀ j,L.C j=some 0→|X.x 2 j-1|≤M*e
  ghostA:|X.z 0-jLo s|≤M*e
  ghostB:|X.z 1|≤M*e
  ghostC:|X.z 2|≤M*e
  posA:0<labelledMass (X.w 0) L.A 0
  posBL:0<labelledMass (X.w 1) L.B 0
  posBH:0<labelledMass (X.w 1) L.B 1
  posC:0<labelledMass (X.w 2) L.C 0
  sumB:1/2≤labelledMass (X.w 1) L.B 0+labelledMass (X.w 1) L.B 1

theorem knot_direction_valid {n:ℕ}(X:KnotBundle n)(L:KnotLabels n)(s K e M:ℝ)(ep:0<e)
    (h:KnotGood X L s K e M):DirectionValid (knotDirection X L s e) K:=by
  obtain ⟨PA,MA⟩:=normalWeight_properties (X.w 0) L.A 0 (h.wp 0) h.posA
  obtain ⟨PL,ML⟩:=normalWeight_properties (X.w 1) L.B 0 (h.wp 1) h.posBL
  obtain ⟨PH,MH⟩:=normalWeight_properties (X.w 1) L.B 1 (h.wp 1) h.posBH
  obtain ⟨PC,MC⟩:=normalWeight_properties (X.w 2) L.C 0 (h.wp 2) h.posC
  obtain ⟨OA,_⟩:=offRate_properties (X.w 0) L.A e ep (h.wp 0)
  obtain ⟨OB,_⟩:=offRate_properties (X.w 1) L.B e ep (h.wp 1)
  obtain ⟨OC,_⟩:=offRate_properties (X.w 2) L.C e ep (h.wp 2)
  constructor
  · intro i j
    fin_cases i
    · exact PA j
    · exact PL j
    · exact PH j
    · exact PC j
  · intro i
    fin_cases i
    · exact MA
    · exact ML
    · exact MH
    · exact MC
  · intro j
    change 0≤normalShift (X.x 0) L.A (fun _=>0) e 0 j
    unfold normalShift
    split_ifs
    · exact div_nonneg (by simpa using h.xp 0 j) ep.le
    · norm_num
  · intro i j
    fin_cases i
    · exact OA j
    · exact OB j
    · exact OC j
  · intro i j
    fin_cases i
    · exact h.xp 0 j
    · exact h.xp 1 j
    · exact h.xp 2 j
  · intro i j
    fin_cases i
    · exact h.xK 0 j
    · exact h.xK 1 j
    · exact h.xK 2 j
  · exact div_nonneg (h.zp 1) ep.le
  · exact div_nonneg (h.zp 2) ep.le

theorem knot_direction_stage_exact {n:ℕ}(X:KnotBundle n)(L:KnotLabels n)(s K e M:ℝ)(ep:0<e)
    (h:KnotGood X L s K e M)(t:ℝ):
    knotBundleStage X 0 t=compactA s (knotDirection X L s e) e t ∧
    knotBundleStage X 1 t=compactB s (knotDirection X L s e) e t ∧
    knotBundleStage X 2 t=compactC (knotDirection X L s e) e t:=by
  have E0:=labelled_single_formula (X.w 0) (X.x 0) L.A 0 e t ep (h.wm 0) h.posA
  have E1:=labelled_double_formula (X.w 1) (X.x 1) L.B (jLo s) (jHi s) e t (jQ s) ep (h.wm 1) h.posBL h.posBH
  have E2:=labelled_single_formula (X.w 2) (X.x 2) L.C 1 e t ep (h.wm 2) h.posC
  have aEq:jLo s+e*dDa (knotDirection X L s e)=X.z 0:=by
    change jLo s+e*((X.z 0-jLo s)/e)=X.z 0
    field_simp
    <;> ring
  have qEq:jQ s+e*dDq (knotDirection X L s e)=labelledMass (X.w 1) L.B 1/(labelledMass (X.w 1) L.B 0+labelledMass (X.w 1) L.B 1):=by
    change jQ s+e*((labelledMass (X.w 1) L.B 1/(labelledMass (X.w 1) L.B 0+labelledMass (X.w 1) L.B 1)-jQ s)/e)=_
    field_simp
    <;> ring
  have bEq:e*dZB (knotDirection X L s e)=X.z 1:=by change e*(X.z 1/e)=X.z 1;field_simp
  have cEq:e*dZC (knotDirection X L s e)=X.z 2:=by change e*(X.z 2/e)=X.z 2;field_simp
  have L0:dLam (knotDirection X L s e) 0=∑ j,offRate (X.w 0) L.A e j:=rfl
  have L1:dLam (knotDirection X L s e) 1=∑ j,offRate (X.w 1) L.B e j:=rfl
  have L2:dLam (knotDirection X L s e) 2=∑ j,offRate (X.w 2) L.C e j:=rfl
  have S0:dShift (knotDirection X L s e) 0 0 e t=shiftedFinite (normalWeight (X.w 0) L.A 0) (normalShift (X.x 0) L.A (fun _=>0) e 0) 0 e t:=rfl
  have S1:dShift (knotDirection X L s e) 1 (jLo s) e t=shiftedFinite (normalWeight (X.w 1) L.B 0) (normalShift (X.x 1) L.B ![jLo s,jHi s] e 0) (jLo s) e t:=rfl
  have S2:dShift (knotDirection X L s e) 2 (jHi s) e t=shiftedFinite (normalWeight (X.w 1) L.B 1) (normalShift (X.x 1) L.B ![jLo s,jHi s] e 1) (jHi s) e t:=rfl
  have S3:dShift (knotDirection X L s e) 3 1 e t=shiftedFinite (normalWeight (X.w 2) L.C 0) (normalShift (X.x 2) L.C (fun _=>1) e 0) 1 e t:=rfl
  have O0:dOff (knotDirection X L s e) 0 t=∑ j,offRate (X.w 0) L.A e j*max (X.x 0 j) t:=rfl
  have O1:dOff (knotDirection X L s e) 1 t=∑ j,offRate (X.w 1) L.B e j*max (X.x 1 j) t:=rfl
  have O2:dOff (knotDirection X L s e) 2 t=∑ j,offRate (X.w 2) L.C e j*max (X.x 2 j) t:=rfl
  refine ⟨?_,?_,?_⟩
  · unfold knotBundleStage compactA
    rw [aEq,E0,L0,S0,O0]
    ring
  · unfold knotBundleStage compactB
    rw [qEq,bEq,E1,L1,S1,S2,O1]
    ring
  · unfold knotBundleStage compactC
    rw [cEq,E2,L2,S3,O2]
    ring

#print axioms knot_direction_valid
#print axioms knot_direction_stage_exact
end
end OrderValue
