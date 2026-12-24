import MathProofs.OrderValueMovingBase
import MathProofs.OrderValueKnotDirectionBound
namespace OrderValue
open Finset
noncomputable section

def movingCompactA {n:ℕ}(a:ℝ)(D:FDirection n)(e t:ℝ):ℝ:=
  a+e*dDa D+(1-e*dLam D 0)*dShift D 0 0 e t+e*dOff D 0 t

def movingCompactB {n:ℕ}(a:ℝ)(D:FDirection n)(e t:ℝ):ℝ:=
  (1-e*dLam D 1)*((1-(movingQ a+e*dDq D))*dShift D 1 a e t+
    (movingQ a+e*dDq D)*dShift D 2 (movingHi a) e t)+e*dOff D 1 t+e*dZB D
def movingKnotDirection {n:ℕ}(X:KnotBundle n)(L:KnotLabels n)(s e:ℝ):FDirection n:=
  fun k=>match k with
  | .inl (i,j) => (![normalWeight (X.w 0) L.A 0,
    normalWeight (X.w 1) L.B 0,normalWeight (X.w 1) L.B 1,normalWeight (X.w 2) L.C 0,
    normalShift (X.x 0) L.A (fun _=>0) e 0,
    normalShift (X.x 1) L.B ![s,movingHi s] e 0,
    normalShift (X.x 1) L.B ![s,movingHi s] e 1,
    normalShift (X.x 2) L.C (fun _=>1) e 0,
    offRate (X.w 0) L.A e,offRate (X.w 1) L.B e,offRate (X.w 2) L.C e,
    X.x 0,X.x 1,X.x 2]:Fin 14→Fin n→ℝ) i j
  | .inr i=>(![(X.z 0-s)/e,
     (labelledMass (X.w 1) L.B 1/(labelledMass (X.w 1) L.B 0+labelledMass (X.w 1) L.B 1)-movingQ s)/e,
     X.z 1/e,X.z 2/e]:Fin 4→ℝ) i

structure MovingKnotGood {n:ℕ}(X:KnotBundle n)(L:KnotLabels n)(s K e M:ℝ):Prop where
  wp:∀ i j,0≤X.w i j
  wm:∀ i,∑ j,X.w i j=1
  xp:∀ i j,0≤X.x i j
  xK:∀ i j,X.x i j≤K
  zp:∀ i,0≤X.z i
  massA:|labelledMass (X.w 0) L.A 0-1|≤M*e
  massBL:|labelledMass (X.w 1) L.B 0-(1-movingQ s)|≤M*e
  massBH:|labelledMass (X.w 1) L.B 1-movingQ s|≤M*e
  massC:|labelledMass (X.w 2) L.C 0-1|≤M*e
  shiftA:∀ j,L.A j=some 0→|X.x 0 j|≤M*e
  shiftBL:∀ j,L.B j=some 0→|X.x 1 j-s|≤M*e
  shiftBH:∀ j,L.B j=some 1→|X.x 1 j-movingHi s|≤M*e
  shiftC:∀ j,L.C j=some 0→|X.x 2 j-1|≤M*e
  ghostA:|X.z 0-s|≤M*e
  ghostB:|X.z 1|≤M*e
  ghostC:|X.z 2|≤M*e
  posA:0<labelledMass (X.w 0) L.A 0
  posBL:0<labelledMass (X.w 1) L.B 0
  posBH:0<labelledMass (X.w 1) L.B 1
  posC:0<labelledMass (X.w 2) L.C 0
  sumB:1/2≤labelledMass (X.w 1) L.B 0+labelledMass (X.w 1) L.B 1

theorem moving_knot_direction_valid {n:ℕ}(X:KnotBundle n)(L:KnotLabels n)(s K e M:ℝ)(ep:0<e)
    (h:MovingKnotGood X L s K e M):DirectionValid (movingKnotDirection X L s e) K:=by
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

theorem moving_knot_direction_stage_exact {n:ℕ}(X:KnotBundle n)(L:KnotLabels n)(s K e M:ℝ)(ep:0<e)
    (h:MovingKnotGood X L s K e M)(t:ℝ):
    knotBundleStage X 0 t=movingCompactA s (movingKnotDirection X L s e) e t ∧
    knotBundleStage X 1 t=movingCompactB s (movingKnotDirection X L s e) e t ∧
    knotBundleStage X 2 t=compactC (movingKnotDirection X L s e) e t:=by
  have E0:=labelled_single_formula (X.w 0) (X.x 0) L.A 0 e t ep (h.wm 0) h.posA
  have E1:=labelled_double_formula (X.w 1) (X.x 1) L.B (s) (movingHi s) e t (movingQ s) ep (h.wm 1) h.posBL h.posBH
  have E2:=labelled_single_formula (X.w 2) (X.x 2) L.C 1 e t ep (h.wm 2) h.posC
  have aEq:s+e*dDa (movingKnotDirection X L s e)=X.z 0:=by
    change s+e*((X.z 0-s)/e)=X.z 0
    field_simp
    <;> ring
  have qEq:movingQ s+e*dDq (movingKnotDirection X L s e)=labelledMass (X.w 1) L.B 1/(labelledMass (X.w 1) L.B 0+labelledMass (X.w 1) L.B 1):=by
    change movingQ s+e*((labelledMass (X.w 1) L.B 1/(labelledMass (X.w 1) L.B 0+labelledMass (X.w 1) L.B 1)-movingQ s)/e)=_
    field_simp
    <;> ring
  have bEq:e*dZB (movingKnotDirection X L s e)=X.z 1:=by change e*(X.z 1/e)=X.z 1;field_simp
  have cEq:e*dZC (movingKnotDirection X L s e)=X.z 2:=by change e*(X.z 2/e)=X.z 2;field_simp
  have L0:dLam (movingKnotDirection X L s e) 0=∑ j,offRate (X.w 0) L.A e j:=rfl
  have L1:dLam (movingKnotDirection X L s e) 1=∑ j,offRate (X.w 1) L.B e j:=rfl
  have L2:dLam (movingKnotDirection X L s e) 2=∑ j,offRate (X.w 2) L.C e j:=rfl
  have S0:dShift (movingKnotDirection X L s e) 0 0 e t=shiftedFinite (normalWeight (X.w 0) L.A 0) (normalShift (X.x 0) L.A (fun _=>0) e 0) 0 e t:=rfl
  have S1:dShift (movingKnotDirection X L s e) 1 (s) e t=shiftedFinite (normalWeight (X.w 1) L.B 0) (normalShift (X.x 1) L.B ![s,movingHi s] e 0) (s) e t:=rfl
  have S2:dShift (movingKnotDirection X L s e) 2 (movingHi s) e t=shiftedFinite (normalWeight (X.w 1) L.B 1) (normalShift (X.x 1) L.B ![s,movingHi s] e 1) (movingHi s) e t:=rfl
  have S3:dShift (movingKnotDirection X L s e) 3 1 e t=shiftedFinite (normalWeight (X.w 2) L.C 0) (normalShift (X.x 2) L.C (fun _=>1) e 0) 1 e t:=rfl
  have O0:dOff (movingKnotDirection X L s e) 0 t=∑ j,offRate (X.w 0) L.A e j*max (X.x 0 j) t:=rfl
  have O1:dOff (movingKnotDirection X L s e) 1 t=∑ j,offRate (X.w 1) L.B e j*max (X.x 1 j) t:=rfl
  have O2:dOff (movingKnotDirection X L s e) 2 t=∑ j,offRate (X.w 2) L.C e j*max (X.x 2 j) t:=rfl
  refine ⟨?_,?_,?_⟩
  · unfold knotBundleStage movingCompactA
    rw [aEq,E0,L0,S0,O0]
    ring
  · unfold knotBundleStage movingCompactB
    rw [qEq,bEq,E1,L1,S1,S2,O1]
    ring
  · unfold knotBundleStage compactC
    rw [cEq,E2,L2,S3,O2]
    ring

theorem moving_knot_direction_coordinates {n:ℕ}(X:KnotBundle n)(L:KnotLabels n)(s K e M:ℝ)(ep:0<e)
    (Mp:0≤M)(Kp:0≤K)(q0:0≤movingQ s)(q1:movingQ s≤1)
    (h:MovingKnotGood X L s K e M):
    ∀ j,|movingKnotDirection X L s e j|≤1+K+6*M:=by
  have OA:offMass (X.w 0) L.A≤M*e:=by
    have H:=labelledMass_partition (X.w 0) L.A
    rw [Fin.sum_univ_one,h.wm] at H
    linarith only [H,(abs_le.mp h.massA).1]
  have OB:offMass (X.w 1) L.B≤2*M*e:=by
    have H:=labelledMass_partition (X.w 1) L.B
    rw [Fin.sum_univ_two,h.wm] at H
    linarith only [H,(abs_le.mp h.massBL).1,(abs_le.mp h.massBH).1]
  have OC:offMass (X.w 2) L.C≤M*e:=by
    have H:=labelledMass_partition (X.w 2) L.C
    rw [Fin.sum_univ_one,h.wm] at H
    linarith only [H,(abs_le.mp h.massC).1]
  have dq:=cluster_rate_bound (labelledMass (X.w 1) L.B 1) (movingQ s) (labelledMass (X.w 1) L.B 0)
    (labelledMass (X.w 1) L.B 0+labelledMass (X.w 1) L.B 1) e M ep Mp q0 q1 h.massBH h.massBL (by ring) h.sumB
  have R0:∀ j,|normalWeight (X.w 0) L.A 0 j|≤1:=normalWeight_abs_bound _ _ _ (h.wp 0) h.posA
  have R1:∀ j,|normalWeight (X.w 1) L.B 0 j|≤1:=normalWeight_abs_bound _ _ _ (h.wp 1) h.posBL
  have R2:∀ j,|normalWeight (X.w 1) L.B 1 j|≤1:=normalWeight_abs_bound _ _ _ (h.wp 1) h.posBH
  have R3:∀ j,|normalWeight (X.w 2) L.C 0 j|≤1:=normalWeight_abs_bound _ _ _ (h.wp 2) h.posC
  have S0:∀ j,|normalShift (X.x 0) L.A (fun _=>0) e 0 j|≤M:=
    normalShift_abs_bound _ _ _ e M ep Mp _ (by simpa using h.shiftA)
  have S1:∀ j,|normalShift (X.x 1) L.B ![s,movingHi s] e 0 j|≤M:=
    normalShift_abs_bound _ _ _ e M ep Mp _ h.shiftBL
  have S2:∀ j,|normalShift (X.x 1) L.B ![s,movingHi s] e 1 j|≤M:=
    normalShift_abs_bound _ _ _ e M ep Mp _ h.shiftBH
  have S3:∀ j,|normalShift (X.x 2) L.C (fun _=>1) e 0 j|≤M:=
    normalShift_abs_bound _ _ _ e M ep Mp _ h.shiftC
  have T0:∀ j,|offRate (X.w 0) L.A e j|≤M:=offRate_abs_bound _ _ _ _ ep (h.wp 0) OA
  have T1:∀ j,|offRate (X.w 1) L.B e j|≤2*M:=offRate_abs_bound _ _ _ _ ep (h.wp 1) OB
  have T2:∀ j,|offRate (X.w 2) L.C e j|≤M:=offRate_abs_bound _ _ _ _ ep (h.wp 2) OC
  have P (i:Fin 3)(j:Fin n):|X.x i j|≤K:=by rw [abs_of_nonneg (h.xp i j)];exact h.xK i j
  intro j
  rcases j with ⟨i,j⟩|i
  · fin_cases i
    · exact (R0 j).trans (by linarith)
    · exact (R1 j).trans (by linarith)
    · exact (R2 j).trans (by linarith)
    · exact (R3 j).trans (by linarith)
    · exact (S0 j).trans (by linarith)
    · exact (S1 j).trans (by linarith)
    · exact (S2 j).trans (by linarith)
    · exact (S3 j).trans (by linarith)
    · exact (T0 j).trans (by linarith)
    · exact (T1 j).trans (by linarith)
    · exact (T2 j).trans (by linarith)
    · exact (P 0 j).trans (by linarith)
    · exact (P 1 j).trans (by linarith)
    · exact (P 2 j).trans (by linarith)
  · fin_cases i
    · change |(X.z 0-s)/e|≤_
      rw [abs_div,abs_of_pos ep]
      exact ((div_le_iff₀ ep).mpr h.ghostA).trans (by linarith)
    · exact dq.trans (by linarith)
    · change |X.z 1/e|≤_
      rw [abs_div,abs_of_pos ep]
      exact ((div_le_iff₀ ep).mpr h.ghostB).trans (by linarith)
    · change |X.z 2/e|≤_
      rw [abs_div,abs_of_pos ep]
      exact ((div_le_iff₀ ep).mpr h.ghostC).trans (by linarith)


#print axioms moving_knot_direction_valid
#print axioms moving_knot_direction_stage_exact
#print axioms moving_knot_direction_coordinates
end
end OrderValue
