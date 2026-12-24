import MathProofs.OrderValueKnotDirection
namespace OrderValue
open Finset
noncomputable section

theorem normalWeight_abs_bound {n k:ℕ}(w:Fin n→ℝ)(L:Fin n→Option (Fin k))(i:Fin k)
    (wp:∀ j,0≤w j)(hp:0<labelledMass w L i)(j:Fin n):|normalWeight w L i j|≤1:=by
  obtain ⟨p,m⟩:=normalWeight_properties w L i wp hp
  rw [abs_of_nonneg (p j),←m]
  exact single_le_sum (fun k _=>p k) (mem_univ j)

theorem normalShift_abs_bound {n k:ℕ}(x:Fin n→ℝ)(L:Fin n→Option (Fin k))(c:Fin k→ℝ)
    (e M:ℝ)(ep:0<e)(Mp:0≤M)(i:Fin k)
    (H:∀ j,L j=some i→|x j-c i|≤M*e)(j:Fin n):|normalShift x L c e i j|≤M:=by
  unfold normalShift
  by_cases h:L j=some i
  · rw [if_pos h,abs_div,abs_of_pos ep]
    exact (div_le_iff₀ ep).mpr (H j h)
  · simp [h,Mp]

theorem offRate_abs_bound {n k:ℕ}(w:Fin n→ℝ)(L:Fin n→Option (Fin k))(e M:ℝ)(ep:0<e)
    (wp:∀ j,0≤w j)(h:offMass w L≤M*e)(j:Fin n):|offRate w L e j|≤M:=by
  obtain ⟨p,m⟩:=offRate_properties w L e ep wp
  rw [abs_of_nonneg (p j)]
  calc
    _≤∑ j,offRate w L e j:=single_le_sum (fun j _=>p j) (mem_univ _)
    _=offMass w L/e:=m
    _≤M:=(div_le_iff₀ ep).mpr h

/-- All direction coordinates of the labelled compactified knot model are
bounded by one fixed constant as soon as cluster errors are O(e). -/
theorem knot_direction_coordinates {n:ℕ}(X:KnotBundle n)(L:KnotLabels n)(s K e M:ℝ)(ep:0<e)
    (Mp:0≤M)(Kp:0≤K)(q0:0≤jQ s)(q1:jQ s≤1)
    (h:KnotGood X L s K e M):
    ∀ j,|knotDirection X L s e j|≤1+K+6*M:=by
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
  have dq:=cluster_rate_bound (labelledMass (X.w 1) L.B 1) (jQ s) (labelledMass (X.w 1) L.B 0)
    (labelledMass (X.w 1) L.B 0+labelledMass (X.w 1) L.B 1) e M ep Mp q0 q1 h.massBH h.massBL (by ring) h.sumB
  have R0:∀ j,|normalWeight (X.w 0) L.A 0 j|≤1:=normalWeight_abs_bound _ _ _ (h.wp 0) h.posA
  have R1:∀ j,|normalWeight (X.w 1) L.B 0 j|≤1:=normalWeight_abs_bound _ _ _ (h.wp 1) h.posBL
  have R2:∀ j,|normalWeight (X.w 1) L.B 1 j|≤1:=normalWeight_abs_bound _ _ _ (h.wp 1) h.posBH
  have R3:∀ j,|normalWeight (X.w 2) L.C 0 j|≤1:=normalWeight_abs_bound _ _ _ (h.wp 2) h.posC
  have S0:∀ j,|normalShift (X.x 0) L.A (fun _=>0) e 0 j|≤M:=
    normalShift_abs_bound _ _ _ e M ep Mp _ (by simpa using h.shiftA)
  have S1:∀ j,|normalShift (X.x 1) L.B ![jLo s,jHi s] e 0 j|≤M:=
    normalShift_abs_bound _ _ _ e M ep Mp _ h.shiftBL
  have S2:∀ j,|normalShift (X.x 1) L.B ![jLo s,jHi s] e 1 j|≤M:=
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
    · change |(X.z 0-jLo s)/e|≤_
      rw [abs_div,abs_of_pos ep]
      exact ((div_le_iff₀ ep).mpr h.ghostA).trans (by linarith)
    · exact dq.trans (by linarith)
    · change |X.z 1/e|≤_
      rw [abs_div,abs_of_pos ep]
      exact ((div_le_iff₀ ep).mpr h.ghostB).trans (by linarith)
    · change |X.z 2/e|≤_
      rw [abs_div,abs_of_pos ep]
      exact ((div_le_iff₀ ep).mpr h.ghostC).trans (by linarith)

#print axioms normalWeight_abs_bound
#print axioms normalShift_abs_bound
#print axioms offRate_abs_bound
#print axioms knot_direction_coordinates
end
end OrderValue
