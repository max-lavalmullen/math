import MathProofs.OrderValueLinearPanelCompression
namespace OrderValue
open MeasureTheory Filter Set Function
noncomputable section

/-- Nineteen continuation thresholds suffice for one offer in a
four-offer hidden-vs-revealed random-order comparison. -/
def fourPanel (A B C : ℝ→ℝ) : Fin 19→ℝ :=
  ![A 0,B 0,C 0,
    pairF A B,pairF A C,pairF B A,pairF B C,pairF C A,pairF C B,
    avgF A B,avgF A C,avgF B C,
    A (pairF B C),A (pairF C B),B (pairF A C),B (pairF C A),
    C (pairF A B),C (pairF B A),hF A B C]

theorem avgF_swap (A B : ℝ→ℝ) : avgF A B=avgF B A := by unfold avgF; ring

def h4F (F0 F1 F2 F3 : ℝ→ℝ) : ℝ :=
  (F0 (hF F1 F2 F3)+
   F1 (hF F0 F2 F3)+
   F2 (hF F0 F1 F3)+
   F3 (hF F0 F1 F2))/4

def r4F (F0 F1 F2 F3 : ℝ→ℝ) : ℝ :=
  (F0 (F1 (pairF F2 F3))+
   F0 (F1 (pairF F3 F2))+
   F0 (F2 (pairF F1 F3))+
   F0 (F2 (pairF F3 F1))+
   F0 (F3 (pairF F1 F2))+
   F0 (F3 (pairF F2 F1))+
   F1 (F0 (pairF F2 F3))+
   F1 (F0 (pairF F3 F2))+
   F1 (F2 (pairF F0 F3))+
   F1 (F2 (pairF F3 F0))+
   F1 (F3 (pairF F0 F2))+
   F1 (F3 (pairF F2 F0))+
   F2 (F0 (pairF F1 F3))+
   F2 (F0 (pairF F3 F1))+
   F2 (F1 (pairF F0 F3))+
   F2 (F1 (pairF F3 F0))+
   F2 (F3 (pairF F0 F1))+
   F2 (F3 (pairF F1 F0))+
   F3 (F0 (pairF F1 F2))+
   F3 (F0 (pairF F2 F1))+
   F3 (F1 (pairF F0 F2))+
   F3 (F1 (pairF F2 F0))+
   F3 (F2 (pairF F0 F1))+
   F3 (F2 (pairF F1 F0)))/24

/-- Exact stage-panel matching implies both four-offer payoff values
are unchanged. This algebraic implication does not use finiteness of
the original laws. -/
theorem four_panel_matches (F0 F1 F2 F3 P0 P1 P2 P3 : ℝ→ℝ)
    (m0 : P0 0=F0 0)
    (m1 : P1 0=F1 0)
    (m2 : P2 0=F2 0)
    (m3 : P3 0=F3 0)
    (h0 : ∀ j, P0 (fourPanel F1 F2 F3 j)=F0 (fourPanel F1 F2 F3 j))
    (h1 : ∀ j, P1 (fourPanel F0 F2 F3 j)=F1 (fourPanel F0 F2 F3 j))
    (h2 : ∀ j, P2 (fourPanel F0 F1 F3 j)=F2 (fourPanel F0 F1 F3 j))
    (h3 : ∀ j, P3 (fourPanel F0 F1 F2 j)=F3 (fourPanel F0 F1 F2 j))
    : h4F P0 P1 P2 P3=h4F F0 F1 F2 F3 ∧ r4F P0 P1 P2 P3=r4F F0 F1 F2 F3 := by
  have S01 : P0 (F1 0)=F0 (F1 0) := h0 (0 : Fin 19)
  have S02 : P0 (F2 0)=F0 (F2 0) := h0 (1 : Fin 19)
  have S03 : P0 (F3 0)=F0 (F3 0) := h0 (2 : Fin 19)
  have T012 : P0 (pairF F1 F2)=F0 (pairF F1 F2) := h0 (3 : Fin 19)
  have T013 : P0 (pairF F1 F3)=F0 (pairF F1 F3) := h0 (4 : Fin 19)
  have T021 : P0 (pairF F2 F1)=F0 (pairF F2 F1) := h0 (5 : Fin 19)
  have T023 : P0 (pairF F2 F3)=F0 (pairF F2 F3) := h0 (6 : Fin 19)
  have T031 : P0 (pairF F3 F1)=F0 (pairF F3 F1) := h0 (7 : Fin 19)
  have T032 : P0 (pairF F3 F2)=F0 (pairF F3 F2) := h0 (8 : Fin 19)
  have U012 : P0 (avgF F1 F2)=F0 (avgF F1 F2) := h0 (9 : Fin 19)
  have U013 : P0 (avgF F1 F3)=F0 (avgF F1 F3) := h0 (10 : Fin 19)
  have U023 : P0 (avgF F2 F3)=F0 (avgF F2 F3) := h0 (11 : Fin 19)
  have V0123 : P0 (F1 (pairF F2 F3))=F0 (F1 (pairF F2 F3)) := h0 (12 : Fin 19)
  have V0132 : P0 (F1 (pairF F3 F2))=F0 (F1 (pairF F3 F2)) := h0 (13 : Fin 19)
  have V0213 : P0 (F2 (pairF F1 F3))=F0 (F2 (pairF F1 F3)) := h0 (14 : Fin 19)
  have V0231 : P0 (F2 (pairF F3 F1))=F0 (F2 (pairF F3 F1)) := h0 (15 : Fin 19)
  have V0312 : P0 (F3 (pairF F1 F2))=F0 (F3 (pairF F1 F2)) := h0 (16 : Fin 19)
  have V0321 : P0 (F3 (pairF F2 F1))=F0 (F3 (pairF F2 F1)) := h0 (17 : Fin 19)
  have W0 : P0 (hF F1 F2 F3)=F0 (hF F1 F2 F3) := h0 (18 : Fin 19)
  have U021 : P0 (avgF F2 F1)=F0 (avgF F2 F1) := by
    rw [avgF_swap F2 F1]; exact U012
  have U031 : P0 (avgF F3 F1)=F0 (avgF F3 F1) := by
    rw [avgF_swap F3 F1]; exact U013
  have U032 : P0 (avgF F3 F2)=F0 (avgF F3 F2) := by
    rw [avgF_swap F3 F2]; exact U023
  have S10 : P1 (F0 0)=F1 (F0 0) := h1 (0 : Fin 19)
  have S12 : P1 (F2 0)=F1 (F2 0) := h1 (1 : Fin 19)
  have S13 : P1 (F3 0)=F1 (F3 0) := h1 (2 : Fin 19)
  have T102 : P1 (pairF F0 F2)=F1 (pairF F0 F2) := h1 (3 : Fin 19)
  have T103 : P1 (pairF F0 F3)=F1 (pairF F0 F3) := h1 (4 : Fin 19)
  have T120 : P1 (pairF F2 F0)=F1 (pairF F2 F0) := h1 (5 : Fin 19)
  have T123 : P1 (pairF F2 F3)=F1 (pairF F2 F3) := h1 (6 : Fin 19)
  have T130 : P1 (pairF F3 F0)=F1 (pairF F3 F0) := h1 (7 : Fin 19)
  have T132 : P1 (pairF F3 F2)=F1 (pairF F3 F2) := h1 (8 : Fin 19)
  have U102 : P1 (avgF F0 F2)=F1 (avgF F0 F2) := h1 (9 : Fin 19)
  have U103 : P1 (avgF F0 F3)=F1 (avgF F0 F3) := h1 (10 : Fin 19)
  have U123 : P1 (avgF F2 F3)=F1 (avgF F2 F3) := h1 (11 : Fin 19)
  have V1023 : P1 (F0 (pairF F2 F3))=F1 (F0 (pairF F2 F3)) := h1 (12 : Fin 19)
  have V1032 : P1 (F0 (pairF F3 F2))=F1 (F0 (pairF F3 F2)) := h1 (13 : Fin 19)
  have V1203 : P1 (F2 (pairF F0 F3))=F1 (F2 (pairF F0 F3)) := h1 (14 : Fin 19)
  have V1230 : P1 (F2 (pairF F3 F0))=F1 (F2 (pairF F3 F0)) := h1 (15 : Fin 19)
  have V1302 : P1 (F3 (pairF F0 F2))=F1 (F3 (pairF F0 F2)) := h1 (16 : Fin 19)
  have V1320 : P1 (F3 (pairF F2 F0))=F1 (F3 (pairF F2 F0)) := h1 (17 : Fin 19)
  have W1 : P1 (hF F0 F2 F3)=F1 (hF F0 F2 F3) := h1 (18 : Fin 19)
  have U120 : P1 (avgF F2 F0)=F1 (avgF F2 F0) := by
    rw [avgF_swap F2 F0]; exact U102
  have U130 : P1 (avgF F3 F0)=F1 (avgF F3 F0) := by
    rw [avgF_swap F3 F0]; exact U103
  have U132 : P1 (avgF F3 F2)=F1 (avgF F3 F2) := by
    rw [avgF_swap F3 F2]; exact U123
  have S20 : P2 (F0 0)=F2 (F0 0) := h2 (0 : Fin 19)
  have S21 : P2 (F1 0)=F2 (F1 0) := h2 (1 : Fin 19)
  have S23 : P2 (F3 0)=F2 (F3 0) := h2 (2 : Fin 19)
  have T201 : P2 (pairF F0 F1)=F2 (pairF F0 F1) := h2 (3 : Fin 19)
  have T203 : P2 (pairF F0 F3)=F2 (pairF F0 F3) := h2 (4 : Fin 19)
  have T210 : P2 (pairF F1 F0)=F2 (pairF F1 F0) := h2 (5 : Fin 19)
  have T213 : P2 (pairF F1 F3)=F2 (pairF F1 F3) := h2 (6 : Fin 19)
  have T230 : P2 (pairF F3 F0)=F2 (pairF F3 F0) := h2 (7 : Fin 19)
  have T231 : P2 (pairF F3 F1)=F2 (pairF F3 F1) := h2 (8 : Fin 19)
  have U201 : P2 (avgF F0 F1)=F2 (avgF F0 F1) := h2 (9 : Fin 19)
  have U203 : P2 (avgF F0 F3)=F2 (avgF F0 F3) := h2 (10 : Fin 19)
  have U213 : P2 (avgF F1 F3)=F2 (avgF F1 F3) := h2 (11 : Fin 19)
  have V2013 : P2 (F0 (pairF F1 F3))=F2 (F0 (pairF F1 F3)) := h2 (12 : Fin 19)
  have V2031 : P2 (F0 (pairF F3 F1))=F2 (F0 (pairF F3 F1)) := h2 (13 : Fin 19)
  have V2103 : P2 (F1 (pairF F0 F3))=F2 (F1 (pairF F0 F3)) := h2 (14 : Fin 19)
  have V2130 : P2 (F1 (pairF F3 F0))=F2 (F1 (pairF F3 F0)) := h2 (15 : Fin 19)
  have V2301 : P2 (F3 (pairF F0 F1))=F2 (F3 (pairF F0 F1)) := h2 (16 : Fin 19)
  have V2310 : P2 (F3 (pairF F1 F0))=F2 (F3 (pairF F1 F0)) := h2 (17 : Fin 19)
  have W2 : P2 (hF F0 F1 F3)=F2 (hF F0 F1 F3) := h2 (18 : Fin 19)
  have U210 : P2 (avgF F1 F0)=F2 (avgF F1 F0) := by
    rw [avgF_swap F1 F0]; exact U201
  have U230 : P2 (avgF F3 F0)=F2 (avgF F3 F0) := by
    rw [avgF_swap F3 F0]; exact U203
  have U231 : P2 (avgF F3 F1)=F2 (avgF F3 F1) := by
    rw [avgF_swap F3 F1]; exact U213
  have S30 : P3 (F0 0)=F3 (F0 0) := h3 (0 : Fin 19)
  have S31 : P3 (F1 0)=F3 (F1 0) := h3 (1 : Fin 19)
  have S32 : P3 (F2 0)=F3 (F2 0) := h3 (2 : Fin 19)
  have T301 : P3 (pairF F0 F1)=F3 (pairF F0 F1) := h3 (3 : Fin 19)
  have T302 : P3 (pairF F0 F2)=F3 (pairF F0 F2) := h3 (4 : Fin 19)
  have T310 : P3 (pairF F1 F0)=F3 (pairF F1 F0) := h3 (5 : Fin 19)
  have T312 : P3 (pairF F1 F2)=F3 (pairF F1 F2) := h3 (6 : Fin 19)
  have T320 : P3 (pairF F2 F0)=F3 (pairF F2 F0) := h3 (7 : Fin 19)
  have T321 : P3 (pairF F2 F1)=F3 (pairF F2 F1) := h3 (8 : Fin 19)
  have U301 : P3 (avgF F0 F1)=F3 (avgF F0 F1) := h3 (9 : Fin 19)
  have U302 : P3 (avgF F0 F2)=F3 (avgF F0 F2) := h3 (10 : Fin 19)
  have U312 : P3 (avgF F1 F2)=F3 (avgF F1 F2) := h3 (11 : Fin 19)
  have V3012 : P3 (F0 (pairF F1 F2))=F3 (F0 (pairF F1 F2)) := h3 (12 : Fin 19)
  have V3021 : P3 (F0 (pairF F2 F1))=F3 (F0 (pairF F2 F1)) := h3 (13 : Fin 19)
  have V3102 : P3 (F1 (pairF F0 F2))=F3 (F1 (pairF F0 F2)) := h3 (14 : Fin 19)
  have V3120 : P3 (F1 (pairF F2 F0))=F3 (F1 (pairF F2 F0)) := h3 (15 : Fin 19)
  have V3201 : P3 (F2 (pairF F0 F1))=F3 (F2 (pairF F0 F1)) := h3 (16 : Fin 19)
  have V3210 : P3 (F2 (pairF F1 F0))=F3 (F2 (pairF F1 F0)) := h3 (17 : Fin 19)
  have W3 : P3 (hF F0 F1 F2)=F3 (hF F0 F1 F2) := h3 (18 : Fin 19)
  have U310 : P3 (avgF F1 F0)=F3 (avgF F1 F0) := by
    rw [avgF_swap F1 F0]; exact U301
  have U320 : P3 (avgF F2 F0)=F3 (avgF F2 F0) := by
    rw [avgF_swap F2 F0]; exact U302
  have U321 : P3 (avgF F2 F1)=F3 (avgF F2 F1) := by
    rw [avgF_swap F2 F1]; exact U312
  have p01 : pairF P0 P1=pairF F0 F1 := by unfold pairF; rw [m1,S01]
  have p02 : pairF P0 P2=pairF F0 F2 := by unfold pairF; rw [m2,S02]
  have p03 : pairF P0 P3=pairF F0 F3 := by unfold pairF; rw [m3,S03]
  have p10 : pairF P1 P0=pairF F1 F0 := by unfold pairF; rw [m0,S10]
  have p12 : pairF P1 P2=pairF F1 F2 := by unfold pairF; rw [m2,S12]
  have p13 : pairF P1 P3=pairF F1 F3 := by unfold pairF; rw [m3,S13]
  have p20 : pairF P2 P0=pairF F2 F0 := by unfold pairF; rw [m0,S20]
  have p21 : pairF P2 P1=pairF F2 F1 := by unfold pairF; rw [m1,S21]
  have p23 : pairF P2 P3=pairF F2 F3 := by unfold pairF; rw [m3,S23]
  have p30 : pairF P3 P0=pairF F3 F0 := by unfold pairF; rw [m0,S30]
  have p31 : pairF P3 P1=pairF F3 F1 := by unfold pairF; rw [m1,S31]
  have p32 : pairF P3 P2=pairF F3 F2 := by unfold pairF; rw [m2,S32]
  have a01 : avgF P0 P1=avgF F0 F1 := by unfold avgF; rw [p01,p10]
  have a02 : avgF P0 P2=avgF F0 F2 := by unfold avgF; rw [p02,p20]
  have a03 : avgF P0 P3=avgF F0 F3 := by unfold avgF; rw [p03,p30]
  have a10 : avgF P1 P0=avgF F1 F0 := by unfold avgF; rw [p10,p01]
  have a12 : avgF P1 P2=avgF F1 F2 := by unfold avgF; rw [p12,p21]
  have a13 : avgF P1 P3=avgF F1 F3 := by unfold avgF; rw [p13,p31]
  have a20 : avgF P2 P0=avgF F2 F0 := by unfold avgF; rw [p20,p02]
  have a21 : avgF P2 P1=avgF F2 F1 := by unfold avgF; rw [p21,p12]
  have a23 : avgF P2 P3=avgF F2 F3 := by unfold avgF; rw [p23,p32]
  have a30 : avgF P3 P0=avgF F3 F0 := by unfold avgF; rw [p30,p03]
  have a31 : avgF P3 P1=avgF F3 F1 := by unfold avgF; rw [p31,p13]
  have a32 : avgF P3 P2=avgF F3 F2 := by unfold avgF; rw [p32,p23]
  have H0 : hF P1 P2 P3=hF F1 F2 F3 := by
    unfold hF
    rw [a23,a31,a12,U123,U231,U312]
  have H1 : hF P0 P2 P3=hF F0 F2 F3 := by
    unfold hF
    rw [a23,a30,a02,U023,U230,U302]
  have H2 : hF P0 P1 P3=hF F0 F1 F3 := by
    unfold hF
    rw [a13,a30,a01,U013,U130,U301]
  have H3 : hF P0 P1 P2=hF F0 F1 F2 := by
    unfold hF
    rw [a12,a20,a01,U012,U120,U201]
  have R012 : P0 (pairF P1 P2)=F0 (pairF F1 F2) := by rw [p12,T012]
  have R013 : P0 (pairF P1 P3)=F0 (pairF F1 F3) := by rw [p13,T013]
  have R021 : P0 (pairF P2 P1)=F0 (pairF F2 F1) := by rw [p21,T021]
  have R023 : P0 (pairF P2 P3)=F0 (pairF F2 F3) := by rw [p23,T023]
  have R031 : P0 (pairF P3 P1)=F0 (pairF F3 F1) := by rw [p31,T031]
  have R032 : P0 (pairF P3 P2)=F0 (pairF F3 F2) := by rw [p32,T032]
  have R102 : P1 (pairF P0 P2)=F1 (pairF F0 F2) := by rw [p02,T102]
  have R103 : P1 (pairF P0 P3)=F1 (pairF F0 F3) := by rw [p03,T103]
  have R120 : P1 (pairF P2 P0)=F1 (pairF F2 F0) := by rw [p20,T120]
  have R123 : P1 (pairF P2 P3)=F1 (pairF F2 F3) := by rw [p23,T123]
  have R130 : P1 (pairF P3 P0)=F1 (pairF F3 F0) := by rw [p30,T130]
  have R132 : P1 (pairF P3 P2)=F1 (pairF F3 F2) := by rw [p32,T132]
  have R201 : P2 (pairF P0 P1)=F2 (pairF F0 F1) := by rw [p01,T201]
  have R203 : P2 (pairF P0 P3)=F2 (pairF F0 F3) := by rw [p03,T203]
  have R210 : P2 (pairF P1 P0)=F2 (pairF F1 F0) := by rw [p10,T210]
  have R213 : P2 (pairF P1 P3)=F2 (pairF F1 F3) := by rw [p13,T213]
  have R230 : P2 (pairF P3 P0)=F2 (pairF F3 F0) := by rw [p30,T230]
  have R231 : P2 (pairF P3 P1)=F2 (pairF F3 F1) := by rw [p31,T231]
  have R301 : P3 (pairF P0 P1)=F3 (pairF F0 F1) := by rw [p01,T301]
  have R302 : P3 (pairF P0 P2)=F3 (pairF F0 F2) := by rw [p02,T302]
  have R310 : P3 (pairF P1 P0)=F3 (pairF F1 F0) := by rw [p10,T310]
  have R312 : P3 (pairF P1 P2)=F3 (pairF F1 F2) := by rw [p12,T312]
  have R320 : P3 (pairF P2 P0)=F3 (pairF F2 F0) := by rw [p20,T320]
  have R321 : P3 (pairF P2 P1)=F3 (pairF F2 F1) := by rw [p21,T321]
  constructor
  · unfold h4F
    rw [H0,H1,H2,H3,W0,W1,W2,W3]
  · unfold r4F
    simp only [R012,R013,R021,R023,R031,R032,R102,R103,R120,R123,R130,R132,R201,R203,R210,R213,R230,R231,R301,R302,R310,R312,R320,R321,
      V0123,V0132,V0213,V0231,V0312,V0321,V1023,V1032,V1203,V1230,V1302,V1320,V2013,V2031,V2103,V2130,V2301,V2310,V3012,V3021,V3102,V3120,V3201,V3210]

theorem integral_stage_exact_linear_panel_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω→ℝ)
    (hy : Measurable Y) (iy : Integrable Y P) (py : ∀ᵐ y ∂P,0≤Y y)
    {k : ℕ} (t : Fin k→ℝ) :
    ∃ X : Law (k+1), mu X=integralStage P Y 0 ∧
      ∀ j, stop X (t j)=integralStage P Y (t j) := by
  let Y' (y : Ω) := max (Y y) 0
  have E (u : ℝ) : integralStage P Y' u=integralStage P Y u := by
    unfold integralStage
    apply integral_congr_ae
    filter_upwards [py] with y p
    change max (max (Y y) 0) u=max (Y y) u
    rw [max_eq_left p]
  obtain ⟨X,M,H⟩ := integral_stage_exact_linear_panel P Y'
    (hy.max measurable_const) (integrable_stage_max P iy 0)
    (fun y => le_max_right _ _) t
  exact ⟨X,M.trans (E _),fun j => (H j).trans (E _)⟩

/-- All four independent nonnegative integrable offers can be replaced
by at most twenty support points each, preserving their means and both
random-order comparison payoffs exactly. -/
theorem integral_four_exact_twenty_point
    {Ω0 Ω1 Ω2 Ω3 : Type*}
    [MeasurableSpace Ω0] [MeasurableSpace Ω1] [MeasurableSpace Ω2] [MeasurableSpace Ω3]
    (M0 : Measure Ω0) (M1 : Measure Ω1) (M2 : Measure Ω2) (M3 : Measure Ω3)
    [IsProbabilityMeasure M0] [IsProbabilityMeasure M1] [IsProbabilityMeasure M2] [IsProbabilityMeasure M3]
    (X0 : Ω0→ℝ) (X1 : Ω1→ℝ) (X2 : Ω2→ℝ) (X3 : Ω3→ℝ)
    (h0 : Measurable X0) (h1 : Measurable X1) (h2 : Measurable X2) (h3 : Measurable X3)
    (i0 : Integrable X0 M0) (i1 : Integrable X1 M1) (i2 : Integrable X2 M2) (i3 : Integrable X3 M3)
    (p0 : ∀ᵐ x ∂M0,0≤X0 x) (p1 : ∀ᵐ x ∂M1,0≤X1 x)
    (p2 : ∀ᵐ x ∂M2,0≤X2 x) (p3 : ∀ᵐ x ∂M3,0≤X3 x) :
    let F0:=integralStage M0 X0
    let F1:=integralStage M1 X1
    let F2:=integralStage M2 X2
    let F3:=integralStage M3 X3
    ∃ A B C D : Law 20, mu A=F0 0 ∧ mu B=F1 0 ∧ mu C=F2 0 ∧ mu D=F3 0 ∧
      h4F (stop A) (stop B) (stop C) (stop D)=h4F F0 F1 F2 F3 ∧
      r4F (stop A) (stop B) (stop C) (stop D)=r4F F0 F1 F2 F3 := by
  dsimp only
  let F0:=integralStage M0 X0
  let F1:=integralStage M1 X1
  let F2:=integralStage M2 X2
  let F3:=integralStage M3 X3
  obtain ⟨A,m0,q0⟩ := integral_stage_exact_linear_panel_ae M0 X0 h0 i0 p0
    (fourPanel F1 F2 F3)
  obtain ⟨B,m1,q1⟩ := integral_stage_exact_linear_panel_ae M1 X1 h1 i1 p1
    (fourPanel F0 F2 F3)
  obtain ⟨C,m2,q2⟩ := integral_stage_exact_linear_panel_ae M2 X2 h2 i2 p2
    (fourPanel F0 F1 F3)
  obtain ⟨D,m3,q3⟩ := integral_stage_exact_linear_panel_ae M3 X3 h3 i3 p3
    (fourPanel F0 F1 F2)
  have E := four_panel_matches F0 F1 F2 F3 (stop A) (stop B) (stop C) (stop D)
    (by rw [stop_zero_eq]; exact m0) (by rw [stop_zero_eq]; exact m1) (by rw [stop_zero_eq]; exact m2) (by rw [stop_zero_eq]; exact m3)
    q0 q1 q2 q3
  exact ⟨A,B,C,D,m0,m1,m2,m3,E.1,E.2⟩

#print axioms four_panel_matches
#print axioms integral_stage_exact_linear_panel_ae
#print axioms integral_four_exact_twenty_point
end
end OrderValue
