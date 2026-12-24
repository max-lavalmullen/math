import MathProofs.OrderValueFourOfferCompression
namespace OrderValue
namespace TwoEscapedTwoSure
noncomputable section
set_option maxHeartbeats 0

/-- Auxiliary bound for two affine escaped-mean stages and two sure stages. -/
theorem affine_two_sure_bound (a b c d:ℝ)(a0:0≤a)(ab:a≤b)(c0:0≤c)(cd:c≤d):
    24*r4F (fun t=>a+t) (fun t=>b+t) (fun t=>max c t) (fun t=>max d t)≤
    25*h4F (fun t=>a+t) (fun t=>b+t) (fun t=>max c t) (fun t=>max d t):=by
  let A:ℝ→ℝ:=fun t=>a+t
  let B:ℝ→ℝ:=fun t=>b+t
  let C:ℝ→ℝ:=fun t=>max c t
  let D:ℝ→ℝ:=fun t=>max d t
  have b0:0≤b:=a0.trans ab
  have d0:0≤d:=c0.trans cd
  change 24*r4F A B C D≤25*h4F A B C D

  let H1:ℝ:=A 0
  let H2:ℝ:=B 0
  let H3:ℝ:=avgF A B
  let H4:ℝ:=C 0
  let H5:ℝ:=avgF A C
  let H6:ℝ:=avgF B C
  let H7:ℝ:=hF A B C
  let H8:ℝ:=D 0
  let H9:ℝ:=avgF A D
  let H10:ℝ:=avgF B D
  let H11:ℝ:=hF A B D
  let H12:ℝ:=avgF C D
  let H13:ℝ:=hF A C D
  let H14:ℝ:=hF B C D
  let H15:ℝ:=h4F A B C D
  have eq1:H1=a:=by simp [H1,A,B,C,D,a0,b0,c0,d0]
  have eq2:H2=b:=by simp [H2,A,B,C,D,a0,b0,c0,d0]
  have eq3:(2:ℝ)*H3=(a+H2) + (b+H1):=by
    simp only [H3,H2,H1,A,B,C,D,h4F,hF,avgF,pairF]
    ring
  have eq4:H4=c:=by simp [H4,A,B,C,D,a0,b0,c0,d0]
  have eq5:(2:ℝ)*H5=(a+H4) + (max c H1):=by
    simp only [H5,H4,H1,A,B,C,D,h4F,hF,avgF,pairF]
    ring
  have eq6:(2:ℝ)*H6=(b+H4) + (max c H2):=by
    simp only [H6,H4,H2,A,B,C,D,h4F,hF,avgF,pairF]
    ring
  have eq7:(3:ℝ)*H7=(a+H6) + (b+H5) + (max c H3):=by
    simp only [H7,H6,H5,H3,A,B,C,D,h4F,hF,avgF,pairF]
    ring
  have eq8:H8=d:=by simp [H8,A,B,C,D,a0,b0,c0,d0]
  have eq9:(2:ℝ)*H9=(a+H8) + (max d H1):=by
    simp only [H9,H8,H1,A,B,C,D,h4F,hF,avgF,pairF]
    ring
  have eq10:(2:ℝ)*H10=(b+H8) + (max d H2):=by
    simp only [H10,H8,H2,A,B,C,D,h4F,hF,avgF,pairF]
    ring
  have eq11:(3:ℝ)*H11=(a+H10) + (b+H9) + (max d H3):=by
    simp only [H11,H10,H9,H3,A,B,C,D,h4F,hF,avgF,pairF]
    ring
  have eq12:(2:ℝ)*H12=(max c H8) + (max d H4):=by
    simp only [H12,H8,H4,A,B,C,D,h4F,hF,avgF,pairF]
    ring
  have eq13:(3:ℝ)*H13=(a+H12) + (max c H9) + (max d H5):=by
    simp only [H13,H12,H9,H5,A,B,C,D,h4F,hF,avgF,pairF]
    ring
  have eq14:(3:ℝ)*H14=(b+H12) + (max c H10) + (max d H6):=by
    simp only [H14,H12,H10,H6,A,B,C,D,h4F,hF,avgF,pairF]
    ring
  have eq15:(4:ℝ)*H15=(a+H14) + (b+H13) + (max c H11) + (max d H7):=by
    simp only [H15,H14,H13,H11,H7,A,B,C,D,h4F,hF,avgF,pairF]
    ring
  have L1_0: (1*a)≤(1:ℝ)*H1:=by
    linarith only [eq1]
  have L2_0: (1*b)≤(1:ℝ)*H2:=by
    linarith only [eq2]
  have L3_0: (2*a+2*b)≤(2:ℝ)*H3:=by
    linarith only [eq3,L2_0,L1_0]
  have L4_0: (1*c)≤(1:ℝ)*H4:=by
    linarith only [eq4]
  have L5_0: (1*a+2*c)≤(2:ℝ)*H5:=by
    have max_5_0_2: c≤max c H1:=le_max_left _ _
    linarith only [eq5,L4_0,max_5_0_2]
  have L5_1: (2*a+1*c)≤(2:ℝ)*H5:=by
    have max_5_1_2:H1≤max c H1:=le_max_right _ _
    linarith only [eq5,L4_0,L1_0,max_5_1_2]
  have L6_0: (1*b+2*c)≤(2:ℝ)*H6:=by
    have max_6_0_2: c≤max c H2:=le_max_left _ _
    linarith only [eq6,L4_0,max_6_0_2]
  have L6_1: (2*b+1*c)≤(2:ℝ)*H6:=by
    have max_6_1_2:H2≤max c H2:=le_max_right _ _
    linarith only [eq6,L4_0,L2_0,max_6_1_2]
  have L7_0: (3*a+3*b+6*c)≤(6:ℝ)*H7:=by
    have max_7_0_2: c≤max c H3:=le_max_left _ _
    linarith only [eq7,L6_0,L5_0,max_7_0_2]
  have L7_2: (5*a+5*b+4*c)≤(6:ℝ)*H7:=by
    have max_7_2_2:H3≤max c H3:=le_max_right _ _
    linarith only [eq7,L6_0,L5_0,L3_0,max_7_2_2]
  have L7_3: (5*a+6*b+3*c)≤(6:ℝ)*H7:=by
    have max_7_3_2:H3≤max c H3:=le_max_right _ _
    linarith only [eq7,L6_1,L5_0,L3_0,max_7_3_2]
  have L7_4: (6*a+6*b+2*c)≤(6:ℝ)*H7:=by
    have max_7_4_2:H3≤max c H3:=le_max_right _ _
    linarith only [eq7,L6_1,L5_1,L3_0,max_7_4_2]
  have L8_0: (1*d)≤(1:ℝ)*H8:=by
    linarith only [eq8]
  have L9_0: (1*a+2*d)≤(2:ℝ)*H9:=by
    have max_9_0_3: d≤max d H1:=le_max_left _ _
    linarith only [eq9,L8_0,max_9_0_3]
  have L9_1: (2*a+1*d)≤(2:ℝ)*H9:=by
    have max_9_1_3:H1≤max d H1:=le_max_right _ _
    linarith only [eq9,L8_0,L1_0,max_9_1_3]
  have L10_0: (1*b+2*d)≤(2:ℝ)*H10:=by
    have max_10_0_3: d≤max d H2:=le_max_left _ _
    linarith only [eq10,L8_0,max_10_0_3]
  have L10_1: (2*b+1*d)≤(2:ℝ)*H10:=by
    have max_10_1_3:H2≤max d H2:=le_max_right _ _
    linarith only [eq10,L8_0,L2_0,max_10_1_3]
  have L11_0: (3*a+3*b+6*d)≤(6:ℝ)*H11:=by
    have max_11_0_3: d≤max d H3:=le_max_left _ _
    linarith only [eq11,L10_0,L9_0,max_11_0_3]
  have L11_2: (5*a+5*b+4*d)≤(6:ℝ)*H11:=by
    have max_11_2_3:H3≤max d H3:=le_max_right _ _
    linarith only [eq11,L10_0,L9_0,L3_0,max_11_2_3]
  have L11_3: (5*a+6*b+3*d)≤(6:ℝ)*H11:=by
    have max_11_3_3:H3≤max d H3:=le_max_right _ _
    linarith only [eq11,L10_1,L9_0,L3_0,max_11_3_3]
  have L11_4: (6*a+6*b+2*d)≤(6:ℝ)*H11:=by
    have max_11_4_3:H3≤max d H3:=le_max_right _ _
    linarith only [eq11,L10_1,L9_1,L3_0,max_11_4_3]
  have L12_0: (2*d)≤(2:ℝ)*H12:=by
    have max_12_0_2:H8≤max c H8:=le_max_right _ _
    have max_12_0_3: d≤max d H4:=le_max_left _ _
    linarith only [eq12,L8_0,max_12_0_2,max_12_0_3]
  have L13_0: (3*a+6*d)≤(6:ℝ)*H13:=by
    have max_13_0_2:H9≤max c H9:=le_max_right _ _
    have max_13_0_3: d≤max d H5:=le_max_left _ _
    linarith only [eq13,L12_0,L9_0,max_13_0_2,max_13_0_3]
  have L13_2: (4*a+2*c+4*d)≤(6:ℝ)*H13:=by
    have max_13_2_2:H9≤max c H9:=le_max_right _ _
    have max_13_2_3:H5≤max d H5:=le_max_right _ _
    linarith only [eq13,L12_0,L9_0,max_13_2_2,L5_0,max_13_2_3]
  have L13_4: (6*a+1*c+3*d)≤(6:ℝ)*H13:=by
    have max_13_4_2:H9≤max c H9:=le_max_right _ _
    have max_13_4_3:H5≤max d H5:=le_max_right _ _
    linarith only [eq13,L12_0,L9_1,max_13_4_2,L5_1,max_13_4_3]
  have L14_0: (3*b+6*d)≤(6:ℝ)*H14:=by
    have max_14_0_2:H10≤max c H10:=le_max_right _ _
    have max_14_0_3: d≤max d H6:=le_max_left _ _
    linarith only [eq14,L12_0,L10_0,max_14_0_2,max_14_0_3]
  have L14_2: (4*b+2*c+4*d)≤(6:ℝ)*H14:=by
    have max_14_2_2:H10≤max c H10:=le_max_right _ _
    have max_14_2_3:H6≤max d H6:=le_max_right _ _
    linarith only [eq14,L12_0,L10_0,max_14_2_2,L6_0,max_14_2_3]
  have L14_3: (5*b+1*c+4*d)≤(6:ℝ)*H14:=by
    have max_14_3_2:H10≤max c H10:=le_max_right _ _
    have max_14_3_3:H6≤max d H6:=le_max_right _ _
    linarith only [eq14,L12_0,L10_0,max_14_3_2,L6_1,max_14_3_3]
  have L14_4: (6*b+1*c+3*d)≤(6:ℝ)*H14:=by
    have max_14_4_2:H10≤max c H10:=le_max_right _ _
    have max_14_4_3:H6≤max d H6:=le_max_right _ _
    linarith only [eq14,L12_0,L10_1,max_14_4_2,L6_1,max_14_4_3]
  have L15_0: (12*a+12*b+24*d)≤(24:ℝ)*H15:=by
    have max_15_0_2:H11≤max c H11:=le_max_right _ _
    have max_15_0_3: d≤max d H7:=le_max_left _ _
    linarith only [eq15,L14_0,L13_0,L11_0,max_15_0_2,max_15_0_3]
  have L15_5: (13*a+13*b+4*c+20*d)≤(24:ℝ)*H15:=by
    have max_15_5_2:H11≤max c H11:=le_max_right _ _
    have max_15_5_3: d≤max d H7:=le_max_left _ _
    linarith only [eq15,L14_2,L13_2,L11_0,max_15_5_2,max_15_5_3]
  have L15_14: (15*a+16*b+8*c+16*d)≤(24:ℝ)*H15:=by
    have max_15_14_2:H11≤max c H11:=le_max_right _ _
    have max_15_14_3:H7≤max d H7:=le_max_right _ _
    linarith only [eq15,L14_2,L13_0,L11_0,max_15_14_2,L7_0,max_15_14_3]
  have L15_16: (16*a+16*b+10*c+14*d)≤(24:ℝ)*H15:=by
    have max_15_16_2:H11≤max c H11:=le_max_right _ _
    have max_15_16_3:H7≤max d H7:=le_max_right _ _
    linarith only [eq15,L14_2,L13_2,L11_0,max_15_16_2,L7_0,max_15_16_3]
  have L15_23: (17*a+20*b+4*c+16*d)≤(24:ℝ)*H15:=by
    have max_15_23_2:H11≤max c H11:=le_max_right _ _
    have max_15_23_3:H7≤max d H7:=le_max_right _ _
    linarith only [eq15,L14_3,L13_0,L11_0,max_15_23_2,L7_3,max_15_23_3]
  have L15_31: (19*a+20*b+6*c+14*d)≤(24:ℝ)*H15:=by
    have max_15_31_2:H11≤max c H11:=le_max_right _ _
    have max_15_31_3:H7≤max d H7:=le_max_right _ _
    linarith only [eq15,L14_2,L13_0,L11_2,max_15_31_2,L7_2,max_15_31_3]
  have L15_36: (19*a+24*b+4*c+12*d)≤(24:ℝ)*H15:=by
    have max_15_36_2:H11≤max c H11:=le_max_right _ _
    have max_15_36_3:H7≤max d H7:=le_max_right _ _
    linarith only [eq15,L14_4,L13_0,L11_3,max_15_36_2,L7_3,max_15_36_3]
  have L15_37: (20*a+20*b+2*c+16*d)≤(24:ℝ)*H15:=by
    have max_15_37_2:H11≤max c H11:=le_max_right _ _
    have max_15_37_3:H7≤max d H7:=le_max_right _ _
    linarith only [eq15,L14_0,L13_0,L11_2,max_15_37_2,L7_4,max_15_37_3]
  have L15_38: (20*a+20*b+8*c+12*d)≤(24:ℝ)*H15:=by
    have max_15_38_2:H11≤max c H11:=le_max_right _ _
    have max_15_38_3:H7≤max d H7:=le_max_right _ _
    linarith only [eq15,L14_2,L13_2,L11_2,max_15_38_2,L7_2,max_15_38_3]
  have L15_55: (24*a+24*b+4*c+8*d)≤(24:ℝ)*H15:=by
    have max_15_55_2:H11≤max c H11:=le_max_right _ _
    have max_15_55_3:H7≤max d H7:=le_max_right _ _
    linarith only [eq15,L14_4,L13_4,L11_4,max_15_55_2,L7_4,max_15_55_3]
  have R0:A (B (pairF C D))=(1*a+1*b+1*d):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R1:A (B (pairF D C))=(1*a+1*b+1*d):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R2:A (C (pairF B D))=(1*a+1*b+1*d):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R3:A (C (pairF D B))=(max (1*a+1*d) (1*a+1*b)):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R4:A (D (pairF B C))=(max (1*a+1*d) (1*a+1*b+1*c)):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R5:A (D (pairF C B))=(max (1*a+1*d) (1*a+1*b)):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R6:B (A (pairF C D))=(1*a+1*b+1*d):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R7:B (A (pairF D C))=(1*a+1*b+1*d):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R8:B (C (pairF A D))=(1*a+1*b+1*d):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R9:B (C (pairF D A))=(max (1*b+1*d) (1*a+1*b)):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R10:B (D (pairF A C))=(max (1*b+1*d) (1*a+1*b+1*c)):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R11:B (D (pairF C A))=(max (1*b+1*d) (1*a+1*b)):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R12:C (A (pairF B D))=(1*a+1*b+1*d):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R13:C (A (pairF D B))=(max (1*a+1*d) (1*a+1*b)):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R14:C (B (pairF A D))=(1*a+1*b+1*d):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R15:C (B (pairF D A))=(max (1*b+1*d) (1*a+1*b)):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R16:C (D (pairF A B))=(max (1*d) (1*a+1*b)):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R17:C (D (pairF B A))=(max (1*d) (1*a+1*b)):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R18:D (A (pairF B C))=(max (1*d) (1*a+1*b+1*c)):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R19:D (A (pairF C B))=(max (1*d) (max (1*a+1*c) (1*a+1*b))):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R20:D (B (pairF A C))=(max (1*d) (1*a+1*b+1*c)):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R21:D (B (pairF C A))=(max (1*d) (max (1*b+1*c) (1*a+1*b))):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R22:D (C (pairF A B))=(max (1*d) (1*a+1*b)):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have R23:D (C (pairF B A))=(max (1*d) (1*a+1*b)):=by
    simp only [A,B,C,D,pairF,max_def]
    split_ifs <;> linarith
  have Rsum:24*r4F A B C D=8*(1*a+1*b+1*d) + 3*(max (1*a+1*d) (1*a+1*b)) + 1*(max (1*a+1*d) (1*a+1*b+1*c)) + 3*(max (1*b+1*d) (1*a+1*b)) + 1*(max (1*b+1*d) (1*a+1*b+1*c)) + 4*(max (1*d) (1*a+1*b)) + 2*(max (1*d) (1*a+1*b+1*c)) + 1*(max (1*d) (max (1*a+1*c) (1*a+1*b))) + 1*(max (1*d) (max (1*b+1*c) (1*a+1*b))):=by
    unfold r4F
    rw [R0,R1,R2,R3,R4,R5,R6,R7,R8,R9,R10,R11,R12,R13,R14,R15,R16,R17,R18,R19,R20,R21,R22,R23]
    ring
  have B0:24*(12*a+12*b+24*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_55]
  have B1:24*(12*a+13*b+1*c+23*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_55]
  have B2:24*(13*a+13*b+23*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_55]
  have B3:24*(14*a+14*b+2*c+22*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_31,L15_55]
  have B4:24*(14*a+15*b+3*c+21*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_14,L15_31]
  have B5:24*(14*a+16*b+4*c+20*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_14,L15_23]
  have B6:24*(14*a+18*b+3*c+18*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_31,L15_55]
  have B7:24*(14*a+19*b+4*c+17*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_31,L15_36]
  have B8:24*(15*a+15*b+2*c+21*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_31,L15_55]
  have B9:24*(15*a+16*b+3*c+20*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_31,L15_55]
  have B10:24*(15*a+16*b+5*c+19*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_14,L15_31]
  have B11:24*(15*a+17*b+4*c+19*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_14,L15_31]
  have B12:24*(15*a+19*b+5*c+16*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_31,L15_55]
  have B13:24*(16*a+16*b+2*c+20*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_31,L15_55]
  have B14:24*(16*a+16*b+6*c+18*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_16,L15_38]
  have B15:24*(16*a+17*b+3*c+19*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_31,L15_55]
  have B16:24*(16*a+17*b+5*c+18*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_14,L15_31]
  have B17:24*(16*a+19*b+6*c+15*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_31,L15_55]
  have B18:24*(17*a+17*b+19*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_55]
  have B19:24*(17*a+17*b+4*c+18*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_38,L15_55]
  have B20:24*(18*a+18*b+2*c+18*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_31,L15_37,L15_55]
  have B21:24*(18*a+19*b+3*c+17*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_31,L15_36]
  have B22:24*(18*a+20*b+4*c+16*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_31,L15_36]
  have B23:24*(18*a+22*b+3*c+14*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_36,L15_55]
  have B24:24*(18*a+23*b+4*c+13*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_36,L15_55]
  have B25:24*(19*a+19*b+2*c+17*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_36,L15_37]
  have B26:24*(19*a+20*b+3*c+16*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_31,L15_36]
  have B27:24*(19*a+20*b+5*c+15*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_31,L15_55]
  have B28:24*(19*a+21*b+4*c+15*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_31,L15_36]
  have B29:24*(19*a+22*b+2*c+14*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_36,L15_55]
  have B30:24*(19*a+23*b+3*c+13*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_36,L15_55]
  have B31:24*(19*a+23*b+5*c+12*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_31,L15_36,L15_55]
  have B32:24*(19*a+24*b+4*c+12*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_36,L15_55]
  have B33:24*(20*a+20*b+2*c+16*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_37,L15_55]
  have B34:24*(20*a+20*b+6*c+14*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_16,L15_37,L15_55]
  have B35:24*(20*a+21*b+3*c+15*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_36,L15_37]
  have B36:24*(20*a+21*b+5*c+14*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_31,L15_55]
  have B37:24*(20*a+23*b+2*c+13*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_36,L15_55]
  have B38:24*(20*a+23*b+6*c+11*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_31,L15_36,L15_55]
  have B39:24*(20*a+24*b+3*c+12*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_36,L15_55]
  have B40:24*(20*a+24*b+5*c+11*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_31,L15_36,L15_55]
  have B41:24*(21*a+21*b+4*c+14*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_16,L15_37,L15_55]
  have B42:24*(21*a+24*b+4*c+11*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_36,L15_55]
  have B43:24*(22*a+24*b+4*c+9*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_55]
  have B44:24*(23*a+23*b+2*c+10*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_55]
  have B45:24*(23*a+23*b+6*c+8*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_5,L15_55]
  have B46:24*(23*a+24*b+3*c+9*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_0,L15_55]
  have B47:24*(23*a+24*b+5*c+8*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_5,L15_55]
  have B48:24*(24*a+24*b+4*c+8*d)≤(25*24:ℝ)*H15:=by linarith only [a0,ab,c0,cd,L15_55]
  have Q:24*(24*r4F A B C D)≤(25*24:ℝ)*H15:=by
    rw [Rsum]
    simp only [max_def]
    split_ifs <;> linarith only [a0,ab,c0,cd,B0,B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,B13,B14,B15,B16,B17,B18,B19,B20,B21,B22,B23,B24,B25,B26,B27,B28,B29,B30,B31,B32,B33,B34,B35,B36,B37,B38,B39,B40,B41,B42,B43,B44,B45,B46,B47,B48]
  change 24*r4F A B C D≤25*H15
  linarith only [Q]
#print axioms affine_two_sure_bound
end
end TwoEscapedTwoSure
end OrderValue
