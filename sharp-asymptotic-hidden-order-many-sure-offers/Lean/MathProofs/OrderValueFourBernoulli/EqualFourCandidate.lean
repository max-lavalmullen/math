import MathProofs.OrderValueFourOfferElevenPoint
namespace OrderValue
noncomputable section

def eq4P (r : ℝ) : ℝ := 2-2*r/3
def eq4Q (r : ℝ) : ℝ := (3-r)/2
def eq4A (t : ℝ) : ℝ := 1+t
def eq4B (r t : ℝ) : ℝ := max t (1+(1-eq4P r)*t)
def eq4C (r t : ℝ) : ℝ := max t (1+(1-eq4Q r)*t)
def eq4D (t : ℝ) : ℝ := max 1 t

theorem equal_four_candidate_payoffs (r : ℝ) (hr : r^2=3)
    (hl : (1732050807:ℝ)/1000000000≤r) (hu : r≤(1732050808:ℝ)/1000000000) :
    h4F eq4A (eq4B r) (eq4C r) eq4D=4/3+r/3 ∧
    r4F eq4A (eq4B r) (eq4C r) eq4D=19/12+2*r/9 := by
  have e0 : (eq4A) (((0:ℝ)+(0:ℝ)*r))=((1:ℝ)+(0:ℝ)*r) := by
    unfold eq4A
    nlinarith only [hr]
  have e1 : (eq4A) (((1:ℝ)+(0:ℝ)*r))=((2:ℝ)+(0:ℝ)*r) := by
    unfold eq4A
    nlinarith only [hr]
  have e2 : (eq4B r) (((0:ℝ)+(0:ℝ)*r))=((1:ℝ)+(0:ℝ)*r) := by
    unfold eq4B eq4P
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e3 : (eq4B r) (((1:ℝ)+(0:ℝ)*r))=((0:ℝ)+((2:ℝ)/3)*r) := by
    unfold eq4B eq4P
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e4 : (eq4C r) (((0:ℝ)+(0:ℝ)*r))=((1:ℝ)+(0:ℝ)*r) := by
    unfold eq4C eq4Q
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e5 : (eq4C r) (((1:ℝ)+(0:ℝ)*r))=(((1:ℝ)/2)+((1:ℝ)/2)*r) := by
    unfold eq4C eq4Q
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e6 : (eq4D) (((0:ℝ)+(0:ℝ)*r))=((1:ℝ)+(0:ℝ)*r) := by
    unfold eq4D
    rw [max_eq_left (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e7 : (eq4D) (((1:ℝ)+(0:ℝ)*r))=((1:ℝ)+(0:ℝ)*r) := by
    unfold eq4D
    rw [max_eq_left (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e8 : (eq4B r) ((((3:ℝ)/4)+((1:ℝ)/4)*r))=(((3:ℝ)/4)+((1:ℝ)/4)*r) := by
    unfold eq4B eq4P
    rw [max_eq_left (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e9 : (eq4C r) ((((1:ℝ)/2)+((1:ℝ)/3)*r))=(((5:ℝ)/4)+((1:ℝ)/12)*r) := by
    unfold eq4C eq4Q
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e10 : (eq4D) ((((1:ℝ)/4)+((7:ℝ)/12)*r))=(((1:ℝ)/4)+((7:ℝ)/12)*r) := by
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e11 : (eq4A) ((((3:ℝ)/4)+((11:ℝ)/36)*r))=(((7:ℝ)/4)+((11:ℝ)/36)*r) := by
    unfold eq4A
    nlinarith only [hr]
  have e12 : (eq4A) ((((3:ℝ)/4)+((1:ℝ)/4)*r))=(((7:ℝ)/4)+((1:ℝ)/4)*r) := by
    unfold eq4A
    nlinarith only [hr]
  have e13 : (eq4C r) ((((3:ℝ)/2)+(0:ℝ)*r))=(((1:ℝ)/4)+((3:ℝ)/4)*r) := by
    unfold eq4C eq4Q
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e14 : (eq4D) ((((5:ℝ)/4)+((1:ℝ)/4)*r))=(((5:ℝ)/4)+((1:ℝ)/4)*r) := by
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e15 : (eq4B r) ((((13:ℝ)/12)+((5:ℝ)/12)*r))=(((13:ℝ)/12)+((5:ℝ)/12)*r) := by
    unfold eq4B eq4P
    rw [max_eq_left (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e16 : (eq4A) ((((1:ℝ)/2)+((1:ℝ)/3)*r))=(((3:ℝ)/2)+((1:ℝ)/3)*r) := by
    unfold eq4A
    nlinarith only [hr]
  have e17 : (eq4B r) ((((3:ℝ)/2)+(0:ℝ)*r))=(((3:ℝ)/2)+(0:ℝ)*r) := by
    unfold eq4B eq4P
    rw [max_eq_left (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e18 : (eq4D) (((1:ℝ)+((1:ℝ)/3)*r))=((1:ℝ)+((1:ℝ)/3)*r) := by
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e19 : (eq4C r) ((((4:ℝ)/3)+((2:ℝ)/9)*r))=(((4:ℝ)/3)+((2:ℝ)/9)*r) := by
    unfold eq4C eq4Q
    rw [max_eq_left (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e20 : (eq4A) ((((1:ℝ)/4)+((7:ℝ)/12)*r))=(((5:ℝ)/4)+((7:ℝ)/12)*r) := by
    unfold eq4A
    nlinarith only [hr]
  have e21 : (eq4B r) ((((5:ℝ)/4)+((1:ℝ)/4)*r))=(((5:ℝ)/4)+((1:ℝ)/4)*r) := by
    unfold eq4B eq4P
    rw [max_eq_left (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e22 : (eq4C r) (((1:ℝ)+((1:ℝ)/3)*r))=((1:ℝ)+((1:ℝ)/3)*r) := by
    unfold eq4C eq4Q
    rw [max_eq_left (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e23 : (eq4D) ((((7:ℝ)/6)+((7:ℝ)/18)*r))=(((7:ℝ)/6)+((7:ℝ)/18)*r) := by
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e24 : (eq4A) (((0:ℝ)+((2:ℝ)/3)*r))=((1:ℝ)+((2:ℝ)/3)*r) := by
    unfold eq4A
    nlinarith only [hr]
  have e25 : (eq4A) ((((1:ℝ)/2)+((1:ℝ)/2)*r))=(((3:ℝ)/2)+((1:ℝ)/2)*r) := by
    unfold eq4A
    nlinarith only [hr]
  have e26 : (eq4B r) (((2:ℝ)+(0:ℝ)*r))=((2:ℝ)+(0:ℝ)*r) := by
    unfold eq4B eq4P
    rw [max_eq_left (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e27 : (eq4B r) ((((1:ℝ)/2)+((1:ℝ)/2)*r))=(((1:ℝ)/2)+((1:ℝ)/2)*r) := by
    unfold eq4B eq4P
    rw [max_eq_left (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e28 : (eq4C r) (((2:ℝ)+(0:ℝ)*r))=((2:ℝ)+(0:ℝ)*r) := by
    unfold eq4C eq4Q
    rw [max_eq_left (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e29 : (eq4C r) (((0:ℝ)+((2:ℝ)/3)*r))=((2:ℝ)+((-1:ℝ)/3)*r) := by
    unfold eq4C eq4Q
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e30 : (eq4D) (((2:ℝ)+(0:ℝ)*r))=((2:ℝ)+(0:ℝ)*r) := by
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e31 : (eq4D) (((0:ℝ)+((2:ℝ)/3)*r))=((0:ℝ)+((2:ℝ)/3)*r) := by
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e32 : (eq4D) ((((1:ℝ)/2)+((1:ℝ)/2)*r))=(((1:ℝ)/2)+((1:ℝ)/2)*r) := by
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e33 : (eq4A) (((2:ℝ)+((-1:ℝ)/3)*r))=((3:ℝ)+((-1:ℝ)/3)*r) := by
    unfold eq4A
    nlinarith only [hr]
  have e34 : (eq4B r) ((((3:ℝ)/2)+((1:ℝ)/2)*r))=(((3:ℝ)/2)+((1:ℝ)/2)*r) := by
    unfold eq4B eq4P
    rw [max_eq_left (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e35 : (eq4C r) (((1:ℝ)+((2:ℝ)/3)*r))=((1:ℝ)+((2:ℝ)/3)*r) := by
    unfold eq4C eq4Q
    rw [max_eq_left (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e36 : (eq4D) (((1:ℝ)+((2:ℝ)/3)*r))=((1:ℝ)+((2:ℝ)/3)*r) := by
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e37 : (eq4D) ((((3:ℝ)/2)+((1:ℝ)/2)*r))=(((3:ℝ)/2)+((1:ℝ)/2)*r) := by
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have e38 : (eq4D) (((2:ℝ)+((-1:ℝ)/3)*r))=((2:ℝ)+((-1:ℝ)/3)*r) := by
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])] <;> nlinarith only [hr]
  have P01 : pairF (eq4A) (eq4B r)=((2:ℝ)+(0:ℝ)*r) := by
    unfold pairF
    have z : (eq4B r) 0=1 := by simpa using e2
    rw [z]
    simpa using e1
  have P02 : pairF (eq4A) (eq4C r)=((2:ℝ)+(0:ℝ)*r) := by
    unfold pairF
    have z : (eq4C r) 0=1 := by simpa using e4
    rw [z]
    simpa using e1
  have P03 : pairF (eq4A) (eq4D)=((2:ℝ)+(0:ℝ)*r) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e1
  have P10 : pairF (eq4B r) (eq4A)=((0:ℝ)+((2:ℝ)/3)*r) := by
    unfold pairF
    have z : (eq4A) 0=1 := by simpa using e0
    rw [z]
    simpa using e3
  have P12 : pairF (eq4B r) (eq4C r)=((0:ℝ)+((2:ℝ)/3)*r) := by
    unfold pairF
    have z : (eq4C r) 0=1 := by simpa using e4
    rw [z]
    simpa using e3
  have P13 : pairF (eq4B r) (eq4D)=((0:ℝ)+((2:ℝ)/3)*r) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e3
  have P20 : pairF (eq4C r) (eq4A)=(((1:ℝ)/2)+((1:ℝ)/2)*r) := by
    unfold pairF
    have z : (eq4A) 0=1 := by simpa using e0
    rw [z]
    simpa using e5
  have P21 : pairF (eq4C r) (eq4B r)=(((1:ℝ)/2)+((1:ℝ)/2)*r) := by
    unfold pairF
    have z : (eq4B r) 0=1 := by simpa using e2
    rw [z]
    simpa using e5
  have P23 : pairF (eq4C r) (eq4D)=(((1:ℝ)/2)+((1:ℝ)/2)*r) := by
    unfold pairF
    have z : (eq4D) 0=1 := by simpa using e6
    rw [z]
    simpa using e5
  have P30 : pairF (eq4D) (eq4A)=((1:ℝ)+(0:ℝ)*r) := by
    unfold pairF
    have z : (eq4A) 0=1 := by simpa using e0
    rw [z]
    simpa using e7
  have P31 : pairF (eq4D) (eq4B r)=((1:ℝ)+(0:ℝ)*r) := by
    unfold pairF
    have z : (eq4B r) 0=1 := by simpa using e2
    rw [z]
    simpa using e7
  have P32 : pairF (eq4D) (eq4C r)=((1:ℝ)+(0:ℝ)*r) := by
    unfold pairF
    have z : (eq4C r) 0=1 := by simpa using e4
    rw [z]
    simpa using e7
  have M01 : avgF (eq4A) (eq4B r)=((1:ℝ)+((1:ℝ)/3)*r) := by unfold avgF; rw [P01,P10]; ring
  have M02 : avgF (eq4A) (eq4C r)=(((5:ℝ)/4)+((1:ℝ)/4)*r) := by unfold avgF; rw [P02,P20]; ring
  have M03 : avgF (eq4A) (eq4D)=(((3:ℝ)/2)+(0:ℝ)*r) := by unfold avgF; rw [P03,P30]; ring
  have M10 : avgF (eq4B r) (eq4A)=((1:ℝ)+((1:ℝ)/3)*r) := by unfold avgF; rw [P10,P01]; ring
  have M12 : avgF (eq4B r) (eq4C r)=(((1:ℝ)/4)+((7:ℝ)/12)*r) := by unfold avgF; rw [P12,P21]; ring
  have M13 : avgF (eq4B r) (eq4D)=(((1:ℝ)/2)+((1:ℝ)/3)*r) := by unfold avgF; rw [P13,P31]; ring
  have M20 : avgF (eq4C r) (eq4A)=(((5:ℝ)/4)+((1:ℝ)/4)*r) := by unfold avgF; rw [P20,P02]; ring
  have M21 : avgF (eq4C r) (eq4B r)=(((1:ℝ)/4)+((7:ℝ)/12)*r) := by unfold avgF; rw [P21,P12]; ring
  have M23 : avgF (eq4C r) (eq4D)=(((3:ℝ)/4)+((1:ℝ)/4)*r) := by unfold avgF; rw [P23,P32]; ring
  have M30 : avgF (eq4D) (eq4A)=(((3:ℝ)/2)+(0:ℝ)*r) := by unfold avgF; rw [P30,P03]; ring
  have M31 : avgF (eq4D) (eq4B r)=(((1:ℝ)/2)+((1:ℝ)/3)*r) := by unfold avgF; rw [P31,P13]; ring
  have M32 : avgF (eq4D) (eq4C r)=(((3:ℝ)/4)+((1:ℝ)/4)*r) := by unfold avgF; rw [P32,P23]; ring
  have H0 : hF (eq4B r) (eq4C r) (eq4D)=(((3:ℝ)/4)+((11:ℝ)/36)*r) := by
    unfold hF
    rw [M23,M31,M12,e8,e9,e10]
    ring
  have H1 : hF (eq4A) (eq4C r) (eq4D)=(((13:ℝ)/12)+((5:ℝ)/12)*r) := by
    unfold hF
    rw [M23,M30,M02,e12,e13,e14]
    ring
  have H2 : hF (eq4A) (eq4B r) (eq4D)=(((4:ℝ)/3)+((2:ℝ)/9)*r) := by
    unfold hF
    rw [M13,M30,M01,e16,e17,e18]
    ring
  have H3 : hF (eq4A) (eq4B r) (eq4C r)=(((7:ℝ)/6)+((7:ℝ)/18)*r) := by
    unfold hF
    rw [M12,M20,M01,e20,e21,e22]
    ring
  have R012 : (eq4A) (pairF (eq4B r) (eq4C r))=((1:ℝ)+((2:ℝ)/3)*r) := by rw [P12,e24]
  have R013 : (eq4A) (pairF (eq4B r) (eq4D))=((1:ℝ)+((2:ℝ)/3)*r) := by rw [P13,e24]
  have R021 : (eq4A) (pairF (eq4C r) (eq4B r))=(((3:ℝ)/2)+((1:ℝ)/2)*r) := by rw [P21,e25]
  have R023 : (eq4A) (pairF (eq4C r) (eq4D))=(((3:ℝ)/2)+((1:ℝ)/2)*r) := by rw [P23,e25]
  have R031 : (eq4A) (pairF (eq4D) (eq4B r))=((2:ℝ)+(0:ℝ)*r) := by rw [P31,e1]
  have R032 : (eq4A) (pairF (eq4D) (eq4C r))=((2:ℝ)+(0:ℝ)*r) := by rw [P32,e1]
  have R102 : (eq4B r) (pairF (eq4A) (eq4C r))=((2:ℝ)+(0:ℝ)*r) := by rw [P02,e26]
  have R103 : (eq4B r) (pairF (eq4A) (eq4D))=((2:ℝ)+(0:ℝ)*r) := by rw [P03,e26]
  have R120 : (eq4B r) (pairF (eq4C r) (eq4A))=(((1:ℝ)/2)+((1:ℝ)/2)*r) := by rw [P20,e27]
  have R123 : (eq4B r) (pairF (eq4C r) (eq4D))=(((1:ℝ)/2)+((1:ℝ)/2)*r) := by rw [P23,e27]
  have R130 : (eq4B r) (pairF (eq4D) (eq4A))=((0:ℝ)+((2:ℝ)/3)*r) := by rw [P30,e3]
  have R132 : (eq4B r) (pairF (eq4D) (eq4C r))=((0:ℝ)+((2:ℝ)/3)*r) := by rw [P32,e3]
  have R201 : (eq4C r) (pairF (eq4A) (eq4B r))=((2:ℝ)+(0:ℝ)*r) := by rw [P01,e28]
  have R203 : (eq4C r) (pairF (eq4A) (eq4D))=((2:ℝ)+(0:ℝ)*r) := by rw [P03,e28]
  have R210 : (eq4C r) (pairF (eq4B r) (eq4A))=((2:ℝ)+((-1:ℝ)/3)*r) := by rw [P10,e29]
  have R213 : (eq4C r) (pairF (eq4B r) (eq4D))=((2:ℝ)+((-1:ℝ)/3)*r) := by rw [P13,e29]
  have R230 : (eq4C r) (pairF (eq4D) (eq4A))=(((1:ℝ)/2)+((1:ℝ)/2)*r) := by rw [P30,e5]
  have R231 : (eq4C r) (pairF (eq4D) (eq4B r))=(((1:ℝ)/2)+((1:ℝ)/2)*r) := by rw [P31,e5]
  have R301 : (eq4D) (pairF (eq4A) (eq4B r))=((2:ℝ)+(0:ℝ)*r) := by rw [P01,e30]
  have R302 : (eq4D) (pairF (eq4A) (eq4C r))=((2:ℝ)+(0:ℝ)*r) := by rw [P02,e30]
  have R310 : (eq4D) (pairF (eq4B r) (eq4A))=((0:ℝ)+((2:ℝ)/3)*r) := by rw [P10,e31]
  have R312 : (eq4D) (pairF (eq4B r) (eq4C r))=((0:ℝ)+((2:ℝ)/3)*r) := by rw [P12,e31]
  have R320 : (eq4D) (pairF (eq4C r) (eq4A))=(((1:ℝ)/2)+((1:ℝ)/2)*r) := by rw [P20,e32]
  have R321 : (eq4D) (pairF (eq4C r) (eq4B r))=(((1:ℝ)/2)+((1:ℝ)/2)*r) := by rw [P21,e32]
  constructor
  · unfold h4F
    rw [H0,H1,H2,H3,e11,e15,e19,e23]
    ring
  · unfold r4F
    rw [R123,R132,R213,R231,R312,R321,R023,R032,R203,R230,R302,R320,R013,R031,R103,R130,R301,R310,R012,R021,R102,R120,R201,R210]
    rw [e25,e24,e33,e34,e26,e27,e35,e28,e29,e36,e37,e30,e32,e38]
    ring

theorem equal_four_candidate_ratio :
    h4F eq4A (eq4B (Real.sqrt 3)) (eq4C (Real.sqrt 3)) eq4D/
      r4F eq4A (eq4B (Real.sqrt 3)) (eq4C (Real.sqrt 3)) eq4D=
    (816+100*Real.sqrt 3)/1019 := by
  let r:=Real.sqrt (3:ℝ)
  have hr : r^2=3 := Real.sq_sqrt (by norm_num)
  have r0 : 0≤r := Real.sqrt_nonneg _
  have hl : (1732050807:ℝ)/1000000000≤r := by
    by_contra! h
    nlinarith only [hr,r0,h,mul_nonneg (show 0≤r by exact r0) (show 0≤(1732050807:ℝ)/1000000000-r by linarith)]
  have hu : r≤(1732050808:ℝ)/1000000000 := by
    by_contra! h
    nlinarith only [hr,r0,h,mul_nonneg (show 0≤r by exact r0) (show 0≤r-(1732050808:ℝ)/1000000000 by linarith)]
  have V := equal_four_candidate_payoffs r hr hl hu
  change h4F eq4A (eq4B r) (eq4C r) eq4D/r4F eq4A (eq4B r) (eq4C r) eq4D=(816+100*r)/1019
  rw [V.1,V.2]
  apply (div_eq_iff (show 19/12+2*r/9≠0 by positivity)).2
  nlinarith only [hr]

#print axioms equal_four_candidate_payoffs
#print axioms equal_four_candidate_ratio
end
end OrderValue
