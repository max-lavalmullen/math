import Mathlib
namespace DecisionStoppingTiming.PrefixIncompatibility
noncomputable section
set_option maxHeartbeats 4000000
def V2 (x:Fin 4→Fin 8→ℝ):ℝ := max (max (x 0 0+x 0 1) (x 1 0+x 1 1)) (max (x 2 0+x 2 1) (x 3 0+x 3 1))+max (max (x 0 2+x 0 3) (x 1 2+x 1 3)) (max (x 2 2+x 2 3) (x 3 2+x 3 3))+max (max (x 0 4+x 0 5) (x 1 4+x 1 5)) (max (x 2 4+x 2 5) (x 3 4+x 3 5))+max (max (x 0 6+x 0 7) (x 1 6+x 1 7)) (max (x 2 6+x 2 7) (x 3 6+x 3 7))
def V3 (x:Fin 4→Fin 8→ℝ):ℝ := max (max (x 0 0) (x 1 0)) (max (x 2 0) (x 3 0))+max (max (x 0 1) (x 1 1)) (max (x 2 1) (x 3 1))+max (max (x 0 2) (x 1 2)) (max (x 2 2) (x 3 2))+max (max (x 0 3) (x 1 3)) (max (x 2 3) (x 3 3))+max (max (x 0 4) (x 1 4)) (max (x 2 4) (x 3 4))+max (max (x 0 5) (x 1 5)) (max (x 2 5) (x 3 5))+max (max (x 0 6) (x 1 6)) (max (x 2 6) (x 3 6))+max (max (x 0 7) (x 1 7)) (max (x 2 7) (x 3 7))
theorem lower0 (x:Fin 4→Fin 8→ℝ) (P:∀ a h,0≤x a h)
    (E00: x 0 0+x 0 1+x 0 2+x 0 3+x 0 4+x 0 5+x 0 6+x 0 7=(1:ℝ)/4)
    (E01: x 0 4+x 0 5+x 0 6+x 0 7=(3:ℝ)/20)
    (E02: x 0 2+x 0 3+x 0 6+x 0 7=(3:ℝ)/20)
    (E03: x 0 1+x 0 3+x 0 5+x 0 7=(1:ℝ)/20)
    (E10: x 1 0+x 1 1+x 1 2+x 1 3+x 1 4+x 1 5+x 1 6+x 1 7=(1:ℝ)/4)
    (E11: x 1 4+x 1 5+x 1 6+x 1 7=(3:ℝ)/20)
    (E12: x 1 2+x 1 3+x 1 6+x 1 7=(1:ℝ)/20)
    (E13: x 1 1+x 1 3+x 1 5+x 1 7=(3:ℝ)/20)
    (E20: x 2 0+x 2 1+x 2 2+x 2 3+x 2 4+x 2 5+x 2 6+x 2 7=(1:ℝ)/4)
    (E21: x 2 4+x 2 5+x 2 6+x 2 7=(1:ℝ)/20)
    (E22: x 2 2+x 2 3+x 2 6+x 2 7=(1:ℝ)/8)
    (E23: x 2 1+x 2 3+x 2 5+x 2 7=(1:ℝ)/10)
    (E30: x 3 0+x 3 1+x 3 2+x 3 3+x 3 4+x 3 5+x 3 6+x 3 7=(1:ℝ)/4)
    (E31: x 3 4+x 3 5+x 3 6+x 3 7=(3:ℝ)/20)
    (E32: x 3 2+x 3 3+x 3 6+x 3 7=(7:ℝ)/40)
    (E33: x 3 1+x 3 3+x 3 5+x 3 7=(1:ℝ)/8)
    : (3:ℝ)/8≤V2 x:=by
  have L2:(1)*((x 1 0+x 1 1)) ≤ max (max (x 0 0+x 0 1) (x 1 0+x 1 1)) (max (x 2 0+x 2 1) (x 3 0+x 3 1)):=by
    have A1:(x 1 0+x 1 1) ≤ max (max (x 0 0+x 0 1) (x 1 0+x 1 1)) (max (x 2 0+x 2 1) (x 3 0+x 3 1)):=(le_max_right _ _).trans (le_max_left _ _)
    linarith only [A1]
  have L3:(1)*((x 3 2+x 3 3)) ≤ max (max (x 0 2+x 0 3) (x 1 2+x 1 3)) (max (x 2 2+x 2 3) (x 3 2+x 3 3)):=by
    have A3:(x 3 2+x 3 3) ≤ max (max (x 0 2+x 0 3) (x 1 2+x 1 3)) (max (x 2 2+x 2 3) (x 3 2+x 3 3)):=(le_max_right _ _).trans (le_max_right _ _)
    linarith only [A3]
  have L4:(1)*((x 1 4+x 1 5)) ≤ max (max (x 0 4+x 0 5) (x 1 4+x 1 5)) (max (x 2 4+x 2 5) (x 3 4+x 3 5)):=by
    have A1:(x 1 4+x 1 5) ≤ max (max (x 0 4+x 0 5) (x 1 4+x 1 5)) (max (x 2 4+x 2 5) (x 3 4+x 3 5)):=(le_max_right _ _).trans (le_max_left _ _)
    linarith only [A1]
  have L5:(1)*((x 3 6+x 3 7)) ≤ max (max (x 0 6+x 0 7) (x 1 6+x 1 7)) (max (x 2 6+x 2 7) (x 3 6+x 3 7)):=by
    have A3:(x 3 6+x 3 7) ≤ max (max (x 0 6+x 0 7) (x 1 6+x 1 7)) (max (x 2 6+x 2 7) (x 3 6+x 3 7)):=(le_max_right _ _).trans (le_max_right _ _)
    linarith only [A3]
  unfold V2
  linarith only [L2,L3,L4,L5,E00,E01,E02,E03,E10,E11,E12,E13,E20,E21,E22,E23,E30,E31,E32,E33,P 0 0,P 0 1,P 0 2,P 0 3,P 0 4,P 0 5,P 0 6,P 0 7,P 1 0,P 1 1,P 1 2,P 1 3,P 1 4,P 1 5,P 1 6,P 1 7,P 2 0,P 2 1,P 2 2,P 2 3,P 2 4,P 2 5,P 2 6,P 2 7,P 3 0,P 3 1,P 3 2,P 3 3,P 3 4,P 3 5,P 3 6,P 3 7]
theorem lower1 (x:Fin 4→Fin 8→ℝ) (P:∀ a h,0≤x a h)
    (E00: x 0 0+x 0 1+x 0 2+x 0 3+x 0 4+x 0 5+x 0 6+x 0 7=(1:ℝ)/4)
    (E01: x 0 4+x 0 5+x 0 6+x 0 7=(3:ℝ)/20)
    (E02: x 0 2+x 0 3+x 0 6+x 0 7=(3:ℝ)/20)
    (E03: x 0 1+x 0 3+x 0 5+x 0 7=(1:ℝ)/20)
    (E10: x 1 0+x 1 1+x 1 2+x 1 3+x 1 4+x 1 5+x 1 6+x 1 7=(1:ℝ)/4)
    (E11: x 1 4+x 1 5+x 1 6+x 1 7=(3:ℝ)/20)
    (E12: x 1 2+x 1 3+x 1 6+x 1 7=(1:ℝ)/20)
    (E13: x 1 1+x 1 3+x 1 5+x 1 7=(3:ℝ)/20)
    (E20: x 2 0+x 2 1+x 2 2+x 2 3+x 2 4+x 2 5+x 2 6+x 2 7=(1:ℝ)/4)
    (E21: x 2 4+x 2 5+x 2 6+x 2 7=(1:ℝ)/20)
    (E22: x 2 2+x 2 3+x 2 6+x 2 7=(1:ℝ)/8)
    (E23: x 2 1+x 2 3+x 2 5+x 2 7=(1:ℝ)/10)
    (E30: x 3 0+x 3 1+x 3 2+x 3 3+x 3 4+x 3 5+x 3 6+x 3 7=(1:ℝ)/4)
    (E31: x 3 4+x 3 5+x 3 6+x 3 7=(3:ℝ)/20)
    (E32: x 3 2+x 3 3+x 3 6+x 3 7=(7:ℝ)/40)
    (E33: x 3 1+x 3 3+x 3 5+x 3 7=(1:ℝ)/8)
    : (23:ℝ)/60≤V3 x:=by
  have L6:((1:ℝ)/3)*((x 1 0))+((2:ℝ)/3)*((x 2 0)) ≤ max (max (x 0 0) (x 1 0)) (max (x 2 0) (x 3 0)):=by
    have A1:(x 1 0) ≤ max (max (x 0 0) (x 1 0)) (max (x 2 0) (x 3 0)):=(le_max_right _ _).trans (le_max_left _ _)
    have A2:(x 2 0) ≤ max (max (x 0 0) (x 1 0)) (max (x 2 0) (x 3 0)):=(le_max_left _ _).trans (le_max_right _ _)
    linarith only [A1,A2]
  have L7:((1:ℝ)/3)*((x 1 1))+((2:ℝ)/3)*((x 2 1)) ≤ max (max (x 0 1) (x 1 1)) (max (x 2 1) (x 3 1)):=by
    have A1:(x 1 1) ≤ max (max (x 0 1) (x 1 1)) (max (x 2 1) (x 3 1)):=(le_max_right _ _).trans (le_max_left _ _)
    have A2:(x 2 1) ≤ max (max (x 0 1) (x 1 1)) (max (x 2 1) (x 3 1)):=(le_max_left _ _).trans (le_max_right _ _)
    linarith only [A1,A2]
  have L8:((1:ℝ)/3)*((x 0 2))+((2:ℝ)/3)*((x 2 2)) ≤ max (max (x 0 2) (x 1 2)) (max (x 2 2) (x 3 2)):=by
    have A0:(x 0 2) ≤ max (max (x 0 2) (x 1 2)) (max (x 2 2) (x 3 2)):=(le_max_left _ _).trans (le_max_left _ _)
    have A2:(x 2 2) ≤ max (max (x 0 2) (x 1 2)) (max (x 2 2) (x 3 2)):=(le_max_left _ _).trans (le_max_right _ _)
    linarith only [A0,A2]
  have L9:((2:ℝ)/3)*((x 2 3))+((1:ℝ)/3)*((x 3 3)) ≤ max (max (x 0 3) (x 1 3)) (max (x 2 3) (x 3 3)):=by
    have A2:(x 2 3) ≤ max (max (x 0 3) (x 1 3)) (max (x 2 3) (x 3 3)):=(le_max_left _ _).trans (le_max_right _ _)
    have A3:(x 3 3) ≤ max (max (x 0 3) (x 1 3)) (max (x 2 3) (x 3 3)):=(le_max_right _ _).trans (le_max_right _ _)
    linarith only [A2,A3]
  have L10:((1:ℝ)/3)*((x 0 4))+((2:ℝ)/3)*((x 1 4)) ≤ max (max (x 0 4) (x 1 4)) (max (x 2 4) (x 3 4)):=by
    have A0:(x 0 4) ≤ max (max (x 0 4) (x 1 4)) (max (x 2 4) (x 3 4)):=(le_max_left _ _).trans (le_max_left _ _)
    have A1:(x 1 4) ≤ max (max (x 0 4) (x 1 4)) (max (x 2 4) (x 3 4)):=(le_max_right _ _).trans (le_max_left _ _)
    linarith only [A0,A1]
  have L11:((2:ℝ)/3)*((x 1 5))+((1:ℝ)/3)*((x 3 5)) ≤ max (max (x 0 5) (x 1 5)) (max (x 2 5) (x 3 5)):=by
    have A1:(x 1 5) ≤ max (max (x 0 5) (x 1 5)) (max (x 2 5) (x 3 5)):=(le_max_right _ _).trans (le_max_left _ _)
    have A3:(x 3 5) ≤ max (max (x 0 5) (x 1 5)) (max (x 2 5) (x 3 5)):=(le_max_right _ _).trans (le_max_right _ _)
    linarith only [A1,A3]
  have L12:((2:ℝ)/3)*((x 0 6))+((1:ℝ)/3)*((x 3 6)) ≤ max (max (x 0 6) (x 1 6)) (max (x 2 6) (x 3 6)):=by
    have A0:(x 0 6) ≤ max (max (x 0 6) (x 1 6)) (max (x 2 6) (x 3 6)):=(le_max_left _ _).trans (le_max_left _ _)
    have A3:(x 3 6) ≤ max (max (x 0 6) (x 1 6)) (max (x 2 6) (x 3 6)):=(le_max_right _ _).trans (le_max_right _ _)
    linarith only [A0,A3]
  have L13:((1:ℝ)/3)*((x 0 7))+((2:ℝ)/3)*((x 3 7)) ≤ max (max (x 0 7) (x 1 7)) (max (x 2 7) (x 3 7)):=by
    have A0:(x 0 7) ≤ max (max (x 0 7) (x 1 7)) (max (x 2 7) (x 3 7)):=(le_max_left _ _).trans (le_max_left _ _)
    have A3:(x 3 7) ≤ max (max (x 0 7) (x 1 7)) (max (x 2 7) (x 3 7)):=(le_max_right _ _).trans (le_max_right _ _)
    linarith only [A0,A3]
  unfold V3
  linarith only [L6,L7,L8,L9,L10,L11,L12,L13,E00,E01,E02,E03,E10,E11,E12,E13,E20,E21,E22,E23,E30,E31,E32,E33,P 0 0,P 0 1,P 0 2,P 0 3,P 0 4,P 0 5,P 0 6,P 0 7,P 1 0,P 1 1,P 1 2,P 1 3,P 1 4,P 1 5,P 1 6,P 1 7,P 2 0,P 2 1,P 2 2,P 2 3,P 2 4,P 2 5,P 2 6,P 2 7,P 3 0,P 3 1,P 3 2,P 3 3,P 3 4,P 3 5,P 3 6,P 3 7]
theorem lower2 (x:Fin 4→Fin 8→ℝ) (P:∀ a h,0≤x a h)
    (E00: x 0 0+x 0 1+x 0 2+x 0 3+x 0 4+x 0 5+x 0 6+x 0 7=(1:ℝ)/4)
    (E01: x 0 4+x 0 5+x 0 6+x 0 7=(3:ℝ)/20)
    (E02: x 0 2+x 0 3+x 0 6+x 0 7=(3:ℝ)/20)
    (E03: x 0 1+x 0 3+x 0 5+x 0 7=(1:ℝ)/20)
    (E10: x 1 0+x 1 1+x 1 2+x 1 3+x 1 4+x 1 5+x 1 6+x 1 7=(1:ℝ)/4)
    (E11: x 1 4+x 1 5+x 1 6+x 1 7=(3:ℝ)/20)
    (E12: x 1 2+x 1 3+x 1 6+x 1 7=(1:ℝ)/20)
    (E13: x 1 1+x 1 3+x 1 5+x 1 7=(3:ℝ)/20)
    (E20: x 2 0+x 2 1+x 2 2+x 2 3+x 2 4+x 2 5+x 2 6+x 2 7=(1:ℝ)/4)
    (E21: x 2 4+x 2 5+x 2 6+x 2 7=(1:ℝ)/20)
    (E22: x 2 2+x 2 3+x 2 6+x 2 7=(1:ℝ)/8)
    (E23: x 2 1+x 2 3+x 2 5+x 2 7=(1:ℝ)/10)
    (E30: x 3 0+x 3 1+x 3 2+x 3 3+x 3 4+x 3 5+x 3 6+x 3 7=(1:ℝ)/4)
    (E31: x 3 4+x 3 5+x 3 6+x 3 7=(3:ℝ)/20)
    (E32: x 3 2+x 3 3+x 3 6+x 3 7=(7:ℝ)/40)
    (E33: x 3 1+x 3 3+x 3 5+x 3 7=(1:ℝ)/8)
    : (23:ℝ)/30≤V2 x+V3 x:=by
  have L2:(1)*((x 2 0+x 2 1)) ≤ max (max (x 0 0+x 0 1) (x 1 0+x 1 1)) (max (x 2 0+x 2 1) (x 3 0+x 3 1)):=by
    have A2:(x 2 0+x 2 1) ≤ max (max (x 0 0+x 0 1) (x 1 0+x 1 1)) (max (x 2 0+x 2 1) (x 3 0+x 3 1)):=(le_max_left _ _).trans (le_max_right _ _)
    linarith only [A2]
  have L3:(1)*((x 2 2+x 2 3)) ≤ max (max (x 0 2+x 0 3) (x 1 2+x 1 3)) (max (x 2 2+x 2 3) (x 3 2+x 3 3)):=by
    have A2:(x 2 2+x 2 3) ≤ max (max (x 0 2+x 0 3) (x 1 2+x 1 3)) (max (x 2 2+x 2 3) (x 3 2+x 3 3)):=(le_max_left _ _).trans (le_max_right _ _)
    linarith only [A2]
  have L4:(1)*((x 1 4+x 1 5)) ≤ max (max (x 0 4+x 0 5) (x 1 4+x 1 5)) (max (x 2 4+x 2 5) (x 3 4+x 3 5)):=by
    have A1:(x 1 4+x 1 5) ≤ max (max (x 0 4+x 0 5) (x 1 4+x 1 5)) (max (x 2 4+x 2 5) (x 3 4+x 3 5)):=(le_max_right _ _).trans (le_max_left _ _)
    linarith only [A1]
  have L5:((2:ℝ)/3)*((x 0 6+x 0 7))+((1:ℝ)/3)*((x 3 6+x 3 7)) ≤ max (max (x 0 6+x 0 7) (x 1 6+x 1 7)) (max (x 2 6+x 2 7) (x 3 6+x 3 7)):=by
    have A0:(x 0 6+x 0 7) ≤ max (max (x 0 6+x 0 7) (x 1 6+x 1 7)) (max (x 2 6+x 2 7) (x 3 6+x 3 7)):=(le_max_left _ _).trans (le_max_left _ _)
    have A3:(x 3 6+x 3 7) ≤ max (max (x 0 6+x 0 7) (x 1 6+x 1 7)) (max (x 2 6+x 2 7) (x 3 6+x 3 7)):=(le_max_right _ _).trans (le_max_right _ _)
    linarith only [A0,A3]
  have L6:((2:ℝ)/3)*((x 1 0))+((1:ℝ)/3)*((x 2 0)) ≤ max (max (x 0 0) (x 1 0)) (max (x 2 0) (x 3 0)):=by
    have A1:(x 1 0) ≤ max (max (x 0 0) (x 1 0)) (max (x 2 0) (x 3 0)):=(le_max_right _ _).trans (le_max_left _ _)
    have A2:(x 2 0) ≤ max (max (x 0 0) (x 1 0)) (max (x 2 0) (x 3 0)):=(le_max_left _ _).trans (le_max_right _ _)
    linarith only [A1,A2]
  have L7:((2:ℝ)/3)*((x 1 1))+((1:ℝ)/3)*((x 2 1)) ≤ max (max (x 0 1) (x 1 1)) (max (x 2 1) (x 3 1)):=by
    have A1:(x 1 1) ≤ max (max (x 0 1) (x 1 1)) (max (x 2 1) (x 3 1)):=(le_max_right _ _).trans (le_max_left _ _)
    have A2:(x 2 1) ≤ max (max (x 0 1) (x 1 1)) (max (x 2 1) (x 3 1)):=(le_max_left _ _).trans (le_max_right _ _)
    linarith only [A1,A2]
  have L8:((2:ℝ)/3)*((x 0 2))+((1:ℝ)/3)*((x 2 2)) ≤ max (max (x 0 2) (x 1 2)) (max (x 2 2) (x 3 2)):=by
    have A0:(x 0 2) ≤ max (max (x 0 2) (x 1 2)) (max (x 2 2) (x 3 2)):=(le_max_left _ _).trans (le_max_left _ _)
    have A2:(x 2 2) ≤ max (max (x 0 2) (x 1 2)) (max (x 2 2) (x 3 2)):=(le_max_left _ _).trans (le_max_right _ _)
    linarith only [A0,A2]
  have L9:((1:ℝ)/3)*((x 2 3))+((2:ℝ)/3)*((x 3 3)) ≤ max (max (x 0 3) (x 1 3)) (max (x 2 3) (x 3 3)):=by
    have A2:(x 2 3) ≤ max (max (x 0 3) (x 1 3)) (max (x 2 3) (x 3 3)):=(le_max_left _ _).trans (le_max_right _ _)
    have A3:(x 3 3) ≤ max (max (x 0 3) (x 1 3)) (max (x 2 3) (x 3 3)):=(le_max_right _ _).trans (le_max_right _ _)
    linarith only [A2,A3]
  have L10:((2:ℝ)/3)*((x 0 4))+((1:ℝ)/3)*((x 1 4)) ≤ max (max (x 0 4) (x 1 4)) (max (x 2 4) (x 3 4)):=by
    have A0:(x 0 4) ≤ max (max (x 0 4) (x 1 4)) (max (x 2 4) (x 3 4)):=(le_max_left _ _).trans (le_max_left _ _)
    have A1:(x 1 4) ≤ max (max (x 0 4) (x 1 4)) (max (x 2 4) (x 3 4)):=(le_max_right _ _).trans (le_max_left _ _)
    linarith only [A0,A1]
  have L11:((1:ℝ)/3)*((x 1 5))+((2:ℝ)/3)*((x 3 5)) ≤ max (max (x 0 5) (x 1 5)) (max (x 2 5) (x 3 5)):=by
    have A1:(x 1 5) ≤ max (max (x 0 5) (x 1 5)) (max (x 2 5) (x 3 5)):=(le_max_right _ _).trans (le_max_left _ _)
    have A3:(x 3 5) ≤ max (max (x 0 5) (x 1 5)) (max (x 2 5) (x 3 5)):=(le_max_right _ _).trans (le_max_right _ _)
    linarith only [A1,A3]
  have L12:((2:ℝ)/3)*((x 0 6))+((1:ℝ)/3)*((x 3 6)) ≤ max (max (x 0 6) (x 1 6)) (max (x 2 6) (x 3 6)):=by
    have A0:(x 0 6) ≤ max (max (x 0 6) (x 1 6)) (max (x 2 6) (x 3 6)):=(le_max_left _ _).trans (le_max_left _ _)
    have A3:(x 3 6) ≤ max (max (x 0 6) (x 1 6)) (max (x 2 6) (x 3 6)):=(le_max_right _ _).trans (le_max_right _ _)
    linarith only [A0,A3]
  have L13:(1)*((x 3 7)) ≤ max (max (x 0 7) (x 1 7)) (max (x 2 7) (x 3 7)):=by
    have A3:(x 3 7) ≤ max (max (x 0 7) (x 1 7)) (max (x 2 7) (x 3 7)):=(le_max_right _ _).trans (le_max_right _ _)
    linarith only [A3]
  unfold V2 V3
  linarith only [L2,L3,L4,L5,L6,L7,L8,L9,L10,L11,L12,L13,E00,E01,E02,E03,E10,E11,E12,E13,E20,E21,E22,E23,E30,E31,E32,E33,P 0 0,P 0 1,P 0 2,P 0 3,P 0 4,P 0 5,P 0 6,P 0 7,P 1 0,P 1 1,P 1 2,P 1 3,P 1 4,P 1 5,P 1 6,P 1 7,P 2 0,P 2 1,P 2 2,P 2 3,P 2 4,P 2 5,P 2 6,P 2 7,P 3 0,P 3 1,P 3 2,P 3 3,P 3 4,P 3 5,P 3 6,P 3 7]
def witness0 (a:Fin 4) (h:Fin 8):ℝ:= if a.val=0 then (if h.val=0 then (0:ℝ)/1 else if h.val=1 then (0:ℝ)/1 else if h.val=2 then (1:ℝ)/20 else if h.val=3 then (1:ℝ)/20 else if h.val=4 then (1:ℝ)/10 else if h.val=5 then (0:ℝ)/1 else if h.val=6 then (1:ℝ)/20 else if h.val=7 then (0:ℝ)/1 else 0) else if a.val=1 then (if h.val=0 then (0:ℝ)/1 else if h.val=1 then (1:ℝ)/10 else if h.val=2 then (0:ℝ)/1 else if h.val=3 then (0:ℝ)/1 else if h.val=4 then (1:ℝ)/10 else if h.val=5 then (0:ℝ)/1 else if h.val=6 then (0:ℝ)/1 else if h.val=7 then (1:ℝ)/20 else 0) else if a.val=2 then (if h.val=0 then (1:ℝ)/20 else if h.val=1 then (1:ℝ)/20 else if h.val=2 then (1:ℝ)/10 else if h.val=3 then (0:ℝ)/1 else if h.val=4 then (0:ℝ)/1 else if h.val=5 then (1:ℝ)/40 else if h.val=6 then (0:ℝ)/1 else if h.val=7 then (1:ℝ)/40 else 0) else if a.val=3 then (if h.val=0 then (0:ℝ)/1 else if h.val=1 then (0:ℝ)/1 else if h.val=2 then (1:ℝ)/10 else if h.val=3 then (0:ℝ)/1 else if h.val=4 then (1:ℝ)/40 else if h.val=5 then (1:ℝ)/20 else if h.val=6 then (0:ℝ)/1 else if h.val=7 then (3:ℝ)/40 else 0) else 0
theorem witness0_value:V2 witness0=(3:ℝ)/8:=by norm_num [V2,witness0,Fin.val_natCast]
theorem witness0_nonneg (a:Fin 4) (h:Fin 8):0≤witness0 a h:=by fin_cases a <;> fin_cases h <;> norm_num [witness0,Fin.val_natCast]
theorem witness0_m00:witness0 0 0+witness0 0 1+witness0 0 2+witness0 0 3+witness0 0 4+witness0 0 5+witness0 0 6+witness0 0 7=(1:ℝ)/4:=by norm_num [witness0,Fin.val_natCast]
theorem witness0_m01:witness0 0 4+witness0 0 5+witness0 0 6+witness0 0 7=(3:ℝ)/20:=by norm_num [witness0,Fin.val_natCast]
theorem witness0_m02:witness0 0 2+witness0 0 3+witness0 0 6+witness0 0 7=(3:ℝ)/20:=by norm_num [witness0,Fin.val_natCast]
theorem witness0_m03:witness0 0 1+witness0 0 3+witness0 0 5+witness0 0 7=(1:ℝ)/20:=by norm_num [witness0,Fin.val_natCast]
theorem witness0_m10:witness0 1 0+witness0 1 1+witness0 1 2+witness0 1 3+witness0 1 4+witness0 1 5+witness0 1 6+witness0 1 7=(1:ℝ)/4:=by norm_num [witness0,Fin.val_natCast]
theorem witness0_m11:witness0 1 4+witness0 1 5+witness0 1 6+witness0 1 7=(3:ℝ)/20:=by norm_num [witness0,Fin.val_natCast]
theorem witness0_m12:witness0 1 2+witness0 1 3+witness0 1 6+witness0 1 7=(1:ℝ)/20:=by norm_num [witness0,Fin.val_natCast]
theorem witness0_m13:witness0 1 1+witness0 1 3+witness0 1 5+witness0 1 7=(3:ℝ)/20:=by norm_num [witness0,Fin.val_natCast]
theorem witness0_m20:witness0 2 0+witness0 2 1+witness0 2 2+witness0 2 3+witness0 2 4+witness0 2 5+witness0 2 6+witness0 2 7=(1:ℝ)/4:=by norm_num [witness0,Fin.val_natCast]
theorem witness0_m21:witness0 2 4+witness0 2 5+witness0 2 6+witness0 2 7=(1:ℝ)/20:=by norm_num [witness0,Fin.val_natCast]
theorem witness0_m22:witness0 2 2+witness0 2 3+witness0 2 6+witness0 2 7=(1:ℝ)/8:=by norm_num [witness0,Fin.val_natCast]
theorem witness0_m23:witness0 2 1+witness0 2 3+witness0 2 5+witness0 2 7=(1:ℝ)/10:=by norm_num [witness0,Fin.val_natCast]
theorem witness0_m30:witness0 3 0+witness0 3 1+witness0 3 2+witness0 3 3+witness0 3 4+witness0 3 5+witness0 3 6+witness0 3 7=(1:ℝ)/4:=by norm_num [witness0,Fin.val_natCast]
theorem witness0_m31:witness0 3 4+witness0 3 5+witness0 3 6+witness0 3 7=(3:ℝ)/20:=by norm_num [witness0,Fin.val_natCast]
theorem witness0_m32:witness0 3 2+witness0 3 3+witness0 3 6+witness0 3 7=(7:ℝ)/40:=by norm_num [witness0,Fin.val_natCast]
theorem witness0_m33:witness0 3 1+witness0 3 3+witness0 3 5+witness0 3 7=(1:ℝ)/8:=by norm_num [witness0,Fin.val_natCast]
def witness1 (a:Fin 4) (h:Fin 8):ℝ:= if a.val=0 then (if h.val=0 then (1:ℝ)/30 else if h.val=1 then (0:ℝ)/1 else if h.val=2 then (1:ℝ)/15 else if h.val=3 then (0:ℝ)/1 else if h.val=4 then (1:ℝ)/15 else if h.val=5 then (0:ℝ)/1 else if h.val=6 then (1:ℝ)/30 else if h.val=7 then (1:ℝ)/20 else 0) else if a.val=1 then (if h.val=0 then (1:ℝ)/30 else if h.val=1 then (1:ℝ)/15 else if h.val=2 then (0:ℝ)/1 else if h.val=3 then (0:ℝ)/1 else if h.val=4 then (1:ℝ)/15 else if h.val=5 then (1:ℝ)/30 else if h.val=6 then (0:ℝ)/1 else if h.val=7 then (1:ℝ)/20 else 0) else if a.val=2 then (if h.val=0 then (1:ℝ)/30 else if h.val=1 then (1:ℝ)/15 else if h.val=2 then (1:ℝ)/15 else if h.val=3 then (1:ℝ)/30 else if h.val=4 then (1:ℝ)/40 else if h.val=5 then (0:ℝ)/1 else if h.val=6 then (1:ℝ)/40 else if h.val=7 then (0:ℝ)/1 else 0) else if a.val=3 then (if h.val=0 then (0:ℝ)/1 else if h.val=1 then (1:ℝ)/120 else if h.val=2 then (7:ℝ)/120 else if h.val=3 then (1:ℝ)/30 else if h.val=4 then (1:ℝ)/30 else if h.val=5 then (1:ℝ)/30 else if h.val=6 then (1:ℝ)/30 else if h.val=7 then (1:ℝ)/20 else 0) else 0
theorem witness1_value:V3 witness1=(23:ℝ)/60:=by norm_num [V3,witness1,Fin.val_natCast]
theorem witness1_nonneg (a:Fin 4) (h:Fin 8):0≤witness1 a h:=by fin_cases a <;> fin_cases h <;> norm_num [witness1,Fin.val_natCast]
theorem witness1_m00:witness1 0 0+witness1 0 1+witness1 0 2+witness1 0 3+witness1 0 4+witness1 0 5+witness1 0 6+witness1 0 7=(1:ℝ)/4:=by norm_num [witness1,Fin.val_natCast]
theorem witness1_m01:witness1 0 4+witness1 0 5+witness1 0 6+witness1 0 7=(3:ℝ)/20:=by norm_num [witness1,Fin.val_natCast]
theorem witness1_m02:witness1 0 2+witness1 0 3+witness1 0 6+witness1 0 7=(3:ℝ)/20:=by norm_num [witness1,Fin.val_natCast]
theorem witness1_m03:witness1 0 1+witness1 0 3+witness1 0 5+witness1 0 7=(1:ℝ)/20:=by norm_num [witness1,Fin.val_natCast]
theorem witness1_m10:witness1 1 0+witness1 1 1+witness1 1 2+witness1 1 3+witness1 1 4+witness1 1 5+witness1 1 6+witness1 1 7=(1:ℝ)/4:=by norm_num [witness1,Fin.val_natCast]
theorem witness1_m11:witness1 1 4+witness1 1 5+witness1 1 6+witness1 1 7=(3:ℝ)/20:=by norm_num [witness1,Fin.val_natCast]
theorem witness1_m12:witness1 1 2+witness1 1 3+witness1 1 6+witness1 1 7=(1:ℝ)/20:=by norm_num [witness1,Fin.val_natCast]
theorem witness1_m13:witness1 1 1+witness1 1 3+witness1 1 5+witness1 1 7=(3:ℝ)/20:=by norm_num [witness1,Fin.val_natCast]
theorem witness1_m20:witness1 2 0+witness1 2 1+witness1 2 2+witness1 2 3+witness1 2 4+witness1 2 5+witness1 2 6+witness1 2 7=(1:ℝ)/4:=by norm_num [witness1,Fin.val_natCast]
theorem witness1_m21:witness1 2 4+witness1 2 5+witness1 2 6+witness1 2 7=(1:ℝ)/20:=by norm_num [witness1,Fin.val_natCast]
theorem witness1_m22:witness1 2 2+witness1 2 3+witness1 2 6+witness1 2 7=(1:ℝ)/8:=by norm_num [witness1,Fin.val_natCast]
theorem witness1_m23:witness1 2 1+witness1 2 3+witness1 2 5+witness1 2 7=(1:ℝ)/10:=by norm_num [witness1,Fin.val_natCast]
theorem witness1_m30:witness1 3 0+witness1 3 1+witness1 3 2+witness1 3 3+witness1 3 4+witness1 3 5+witness1 3 6+witness1 3 7=(1:ℝ)/4:=by norm_num [witness1,Fin.val_natCast]
theorem witness1_m31:witness1 3 4+witness1 3 5+witness1 3 6+witness1 3 7=(3:ℝ)/20:=by norm_num [witness1,Fin.val_natCast]
theorem witness1_m32:witness1 3 2+witness1 3 3+witness1 3 6+witness1 3 7=(7:ℝ)/40:=by norm_num [witness1,Fin.val_natCast]
theorem witness1_m33:witness1 3 1+witness1 3 3+witness1 3 5+witness1 3 7=(1:ℝ)/8:=by norm_num [witness1,Fin.val_natCast]

theorem witness1_sum:V2 witness1+V3 witness1=(23:ℝ)/30:=by norm_num [V2,V3,witness1,Fin.val_natCast]
#print axioms witness1_sum
#print axioms lower0
#print axioms lower1
#print axioms lower2
#print axioms witness0_value
#print axioms witness1_value
def admissible (x:Fin 4→Fin 8→ℝ):Prop := (∀ a h,0≤x a h) ∧
  (x 0 0+x 0 1+x 0 2+x 0 3+x 0 4+x 0 5+x 0 6+x 0 7=(1:ℝ)/4) ∧
  (x 0 4+x 0 5+x 0 6+x 0 7=(3:ℝ)/20) ∧
  (x 0 2+x 0 3+x 0 6+x 0 7=(3:ℝ)/20) ∧
  (x 0 1+x 0 3+x 0 5+x 0 7=(1:ℝ)/20) ∧
  (x 1 0+x 1 1+x 1 2+x 1 3+x 1 4+x 1 5+x 1 6+x 1 7=(1:ℝ)/4) ∧
  (x 1 4+x 1 5+x 1 6+x 1 7=(3:ℝ)/20) ∧
  (x 1 2+x 1 3+x 1 6+x 1 7=(1:ℝ)/20) ∧
  (x 1 1+x 1 3+x 1 5+x 1 7=(3:ℝ)/20) ∧
  (x 2 0+x 2 1+x 2 2+x 2 3+x 2 4+x 2 5+x 2 6+x 2 7=(1:ℝ)/4) ∧
  (x 2 4+x 2 5+x 2 6+x 2 7=(1:ℝ)/20) ∧
  (x 2 2+x 2 3+x 2 6+x 2 7=(1:ℝ)/8) ∧
  (x 2 1+x 2 3+x 2 5+x 2 7=(1:ℝ)/10) ∧
  (x 3 0+x 3 1+x 3 2+x 3 3+x 3 4+x 3 5+x 3 6+x 3 7=(1:ℝ)/4) ∧
  (x 3 4+x 3 5+x 3 6+x 3 7=(3:ℝ)/20) ∧
  (x 3 2+x 3 3+x 3 6+x 3 7=(7:ℝ)/40) ∧
  (x 3 1+x 3 3+x 3 5+x 3 7=(1:ℝ)/8)
theorem witness0_admissible:admissible witness0:=by
  exact ⟨witness0_nonneg,witness0_m00,witness0_m01,witness0_m02,witness0_m03,witness0_m10,witness0_m11,witness0_m12,witness0_m13,witness0_m20,witness0_m21,witness0_m22,witness0_m23,witness0_m30,witness0_m31,witness0_m32,witness0_m33⟩
theorem witness1_admissible:admissible witness1:=by
  exact ⟨witness1_nonneg,witness1_m00,witness1_m01,witness1_m02,witness1_m03,witness1_m10,witness1_m11,witness1_m12,witness1_m13,witness1_m20,witness1_m21,witness1_m22,witness1_m23,witness1_m30,witness1_m31,witness1_m32,witness1_m33⟩
theorem exact_prefix_incompatibility:
    (∃ x,admissible x ∧ V2 x=3/8) ∧
    (∃ x,admissible x ∧ V3 x=23/60 ∧ V2 x+V3 x=23/30) ∧
    (∀ x,admissible x → 3/8≤V2 x ∧ 23/60≤V3 x ∧ 23/30≤V2 x+V3 x) ∧
    (¬ ∃ x,admissible x ∧ V2 x=3/8 ∧ V3 x=23/60):=by
  refine ⟨⟨witness0,witness0_admissible,witness0_value⟩,⟨witness1,witness1_admissible,witness1_value,witness1_sum⟩,?_,?_⟩
  · intro x H
    rcases H with ⟨P,E00,E01,E02,E03,E10,E11,E12,E13,E20,E21,E22,E23,E30,E31,E32,E33⟩
    exact ⟨lower0 x P E00 E01 E02 E03 E10 E11 E12 E13 E20 E21 E22 E23 E30 E31 E32 E33,lower1 x P E00 E01 E02 E03 E10 E11 E12 E13 E20 E21 E22 E23 E30 E31 E32 E33,lower2 x P E00 E01 E02 E03 E10 E11 E12 E13 E20 E21 E22 E23 E30 E31 E32 E33⟩
  · rintro ⟨x,H,U,V⟩
    rcases H with ⟨P,E00,E01,E02,E03,E10,E11,E12,E13,E20,E21,E22,E23,E30,E31,E32,E33⟩
    have L:=lower2 x P E00 E01 E02 E03 E10 E11 E12 E13 E20 E21 E22 E23 E30 E31 E32 E33
    linarith only [L,U,V]
#print axioms exact_prefix_incompatibility
end
end DecisionStoppingTiming.PrefixIncompatibility
