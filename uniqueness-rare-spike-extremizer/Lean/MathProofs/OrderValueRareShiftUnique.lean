import MathProofs.OrderValueRareShiftRate
import Mathlib.Topology.Order.IntermediateValue

namespace OrderValue
open Set Filter
noncomputable section

def shiftPolyN (p e : ℝ) : ℝ :=
  (e^3-4*e^2+5*e-2)*p^2+(-e^3-2*e^2+19*e-22)*p+6*e^2-30*e+48

def shiftCriticalA (e : ℝ) : ℝ := -4*e^4+32*e^3-90*e^2+106*e-44
def shiftCriticalB (e : ℝ) : ℝ := 8*e^4-76*e^3+264*e^2-380*e+184
def shiftCriticalC (e : ℝ) : ℝ := -4*e^4+38*e^3-120*e^2+130*e-44

def shiftCritical (p e : ℝ) : ℝ :=
  shiftCriticalA e*p^2+shiftCriticalB e*p+shiftCriticalC e

lemma shift_curve_poly {p e : ℝ} (hp : p∈shiftInterval) (he : 0≤e) (hu : e≤1/100) :
    shiftCurve p e=shiftPolyN p e/shiftPolyL p e := by
  have D := (shifted_balance_admissible hp.1 hp.2 he hu).1.ne'
  have L := (shifted_balance_coefficient_bounds hp.1 hp.2 he hu).2.1
  have L0 : shiftPolyL p e≠0 := by linarith only [L]
  have h : shiftHidden p e=shiftPolyN p e/(6*shiftDiv p e) := by
    unfold shiftHidden shiftShoulderHigh shiftMean shiftPolyN
    field_simp [D]
    unfold shiftDiv
    ring
  have r : shiftRevealed p e=shiftPolyL p e/(6*shiftDiv p e) := by
    unfold shiftRevealed shiftHidden shiftShoulderHigh shiftMean shiftShoulderMean shiftPolyL
    field_simp [D]
    unfold shiftDiv
    ring
  rw [shiftCurve,h,r]
  field_simp [D,L0]

lemma shift_critical_bounds {e : ℝ} (he : 0≤e) (hu : e≤1/100) :
    -45≤shiftCriticalA e ∧ shiftCriticalB e≥179 ∧
      shiftCritical (1/4) e<0 ∧ 0<shiftCritical (13/50) e := by
  have h1 : e≤1 := by linarith only [hu]
  have h2 : e^2≤e := by nlinarith only [mul_le_mul_of_nonneg_right h1 he]
  have h3 : e^3≤e^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg e)]
  have h4 : e^4≤e^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right h1 (pow_nonneg he 3)]
  have h3n : 0≤e^3 := pow_nonneg he _
  have h4n : 0≤e^4 := pow_nonneg he _
  refine ⟨?_,?_,?_,?_⟩
  · unfold shiftCriticalA
    linarith only [he,hu,h2,h3,h4,h3n]
  · unfold shiftCriticalB
    linarith only [hu,h2,h3,sq_nonneg e,h4n]
  · have E : shiftCritical (1/4) e=3*(1-e)*(6*e^3-50*e^2+109*e-2)/8 := by
      unfold shiftCritical shiftCriticalA shiftCriticalB shiftCriticalC; ring
    have h : 6*e^3-50*e^2+109*e-2<0 := by
      linarith only [hu,h2,h3,sq_nonneg e]
    rw [E]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith only [hu]) h) (by norm_num)
  · have E : shiftCritical (13/50) e=(1-e)*(2738*e^3-22766*e^2+49039*e+1082)/1250 := by
      unfold shiftCritical shiftCriticalA shiftCriticalB shiftCriticalC; ring
    have h : 0<2738*e^3-22766*e^2+49039*e+1082 := by
      linarith only [h3n,h2,he]
    rw [E]
    exact div_pos (mul_pos (by linarith only [hu]) h) (by norm_num)

lemma shift_critical_strict {e : ℝ} (he : 0≤e) (hu : e≤1/100)
    {p q : ℝ} (hp : p∈shiftInterval) (hq : q∈shiftInterval) (pq : p<q) :
    shiftCritical p e < shiftCritical q e := by
  obtain ⟨A,B,_,_⟩ := shift_critical_bounds he hu
  have S0 : 0≤p+q := by linarith only [hp.1,hq.1]
  have T := mul_le_mul_of_nonneg_right A S0
  have W : 0<shiftCriticalA e*(p+q)+shiftCriticalB e := by
    linarith only [B,T,hp.2,hq.2]
  have X := mul_pos (sub_pos.mpr pq) W
  unfold shiftCritical
  nlinarith only [X]

lemma shift_critical_comparison (p q e : ℝ) :
    shiftPolyN p e*shiftPolyL q e-shiftPolyN q e*shiftPolyL p e =
      (p-q)*shiftCritical q e+(p-q)^2*(shiftCriticalA e*q+shiftCriticalB e/2) := by
  unfold shiftPolyN shiftPolyL shiftCritical shiftCriticalA shiftCriticalB shiftCriticalC
  ring

/-- The rational comparison curve has a unique minimizing parameter,
the unique root in the interval of an explicit quadratic. -/
theorem shift_curve_unique {e : ℝ} (he : 0≤e) (hu : e≤1/100) :
    ∃ q∈shiftInterval, shiftCritical q e=0 ∧
      ∀ p∈shiftInterval, p≠q → shiftCurve q e<shiftCurve p e := by
  obtain ⟨A,B,lo,hi⟩ := shift_critical_bounds he hu
  have C : Continuous (fun p => shiftCritical p e) := by
    unfold shiftCritical
    fun_prop
  have mid : (0:ℝ) ∈ Icc (shiftCritical (1/4) e) (shiftCritical (13/50) e) := ⟨lo.le,hi.le⟩
  obtain ⟨q,hq,zero⟩ := intermediate_value_Icc (by norm_num : (1/4:ℝ)≤13/50)
    C.continuousOn mid
  change shiftCritical q e=0 at zero
  refine ⟨q,hq,zero,?_⟩
  intro p hp ne
  have Q0 : 0≤q := by linarith only [hq.1]
  have T := mul_le_mul_of_nonneg_right A Q0
  have P : 0<shiftCriticalA e*q+shiftCriticalB e/2 := by linarith only [T,B,hq.2]
  have PS : 0<(p-q)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  have X := mul_pos PS P
  have E := shift_critical_comparison p q e
  rw [zero,mul_zero,zero_add] at E
  have pD := (shifted_balance_coefficient_bounds hp.1 hp.2 he hu).2.1
  have qD := (shifted_balance_coefficient_bounds hq.1 hq.2 he hu).2.1
  rw [shift_curve_poly hq he hu,shift_curve_poly hp he hu]
  apply (div_lt_div_iff₀ (by linarith only [qD]) (by linarith only [pD])).mpr
  linarith only [X,E]

#print axioms shift_curve_unique
#print axioms shift_critical_strict
end
end OrderValue
