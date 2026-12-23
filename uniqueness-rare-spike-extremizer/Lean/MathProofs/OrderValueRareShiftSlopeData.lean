import MathProofs.OrderValueRareShiftCurve
import MathProofs.OrderValueRareSlopeSqueeze

namespace OrderValue
open Set Filter
noncomputable section

def shiftedBase (p : ℝ) : ℝ := (24-11*p-p^2)/(25-11*p-2*p^2)
def shiftedSlope (p e : ℝ) : ℝ :=
  (1-p)*shiftPolyU p e / ((25-11*p-2*p^2)*shiftPolyL p e)

lemma shifted_base_gap {p : ℝ} (hp : p∈shiftInterval) :
    optRetain+(1/30)*(p-optQ)^2≤shiftedBase p := by
  obtain ⟨pl,pu⟩ := hp
  have pp : 0≤p := by linarith only [pl]
  have K0 : 0<25-11*p-2*p^2 := by
    have T := (shifted_balance_coefficient_bounds pl pu (e:=0) le_rfl (by norm_num)).1
    linarith only [T]
  have K1 : 25-11*p-2*p^2≤25 := by linarith only [pp,sq_nonneg p]
  have rho : (19/20:ℝ)≤optRetain := optRetain_ge_nineteen_twentieths
  have cmp : (1/30)*(25-11*p-2*p^2)≤2*optRetain-1 := by linarith only [K1,rho]
  have S := mul_le_mul_of_nonneg_right cmp (sq_nonneg (p-optQ))
  unfold shiftedBase
  apply (le_div_iff₀ K0).mpr
  have E := opt_retention_square p
  unfold ratN ratD at E
  nlinarith only [S,E]

lemma shifted_base_optQ : shiftedBase optQ=optRetain := by
  unfold shiftedBase
  have A := (shifted_balance_coefficient_bounds optQ_mem_shiftInterval.1 optQ_mem_shiftInterval.2
    (e:=0) le_rfl (by norm_num)).1
  apply (div_eq_iff (ne_of_gt (by linarith only [A]))).mpr
  have E := opt_retention_square optQ
  unfold ratN ratD at E
  rw [sub_self] at E
  linarith only [E]

lemma shift_curve_decompose {p e : ℝ} (hp : p∈shiftInterval) (e0 : 0≤e) (e1 : e≤1/100) :
    shiftCurve p e=shiftedBase p+e*shiftedSlope p e := by
  obtain ⟨K,L,_⟩ := shifted_balance_coefficient_bounds hp.1 hp.2 e0 e1
  have D := (shifted_balance_admissible hp.1 hp.2 e0 e1).1
  have E := shifted_balance_ratio_identity p e D.ne'
    (ne_of_gt (by linarith only [L])) (ne_of_gt (by linarith only [K]))
  unfold shiftCurve shiftedBase shiftedSlope
  linarith only [E]

lemma shifted_slope_at_zero_formula (p : ℝ) :
    shiftedSlope p 0=(1-p)*(2*p^3-11*p^2+39*p+18)/(2*(25-11*p-2*p^2)^2) := by
  unfold shiftedSlope shiftPolyU shiftPolyL
  congr 1 <;> ring

lemma shifted_slope_nonneg {p e : ℝ} (hp : p∈shiftInterval)
    (he : 0≤e) (he' : e≤1/100) : 0≤shiftedSlope p e := by
  have p0 : 0≤p := by linarith only [hp.1]
  have p1 : p≤1 := by linarith only [hp.2]
  have e1 : e≤1 := by linarith only [he']
  have p2 : p^2≤1 := by
    rw [pow_two]
    simpa only [one_mul] using mul_le_mul p1 p1 p0 zero_le_one
  have p3 : p^3≤1 := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul p2 p1 p0 zero_le_one
  have a : e*p≤1/100 := by simpa using mul_le_mul he' p1 p0 (by norm_num : (0:ℝ)≤1/100)
  have b : e*p^3≤1/100 := by simpa using mul_le_mul he' p3 (pow_nonneg p0 _) (by norm_num : (0:ℝ)≤1/100)
  have d : e^2*p≤1/100 := by
    have h := mul_le_mul_of_nonneg_right e1 (mul_nonneg he p0)
    nlinarith only [h,a]
  have U : 0≤shiftPolyU p e := by
    unfold shiftPolyU
    linarith only [p0, p2, he, a,b,d,pow_nonneg p0 3,
      mul_nonneg he (sq_nonneg p),mul_nonneg (sq_nonneg e) (pow_nonneg p0 3)]
  obtain ⟨K,L,_⟩ := shifted_balance_coefficient_bounds hp.1 hp.2 he he'
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr p1) U)
    (mul_nonneg (by linarith only [K]) (by linarith only [L]))

lemma shifted_slope_continuousAt :
    ContinuousAt (fun z : ℝ × ℝ => shiftedSlope z.1 z.2) (optQ,0) := by
  have h := shifted_balance_coefficient_bounds optQ_mem_shiftInterval.1
    optQ_mem_shiftInterval.2 (e:=0) le_rfl (by norm_num)
  have D : (25-11*optQ-2*optQ^2)*shiftPolyL optQ 0 ≠ 0 :=
    (mul_pos (by linarith only [h.1]) (by linarith only [h.2.1])).ne'
  have hn : ContinuousAt (fun z : ℝ×ℝ => (1-z.1)*shiftPolyU z.1 z.2) (optQ,0) := by
    unfold shiftPolyU
    fun_prop
  have hd : ContinuousAt (fun z : ℝ×ℝ => (25-11*z.1-2*z.1^2)*shiftPolyL z.1 z.2) (optQ,0) := by
    unfold shiftPolyL
    fun_prop
  exact hn.div hd D

lemma shifted_slope_local (η : ℝ) (hη : 0<η) :
    ∃ r>0, ∀ p∈shiftInterval, ∀ e, 0<e → e≤r → |p-optQ|≤r →
        |shiftedSlope p e-shiftedSlope optQ 0|≤η := by
  obtain ⟨d,hd,C⟩ := Metric.continuousAt_iff.mp shifted_slope_continuousAt η hη
  refine ⟨d/2,by positivity,?_⟩
  intro p hp e he hr hpr
  have A : dist (p,e) (optQ,(0:ℝ))<d := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos he]
    exact max_lt (lt_of_le_of_lt hpr (by linarith only [hd]))
      (lt_of_le_of_lt hr (by linarith only [hd]))
  exact le_of_lt (by simpa only [Real.dist_eq] using C A)

theorem shifted_curve_sharp_slope :
    ∀ η>0, ∃ δ>0, ∀ e, 0<e → e≤δ → ∀ p∈shiftInterval,
      IsMinOn (fun q => shiftCurve q e) shiftInterval p →
      |(shiftCurve p e-optRetain)/e-shiftedSlope optQ 0|≤η := by
  have H := quadratic_minimum_slope_squeeze shiftInterval shiftedBase shiftedSlope
    (k:=shiftedSlope optQ 0) (κ:=1/30) (M:=1/40) (emax:=1/100)
    optQ_mem_shiftInterval (by norm_num) (by norm_num) (by norm_num)
    shifted_base_optQ (fun _ hp => shifted_base_gap hp)
    (fun _ hp _ h h' => shifted_slope_nonneg hp h.le h')
    (fun _ h h' =>
      (shifted_balance_coefficient_bounds optQ_mem_shiftInterval.1
        optQ_mem_shiftInterval.2 h.le h').2.2) shifted_slope_local
  intro η hη
  obtain ⟨δ,hδ,Hδ⟩ := H η hη
  refine ⟨min δ (1/100),lt_min hδ (by norm_num),?_⟩
  intro e he ed p hp HM
  have es := ed.trans (min_le_right _ _)
  rw [shift_curve_decompose hp he.le es]
  apply Hδ e he (ed.trans (min_le_left _ _)) p hp
  have L := isMinOn_iff.mp HM optQ optQ_mem_shiftInterval
  rwa [shift_curve_decompose hp he.le es,
    shift_curve_decompose optQ_mem_shiftInterval he.le es] at L

#print axioms shifted_curve_sharp_slope

#print axioms shifted_base_gap
#print axioms shifted_base_optQ
#print axioms shift_curve_decompose
#print axioms shifted_slope_at_zero_formula
end
end OrderValue
