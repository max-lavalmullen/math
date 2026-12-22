import MathProofs.EqualMeansIntegrable.ExactStageApprox
import MathProofs.OrderValueEqualMeansRelease
namespace OrderValue
open MeasureTheory Filter Topology
noncomputable section

def unitStage (F : ℝ → ℝ) : Prop :=
  F 0=1 ∧ (∀ t, 1≤F t) ∧ ∀ t≥0, F t≤1+t

theorem finite_unitStage {n : ℕ} (X : Law n) (m : mu X=1) :
    unitStage (stop X) := by
  refine ⟨(stop_zero_eq X).trans m,?_,?_⟩
  · intro t; exact m ▸ stop_ge_mu X t
  · intro t ht; exact m ▸ stop_le_mean_plus X t ht

theorem integral_unitStage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hi : Integrable X P) (hn : ∀ ω, 0≤X ω) (m : ∫ ω,X ω ∂P=1) :
    unitStage (integralStage P X) := by
  refine ⟨?_,?_,?_⟩
  · unfold integralStage
    simpa only [max_eq_left (hn _)] using m
  · intro t
    have H := integral_mono hi (integrable_stage_max P hi t) (fun ω => le_max_left (X ω) t)
    rw [m] at H
    exact H
  · intro t ht
    have hadd : Integrable (fun ω => X ω+t) P := hi.add (integrable_const t)
    have H := integral_mono (integrable_stage_max P hi t) hadd
      (fun ω => max_le (by linarith) (by linarith only [hn ω]))
    rw [integral_add hi (integrable_const t),m,integral_const] at H
    have pu : P.real Set.univ=1 := by simp [measureReal_def]
    simpa only [pu,one_smul] using H

theorem unitStage_range (F G J : ℝ → ℝ)
    (a : unitStage F) (b : unitStage G) (c : unitStage J) :
    1≤hF F G J ∧ hF F G J≤3 ∧ 1≤rF F G J ∧ rF F G J≤3 := by
  have P {U V : ℝ → ℝ} (u : unitStage U) (v : unitStage V) :
      1≤pairF U V ∧ pairF U V≤2 := by
    unfold pairF
    rw [v.1]
    exact ⟨u.2.1 _, by linarith only [u.2.2 1 (by norm_num)]⟩
  have A {U V : ℝ → ℝ} (u : unitStage U) (v : unitStage V) :
      1≤avgF U V ∧ avgF U V≤2 := by
    unfold avgF
    constructor <;> linarith only [(P u v).1,(P v u).1,(P u v).2,(P v u).2]
  have C {U : ℝ → ℝ} (u : unitStage U) {t : ℝ} (t1 : 1≤t) (t2 : t≤2) :
      1≤U t ∧ U t≤3 := ⟨u.2.1 _,by linarith only [u.2.2 _ (by linarith),t2]⟩
  have h1 := C a (A b c).1 (A b c).2
  have h2 := C b (A c a).1 (A c a).2
  have h3 := C c (A a b).1 (A a b).2
  have r1 := C a (P b c).1 (P b c).2
  have r2 := C a (P c b).1 (P c b).2
  have r3 := C b (P c a).1 (P c a).2
  have r4 := C b (P a c).1 (P a c).2
  have r5 := C c (P a b).1 (P a b).2
  have r6 := C c (P b a).1 (P b a).2
  refine ⟨?_,?_,?_,?_⟩
  · unfold hF; linarith only [h1.1,h2.1,h3.1]
  · unfold hF; linarith only [h1.2,h2.2,h3.2]
  · unfold rF; linarith only [r1.1,r2.1,r3.1,r4.1,r5.1,r6.1]
  · unfold rF; linarith only [r1.2,r2.2,r3.2,r4.2,r5.2,r6.2]

theorem ratio_difference_bound {h h' r r' : ℝ}
    (hr : 1≤r) (hr' : 1≤r') (hh' : |h'|≤3) :
    |h/r-h'/r'|≤|h-h'|+3*|r-r'| := by
  have p : 0<r := by linarith
  have q : 0<r' := by linarith
  have den : 1≤r*r' := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr'),hr,hr']
  have D : h/r-h'/r'=(h-h')/r+h'*(r'-r)/(r*r') := by field_simp [p.ne',q.ne']; ring
  rw [D]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_nonneg p.le,abs_div,abs_mul,abs_of_nonneg (mul_nonneg p.le q.le),abs_sub_comm r' r]
  have A : |h-h'|/r≤|h-h'| := (div_le_iff₀ p).2 (by nlinarith only [mul_nonneg (abs_nonneg (h-h')) (sub_nonneg.mpr hr)])
  have B : |h'| *|r-r'|/(r*r')≤3*|r-r'| := by
    apply (div_le_iff₀ (mul_pos p q)).2
    have B1 := mul_le_mul_of_nonneg_right hh' (abs_nonneg (r-r'))
    have B2 := mul_le_mul_of_nonneg_left den (by positivity : 0≤3*|r-r'|)
    linarith only [B1,B2]
  linarith only [A,B]

theorem unit_stage_approx_ratio (F G J F' G' J' : ℝ → ℝ)
    (a : unitStage F) (b : unitStage G) (c : unitStage J)
    (a' : unitStage F') (b' : unitStage G') (c' : unitStage J')
    {e : ℝ} (he : 0≤e)
    (A : stageLE F F' e) (B : stageLE G G' e) (C : stageLE J J' e)
    (A' : stageLE F' F e) (B' : stageLE G' G e) (C' : stageLE J' J e) :
    |hF F G J/rF F G J-hF F' G' J'/rF F' G' J'|≤12*e := by
  have R := unitStage_range F G J a b c
  have R' := unitStage_range F' G' J' a' b' c'
  have H := stage_approx_payoff_errors F G J F' G' J' he he he A B C A' B' C'
  have T := ratio_difference_bound (h := hF F G J) R.2.2.1 R'.2.2.1
    (by rw [abs_of_nonneg (by linarith only [R'.1])]; exact R'.2.1)
  linarith only [T,H.1,H.2]

#print axioms integral_unitStage
#print axioms unitStage_range
#print axioms unit_stage_approx_ratio
end
end OrderValue
