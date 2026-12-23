import MathProofs.OrderValueSharpGlobal.Joins.ShoulderJoint
import MathProofs.OrderValueThreeFourPoint
import MathProofs.OrderValueSharpGlobal.Core.FlexibleCenteredGlobalAE
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory Filter Topology
noncomputable section

def shoulderTailMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω→ℝ) (T : ℝ) : ℝ := ∫ x,if T<X x then X x else 0 ∂P

def shoulderTailProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω→ℝ) (T : ℝ) : ℝ := ∫ x,if T<X x then (1:ℝ) else 0 ∂P

private theorem shoulder_tail_mean_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : Ω→ℝ} (hx : Measurable X) (ix : Integrable X P) (T : ℝ) :
    Integrable (fun x => if T<X x then X x else 0) P :=
  ix.indicator (measurableSet_lt measurable_const hx)

private theorem shoulder_tail_prob_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω→ℝ} (hx : Measurable X) (T : ℝ) :
    Integrable (fun x => if T<X x then (1:ℝ) else 0) P :=
  (integrable_const (1:ℝ)).indicator (measurableSet_lt measurable_const hx)

private theorem shoulder_min_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω→ℝ} (ix : Integrable X P) :
    Integrable (fun x => min (X x) 1) P := by
  have E : (fun x => min (X x) 1)=(fun x => X x+1-max (X x) 1) := by
    funext x; linarith only [min_add_max (X x) (1:ℝ)]
  rw [E]
  exact (ix.add (integrable_const 1)).sub (integrable_stage_max P ix 1)

/-- Exact integral tail mean deficit bound. No uniform integrability of
the escaping small offer is assumed. -/
theorem shoulder_tail_mean_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω→ℝ)
    (hx : Measurable X) (ix : Integrable X P) (px : ∀ᵐ x ∂P, 0≤X x)
    (T : ℝ) (hT : 1≤T) :
    0 ≤ integralStage P X 0-shoulderTailMean P X T ∧
    integralStage P X 0-shoulderTailMean P X T≤T*(∫ x,min (X x) 1 ∂P) := by
  have F := shoulder_tail_mean_integrable P hx ix T
  have J := shoulder_min_integrable P ix
  have H0 : integralStage P X 0=(∫ x,X x ∂P) := by
    unfold integralStage
    apply integral_congr_ae
    filter_upwards [px] with x p
    exact max_eq_left p
  unfold shoulderTailMean
  rw [H0,←integral_sub ix F]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [px] with x p
    change 0 ≤ X x-(if T<X x then X x else 0)
    split_ifs <;> linarith
  · calc
      _ ≤ ∫ x,T*min (X x) 1 ∂P := by
        apply integral_mono_ae (ix.sub F) (J.const_mul T)
        filter_upwards [px] with x p
        simp only [Pi.sub_apply]
        by_cases H : T<X x
        · rw [if_pos H,sub_self]
          exact mul_nonneg (by linarith) (le_min p zero_le_one)
        · rw [if_neg H,sub_zero]
          rcases le_total (X x) 1 with q|q
          · rw [min_eq_left q]
            nlinarith only [mul_nonneg (show 0≤T-1 by linarith) p]
          · rw [min_eq_right q,mul_one]
            exact le_of_not_gt H
      _ = _ := integral_const_mul T _

theorem shoulder_tail_prob_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω→ℝ)
    (hx : Measurable X) (ix : Integrable X P) (px : ∀ᵐ x ∂P, 0≤X x)
    (T : ℝ) (hT : 0<T) :
    0≤shoulderTailProb P X T ∧
    min T 1*shoulderTailProb P X T≤(∫ x,min (X x) 1 ∂P) := by
  have I := shoulder_tail_prob_integrable P hx T
  have J := shoulder_min_integrable P ix
  have T0 : 0≤min T 1 := le_min hT.le zero_le_one
  unfold shoulderTailProb
  constructor
  · exact integral_nonneg (fun _ => by split_ifs <;> norm_num)
  · rw [←integral_const_mul]
    apply integral_mono_ae (I.const_mul _) J
    filter_upwards [px] with x p
    by_cases H : T<X x
    · rw [if_pos H,mul_one]
      exact min_le_min H.le le_rfl
    · rw [if_neg H,mul_zero]
      exact le_min p zero_le_one

/-- The gap tends to zero with the retention ratio in the normalized
integrable model, since its announced-order benchmark is at most three. -/
theorem normalized_integrable_gap_tendsto_zero
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : ℕ→Ω→ℝ) (Y : ℕ→Ξ→ℝ) (Z : ℕ→Γ→ℝ)
    (hx : ∀ i, Measurable (X i)) (hy : ∀ i, Measurable (Y i)) (hz : ∀ i, Measurable (Z i))
    (ix : ∀ i, Integrable (X i) P) (iy : ∀ i, Integrable (Y i) Q) (iz : ∀ i, Integrable (Z i) S)
    (px : ∀ i, ∀ᵐ x ∂P, 0≤X i x) (py : ∀ i, ∀ᵐ y ∂Q, 0≤Y i y) (pz : ∀ i, ∀ᵐ z ∂S, 0≤Z i z)
    (hab : ∀ i, integralStage P (X i) 0 ≤ integralStage Q (Y i) 0)
    (hbc : ∀ i, integralStage Q (Y i) 0 ≤ integralStage S (Z i) 0)
    (hc : ∀ i, integralStage S (Z i) 0=1)
    (hR : ∀ i, 0<rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)))
    (root : FlexibleCoverBox unit)
    (lim : Tendsto (fun i => hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)))
      atTop (𝓝 ((267+4*Real.sqrt 102)/321))) :
    let R i:=rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))
    let H i:=hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))
    let d i:= -(12*(R i-H i)-exactK*(3*H i))
    (∀ i, 0≤d i) ∧ Tendsto d atTop (𝓝 0) := by
  dsimp only
  let R i:=rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))
  let H i:=hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))
  let d i:= -(12*(R i-H i)-exactK*(3*H i))
  let rho : ℝ := (267+4*Real.sqrt 102)/321
  have K := candidate_k_interval
  change 1769950275/10000000000≤exactK ∧ exactK≤1769950277/10000000000 at K
  have K0 : 0≤exactK := by linarith only [K.1]
  have re : (12+3*exactK)*rho=12 := by
    change (12+3*exactK)*((267+4*Real.sqrt 102)/321)=12
    rw [←sharp_candidate_retention_constant]
    change (12+3*exactK)*(4/(4+exactK))=12
    field_simp [show 4+exactK≠0 by linarith] <;> ring
  have Rd (i : ℕ) : R i≤3 := by
    obtain ⟨A,B,C,am,bm,cm,_,r⟩ := integral_three_exact_four_point_ae P Q S
      (X i) (Y i) (Z i) (hx i) (hy i) (hz i) (ix i) (iy i) (iz i) (px i) (py i) (pz i)
    rw [rF_stop,revealedThree_value] at r
    have H := r3_le_μsum A B C
    rw [am,bm,cm,r] at H
    exact H.trans (by linarith only [hab i,hbc i,hc i])
  have d0 (i : ℕ) : 0≤d i := by
    have T := integral_mixed_sharp_ae_flexible root P Q S (X i) (Y i) (Z i)
      (hx i) (hy i) (hz i) (ix i) (iy i) (iz i) (px i) (py i) (pz i)
    change rho*R i≤H i at T
    have Q := mul_le_mul_of_nonneg_left T (show 0≤12+3*exactK by linarith)
    change 0≤-(12*(R i-H i)-exactK*(3*H i))
    have R0 : (12+3*exactK)*(rho*R i)=12*R i := by rw [←mul_assoc,re]
    rw [R0] at Q
    linarith only [Q]
  let e (i : ℕ) := |H i/R i-rho|
  have el : Tendsto e atTop (𝓝 0) := by
    have t := tendsto_iff_dist_tendsto_zero.mp lim
    simpa only [Real.dist_eq] using t
  have dd (i : ℕ) : d i≤3*(12+3*exactK)*e i := by
    have E : d i=(12+3*exactK)*R i*(H i/R i-rho) := by
      change -(12*(R i-H i)-exactK*(3*H i))=(12+3*exactK)*R i*(H i/R i-rho)
      have r : R i≠0 := (hR i).ne'
      calc
        _ = (12+3*exactK)*H i-12*R i := by ring
        _ = (12+3*exactK)*H i-((12+3*exactK)*rho)*R i := by rw [re]
        _ = _ := by field_simp [r]; ring
    have A : 0≤(12+3*exactK)*R i := mul_nonneg (by linarith) (hR i).le
    have B := mul_le_mul_of_nonneg_left (le_abs_self (H i/R i-rho)) A
    have C := mul_le_mul_of_nonneg_right (Rd i)
      (mul_nonneg (by linarith : 0≤12+3*exactK) (abs_nonneg (H i/R i-rho)))
    rw [E]
    calc
      _ ≤ (12+3*exactK)*R i*|H i/R i-rho| := B
      _ ≤ 3*(12+3*exactK)*|H i/R i-rho| := by nlinarith only [C]
  have T : Tendsto (fun i => 3*(12+3*exactK)*e i) atTop (𝓝 0) :=
    by simpa only [mul_zero] using el.const_mul (3*(12+3*exactK))
  exact ⟨d0,squeeze_zero d0 dd T⟩

#print axioms shoulder_tail_mean_bound
#print axioms shoulder_tail_prob_bound
#print axioms normalized_integrable_gap_tendsto_zero
end
end SharpIntervals
