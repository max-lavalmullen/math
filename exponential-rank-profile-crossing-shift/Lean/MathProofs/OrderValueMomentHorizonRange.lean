import MathProofs.OrderValueMomentHorizonAttainment
import MathProofs.OrderValueExactTransfer
namespace OrderValue
open MeasureTheory Filter Topology Finset Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000

theorem atomic_power_nonnegId {k:ℕ}(X:Law k)(q:ℝ):
    (∫ x,(nonnegId x)^(q+1) ∂atomicMeasure X)=panelPowerMoment X (q+1):=by
  unfold atomicMeasure panelPowerMoment
  rw [integral_finset_sum_measure]
  · simp only [nonnegId,integral_smul_measure,integral_dirac,max_eq_left (X.xp _),
      ENNReal.toReal_ofReal (X.pp _),smul_eq_mul]
  · intro j hj
    exact (integrable_dirac (a:=X.x j) (f:=fun x=>(nonnegId x)^(q+1)) (enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top

def horizonMomentPairs {n:ℕ}(m V:Fin n→ℝ)(q:ℝ):Set (ℝ×ℝ):=
  {y | ∃ (P:Fin n→Measure ℝ)(X:Fin n→ℝ→ℝ),
    (∀ i,IsProbabilityMeasure (P i)) ∧ (∀ i,Measurable (X i)) ∧
    (∀ i,Integrable (X i) (P i)) ∧ (∀ i,∀ᵐ x ∂P i,0≤X i x) ∧
    (∀ i,Integrable (fun x=>X i x^(q+1)) (P i)) ∧
    (∀ i,integralStage (P i) (X i) 0=m i) ∧
    (∀ i,(∫ x,X i x^(q+1) ∂P i)≤V i) ∧
    (hiddenOrder (fun i=>integralStage (P i) (X i)),revealedOrder (fun i=>integralStage (P i) (X i)))=y}

theorem horizonMomentPairs_eq_image {n:ℕ}(m V:Fin n→ℝ)(q:ℝ)(hq:0<q):
    horizonMomentPairs m V q=(fun D:HorizonMomentData n (horizonPanelBound n+1)=>
      (momHidden D,momRevealed D)) '' powerAdmissible m V q:=by
  ext y
  constructor
  · rintro ⟨P,X,prob,hX,iX,nX,i2,mX,bX,rfl⟩
    letI : ∀ i,IsProbabilityMeasure (P i):=prob
    obtain ⟨Y,HY,B,H,R⟩:=integral_moment_horizon_exact_reduction (fun _=>ℝ) P X q hq hX iX nX i2
    let D:HorizonMomentData n (horizonPanelBound n+1):=(fun i=>(Y i).p,fun i j=>(Y i).p j*(Y i).x j,fun i j=>(Y i).p j*(Y i).x j^(q+1))
    have hD:=powerLaw_admissible m V q hq Y (fun i=>(HY i).trans (mX i)) (fun i=>(B i).trans (bX i))
    have E:(fun i=>stop (Y i))=momStage D:=by
      funext i t
      unfold stop momStage D
      apply sum_congr rfl
      intro j hj
      exact mul_max_of_nonneg _ _ ((Y i).pp j)
    refine ⟨D,hD,?_⟩
    simp only [momHidden,momRevealed,←E,H,R]
  · rintro ⟨D,hD,rfl⟩
    let W:=powerLaw m V q hq D hD
    let P(i:Fin n):=atomicMeasure (W i)
    let X(_:Fin n):ℝ→ℝ:=nonnegId
    have stages:(fun i=>integralStage (P i) (X i))=momStage D:=by
      funext i t
      rw [show integralStage (P i) (X i) t=stop (W i) t from congrFun (atomic_nonnegId_stage (W i)) t]
      exact powerLaw_stage m V q hq D hD i t
    refine ⟨P,X,fun i=>atomicProbability (W i),fun _=>measurable_id.max measurable_const,
      fun i=>integrable_atomic (W i) _,fun _=>Eventually.of_forall (fun x=>le_max_right x 0),
      fun i=>integrable_atomic (W i) _,?_,?_,?_⟩
    · intro i
      rw [show integralStage (P i) (X i) 0=stop (W i) 0 from congrFun (atomic_nonnegId_stage (W i)) 0,stop_zero_eq]
      exact powerLaw_mean m V q hq D hD i
    · intro i
      exact (atomic_power_nonnegId (W i) q).trans_le (powerLaw_budget m V q hq D hD i)
    · rw [stages]
      rfl

theorem horizonMomentPairs_compact {n:ℕ}(m V:Fin n→ℝ)(q:ℝ)(hq:0<q):
    IsCompact (horizonMomentPairs m V q):=by
  rw [horizonMomentPairs_eq_image m V q hq]
  exact (powerAdmissible_compact m V q hq).image
    (momHidden_cont.prodMk momRevealed_cont)

#print axioms atomic_power_nonnegId
#print axioms horizonMomentPairs_eq_image
#print axioms horizonMomentPairs_compact
end
end OrderValue
