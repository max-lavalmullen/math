import MathProofs.CorrelationGapBlockThreeSecondLoss
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def secondDeficit (l:ℕ):ℝ:=(l:ℝ)^2*(19/27+49/(486*(l:ℝ))-threeOpt l)

theorem secondSize_residue (r:Fin 3)(n:ℕ):secondSize r n%3=r.val:=by
  unfold secondSize
  have H:=r.isLt
  omega

theorem secondOpt_eventual_bounds (r:Fin 3):
    ∀ᶠ n in atTop,
      residueCorrection r.val-(50000000/3)*secondT r n≤secondDeficit (secondSize r n) ∧
        secondDeficit (secondSize r n)≤secondLoss r n:=by
  have U:∀ᶠ n in atTop,secondSize r n%3=r.val→∀q:Law (Ground 3 (secondSize r n)),
      IsPI q (fun _=>1/3)→expect q coverage≤19/27+49/486*secondT r n-
      residueCorrection r.val*(secondT r n)^2+(50000000/3)*(secondT r n)^3:=
    (secondSize_tendsto r).eventually (second_upper_eventual r.val)
  filter_upwards [U,secondWitness_PI_eventual r,secondLoss_deficit r,eventually_gt_atTop (0:ℕ)] with n hu hq he hn
  let L:=secondSize r n
  let t:=secondT r n
  let q:=secondWitness r n
  have Lp:0<L:=secondSize_pos r n hn
  have Lr:0<(L:ℝ):=by exact_mod_cast Lp
  have mem:expect q coverage∈threeValues L:=⟨q,hq,rfl⟩
  have bd:∀v∈threeValues L,v≤19/27+49/486*t-residueCorrection r.val*t^2+(50000000/3)*t^3:=by
    rintro v ⟨p,hp,rfl⟩
    exact hu (secondSize_residue r n) p hp
  have upper:threeOpt L≤19/27+49/486*t-residueCorrection r.val*t^2+(50000000/3)*t^3:=
    csSup_le ⟨_,mem⟩ bd
  have lower:expect q coverage≤threeOpt L:=le_csSup ⟨_,bd⟩ mem
  constructor
  · have E:=mul_le_mul_of_nonneg_left upper (sq_nonneg (L:ℝ))
    have Z:(L:ℝ)^2*(19/27+49/(486*(L:ℝ))-
        (19/27+49/486*t-residueCorrection r.val*t^2+(50000000/3)*t^3))=
        residueCorrection r.val-(50000000/3)*t:=by
      change _=_
      have ht:t=1/(L:ℝ):=rfl
      rw [ht]
      field_simp [Lr.ne'] <;> ring
    change residueCorrection r.val-(50000000/3)*t≤(L:ℝ)^2*(19/27+49/(486*(L:ℝ))-threeOpt L)
    rw [←Z]
    nlinarith only [E]
  · have E:=mul_le_mul_of_nonneg_left lower (sq_nonneg (L:ℝ))
    change (L:ℝ)^2*(19/27+49/(486*(L:ℝ))-threeOpt L)≤secondLoss r n
    change secondLoss r n=(L:ℝ)^2*(19/27+49/(486*(L:ℝ))-expect q coverage) at he
    rw [he]
    nlinarith only [E]

theorem threeOpt_second_order_limit (r:Fin 3):
    Tendsto (fun n=>secondDeficit (3*n+r.val)) atTop (𝓝 (residueCorrection r.val)):=by
  have T:=secondT_tendsto r
  have H:Tendsto (fun n=>residueCorrection r.val-(50000000/3)*secondT r n) atTop (𝓝 (residueCorrection r.val)):=by
    simpa using (tendsto_const_nhds.sub (T.const_mul (50000000/3:ℝ)) :
      Tendsto (fun n=>residueCorrection r.val-(50000000/3)*secondT r n) atTop
        (𝓝 (residueCorrection r.val-(50000000/3)*0)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H (secondLoss_tendsto r)
  · filter_upwards [secondOpt_eventual_bounds r] with n h
    exact h.1
  · filter_upwards [secondOpt_eventual_bounds r] with n h
    exact h.2

theorem threeOpt_second_order_zero:
    Tendsto (fun n=>secondDeficit (3*n)) atTop (𝓝 (343/11664)):=by
  have H:=threeOpt_second_order_limit 0
  change Tendsto (fun n=>secondDeficit (3*n)) atTop (𝓝 (residueCorrection 0)) at H
  rwa [residueCorrection_values.1] at H

theorem threeOpt_second_order_one:
    Tendsto (fun n=>secondDeficit (3*n+1)) atTop (𝓝 (893/11664)):=by
  have H:=threeOpt_second_order_limit 1
  change Tendsto (fun n=>secondDeficit (3*n+1)) atTop (𝓝 (residueCorrection 1)) at H
  rwa [residueCorrection_values.2.1] at H

theorem threeOpt_second_order_two:
    Tendsto (fun n=>secondDeficit (3*n+2)) atTop (𝓝 (89/972)):=by
  have H:=threeOpt_second_order_limit 2
  change Tendsto (fun n=>secondDeficit (3*n+2)) atTop (𝓝 (residueCorrection 2)) at H
  rwa [residueCorrection_values.2.2] at H

/-- The residue formula is a full-sequence asymptotic, rather than merely
three separately selected subsequences. -/
theorem threeOpt_second_order_all_sizes:
    Tendsto (fun l:ℕ=>secondDeficit l-residueCorrection (l%3)) atTop (𝓝 0):=by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N0,H0⟩:=Metric.tendsto_atTop.1 (threeOpt_second_order_limit 0) ε hε
  obtain ⟨N1,H1⟩:=Metric.tendsto_atTop.1 (threeOpt_second_order_limit 1) ε hε
  obtain ⟨N2,H2⟩:=Metric.tendsto_atTop.1 (threeOpt_second_order_limit 2) ε hε
  let M:=max N0 (max N1 N2)
  refine ⟨3*M,?_⟩
  intro l hl
  have hn:M≤l/3:=by omega
  have n0:N0≤l/3:=(le_max_left _ _).trans hn
  have n1:N1≤l/3:=((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have n2:N2≤l/3:=((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have r:l%3=0∨l%3=1∨l%3=2:=by omega
  rcases r with r|r|r
  · have E:3*(l/3)+(0:Fin 3).val=l:=by omega
    simpa only [Real.dist_eq,sub_zero,E,r] using H0 (l/3) n0
  · have E:3*(l/3)+(1:Fin 3).val=l:=by omega
    simpa only [Real.dist_eq,sub_zero,E,r] using H1 (l/3) n1
  · have E:3*(l/3)+(2:Fin 3).val=l:=by omega
    simpa only [Real.dist_eq,sub_zero,E,r] using H2 (l/3) n2

#print axioms secondOpt_eventual_bounds
#print axioms threeOpt_second_order_limit
#print axioms threeOpt_second_order_zero
#print axioms threeOpt_second_order_one
#print axioms threeOpt_second_order_two
#print axioms threeOpt_second_order_all_sizes
end
end MathProofs.CorrelationGapBlock
