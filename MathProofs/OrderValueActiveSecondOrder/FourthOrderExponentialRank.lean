import MathProofs.OrderValueActiveSecondOrder.FourthOrderRankConcentration
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- A no-hit law at any changing integral rank sequence, including bounded
ranks when the limiting scaled rank is zero. -/
theorem rank_no_hit_exponential (ρ:ℕ→ℝ)(r:ℕ→ℕ)(x:ℝ)
    (R:Tendsto ρ atTop (𝓝 0))(L:Tendsto (fun n=>(r n:ℝ)*ρ n) atTop (𝓝 x))
    (bounds:∀ᶠ n in atTop,0≤ρ n ∧ ρ n<1):
    Tendsto (fun n=>(1-ρ n)^(r n)) atTop (𝓝 (Real.exp (-x))) :=by
  have B:Tendsto (fun n=>1-ρ n) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub R
  have low:Tendsto (fun n=>-((r n:ℝ)*ρ n)/(1-ρ n)) atTop (𝓝 (-x)):=by
    simpa using L.neg.div B one_ne_zero
  have high:Tendsto (fun n=>-((r n:ℝ)*ρ n)) atTop (𝓝 (-x)):=L.neg
  have J:Tendsto (fun n=>(r n:ℝ)*Real.log (1-ρ n)) atTop (𝓝 (-x)):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    · filter_upwards [bounds] with n H
      have p:0<1-ρ n:=by linarith
      have I:=Real.one_sub_inv_le_log_of_pos p
      have E:1-(1-ρ n)⁻¹= -ρ n/(1-ρ n):=by field_simp [p.ne'] <;> ring
      rw [E] at I
      have V:=mul_le_mul_of_nonneg_left I (Nat.cast_nonneg (α:=ℝ) (r n))
      convert V using 1 <;> ring
    · filter_upwards [bounds] with n H
      have p:0<1-ρ n:=by linarith
      have I:=Real.log_le_sub_one_of_pos p
      have V:=mul_le_mul_of_nonneg_left I (Nat.cast_nonneg (α:=ℝ) (r n))
      linarith only [V]
  apply (Real.continuous_exp.continuousAt.tendsto.comp J).congr'
  filter_upwards [bounds] with n H
  have p:0<1-ρ n:=by linarith
  change Real.exp ((r n:ℝ)*Real.log (1-ρ n))=(1-ρ n)^(r n)
  rw [Real.exp_nat_mul,Real.exp_log p]

theorem fourth_rank_in_window (m j:ℕ→ℕ)(x:ℝ)
    (M:Tendsto m atTop atTop)
    (J:Tendsto (fun n=>((j n+1:ℕ):ℝ)*fourthU (m n)) atTop (𝓝 x)):
    ∀ᶠ i in atTop,j i<fourthN (m i):=by
  let c:=fun i=>fourthC (m i)
  let u:=fun i=>fourthU (m i)
  let k:=fun i=>fourthN (m i)
  have C:Tendsto c atTop (𝓝 0):=fourthC_limit.comp M
  have N:Tendsto (fun i=>(k i:ℝ)*c i^5) atTop (𝓝 1):=fourthN_scaled_limit.comp M
  have E:Tendsto (fun i=>((j i+1:ℕ):ℝ)*c i^5) atTop (𝓝 0):=by
    apply (show Tendsto (fun i=>((j i+1:ℕ):ℝ)*u i*c i) atTop (𝓝 0) by simpa using J.mul C).congr
    intro i;dsimp [c,u];rw [←fourthC_pow (m i)];ring
  filter_upwards [M.eventually_gt_atTop 0,(N.sub E).eventually_const_lt (show 0<(1:ℝ)-0 by norm_num)] with i mi H
  have cp:0<c i:=fourthC_pos (m i) mi
  have L:((j i+1:ℕ):ℝ)<k i:=by
    change 0<(k i:ℝ)*c i^5-((j i+1:ℕ):ℝ)*c i^5 at H
    by_contra! h
    linarith only [H,mul_le_mul_of_nonneg_right h (pow_nonneg cp.le 5)]
  have Z:j i+1<k i:=by exact_mod_cast L
  change j i<k i
  omega

/-- Every finite mesoscopic scaled rank has the same exponential
expected-max profile in a fourth-order-sharp sequence. -/
theorem fourth_profile_exponential_rank (Q:ℕ→FourthGlobalProfile)(b α:ℝ)(bp:0<b)(ap:0<α)(a2:α^2=b)
    (M:Tendsto (fun i=>(Q i).m) atTop atTop)
    (valid:∀ᶠ i in atTop,(Q i).valid)
    (P:Tendsto (fun i=>(Q i).pbar) atTop (𝓝 (1/b)))
    (Y:Tendsto (fun i=>(Q i).Ybar) atTop (𝓝 (1/α)))
    (B:Tendsto (fun i=>(Q i).Bbar) atTop (𝓝 0))
    (uniform:∀ ε:ℝ,0<ε → ∀ᶠ i in atTop,∀ j<(Q i).k,
      |((Q i).p-(Q i).inc j)/(Q i).p-(1-(Q i).ρ)^(j+1)|<ε)
    (j:ℕ→ℕ)(x:ℝ)(J:Tendsto (fun i=>((j i+1:ℕ):ℝ)*(Q i).u) atTop (𝓝 x)):
    Tendsto (fun i=>(Q i).inc (j i)/(Q i).p) atTop (𝓝 (1-Real.exp (-α*x))):=by
  obtain ⟨_,_,_,_,ρ⟩:=fourth_family_normalized_limits Q b α bp ap a2 M valid P Y B
  have U:=fourthU_limit.comp M
  have R:Tendsto (fun i=>(Q i).ρ) atTop (𝓝 0):=by
    apply (show Tendsto (fun i=>(Q i).ρ/(Q i).u*(Q i).u) atTop (𝓝 0) by simpa using ρ.mul U).congr'
    filter_upwards [M.eventually_gt_atTop 0] with i mi
    have up:0<(Q i).u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos (Q i).m mi;positivity
    field_simp [up.ne']
  have L:Tendsto (fun i=>((j i+1:ℕ):ℝ)*(Q i).ρ) atTop (𝓝 (α*x)):=by
    apply (show Tendsto (fun i=>((Q i).ρ/(Q i).u)*(((j i+1:ℕ):ℝ)*(Q i).u)) atTop (𝓝 (α*x)) by exact ρ.mul J).congr'
    filter_upwards [M.eventually_gt_atTop 0] with i mi
    have up:0<(Q i).u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos (Q i).m mi;positivity
    field_simp [up.ne'];ring
  have bounds:∀ᶠ i in atTop,0≤(Q i).ρ ∧ (Q i).ρ<1:=by
    filter_upwards [valid,R.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with i hi H
    obtain ⟨_,_,_,_,_,_,_,_,_,yp,_,_,Pp,_,_⟩:=hi
    exact ⟨div_nonneg yp.le Pp.le,H⟩
  have E:=rank_no_hit_exponential (fun i=>(Q i).ρ) (fun i=>j i+1) (α*x) R L bounds
  have W:=fourth_rank_in_window (fun i=>(Q i).m) j x M J
  have D:Tendsto (fun i=>((Q i).p-(Q i).inc (j i))/(Q i).p-(1-(Q i).ρ)^(j i+1)) atTop (𝓝 0):=by
    apply Metric.tendsto_nhds.2
    intro ε ep
    filter_upwards [W,uniform ε ep] with i H U
    simpa [Real.dist_eq] using U (j i) H
  have Sum:= D.add E
  have A:Tendsto (fun i=>((Q i).p-(Q i).inc (j i))/(Q i).p) atTop (𝓝 (Real.exp (-(α*x)))):=by
    apply (show Tendsto _ atTop (𝓝 (Real.exp (-(α*x)))) by simpa only [zero_add] using Sum).congr
    intro i;ring
  rw [neg_mul]
  apply (show Tendsto (fun i=>1-((Q i).p-(Q i).inc (j i))/(Q i).p) atTop (𝓝 (1-Real.exp (-(α*x)))) from (tendsto_const_nhds (x:=(1:ℝ))).sub A).congr'
  filter_upwards [valid] with i hi
  have pp:0<(Q i).p:=hi.2.2.2.2.2.2.2.2.1
  field_simp [pp.ne'] <;> ring

#print axioms rank_no_hit_exponential
#print axioms fourth_rank_in_window
#print axioms fourth_profile_exponential_rank
end
end HeterogeneousSure
end OrderValue
