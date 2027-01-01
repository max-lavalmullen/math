import MathProofs.DecisionDispatchFourthAsymptoticLower
import MathProofs.DecisionDispatchSixthMoment
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
/-- IID correction has a strictly faster decay rate than the four-wise
favorable-law gain. A sixth-moment bound suffices; no tail asymptotics needed. -/
theorem iid_slice_sixth_correction (q r d:ℝ) (hq:0<q) (hr:0≤r) (hd:q/2≤d)
    (hn:0<Fintype.card J) (mass:d+(Fintype.card J:ℝ)*r=1):
    0 ≤ iidSlice (J:=J) r d-d-r ∧
    iidSlice (J:=J) r d-d-r≤90/((q/2)^6*(Fintype.card J:ℝ)^3):=by
  let n:ℝ:=Fintype.card J
  have N:0<n:=by dsimp [n];exact_mod_cast hn
  have dp:0<d:=by linarith
  have E(x:J→Bool):sliceScore n r d (factMagnitude x)=d+r*(factMagnitude x)^2/n+sliceExcess n r d (factMagnitude x):=by
    have B:=fact_magnitude_bounds x
    exact slice_excess n r d _ N hr dp.le B.1 B.2 mass
  have S:(∑ x:J→Bool,uniformFacts x*(d+r*(factMagnitude x)^2/n))=d+r:=by
    have H(x:J→Bool):uniformFacts x*(d+r*(factMagnitude x)^2/n)=uniformFacts x*d+(r/n)*(uniformFacts x*(factMagnitude x)^2):=by ring
    simp_rw [H,sum_add_distrib,←sum_mul,←mul_sum]
    change _=d+r
    rw [uniform_facts_sum,show (∑ x:J→Bool,uniformFacts x*(factMagnitude x)^2)=n from iid_magnitude_second]
    field_simp [N.ne']
  have H:iidSlice (J:=J) r d-d-r=∑ x:J→Bool,uniformFacts x*sliceExcess n r d (factMagnitude x):=by
    change (∑ x:J→Bool,uniformFacts x*sliceScore n r d (factMagnitude x))-d-r=_
    have W(x:J→Bool):uniformFacts x*sliceScore n r d (factMagnitude x)=uniformFacts x*(d+r*(factMagnitude x)^2/n)+uniformFacts x*sliceExcess n r d (factMagnitude x):=by rw [E,mul_add]
    simp_rw [W,sum_add_distrib]
    rw [S];ring
  rw [H]
  constructor
  · exact sum_nonneg fun x _=>mul_nonneg (by unfold uniformFacts;positivity) (slice_excess_nonneg _ _ _ _ N (fact_magnitude_bounds x).2)
  · have P(x:J→Bool):sliceExcess n r d (factMagnitude x)≤(factMagnitude x)^6/((q/2)^6*n^6):=by
      let K:=factMagnitude x
      have ⟨K0,K1⟩:=fact_magnitude_bounds x
      change sliceExcess n r d K≤_
      have rd:n*r≤1:=by linarith
      by_cases a:0<r*K-d
      · have M:r*K≤K/n:=by
          apply (le_div_iff₀ N).mpr
          nlinarith [mul_le_mul_of_nonneg_right rd K0]
        have T:q/2*n≤K:=by
          have Z:q/2≤K/n:=by linarith
          exact (le_div_iff₀ N).mp Z
        have A:sliceExcess n r d K≤1:=by
          unfold sliceExcess
          rw [max_eq_left a.le]
          apply (div_le_iff₀ N).mpr
          have V:r*K-d≤1:=by nlinarith [mul_le_mul_of_nonneg_left K1 hr]
          calc
            _≤(n-K)*1:=mul_le_mul_of_nonneg_left V (by linarith)
            _≤n:=by linarith
            _=1*n:=by ring
        have B:1≤K^6/((q/2)^6*n^6):=by
          apply (le_div_iff₀ (by positivity)).mpr
          rw [one_mul,←mul_pow]
          exact pow_le_pow_left₀ (by positivity) T _
        exact A.trans B
      · unfold sliceExcess
        rw [max_eq_right (le_of_not_gt a),mul_zero,zero_div]
        positivity
    calc
      _≤∑ x:J→Bool,uniformFacts x*((factMagnitude x)^6/((q/2)^6*n^6)):=sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (P x) (by unfold uniformFacts;positivity)
      _=iidMagnitudeMoment 6 J/((q/2)^6*n^6):=by unfold iidMagnitudeMoment; simp_rw [←mul_div_assoc];rw [sum_div]
      _≤90*n^3/((q/2)^6*n^6):=div_le_div_of_nonneg_right (iid_magnitude_sixth_bound hn) (by positivity)
      _=_:=by field_simp [N.ne',hq.ne'];ring
theorem iid_fourth_scaled_zero (q:ℝ) (hq:0<q) (h1:q<1/2):
    Tendsto (fun n:ℕ=>(n:ℝ)^2*(iidSlice (J:=Fin n) (feedbackR q n) (feedbackD q n)-q)) atTop (𝓝 0):=by
  have U:Tendsto (fun n:ℕ=> (90/(q/2)^6)*(1/(n:ℝ))) atTop (𝓝 0):=by
    simpa using nat_real_inv_zero.const_mul (90/(q/2)^6)
  have D:=(tendsto_const_nhds (x:=q/2)).eventually_lt (feedback_d_limit q) (by linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) U
  · filter_upwards [feedback_mass_eventual q hq (by linarith),D,eventually_ge_atTop (2:ℕ)] with n h d hn
    have H:=iid_slice_sixth_correction (J:=Fin n) q _ _ hq h.1.le d.le (by simp;omega) (by simpa using h.2.2)
    have eq:q=feedbackD q n+feedbackR q n:=by unfold feedbackD;ring
    apply mul_nonneg (sq_nonneg _)
    linarith [H.1,eq]
  · filter_upwards [feedback_mass_eventual q hq (by linarith),D,eventually_ge_atTop (2:ℕ)] with n h d hn
    have N:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
    have H:=iid_slice_sixth_correction (J:=Fin n) q _ _ hq h.1.le d.le (by simp;omega) (by simpa using h.2.2)
    have eq:q=feedbackD q n+feedbackR q n:=by unfold feedbackD;ring
    have E:(n:ℝ)^2*(iidSlice (J:=Fin n) (feedbackR q n) (feedbackD q n)-q)≤(n:ℝ)^2*(90/((q/2)^6*(n:ℝ)^3)):=by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simp only [Fintype.card_fin] at H
      linarith [H.2,eq]
    apply E.trans_eq
    field_simp [N.ne',hq.ne']
    <;> ring
#print axioms iid_slice_sixth_correction
#print axioms iid_fourth_scaled_zero
end
end DecisionDispatch
