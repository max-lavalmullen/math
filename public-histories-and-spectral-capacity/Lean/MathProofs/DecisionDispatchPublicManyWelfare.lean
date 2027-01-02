import MathProofs.DecisionDispatchPublicManyVarying
namespace DecisionDispatch
open Set Finset
noncomputable section
variable {P:Type} [Fintype P] [DecidableEq P] [Nonempty P]
def publicManyPayoff (c w:(P→Bool)→ℝ):ℝ:=∑ z,c z*w z
def publicManyWelfareRatio (c d:(P→Bool)→ℝ):ℝ:=publicManyPayoff c d/(2*publicManyMarginalNorm d)
theorem public_many_welfare_ratio_max (S:Set (P→Bool)) (H:S.Nonempty) (c:(P→Bool)→ℝ):
    ∃ d∈publicManyDistribution S,∀ v∈publicManyDistribution S,
      publicManyWelfareRatio c v≤publicManyWelfareRatio c d:=by
  have C:ContinuousOn (publicManyWelfareRatio c) (publicManyDistribution S):=by
    unfold publicManyWelfareRatio
    apply ContinuousOn.div
    · unfold publicManyPayoff;fun_prop
    · exact (continuous_const.mul (public_many_marginal_norm_continuous (P:=P))).continuousOn
    · intro v hv;have Q:=(public_many_marginal_norm_bounds S v hv).1;linarith
  obtain ⟨d,hd,hm⟩:=(public_many_distribution_compact S).exists_isMaxOn (public_many_distribution_nonempty S H) C
  exact ⟨d,hd,hm⟩
theorem public_many_welfare_scale (c w:(P→Bool)→ℝ) (t:ℝ):
    publicManyPayoff c (fun z=>t*w z)=t*publicManyPayoff c w:=by
  unfold publicManyPayoff;rw [mul_sum];apply sum_congr rfl;intro z _;ring
theorem public_many_welfare_optimum (S:Set (P→Bool)) (H:S.Nonempty) (c:(P→Bool)→ℝ)
    (cn:∀ z,0≤c z) (B:ℝ) (Bn:0≤B):
    ∃ d∈publicManyDistribution S,
      (∀ v∈publicManyDistribution S,publicManyWelfareRatio c v≤publicManyWelfareRatio c d)∧
      (∀ w,publicManySupportedPacking S B w→publicManyPayoff c w≤B*publicManyWelfareRatio c d)∧
      ∃ w,publicManySupportedPacking S B w∧publicManyPayoff c w=B*publicManyWelfareRatio c d:=by
  obtain ⟨d,hd,dm⟩:=public_many_welfare_ratio_max S H c
  have dp:0<publicManyMarginalNorm d:=by linarith [(public_many_marginal_norm_bounds S d hd).1]
  have dn:0≤publicManyPayoff c d:=sum_nonneg fun z _=>mul_nonneg (cn z) (hd.1 z)
  have dr:0≤publicManyWelfareRatio c d:=div_nonneg dn (by positivity)
  refine ⟨d,hd,dm,?_,?_⟩
  · intro w hw
    have wn:∀ z,0≤w z:=hw.1
    let t:=∑ z,w z
    have tn:0≤t:=sum_nonneg fun z _=>wn z
    by_cases hz:t=0
    · have E:∀ z,w z=0:=by
        intro z;have Q:w z≤t:=single_le_sum (fun z _=>wn z) (mem_univ z);linarith [wn z]
      simp [publicManyPayoff,E,mul_nonneg Bn dr]
    have tp:0<t:=lt_of_le_of_ne tn (Ne.symm hz)
    let v(z:P→Bool):=w z/t
    have hv:v∈publicManyDistribution S:=by
      refine ⟨fun z=>div_nonneg (wn z) tn,fun z h=>by simp [v,hw.2.1 z h],?_⟩
      unfold v;rw [←sum_div];exact div_self hz
    have vp:0<publicManyMarginalNorm v:=by linarith [(public_many_marginal_norm_bounds S v hv).1]
    have vn:0≤publicManyPayoff c v:=sum_nonneg fun z _=>mul_nonneg (cn z) (hv.1 z)
    have E:w=(fun z=>t*v z):=by funext z;unfold v;field_simp [hz]
    have M:publicManyMarginalNorm w≤B/2:=
      (public_many_marginal_norm_iff w wn _ (by positivity)).mpr ((public_many_fair_pack_iff B w).mp hw.2.2)
    rw [E,public_many_marginal_norm_scale,abs_of_nonneg tn] at M
    have L:t≤B/(2*publicManyMarginalNorm v):= (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    calc
      publicManyPayoff c w=t*publicManyPayoff c v:=by rw [E,public_many_welfare_scale]
      _≤(B/(2*publicManyMarginalNorm v))*publicManyPayoff c v:=mul_le_mul_of_nonneg_right L vn
      _=B*publicManyWelfareRatio c v:=by unfold publicManyWelfareRatio;ring
      _≤B*publicManyWelfareRatio c d:=mul_le_mul_of_nonneg_left (dm v hv) Bn
  · let T:=B/(2*publicManyMarginalNorm d)
    have Tn:0≤T:=div_nonneg Bn (by positivity)
    let w(z:P→Bool):=T*d z
    have wn:∀ z,0≤w z:=fun z=>mul_nonneg Tn (hd.1 z)
    have M:publicManyMarginalNorm w=T*publicManyMarginalNorm d:=by unfold w;rw [public_many_marginal_norm_scale,abs_of_nonneg Tn]
    have E:T*publicManyMarginalNorm d=B/2:=by unfold T;field_simp [dp.ne'] <;> ring
    refine ⟨w,⟨wn,fun z h=>by simp [w,hd.2.1 z h],?_⟩,?_⟩
    · exact (public_many_fair_pack_iff B w).mpr ((public_many_marginal_norm_iff w wn _ (by positivity)).mp (by rw [M,E]))
    · unfold w;rw [public_many_welfare_scale];unfold T publicManyWelfareRatio;ring
#print axioms public_many_welfare_ratio_max
#print axioms public_many_welfare_optimum
end
end DecisionDispatch
