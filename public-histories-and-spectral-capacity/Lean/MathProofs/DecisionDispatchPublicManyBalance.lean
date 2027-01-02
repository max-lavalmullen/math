import MathProofs.DecisionDispatchPublicManyPrior
import MathProofs.DecisionDispatchPublicBitBalance
namespace DecisionDispatch
open Finset
noncomputable section
variable {P:Type} [Fintype P] [DecidableEq P]
def publicManySlice (i:P) (b:Bool) (A:(P→Bool)→ℝ):ℝ:=∑ z:P→Bool,if z i=b then A z else 0
theorem public_many_slice_partition (i:P) (A:(P→Bool)→ℝ):
    (∑ b:Bool,publicManySlice i b A)=∑ z,A z:=by
  unfold publicManySlice;rw [sum_comm];apply sum_congr rfl;intro z _
  cases z i <;> simp [Fintype.sum_bool]
theorem public_many_slice_sub (i:P) (b:Bool) (A H:(P→Bool)→ℝ):
    publicManySlice i b (fun z=>A z-H z)=publicManySlice i b A-publicManySlice i b H:=by
  unfold publicManySlice;rw [←sum_sub_distrib]
  apply sum_congr rfl;intro z _;split <;> simp_all
theorem public_many_slice_mul (i:P) (b:Bool) (c:ℝ) (A:(P→Bool)→ℝ):
    publicManySlice i b (fun z=>c*A z)=c*publicManySlice i b A:=by
  unfold publicManySlice;rw [mul_sum];apply sum_congr rfl;intro z _;split <;> simp_all
/-- The same jointly distributed residual array finances the minimal signed
balancing cost and supplies all one-coordinate central moment margins. -/
theorem public_many_odd_capacity (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ)
    (A H:(P→Bool)→ℝ) (B:ℝ)
    (caps:∀ i b,publicManySlice i b (fun z=>publicManyProb p z*A z)<B*bernProb p b)
    (cap:(∑ z,publicManyProb p z*A z)+max ((∑ z,publicManyProb p z*H z)/p)
        (-(∑ z,publicManyProb p z*H z)/(1-p))<B):
    ∃ t:ℝ,∃ w d:(P→Bool)→ℝ,-p≤t ∧ t≤1-p ∧ (∀ z,0≤w z) ∧ (∀ z,d z<B)∧
      (∑ z,publicManyProb p z*(H z+w z*t^(2*s+1)))=0∧
      (∀ i b,publicManySlice i b (fun z=>publicManyProb p z*(A z+w z*t^(2*s)-d z))=0)∧
      (∑ z,publicManyProb p z*(A z+w z*t^(2*s)-d z))=0:=by
  let π:=publicManyProb (P:=P) p
  let A0:=∑ z,π z*A z
  let H0:=∑ z,π z*H z
  obtain ⟨t,c,tl,tu,tn,cn,CE,CT⟩:=public_bit_endpoint_cost p hp hp1 H0
  let T:=B-A0
  have CT':c<T:=by unfold T A0;rw [CE];linarith [cap]
  have Tp:0<T:=cn.trans_lt CT'
  let m(i:P)(b:Bool):ℝ:=B*bernProb p b-publicManySlice i b (fun z=>π z*A z)
  have mp(i:P)(b:Bool):0 < m i b:=sub_pos.mpr (caps i b)
  have ms(i:P):∑ b:Bool,m i b=T:=by
    unfold m T A0
    rw [sum_sub_distrib,←mul_sum,public_many_slice_partition]
    simp [Fintype.sum_bool,bernProb]
  obtain ⟨r,rp,rs,rm⟩:=public_many_capacity_glue T Tp m mp ms
  let v(z:P→Bool):ℝ:=r z*(c/T)
  let d(z:P→Bool):ℝ:=B-(r z-v z)/π z
  let w(z:P→Bool):ℝ:=v z/(t^(2*s)*π z)
  have pp(z:P→Bool):0<π z:=public_many_prob_pos p hp hp1 z
  have tp:0<t^(2*s):=by rw [pow_mul];exact pow_pos (sq_pos_of_ne_zero tn) _
  have vn(z:P→Bool):0≤v z:=mul_nonneg (rp z).le (div_nonneg cn Tp.le)
  have vlt(z:P→Bool):v z<r z:=by
    unfold v;exact (mul_lt_mul_of_pos_left ((div_lt_one Tp).mpr CT') (rp z)).trans_eq (mul_one _)
  have VE:∑ z,v z=c:=by unfold v;rw [←sum_mul,rs];field_simp [Tp.ne']
  have W(z:P→Bool):π z*(w z*t^(2*s))=v z:=by unfold w;field_simp [(pp z).ne',tp.ne'];ring
  have D(z:P→Bool):π z*(A z+w z*t^(2*s)-d z)=π z*A z+r z-B*π z:=by
    have X:π z*((r z-v z)/π z)=r z-v z:=by field_simp [(pp z).ne']
    unfold d;nlinarith [W z,X]
  refine ⟨t,w,d,tl,tu,fun z=>div_nonneg (vn z) (mul_nonneg tp.le (pp z).le),?_,?_,?_,?_⟩
  · intro z;unfold d;have Q:=div_pos (sub_pos.mpr (vlt z)) (pp z);linarith
  · change (∑ z,π z*(H z+w z*t^(2*s+1)))=0
    have K(z:P→Bool):π z*(H z+w z*t^(2*s+1))=π z*H z+v z*t:=by
      rw [pow_succ];nlinarith [congrArg (fun a:ℝ=>a*t) (W z)]
    simp_rw [K,sum_add_distrib,←sum_mul,VE,CT]
    exact add_neg_cancel _
  · intro i b
    change publicManySlice i b (fun z=>π z*(A z+w z*t^(2*s)-d z))=0
    simp_rw [D,show ∀ z,π z*A z+r z-B*π z=π z*A z-(B*π z-r z) by intro z;ring]
    rw [public_many_slice_sub,public_many_slice_sub,public_many_slice_mul]
    have R:publicManySlice i b r=m i b:=rm i b
    have P:publicManySlice i b π=bernProb p b:=public_many_prior_slice p i b
    rw [R,P];unfold m;ring
  · change (∑ z,π z*(A z+w z*t^(2*s)-d z))=0
    simp_rw [D,sum_sub_distrib,sum_add_distrib,←mul_sum,rs]
    have PS:∑ z,π z=1:=public_many_prior_sum p
    rw [PS];unfold T A0;ring
#print axioms public_many_slice_partition
#print axioms public_many_slice_sub
#print axioms public_many_slice_mul
#print axioms public_many_odd_capacity
end
end DecisionDispatch
