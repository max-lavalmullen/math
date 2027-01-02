import MathProofs.DecisionDispatchPublicManyPacking
namespace DecisionDispatch
open Set Finset
noncomputable section
variable {P:Type} [Fintype P] [DecidableEq P] [Nonempty P]
theorem public_many_marginal_norm_scale (c:ℝ) (w:(P→Bool)→ℝ):
    publicManyMarginalNorm (fun z=>c*w z)= |c| *publicManyMarginalNorm w:=by
  unfold publicManyMarginalNorm
  have E:(fun u:P×Bool=>publicManySlice u.1 u.2 (fun z=>c*w z))=
      c • (fun u:P×Bool=>publicManySlice u.1 u.2 w):=by
    funext u;exact public_many_slice_mul u.1 u.2 c w
  rw [E,norm_smul,Real.norm_eq_abs]
def publicManySupportedPacking (S:Set (P→Bool)) (B:ℝ) (w:(P→Bool)→ℝ):Prop:=
  (∀ z,0≤w z)∧(∀ z,z∉S→w z=0)∧publicManyPacking (1/2) B true w
theorem public_many_sharp_packing (S:Set (P→Bool)) (H:S.Nonempty) (B:ℝ) (Bn:0≤B):
    ∃ d∈publicManyDistribution S,
      (∀ v∈publicManyDistribution S,publicManyMarginalNorm d≤publicManyMarginalNorm v)∧
      (∀ w,publicManySupportedPacking S B w→(∑ z,w z)≤ B/(2*publicManyMarginalNorm d))∧
      ∃ w,publicManySupportedPacking S B w∧(∑ z,w z)=B/(2*publicManyMarginalNorm d):=by
  obtain ⟨d,hd,min,dl,du⟩:=public_many_minimum_imbalance S H
  have dp:0<publicManyMarginalNorm d:=by linarith
  let T:=B/(2*publicManyMarginalNorm d)
  have Tn:0≤T:=div_nonneg Bn (by positivity)
  refine ⟨d,hd,min,?_,?_⟩
  · intro w hw
    have wn:∀ z,0≤w z:=hw.1
    let t:=∑ z,w z
    have tn:0≤t:=sum_nonneg fun z _=>wn z
    change t≤T
    by_cases hz:t=0
    · rw [hz];exact Tn
    have tp:0<t:=lt_of_le_of_ne tn (Ne.symm hz)
    let v(z:P→Bool):=w z/t
    have hv:v∈publicManyDistribution S:=by
      refine ⟨fun z=>div_nonneg (wn z) tn,fun z h=>by simp [v,hw.2.1 z h],?_⟩
      unfold v
      rw [←sum_div];exact div_self hz
    have E:w=(fun z=>t*v z):=by funext z;unfold v;field_simp [hz]
    have M:publicManyMarginalNorm w≤B/2:=
      (public_many_marginal_norm_iff w wn _ (by positivity)).mpr ((public_many_fair_pack_iff B w).mp hw.2.2)
    rw [E,public_many_marginal_norm_scale,abs_of_nonneg tn] at M
    have L:=mul_le_mul_of_nonneg_left (min v hv) tn
    apply (le_div_iff₀ (show 0<2*publicManyMarginalNorm d by positivity)).mpr
    dsimp [T];nlinarith
  · let w(z:P→Bool):=T*d z
    have wn:∀ z,0≤w z:=fun z=>mul_nonneg Tn (hd.1 z)
    have M:publicManyMarginalNorm w=T*publicManyMarginalNorm d:=by
      unfold w;rw [public_many_marginal_norm_scale,abs_of_nonneg Tn]
    have E:T*publicManyMarginalNorm d=B/2:=by unfold T;field_simp [dp.ne'] <;> ring
    refine ⟨w,⟨wn,fun z h=>by simp [w,hd.2.1 z h],?_⟩,?_⟩
    · exact (public_many_fair_pack_iff B w).mpr ((public_many_marginal_norm_iff w wn _ (by positivity)).mp (by rw [M,E]))
    · unfold w;rw [←mul_sum,hd.2.2,mul_one]
theorem public_many_full_packing_iff (S:Set (P→Bool)) (B:ℝ) (Bp:0<B):
    (∃ w,publicManySupportedPacking S B w∧(∑ z,w z)=B)↔
      ∃ d∈publicManyDistribution S,∀ i b,publicManySlice i b d=1/2:=by
  constructor
  · rintro ⟨w,hw,ws⟩
    let d(z:P→Bool):=w z/B
    have hd:d∈publicManyDistribution S:=by
      refine ⟨fun z=>div_nonneg (hw.1 z) Bp.le,fun z h=>by simp [d,hw.2.1 z h],?_⟩
      unfold d;rw [←sum_div,ws,div_self Bp.ne']
    have Q:= (public_many_fair_pack_iff B w).mp hw.2.2
    have E(i:P)(b:Bool):publicManySlice i b d=publicManySlice i b w/B:=by
      unfold d; simp_rw [div_eq_mul_inv,mul_comm (a:=w _)];rw [public_many_slice_mul];ring
    refine ⟨d,hd,fun i b=>?_⟩
    rw [E]
    have K:=public_many_coordinate_total w i
    have T:publicManySlice i b w=B/2:=by cases b <;> linarith [Q i true,Q i false]
    rw [T];field_simp [Bp.ne'] <;> ring
  · rintro ⟨d,hd,h⟩
    let w(z:P→Bool):=B*d z
    refine ⟨w,⟨fun z=>mul_nonneg Bp.le (hd.1 z),fun z hz=>by simp [w,hd.2.1 z hz],?_⟩,?_⟩
    · apply (public_many_fair_pack_iff B w).mpr
      intro i b;unfold w;rw [public_many_slice_mul,h];ring_nf;exact le_rfl
    · unfold w;rw [←mul_sum,hd.2.2,mul_one]
#print axioms public_many_marginal_norm_scale
#print axioms public_many_sharp_packing
#print axioms public_many_full_packing_iff
end
end DecisionDispatch
