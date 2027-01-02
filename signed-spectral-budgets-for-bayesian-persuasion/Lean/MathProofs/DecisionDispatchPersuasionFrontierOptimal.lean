import MathProofs.DecisionDispatchPersuasionMixedFrontier
namespace DecisionDispatch
open Finset
noncomputable section
theorem persuasion_frontier_interior_global {I:Type} [Fintype I]
    (L a r R:ℝ) (ap:0 < a) (aL:a < L) (rn:0≤r) (ra:r≤a)
    (moment:R*persuasionCubicMean L a r=a^3)
    (u v h x:I→ℝ) (un:∀ i,0≤u i) (vn:∀ i,0≤v i) (hn:∀ i,0≤h i)
    (xl:∀ i,-L≤x i) (xu:∀ i,x i≤L)
    (um:∑ i,u i=1) (vm:∑ i,v i=R)
    (uy:∑ i,u i*x i= -a) (vy:∑ i,v i*x i=R*a)
    (bal:∑ i,(u i+v i+h i)*(x i)^3=0):
    a^2+R*persuasionSecondMean L a r≤∑ i,(u i+v i+h i)*(x i)^2:=by
  obtain ⟨d,dp,du,H,E⟩:=persuasion_frontier_price L a r R ap aL rn ra moment
  have Lp:0 < L:=ap.trans aL
  have dL:d*L≤1:=(le_div_iff₀ Lp).mp du
  have K:d*(L+2*(-a))≤1:=by nlinarith [mul_nonneg dp.le ap.le]
  have A:=persuasion_cubic_signal_bound u x d L (-a) (-a) un xu dp.le K (by rw [um,uy,one_mul])
  have B:=persuasion_cubic_signal_bound v x d L r a vn xu dp.le H.le (by rw [vm,vy])
  rw [um,one_mul] at A
  rw [vm] at B
  have N:∀ i,0≤persuasionCubic d (x i):=by
    intro i
    unfold persuasionCubic
    exact mul_nonneg (sq_nonneg _) (by nlinarith [mul_le_mul_of_nonneg_left (xu i) dp.le])
  have Z:0≤∑ i,h i*persuasionCubic d (x i):=sum_nonneg fun i _=>mul_nonneg (hn i) (N i)
  have C:(∑ i,(u i+v i+h i)*persuasionCubic d (x i))=
      ∑ i,(u i+v i+h i)*(x i)^2:=by
    unfold persuasionCubic
    have Q:(∑ i,(u i+v i+h i)*(x i)^2*(1-d*x i))=
       (∑ i,(u i+v i+h i)*(x i)^2)-d*(∑ i,(u i+v i+h i)*x i^3):=by
      rw [mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro i _;ring
    simp_rw [←mul_assoc]
    rw [Q,bal,mul_zero,sub_zero]
  rw [←C,E.symm]
  simp_rw [add_mul,sum_add_distrib]
  linarith

/-- When the opposite demand is small, the counterweight already needed
for odd balance can supply it at zero additional cost. -/
theorem persuasion_frontier_free_witness (L a R:ℝ) (ap:0 < a) (aL:a < L)
    (Rn:0≤R) (Rhi:R≤a^2/L^2):
    ∃ b c h:ℝ,0≤b ∧ 0≤c ∧ 0≤h ∧
      b+c=R ∧ b*L=R*a ∧ (b+h)*L^3=a^3 ∧
      a^2+(b+h)*L^2=a^2*(1+a/L):=by
  have Lp:0 < L:=ap.trans aL
  let b:ℝ:=R*a/L
  let c:ℝ:=R-b
  let h:ℝ:=a^3/L^3-b
  have B:0≤b:=by unfold b;positivity
  have C:0≤c:=by
    unfold c b
    have H:R*a/L≤R:=(div_le_iff₀ Lp).mpr (mul_le_mul_of_nonneg_left aL.le Rn)
    linarith
  have H:0≤h:=by
    unfold h b
    have P:R*L^2≤a^2:=(le_div_iff₀ (by positivity)).mp Rhi
    have Q:R*a/L≤a^3/L^3:=by
      apply (le_div_iff₀ (show 0 < L^3 by positivity)).mpr
      have E:R*a/L*L^3=R*a*L^2:=by field_simp [Lp.ne'] <;> ring
      rw [E]
      nlinarith [mul_le_mul_of_nonneg_right P ap.le]
    linarith
  refine ⟨b,c,h,B,C,H,by unfold c;ring,?_,?_,?_⟩
  · unfold b;field_simp [Lp.ne']
  · unfold h;field_simp [Lp.ne'] <;> ring
  · unfold h;field_simp [Lp.ne'] <;> ring
/-- The exact endpoint price for the free-opposite-demand regime.
The positive signal's tangent charges a²(1+a/L), the other charges zero. -/
theorem persuasion_frontier_free_price (L a:ℝ) (ap:0 < a) (aL:a < L):
    (∀ x:ℝ,x≤L → persuasionCubicTangent (1/L) (-a) x≤persuasionCubic (1/L) x) ∧
    (∀ x:ℝ,x≤L → persuasionCubicTangent (1/L) 0 x≤persuasionCubic (1/L) x) ∧
    persuasionCubicTangent (1/L) (-a) (-a)=a^2*(1+a/L) ∧
    (∀ x:ℝ,persuasionCubicTangent (1/L) 0 x=0):=by
  have Lp:0 < L:=ap.trans aL
  have D:0≤1/L:=by positivity
  have H:(1/L)*(L+2*(-a))≤1:=by
    have Q:(1/L)*L=1:=by field_simp
    have N:=mul_nonneg D ap.le
    nlinarith
  have H0:(1/L)*(L+2*0)≤1:=by field_simp [Lp.ne']
  refine ⟨fun x hx=>persuasion_cubic_tangent_valid _ _ _ _ D hx H,
    fun x hx=>persuasion_cubic_tangent_valid _ _ _ _ D hx H0,?_,?_⟩
  · unfold persuasionCubicTangent persuasionCubic;ring
  · intro x;unfold persuasionCubicTangent persuasionCubic;ring
#print axioms persuasion_frontier_free_price
#print axioms persuasion_frontier_interior_global
#print axioms persuasion_frontier_free_witness
end
end DecisionDispatch
