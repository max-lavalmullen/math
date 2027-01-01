import MathProofs.DecisionDispatchBinaryFormula
import MathProofs.DecisionDispatchNoisySlice
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
theorem sign_slice_sum (x:J→ℝ) (hx:∀ i,x i=1∨x i= -1) (r d:ℝ) :
    (∑ i,|r*(∑ j,x j)+d*x i|) =
      ((Fintype.card J:ℝ)+|∑ j,x j|)/2*|r*|∑ j,x j|+d|+
      ((Fintype.card J:ℝ)-|∑ j,x j|)/2*|r*|∑ j,x j|-d| := by
  let S:ℝ:=∑ j,x j
  let n:ℝ:=Fintype.card J
  change (∑ i,|r*S+d*x i|)=(n+|S|)/2*|r*|S|+d|+(n-|S|)/2*|r*|S|-d|
  have H (i:J):|r*S+d*x i|=(1+x i)/2*|r*S+d|+(1-x i)/2*|r*S-d|:=by
    rcases hx i with h|h <;> rw [h] <;> ring_nf <;> simp
  simp_rw [H,sum_add_distrib]
  rw [←sum_mul,←sum_mul,←sum_div,←sum_div,sum_add_distrib,sum_sub_distrib,sum_const]
  simp only [card_univ,nsmul_eq_mul,mul_one]
  change (n+S)/2*|r*S+d|+(n-S)/2*|r*S-d|=(n+|S|)/2*|r*|S|+d|+(n-|S|)/2*|r*|S|-d|
  by_cases h:0≤S
  · rw [abs_of_nonneg h]
  · have hS:S≤0:=by linarith
    rw [abs_of_nonpos hS]
    have A:r*(-S)+d=-(r*S-d):=by ring
    have B:r*(-S)-d=-(r*S+d):=by ring
    rw [A,B,abs_neg,abs_neg]
    ring
def symmetricQuery (r d:ℝ) (i y:J):ℝ := r+(if i=y then d else 0)
theorem symmetric_query_sum (x:J→ℝ) (r d:ℝ) (y:J):
    (∑ i,symmetricQuery r d i y*x i)=r*(∑ i,x i)+d*x y := by
  unfold symmetricQuery
  simp_rw [add_mul,sum_add_distrib]
  rw [←mul_sum]
  congr 1
  rw [sum_eq_single y]
  · simp
  · intro i _ h;simp [h]
  · simp
/-- With a uniform query prior and permutation-symmetric reverse channel,
the encoder's exact sign-envelope depends only on the absolute sum of signs. -/
theorem symmetric_envelope_slice (μ:Ω→ℝ) (F:Ω→J→Bool) (s:J→ℝ)
    (hs:∀ i,s i=1∨s i= -1) (r d:ℝ) (hn:0<Fintype.card J):
    dispatchEnvelope μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F s =
    ∑ ω,μ ω*sliceScore (Fintype.card J:ℝ) r d |∑ i,s i*bitSign (F ω i)| := by
  let n:ℝ:=Fintype.card J
  have np:0<n:=by unfold n;exact_mod_cast hn
  unfold dispatchEnvelope dispatchSum
  apply sum_congr rfl;intro ω _
  let x:J→ℝ:=fun i=>s i*bitSign (F ω i)
  have hx (i:J):x i=1∨x i= -1:=by
    unfold x bitSign
    rcases hs i with h|h <;> cases F ω i <;> norm_num [h]
  have A (y:J):(∑ i:J,1/n*symmetricQuery r d i y*s i*bitSign (F ω i)) =
      (r*(∑ i,x i)+d*x y)/n := by
    calc
      _ =(∑ i:J,symmetricQuery r d i y*x i)/n := by
        rw [sum_div];apply sum_congr rfl;intro i _;unfold x;ring
      _ = _:=by rw [symmetric_query_sum]
  change (∑ y:J,μ ω*|(∑ i:J,1/n*symmetricQuery r d i y*s i*bitSign (F ω i))|) =
      μ ω*sliceScore n r d |∑ i,x i|
  simp_rw [A,abs_div,abs_of_pos np]
  rw [←mul_sum,←sum_div,sign_slice_sum x hx r d]
  unfold sliceScore
  change μ ω*(((n+|∑ i,x i|)/2*|r*|∑ i,x i|+d|+(n-|∑ i,x i|)/2*|r*|∑ i,x i|-d|)/n) = _
  ring
#print axioms sign_slice_sum
#print axioms symmetric_query_sum
#print axioms symmetric_envelope_slice
end
end DecisionDispatch
