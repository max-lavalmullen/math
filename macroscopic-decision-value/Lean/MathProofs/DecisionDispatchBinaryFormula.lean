import MathProofs.DecisionDispatchSignCompletion
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Y Ω:Type} [Fintype J] [DecidableEq J] [Fintype Y] [Fintype Ω]

def bitSign (b:Bool):ℝ:=if b then 1 else -1
def decodeOffset (d:J→Bool→Bool) (i:J):ℝ:=(bitSign (d i true)+bitSign (d i false))/2
def decodeSlope (d:J→Bool→Bool) (i:J):ℝ:=(bitSign (d i true)-bitSign (d i false))/2

theorem decoder_affine (d:J→Bool→Bool) (i:J) (m:Bool):
    bitSign (d i m)=decodeOffset d i+decodeSlope d i*bitSign m := by
  cases m <;> unfold decodeOffset decodeSlope bitSign <;> simp <;> ring

theorem decoder_slope_values (d:J→Bool→Bool) (i:J):
    decodeSlope d i=1∨decodeSlope d i= -1∨decodeSlope d i=0 := by
  cases A:d i true <;> cases B:d i false <;> norm_num [decodeSlope,bitSign,A,B]

def dispatchCorr (μ:Ω→ℝ) (p:J→ℝ) (Q:J→Y→ℝ) (F:Ω→J→Bool)
    (e:Y→Ω→Bool) (d:J→Bool→Bool):ℝ :=
  ∑ ω,∑ y,∑ i, μ ω*p i*Q i y*bitSign (F ω i)*bitSign (d i (e y ω))

def dispatchSuccess (μ:Ω→ℝ) (p:J→ℝ) (Q:J→Y→ℝ) (F:Ω→J→Bool)
    (e:Y→Ω→Bool) (d:J→Bool→Bool):ℝ :=
  ∑ ω,∑ y,∑ i,μ ω*p i*Q i y*(if d i (e y ω)=F ω i then 1 else 0)

theorem sign_indicator (a b:Bool) :
    (if a=b then (1:ℝ) else 0)=(1+bitSign a*bitSign b)/2 := by
  cases a <;> cases b <;> norm_num [bitSign]

theorem dispatch_success_corr (μ:Ω→ℝ) (p:J→ℝ) (Q:J→Y→ℝ) (F:Ω→J→Bool)
    (e:Y→Ω→Bool) (d:J→Bool→Bool)
    (μs:∑ ω,μ ω=1) (ps:∑ i,p i=1) (qs:∀ i,∑ y,Q i y=1):
    dispatchSuccess μ p Q F e d=(1+dispatchCorr μ p Q F e d)/2 := by
  have sumw:(∑ ω,∑ y,∑ i,μ ω*p i*Q i y)=1 := by
    calc
      _ = ∑ ω:Ω,∑ i:J,∑ y:Y,μ ω*p i*Q i y := by
        apply sum_congr rfl;intro ω _;rw [sum_comm]
      _ = ∑ ω:Ω,∑ i:J,μ ω*p i := by
        apply sum_congr rfl;intro ω _
        apply sum_congr rfl;intro i _
        rw [←mul_sum,qs,mul_one]
      _ =1:=by simp_rw [←mul_sum,ps,mul_one];exact μs
  unfold dispatchSuccess dispatchCorr
  calc
    _ = ∑ ω:Ω,∑ y:Y,∑ i:J,((μ ω*p i*Q i y+μ ω*p i*Q i y*bitSign (F ω i)*bitSign (d i (e y ω)))/2) := by
      apply sum_congr rfl;intro ω _
      apply sum_congr rfl;intro y _
      apply sum_congr rfl;intro i _
      rw [sign_indicator];ring
    _ = _ := by
      simp_rw [←sum_div,sum_add_distrib]
      rw [sumw]

def dispatchSum (p:J→ℝ) (Q:J→Y→ℝ) (F:Ω→J→Bool) (s:J→ℝ) (ω:Ω) (y:Y):ℝ :=
  ∑ i,p i*Q i y*s i*bitSign (F ω i)

def dispatchEnvelope (μ:Ω→ℝ) (p:J→ℝ) (Q:J→Y→ℝ) (F:Ω→J→Bool) (s:J→ℝ):ℝ :=
  ∑ ω,∑ y,μ ω*|dispatchSum p Q F s ω y|

theorem zero_offset (μ:Ω→ℝ) (p:J→ℝ) (Q:J→Y→ℝ) (F:Ω→J→Bool)
    (c:J→ℝ) (fair:∀ i,∑ ω,μ ω*bitSign (F ω i)=0):
    (∑ ω,∑ y,∑ i, μ ω*p i*Q i y*bitSign (F ω i)*c i)=0 := by
  rw [sum_comm]
  apply sum_eq_zero;intro y _
  rw [sum_comm]
  apply sum_eq_zero;intro i _
  calc
    _ = p i*Q i y*c i*(∑ ω,μ ω*bitSign (F ω i)) := by
      rw [mul_sum];apply sum_congr rfl;intro ω _;ring
    _=0:=by rw [fair,mul_zero]

theorem corr_decomposition (μ:Ω→ℝ) (p:J→ℝ) (Q:J→Y→ℝ) (F:Ω→J→Bool)
    (e:Y→Ω→Bool) (d:J→Bool→Bool) (fair:∀ i,∑ ω,μ ω*bitSign (F ω i)=0):
    dispatchCorr μ p Q F e d =
      ∑ ω,∑ y,μ ω*bitSign (e y ω)*dispatchSum p Q F (decodeSlope d) ω y := by
  unfold dispatchCorr dispatchSum
  simp_rw [decoder_affine,mul_add,sum_add_distrib]
  rw [zero_offset μ p Q F (decodeOffset d) fair,zero_add]
  apply sum_congr rfl;intro ω _
  apply sum_congr rfl;intro y _
  rw [mul_sum]
  apply sum_congr rfl;intro i _;ring

theorem encoder_upper (μ:Ω→ℝ) (p:J→ℝ) (Q:J→Y→ℝ) (F:Ω→J→Bool)
    (e:Y→Ω→Bool) (d:J→Bool→Bool) (μn:∀ ω,0≤μ ω)
    (fair:∀ i,∑ ω,μ ω*bitSign (F ω i)=0):
    dispatchCorr μ p Q F e d≤dispatchEnvelope μ p Q F (decodeSlope d) := by
  rw [corr_decomposition μ p Q F e d fair]
  unfold dispatchEnvelope
  apply sum_le_sum;intro ω _
  apply sum_le_sum;intro y _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (μn ω)
  cases h:e y ω
  · simp only [bitSign,h,Bool.false_eq_true,if_false,neg_one_mul]
    exact neg_le_abs _
  · simp only [bitSign,h,if_true,one_mul]
    exact le_abs_self _

def bestEncoder (p:J→ℝ) (Q:J→Y→ℝ) (F:Ω→J→Bool) (s:J→ℝ) : Y→Ω→Bool :=
  fun y ω=>decide (0≤dispatchSum p Q F s ω y)

theorem encoder_attains (μ:Ω→ℝ) (p:J→ℝ) (Q:J→Y→ℝ) (F:Ω→J→Bool)
    (d:J→Bool→Bool) (fair:∀ i,∑ ω,μ ω*bitSign (F ω i)=0):
    dispatchCorr μ p Q F (bestEncoder p Q F (decodeSlope d)) d=
      dispatchEnvelope μ p Q F (decodeSlope d) := by
  rw [corr_decomposition μ p Q F _ d fair]
  unfold dispatchEnvelope
  apply sum_congr rfl;intro ω _
  apply sum_congr rfl;intro y _
  rw [mul_assoc]
  congr 1
  unfold bestEncoder bitSign
  by_cases h:0≤dispatchSum p Q F (decodeSlope d) ω y
  · simp [h,abs_of_nonneg h]
  · have H:dispatchSum p Q F (decodeSlope d) ω y≤0:=by linarith
    simp [h,abs_of_nonpos H]

def signDecoder (s:J→ℝ) (i:J) (m:Bool):Bool:=if s i=1 then m else !m
theorem sign_decoder_slope (s:J→ℝ) (hs:∀ i,s i=1∨s i= -1) :
    decodeSlope (signDecoder s)=s := by
  funext i
  rcases hs i with h|h <;> norm_num [decodeSlope,signDecoder,bitSign,h]

/-- Every pure encoder/decoder is weakly dominated by a sign decoder and its Bayes encoder. -/
theorem pure_formula_dominance (μ:Ω→ℝ) (p:J→ℝ) (Q:J→Y→ℝ) (F:Ω→J→Bool)
    (e:Y→Ω→Bool) (d:J→Bool→Bool) (μn:∀ ω,0≤μ ω)
    (fair:∀ i,∑ ω,μ ω*bitSign (F ω i)=0):
    ∃ s:J→ℝ,(∀ i,s i=1∨s i= -1) ∧
      dispatchCorr μ p Q F e d≤dispatchEnvelope μ p Q F s := by
  let w:Ω×Y→ℝ:=fun v=>μ v.1
  let z:Ω×Y→J→ℝ:=fun v i=>p i*Q i v.2*bitSign (F v.1 i)
  have W (s:J→ℝ):signObjective w z s=dispatchEnvelope μ p Q F s := by
    unfold signObjective dispatchEnvelope dispatchSum
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl;intro ω _
    apply sum_congr rfl;intro y _
    congr 2
    apply sum_congr rfl;intro i _
    unfold z;ring
  obtain ⟨s,hs,H⟩:=sign_completion w (fun v=>μn v.1) z (decodeSlope d) (decoder_slope_values d)
  rw [W,W] at H
  exact ⟨s,hs,(encoder_upper μ p Q F e d μn fair).trans H⟩

theorem sign_formula_attained (μ:Ω→ℝ) (p:J→ℝ) (Q:J→Y→ℝ) (F:Ω→J→Bool)
    (s:J→ℝ) (hs:∀ i,s i=1∨s i= -1) (fair:∀ i,∑ ω,μ ω*bitSign (F ω i)=0):
    dispatchCorr μ p Q F (bestEncoder p Q F s) (signDecoder s)=dispatchEnvelope μ p Q F s := by
  have H:=encoder_attains μ p Q F (signDecoder s) fair
  rw [sign_decoder_slope s hs] at H
  exact H

#print axioms dispatch_success_corr
#print axioms pure_formula_dominance
#print axioms sign_formula_attained
end
end DecisionDispatch
