import MathProofs.CorrelationGapTwoSureAffineConditional
namespace MathProofs.TwoSureAffineEnvelope
open Finset MeasureTheory intervalIntegral Set
noncomputable section
set_option maxHeartbeats 0

/-- Independent Bernoulli thinning of a finite list of nonnegative increments.
The payoff is evaluated on the sum of retained increments. -/
def bernAvg (p:ℝ) (as:List ℝ) (f:ℝ→ℝ):ℝ:=
  match as with
  | []=>f 0
  | a::bs=>(1-p)*bernAvg p bs f+p*bernAvg p bs (fun x=>f (x+a))

theorem bern_mono (as:List ℝ)(p:ℝ)(p0:0≤p)(p1:p≤1)(A:∀a∈as,0≤a)
    (f g:ℝ→ℝ)(B:∀x∈Icc (0:ℝ) as.sum,f x≤g x):
    bernAvg p as f≤bernAvg p as g:=by
  induction as generalizing f g with
  | nil =>
    simp only [bernAvg]
    exact B 0 (by simp)
  | cons a bs ih =>
    have a0:=A a (by simp)
    have Bs:∀b∈bs,0≤b:=fun b hb=>A b (by simp [hb])
    have b0:0≤bs.sum:=List.sum_nonneg Bs
    have X:=ih Bs f g (fun x hx=>B x ⟨hx.1,by simp only [List.sum_cons];linarith [hx.2]⟩)
    have Y:=ih Bs (fun x=>f (x+a)) (fun x=>g (x+a))
      (fun x hx=>B (x+a) ⟨by linarith [hx.1],by simp only [List.sum_cons];linarith [hx.2]⟩)
    simp only [bernAvg]
    exact add_le_add (mul_le_mul_of_nonneg_left X (by linarith)) (mul_le_mul_of_nonneg_left Y p0)

theorem bern_affine (as:List ℝ)(p m c:ℝ):
    bernAvg p as (fun x=>m*x+c)=m*p*as.sum+c:=by
  induction as generalizing m c with
  | nil => simp [bernAvg]
  | cons a bs ih =>
    simp only [bernAvg,List.sum_cons]
    have E:(fun x:ℝ=>m*(x+a)+c)=(fun x=>m*x+(m*a+c)):=by funext x;ring
    rw [E,ih m c,ih m (m*a+c)]
    ring

theorem bern_cont (as:List ℝ)(f:ℝ→ℝ):Continuous (fun p:ℝ=>bernAvg p as f):=by
  induction as generalizing f with
  | nil => simp only [bernAvg];exact continuous_const
  | cons a bs ih =>
    simp only [bernAvg]
    exact ((continuous_const.sub continuous_id).mul (ih f)).add
      (continuous_id.mul (ih (fun x=>f (x+a))))

#print axioms bern_mono
#print axioms bern_affine
#print axioms bern_cont
end
end MathProofs.TwoSureAffineEnvelope
