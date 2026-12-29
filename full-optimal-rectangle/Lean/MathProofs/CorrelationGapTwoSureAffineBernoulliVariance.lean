import MathProofs.CorrelationGapTwoSureAffineBernoulliCore
namespace MathProofs.TwoSureAffineEnvelope
open Finset MeasureTheory intervalIntegral Set
noncomputable section
set_option maxHeartbeats 0

def sumSquares (as:List ℝ):ℝ:=(as.map (fun x=>x^2)).sum

theorem bern_quadratic (as:List ℝ)(p m b c:ℝ):
    bernAvg p as (fun x=>m*x^2+b*x+c)=
      m*((p*as.sum)^2+p*(1-p)*sumSquares as)+b*p*as.sum+c:=by
  induction as generalizing m b c with
  | nil=>simp [bernAvg,sumSquares]
  | cons a bs ih=>
    simp only [bernAvg,List.sum_cons,sumSquares,List.map_cons]
    have E:(fun x:ℝ=>m*(x+a)^2+b*(x+a)+c)=
        (fun x=>m*x^2+(2*m*a+b)*x+(m*a^2+b*a+c)):=by funext x;ring
    rw [E,ih m b c,ih m (2*m*a+b) (m*a^2+b*a+c)]
    unfold sumSquares
    ring

theorem bern_variance (as:List ℝ)(p:ℝ):
    bernAvg p as (fun x=>(x-p*as.sum)^2)=p*(1-p)*sumSquares as:=by
  have E:(fun x:ℝ=>(x-p*as.sum)^2)=
      (fun x=>1*x^2+(-2*p*as.sum)*x+(p*as.sum)^2):=by funext x;ring
  rw [E,bern_quadratic]
  ring

theorem bern_linear (p:ℝ)(as:List ℝ)(f g:ℝ→ℝ)(a b:ℝ):
    bernAvg p as (fun x=>a*f x+b*g x)=a*bernAvg p as f+b*bernAvg p as g:=by
  induction as generalizing f g with
  | nil=>rfl
  | cons u us ih=>
    simp only [bernAvg]
    rw [ih f g,ih (fun x=>f (x+u)) (fun x=>g (x+u))]
    ring

theorem bern_constant (p:ℝ)(as:List ℝ)(c:ℝ):bernAvg p as (fun _=>c)=c:=by
  have E:=bern_affine as p 0 c
  simpa using E

theorem sumSquares_bound (as:List ℝ)(e:ℝ)(A:∀a∈as,0≤a ∧ a≤e):
    sumSquares as≤e*as.sum:=by
  induction as with
  | nil=>simp [sumSquares]
  | cons a bs ih=>
    obtain ⟨a0,ae⟩:=A a (by simp)
    have H:=mul_nonneg a0 (sub_nonneg.mpr ae)
    have T:=ih (fun b hb=>A b (by simp [hb]))
    simp only [sumSquares,List.map_cons,List.sum_cons] at *
    nlinarith only [H,T]

theorem bern_abs_bound (as:List ℝ)(p δ:ℝ)(p0:0≤p)(p1:p≤1)(δ0:0<δ)
    (A:∀a∈as,0≤a):
    bernAvg p as (fun x=>|x-p*as.sum|)≤p*(1-p)*sumSquares as/(2*δ)+δ/2:=by
  have M:∀x∈Icc (0:ℝ) as.sum,|x-p*as.sum|≤
      (1/(2*δ))*(x-p*as.sum)^2+δ/2:=by
    intro x _
    have Q:=sq_nonneg (|x-p*as.sum|-δ)
    have X:|x-p*as.sum|^2=(x-p*as.sum)^2:=sq_abs _
    have Y:|x-p*as.sum| *(2*δ)≤(x-p*as.sum)^2+δ^2:=by
      nlinarith only [Q,X]
    have Z:((1/(2*δ))*(x-p*as.sum)^2+δ/2)*(2*δ)=
        (x-p*as.sum)^2+δ^2:=by field_simp [ne_of_gt δ0] <;> ring
    exact (le_of_mul_le_mul_right (Y.trans_eq Z.symm) (show 0<2*δ by positivity))
  have E:=bern_mono as p p0 p1 A _ _ M
  have K:(fun x:ℝ=> (1/(2*δ))*(x-p*as.sum)^2+δ/2)=
      (fun x=>(1/(2*δ))*((x-p*as.sum)^2)+1*(δ/2)):=by funext x;ring
  rw [K,bern_linear,bern_variance,bern_constant] at E
  convert E using 1 <;> ring

#print axioms bern_quadratic
#print axioms bern_variance
#print axioms sumSquares_bound
#print axioms bern_abs_bound
end
end MathProofs.TwoSureAffineEnvelope
