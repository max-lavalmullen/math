import MathProofs.CorrelationGapBlockInstance
import MathProofs.CorrelationGapBlockRate
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Sqrt
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000
variable {I J:Type*}[Fintype I][DecidableEq I][Fintype J][DecidableEq J]

def restrictBundle (e:I↪J)(T:Bundle J):Bundle I:=fun i=>T (e i)
def extendBundle (e:I↪J)(S:Bundle I):Bundle J:=fun j=>decide (∃ i,e i=j ∧ S i=true)
def pullLaw (e:I↪J)(q:Law J):Law I:=fun S=>∑ T:Bundle J,if restrictBundle e T=S then q T else 0
def pushLaw (e:I↪J)(p:Law I):Law J:=fun T=>∑ S:Bundle I,if extendBundle e S=T then p S else 0

theorem restrict_extend (e:I↪J)(S:Bundle I):restrictBundle e (extendBundle e S)=S:=by
  funext i
  cases h:S i <;> simp [restrictBundle,extendBundle,h, e.injective.eq_iff]

theorem expect_pullLaw (e:I↪J)(q:Law J)(f:Bundle I→ℝ):
    expect (pullLaw e q) f=expect q (fun T=>f (restrictBundle e T)):=by
  classical
  unfold expect pullLaw
  simp_rw [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  simp

theorem expect_pushLaw (e:I↪J)(p:Law I)(f:Bundle J→ℝ):
    expect (pushLaw e p) f=expect p (fun S=>f (extendBundle e S)):=by
  classical
  unfold expect pushLaw
  simp_rw [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp

theorem pullLaw_PI (e:I↪J)(q:Law J)(x:J→ℝ)(hq:IsPI q x):
    IsPI (pullLaw e q) (fun i=>x (e i)):=by
  classical
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro S
    unfold pullLaw
    exact sum_nonneg (fun T _=>by split <;> first | exact hq.nonneg _ | exact le_rfl)
  · rw [←expect_const_one,expect_pullLaw,expect_const_one,hq.mass]
  · intro i
    unfold marginal
    rw [expect_pullLaw]
    exact hq.first (e i)
  · intro i j ij
    unfold pairMoment
    rw [expect_pullLaw]
    exact hq.pair (e i) (e j) (fun H=>ij (e.injective H))

def padMarginal (e:I↪J)(p:ℝ)(j:J):ℝ:=if ∃ i,e i=j then p else 0

theorem pushLaw_uniform_marginals (e:I↪J)(q:Law I)(p:ℝ)(hq:HasMarginals q (fun _=>p)):
    HasMarginals (pushLaw e q) (padMarginal e p):=by
  classical
  refine ⟨?_,?_,?_⟩
  · intro T
    unfold pushLaw
    exact sum_nonneg (fun S _=>by split <;> first | exact hq.nonneg _ | exact le_rfl)
  · rw [←expect_const_one,expect_pushLaw,expect_const_one,hq.mass]
  · intro j
    unfold marginal
    rw [expect_pushLaw]
    by_cases H:∃ i,e i=j
    · obtain ⟨i,rfl⟩:=H
      rw [show padMarginal e p (e i)=p by simp [padMarginal]]
      have T:∀ S:Bundle I,extendBundle e S (e i)=S i:=fun S=>congrFun (restrict_extend e S) i
      simp_rw [T]
      exact hq.first i
    · rw [show padMarginal e p j=0 by simp [padMarginal,H]]
      have T:∀ S:Bundle I,extendBundle e S j=false:=by
        intro S
        unfold extendBundle
        simp [show ¬∃ i,e i=j∧S i=true from fun ⟨i,hi,_⟩=>H ⟨i,hi⟩]
      simp_rw [T,bit]
      simp [expect]

theorem padded_admissible (e:I↪J)(f:Bundle I→ℝ)(hf:Admissible f):
    Admissible (fun T=>f (restrictBundle e T)):=by
  refine ⟨fun T=>hf.1 _,?_,?_⟩
  · intro S T ST
    exact hf.2.1 _ _ (fun i hi=>ST (e i) hi)
  · intro S T
    exact hf.2.2 (restrictBundle e S) (restrictBundle e T)

/-- Padding the rectangular construction by zero-marginal labels gives a
finite witness at every larger ground-set size. -/
theorem padded_block_instance (m l n:ℕ)(hm:0<m)(hl:0<l)(hN:m*l≤n):
    ∃ (f:Bundle (Fin n)→ℝ)(x:Fin n→ℝ)(p:Law (Fin n)),
      Admissible f ∧ HasMarginals p x ∧ expect p f=1 ∧
      (∀ q:Law (Fin n),IsPI q x→expect q f≤
       1-(1-1/(m:ℝ))^m+((m:ℝ)-1)^2/(2*(m:ℝ)^2*(l:ℝ))):=by
  classical
  have C:Fintype.card (Ground m l)≤Fintype.card (Fin n):=by simpa [Ground,Fintype.card_prod] using hN
  let e:Ground m l↪Fin n:=Classical.choice (Function.Embedding.nonempty_of_card_le C)
  let f:Bundle (Fin n)→ℝ:=fun T=>coverage (restrictBundle e T)
  let x:=padMarginal e (1/(m:ℝ))
  obtain ⟨ad,pM,P1,_,_,_,Q⟩:=finite_block_correlation_instance m l hm hl
  refine ⟨f,x,pushLaw e (blockLaw m l),padded_admissible e coverage ad,
    pushLaw_uniform_marginals e _ _ pM,?_,?_⟩
  · rw [expect_pushLaw]
    simp_rw [f,restrict_extend]
    exact P1
  · intro q hq
    have H:=pullLaw_PI e q x hq
    have X:(fun i=>x (e i))=(fun _=>1/(m:ℝ)):=by funext i;simp [x,padMarginal]
    rw [X] at H
    have B:=Q (pullLaw e q) H
    rwa [expect_pullLaw] at B

theorem square_padded_block_rate (n:ℕ)(hn:4≤n):
    ∃ (f:Bundle (Fin n)→ℝ)(x:Fin n→ℝ)(p:Law (Fin n)),
      Admissible f ∧ HasMarginals p x ∧ expect p f=1 ∧
      (∀ q:Law (Fin n),IsPI q x→expect q f≤
        1-Real.exp (-1)+Real.exp (-1)*(1/(2*(Nat.sqrt n:ℝ))+
        1/((Nat.sqrt n:ℝ)*((Nat.sqrt n:ℝ)-1)))+1/(2*(Nat.sqrt n:ℝ))):=by
  let k:=Nat.sqrt n
  have k2:2≤k:=Nat.le_sqrt.mpr (by norm_num;exact hn)
  have kp:0<k:=by omega
  obtain ⟨f,x,p,A,P,E,Q⟩:=padded_block_instance k k n kp kp (Nat.sqrt_le n)
  refine ⟨f,x,p,A,P,E,?_⟩
  intro q hq
  exact (Q q hq).trans (finite_block_rate k k (by omega) kp)

#print axioms expect_pullLaw
#print axioms expect_pushLaw
#print axioms padded_block_instance
#print axioms square_padded_block_rate
end
end MathProofs.CorrelationGapBlock
