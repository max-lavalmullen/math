import Mathlib.Tactic
namespace DecisionDispatch
open Finset
noncomputable section
variable {Ω J : Type} [Fintype Ω] [Fintype J] [DecidableEq J]
/-- A fair-sign exchangeable law with the independent sum-of-signs second moment
is pairwise uncorrelated. This avoids enumerating Hamming slices. -/
theorem exchangeable_second_moment (p:Ω→ℝ) (X:Ω→J→ℝ) (c:ℝ)
    (hs:∑ ω,p ω=1)
    (diag:∀ ω i,(X ω i)^2=1)
    (off:∀ i j,i≠j→(∑ ω,p ω*X ω i*X ω j)=c)
    (size:1<Fintype.card J)
    (moment:∑ ω,p ω*(∑ i,X ω i)^2=(Fintype.card J:ℝ)) :
    c=0 := by
  let n:ℝ:=Fintype.card J
  have hd (i:J) : (∑ ω,p ω*X ω i*X ω i)=1 := by
    calc
      _ = ∑ ω,p ω*(X ω i)^2 := by apply sum_congr rfl;intro ω _;ring
      _ =1:=by simp_rw [diag,mul_one];exact hs
  have H (i j:J):(∑ ω,p ω*X ω i*X ω j)=if i=j then 1 else c := by
    by_cases e:i=j
    · subst j;simp [hd]
    · simp [e,off i j e]
  have V: (∑ ω,p ω*(∑ i,X ω i)^2) = ∑ i:J,∑ j:J,(∑ ω,p ω*X ω i*X ω j) := by
    calc
      _ = ∑ ω:Ω,∑ i:J,∑ j:J,p ω*X ω i*X ω j := by
        apply sum_congr rfl;intro ω _
        rw [pow_two,sum_mul,mul_sum];simp_rw [mul_sum]
        apply sum_congr rfl;intro i _
        apply sum_congr rfl;intro j _;ring
      _ = _ :=by
        rw [sum_comm];apply sum_congr rfl;intro i _;rw [sum_comm]
  have E (i:J):(∑ j:J,if i=j then (1:ℝ) else c)=1+(n-1)*c := by
    have R:(∑ j:J,if i=j then (1:ℝ) else c)=∑ j:J,((if i=j then 1-c else 0)+c) := by
      apply sum_congr rfl;intro j _;by_cases h:i=j <;> simp [h]
    rw [R,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    have t:(∑ j:J,if i=j then (1-c:ℝ) else 0)=1-c := by
      rw [sum_eq_single i]
      · simp
      · intro j _ h;simp [Ne.symm h]
      · simp
    rw [t];unfold n;ring
  rw [moment] at V
  simp_rw [H,E,sum_const,card_univ,nsmul_eq_mul] at V
  change n=n*(1+(n-1)*c) at V
  have hn:1<n:=by unfold n;exact_mod_cast size
  have K:n*(n-1)*c=0:=by nlinarith
  exact (mul_eq_zero.mp K).resolve_left (mul_ne_zero (by linarith) (by linarith))
/-- Exchangeability plus the second moment identifies all pair correlations,
including the diagonal, in the unit-variance normalization. -/
theorem exchangeable_pair_moment (p:Ω→ℝ) (X:Ω→J→ℝ) (c:ℝ)
    (hs:∑ ω,p ω=1)
    (diag:∀ ω i,(X ω i)^2=1)
    (off:∀ i j,i≠j→(∑ ω,p ω*X ω i*X ω j)=c)
    (size:1<Fintype.card J)
    (moment:∑ ω,p ω*(∑ i,X ω i)^2=(Fintype.card J:ℝ)) :
    ∀ i j,(∑ ω,p ω*X ω i*X ω j)=if i=j then 1 else 0 := by
  have hc:=exchangeable_second_moment p X c hs diag off size moment
  intro i j
  by_cases h:i=j
  · subst j
    simp only [if_pos rfl]
    calc
      _ =∑ ω,p ω*(X ω i)^2:=by apply sum_congr rfl;intro ω _;ring
      _=1:=by simp_rw [diag,mul_one];exact hs
  · rw [if_neg h,off i j h,hc]
#print axioms exchangeable_second_moment
#print axioms exchangeable_pair_moment
end
end DecisionDispatch
