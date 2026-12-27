import Mathlib
namespace MathProofs.DiametralMixtures
open Finset
noncomputable section
set_option maxHeartbeats 600000
variable {α ι κ:Type*} [Fintype α] [Fintype ι] [Fintype κ]

def tv (p q:α → ℝ):ℝ:=(∑x,|p x-q x|)/2
def sg (s:α → Bool)(x:α):ℝ:=if s x then 1 else -1
def score (s:α → Bool)(p q:α → ℝ):ℝ:=(∑x,sg s x*(p x-q x))/2
def mix (p:ι → α → ℝ)(a:ι → ℝ)(x:α):ℝ:=∑i,a i*p i x

theorem score_bound (s:α → Bool)(p q:α → ℝ):score s p q ≤ tv p q:=by
  unfold score tv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro x _
  cases E:s x
  · simpa [sg,E] using neg_le_abs (p x-q x)
  · simpa [sg,E] using le_abs_self (p x-q x)
theorem score_attain (p q:α → ℝ):∃s:α → Bool,score s p q=tv p q:=by
  let s:α → Bool:=fun x=>decide (q x ≤ p x)
  refine ⟨s,?_⟩
  unfold score tv
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases H:q x ≤ p x
  · simp [sg,s,H,abs_of_nonneg (sub_nonneg.mpr H)]
  · simp [sg,s,H,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge H))]
theorem score_mix (s:α → Bool)(P:ι → α → ℝ)(Q:κ → α → ℝ)(a:ι → ℝ)(b:κ → ℝ)
    (asum:∑i,a i=1)(bsum:∑j,b j=1):
    score s (mix P a) (mix Q b)=∑i,∑j,a i*b j*score s (P i) (Q j):=by
  have E (x:α):mix P a x-mix Q b x=∑i,∑j,a i*b j*(P i x-Q j x):=by
    simp_rw [mul_sub,sum_sub_distrib]
    have L:(∑i,∑j,a i*b j*P i x)=mix P a x:=by
      unfold mix
      apply sum_congr rfl
      intro i _
      simp_rw [show ∀j,a i*b j*P i x=(a i*P i x)*b j by intro j;ring,←mul_sum,bsum,mul_one]
    have R:(∑i,∑j,a i*b j*Q j x)=mix Q b x:=by
      rw [sum_comm]
      unfold mix
      apply sum_congr rfl
      intro j _
      simp_rw [show ∀i,a i*b j*Q j x=(b j*Q j x)*a i by intro i;ring,←mul_sum,asum,mul_one]
    rw [L,R]
  unfold score
  calc
    _ = (∑x,∑i,∑j,sg s x*(a i*b j*(P i x-Q j x)))/2:=by
      simp_rw [E,mul_sum]
    _ = (∑i,∑j,∑x,sg s x*(a i*b j*(P i x-Q j x)))/2:=by
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = ∑i,∑j,a i*b j*((∑x,sg s x*(P i x-Q j x))/2):=by
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      rw [sum_div]
      apply sum_congr rfl
      intro j _
      rw [←mul_div_assoc,mul_sum]
      congr 1
      apply sum_congr rfl
      intro x _
      ring

/-- Equality in the diameter bound for two convex combinations occurs precisely
when all positive cross pairs attain a common signed diameter. This handles
nonconvex unions of faces as well: restrict each mixture to one face. -/
theorem diameter_mixture_iff (P:ι → α → ℝ)(Q:κ → α → ℝ)(a:ι → ℝ)(b:κ → ℝ)
    (an:∀i,0 ≤ a i)(bn:∀j,0 ≤ b j)(asum:∑i,a i=1)(bsum:∑j,b j=1)
    (D:ℝ)(bound:∀i j,tv (P i) (Q j) ≤ D):
    tv (mix P a) (mix Q b)=D ↔ ∃s:α → Bool,∀i j,0 < a i → 0 < b j → score s (P i) (Q j)=D:=by
  have sumprod:(∑i,∑j,a i*b j*D)=D:=by
    simp_rw [show ∀i j,a i*b j*D=a i*(b j*D) by intro i j;ring,←mul_sum,←sum_mul,asum,bsum,one_mul]
  have upper (s:α → Bool):score s (mix P a) (mix Q b) ≤ D:=by
    rw [score_mix s P Q a b asum bsum,←sumprod]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (le_trans (score_bound s (P i) (Q j)) (bound i j)) (mul_nonneg (an i) (bn j))
  constructor
  · intro E
    obtain ⟨s,S⟩:=score_attain (mix P a) (mix Q b)
    refine ⟨s,?_⟩
    rw [E,score_mix s P Q a b asum bsum] at S
    let d (i:ι)(j:κ):ℝ:=a i*b j*(D-score s (P i) (Q j))
    have dn (i:ι)(j:κ):0 ≤ d i j:=mul_nonneg (mul_nonneg (an i) (bn j)) (sub_nonneg.mpr (le_trans (score_bound s (P i) (Q j)) (bound i j)))
    have Z:(∑i,∑j,d i j)=0:=by
      simp only [d,mul_sub,sum_sub_distrib,sumprod,S,sub_self]
    intro i j ai bj
    have H:d i j ≤ ∑k,d i k:=single_le_sum (fun k _=>dn i k) (mem_univ j)
    have I:(∑k,d i k) ≤ ∑l,∑k,d l k:=single_le_sum (fun l _=>sum_nonneg fun k _=>dn l k) (mem_univ i)
    rw [Z] at I
    have E0:d i j=0:=le_antisymm (le_trans H I) (dn i j)
    have E1:D-score s (P i) (Q j)=0:=(mul_eq_zero.mp E0).resolve_left (mul_pos ai bj).ne'
    linarith only [E1]
  · rintro ⟨s,S⟩
    have H:score s (mix P a) (mix Q b)=D:=by
      rw [score_mix s P Q a b asum bsum,←sumprod]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases A:0 < a i
      · by_cases B:0 < b j
        · rw [S i j A B]
        · have Z:b j=0:=le_antisymm (le_of_not_gt B) (bn j)
          simp [Z]
      · have Z:a i=0:=le_antisymm (le_of_not_gt A) (an i)
        simp [Z]
    obtain ⟨s',S'⟩:=score_attain (mix P a) (mix Q b)
    exact le_antisymm (S' ▸ upper s') (H ▸ score_bound s (mix P a) (mix Q b))

#print axioms score_mix
#print axioms diameter_mixture_iff
end
end MathProofs.DiametralMixtures
