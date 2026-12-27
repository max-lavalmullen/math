import MathProofs.CorrelationGapBlockDiametralSingleRectangle
namespace MathProofs.DiametralMixtures
open Finset
noncomputable section
set_option maxHeartbeats 600000
variable {α ι:Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

def posDiff (a b:ι→ℝ)(i:ι):ℝ:=max (a i-b i) 0

theorem posDiff_nonneg (a b:ι→ℝ)(i:ι):0  ≤  posDiff a b i:=le_max_right _ _
theorem posDiff_sub (a b:ι→ℝ)(i:ι):posDiff a b i-posDiff b a i=a i-b i:=by
  unfold posDiff
  by_cases H:0  ≤  a i-b i
  · rw [max_eq_left H,max_eq_right (by linarith: b i-a i  ≤  0)];ring
  · rw [max_eq_right (by linarith: a i-b i  ≤  0),max_eq_left (by linarith:0  ≤  b i-a i)];ring
theorem posDiff_add (a b:ι→ℝ)(i:ι):posDiff a b i+posDiff b a i=|a i-b i|:=by
  unfold posDiff
  by_cases H:0  ≤  a i-b i
  · rw [max_eq_left H,max_eq_right (by linarith: b i-a i  ≤  0),abs_of_nonneg H];ring
  · rw [max_eq_right (by linarith: a i-b i  ≤  0),max_eq_left (by linarith:0  ≤  b i-a i),abs_of_nonpos (by linarith: a i-b i  ≤  0)];ring

theorem posDiff_total (a b:ι→ℝ)(asum:∑i,a i=1)(bsum:∑i,b i=1):
    (∑i,posDiff a b i)=tv a b∧(∑i,posDiff b a i)=tv a b:=by
  have E:(∑i,posDiff a b i)-(∑i,posDiff b a i)=0:=by
    simp_rw [←sum_sub_distrib,posDiff_sub,sum_sub_distrib,asum,bsum,sub_self]
  have F:(∑i,posDiff a b i)+(∑i,posDiff b a i)=2*tv a b:=by
    unfold tv
    rw [←sum_add_distrib]
    simp_rw [posDiff_add]
    ring
  exact ⟨by linarith,by linarith⟩

theorem tv_nonneg (a b:ι→ℝ):0  ≤  tv a b:=div_nonneg (sum_nonneg (fun _ _=>abs_nonneg _)) (by norm_num)
theorem tv_zero_eq (a b:ι→ℝ)(H:tv a b=0):a=b:=by
  have G:(∑i,|a i-b i|)=0:=by unfold tv at H;linarith
  funext i
  have E:|a i-b i|  ≤  ∑j,|a j-b j|:=single_le_sum (fun j (_:j∈(univ:Finset ι))=>abs_nonneg (a j-b j)) (mem_univ i)
  rw [G] at E
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm E (abs_nonneg _)))

/-- Normalize the disjoint positive and negative parts of the coefficient
difference. Mixture TV scales exactly by the original coefficient TV. -/
theorem mixture_tv_normalized (P:ι→α→ℝ)(a b:ι→ℝ)
    (asum:∑i,a i=1)(bsum:∑i,b i=1)(T:0<tv a b):
    let u:=fun i=>posDiff a b i/tv a b
    let v:=fun i=>posDiff b a i/tv a b
    (∀i,0  ≤  u i)∧(∀i,0  ≤  v i)∧∑i,u i=1∧∑i,v i=1∧
    tv (mix P a) (mix P b)=tv a b*tv (mix P u) (mix P v):=by
  dsimp
  have H:=posDiff_total a b asum bsum
  refine ⟨fun i=>div_nonneg (posDiff_nonneg a b i) T.le,
    fun i=>div_nonneg (posDiff_nonneg b a i) T.le,?_,?_,?_⟩
  · rw [←sum_div,H.1,div_self T.ne']
  · rw [←sum_div,H.2,div_self T.ne']
  have E(x:α):mix P a x-mix P b x=tv a b*(mix P (fun i=>posDiff a b i/tv a b) x-mix P (fun i=>posDiff b a i/tv a b) x):=by
    unfold mix
    rw [←sum_sub_distrib,←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    calc
      _=(a i-b i)*P i x:=by ring
      _=(posDiff a b i-posDiff b a i)*P i x:=by rw [posDiff_sub]
      _=_:=by field_simp [T.ne'] <;> ring
  unfold tv
  -- keep the coefficient TV as a named expression to avoid rewriting its own definition.
  change (∑x,|mix P a x-mix P b x|)/2 =
    tv a b*((∑x,|mix P (fun i=>posDiff a b i/tv a b) x-mix P (fun i=>posDiff b a i/tv a b) x|)/2)
  simp_rw [E,abs_mul,abs_of_nonneg T.le,←mul_sum]
  ring

/-- Sharp Dobrushin contraction: the coefficient-TV Lipschitz constant is
the largest distance between any pair of vertices. -/
theorem mixture_contraction (P:ι→α→ℝ)(a b:ι→ℝ)
    (asum:∑i,a i=1)(bsum:∑i,b i=1)(D:ℝ)
    (bound:∀i j,tv (P i) (P j) ≤ D):
    tv (mix P a) (mix P b) ≤ D*tv a b:=by
  by_cases T:0<tv a b
  · obtain ⟨un,vn,us,vs,E⟩:=mixture_tv_normalized P a b asum bsum T
    rw [E,mul_comm D]
    exact mul_le_mul_of_nonneg_left (mixture_tv_upper P _ _ un vn us vs D bound) T.le
  · have Z:tv a b=0:=le_antisymm (le_of_not_gt T) (tv_nonneg a b)
    have E:=tv_zero_eq a b Z
    subst b
    simp [tv]

#print axioms posDiff_total
#print axioms mixture_tv_normalized
#print axioms mixture_contraction
end
end MathProofs.DiametralMixtures
