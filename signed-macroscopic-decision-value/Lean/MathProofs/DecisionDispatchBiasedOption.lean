import MathProofs.DecisionDispatchGeneralSupport
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
def biasedOption (a t:ℝ):ℝ:=max 0 (t-a)
def biasedOptionRatio (p a:ℝ) (s:ℕ) (odd:Bool) (t:ℝ):ℝ:=
  if odd then p*(t-a)/((p+t)*t^(2*s)) else (t-a)/t^(2*s)
theorem biased_option_continuous (a:ℝ):Continuous (biasedOption a):=by
  unfold biasedOption;fun_prop
theorem biased_option_localized (a:ℝ) (ha:0<a):∀ t,|t|<a  →  biasedOption a t=0:=by
  intro t h
  unfold biasedOption
  apply max_eq_left
  linarith [(abs_lt.mp h).2]
theorem biased_option_ratio_maximum (p a:ℝ) (s:ℕ) (odd:Bool)
    (hp:0<p) (ha:0<a) (hpa:a<1-p):
    ∃ y∈Set.Icc a (1-p),0<biasedOptionRatio p a s odd y ∧
      ∀ t∈Set.Icc a (1-p),biasedOptionRatio p a s odd t ≤ biasedOptionRatio p a s odd y:=by
  have H:ContinuousOn (biasedOptionRatio p a s odd) (Set.Icc a (1-p)):=by
    cases odd
    · unfold biasedOptionRatio
      simp only [Bool.false_eq_true,if_false]
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro t ht;exact pow_ne_zero _ (ne_of_gt (ha.trans_le ht.1))
    · unfold biasedOptionRatio
      simp only [if_true]
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro t ht
      have T:0<t:=ha.trans_le ht.1
      positivity
  obtain ⟨y,hy,hmax⟩:=isCompact_Icc.exists_isMaxOn ⟨a,le_rfl,hpa.le⟩ H
  refine ⟨y,hy,?_,fun t ht=>hmax ht⟩
  have Q:0<biasedOptionRatio p a s odd (1-p):=by
    have T:0<1-p:=ha.trans hpa
    have A:0<1-p-a:=sub_pos.mpr hpa
    cases odd <;> unfold biasedOptionRatio <;> simp only [Bool.false_eq_true,if_false,if_true] <;> positivity
  exact Q.trans_le (hmax ⟨hpa.le,le_rfl⟩)
theorem biased_option_affine_majorant (p a:ℝ) (s:ℕ) (odd:Bool) (C:ℝ)
    (hp:0<p) (ha:0<a) (hC:0 ≤ C)
    (H:∀ t∈Set.Icc a (1-p),biasedOptionRatio p a s odd t ≤ C):
    ∀ t,-p ≤ t  →  t ≤ 1-p  →  
      0 ≤ C+(if odd then C/p else 0)*t ∧
      biasedOption a t ≤ (C+(if odd then C/p else 0)*t)*t^(2*s):=by
  intro t lo hi
  have E:0 ≤ 1+t/p:=by
    have T:=div_le_div_of_nonneg_right lo hp.le
    rw [neg_div,div_self hp.ne'] at T
    linarith
  have K:0 ≤ C+(if odd then C/p else 0)*t:=by
    cases odd
    · simpa
    · simp only [if_true]
      have Z:C+C/p*t=C*(1+t/p):=by ring
      rw [Z];positivity
  refine ⟨K,?_⟩
  have T:0 ≤ t^(2*s):=by rw [show 2*s=s*2 by omega,pow_mul];positivity
  by_cases ht:a ≤ t
  · have tp:0<t:=ha.trans_le ht
    have Q:=H t ⟨ht,hi⟩
    rw [biasedOption,max_eq_right (sub_nonneg.mpr ht)]
    cases odd
    · simp only [biasedOptionRatio,Bool.false_eq_true,if_false] at Q ⊢
      simpa using (div_le_iff₀ (pow_pos tp _)).mp Q
    · simp only [biasedOptionRatio,if_true] at Q ⊢
      have V:0<(p+t)*t^(2*s):=by positivity
      have L: p*(t-a) ≤ C*((p+t)*t^(2*s)):=(div_le_iff₀ V).mp Q
      apply (mul_le_mul_left hp).mp
      convert L using 1 <;> field_simp [hp.ne'] <;> ring
  · rw [biasedOption,max_eq_left (by linarith)]
    exact mul_nonneg K T
theorem biased_odd_option_atoms (p a y b:ℝ) (s:ℕ)
    (hp:0<p) (ha:0<a) (hy:a ≤ y) (hB:0<b):
    ∃ w t:Bool  →  ℝ,
      (∀ i,0 ≤ w i) ∧ (∀ i,-p ≤ t i) ∧ (∀ i,t i ≤ max y (-p)) ∧
      (∑ i,w i*(t i)^(2*s)=b) ∧ (∑ i,w i*(t i)^(2*s+1)=0) ∧
      (∑ i,w i*biasedOption a (t i)=b*biasedOptionRatio p a s true y):=by
  let w:Bool  →  ℝ:=fun i=>if i then b*p/((p+y)*y^(2*s)) else b*y/((p+y)*p^(2*s))
  let t:Bool  →  ℝ:=fun i=>if i then y else -p
  have Y:0<y:=ha.trans_le hy
  have P:0<p+y:=by positivity
  have ev: (-p)^(2*s)=p^(2*s):=by exact (show Even (2*s) from ⟨s,by omega⟩).neg_pow p
  have od: (-p)^(2*s+1)= -(p^(2*s)*p):=by rw [pow_succ,ev];ring
  refine ⟨w,t,?_,?_,?_,?_,?_,?_⟩
  · intro i;cases i <;> simp only [w,if_true,if_false,Bool.false_eq_true] <;> positivity
  · intro i;cases i <;> simp [t] <;> linarith
  · intro i;cases i <;> simp [t,le_max_left,le_max_right]
  · simp only [Fintype.sum_bool,w,t,if_true,if_false,Bool.false_eq_true,ev]
    field_simp [P.ne',Y.ne',hp.ne'];ring
  · simp only [Fintype.sum_bool,w,t,if_true,if_false,Bool.false_eq_true,od,pow_succ]
    field_simp [P.ne',Y.ne',hp.ne'];ring
  · simp [Fintype.sum_bool,w,t,biasedOption,biasedOptionRatio,max_eq_right (sub_nonneg.mpr hy),
      max_eq_left (show -p-a ≤ 0 by linarith)]
    ring
theorem biased_even_option_atom (p a y b:ℝ) (s:ℕ)
    (ha:0<a) (hy:a ≤ y) (hb:0<b):
    ∃ w t:Unit  →  ℝ,(∀ i,0 ≤ w i)∧(∀ i,t i=y)∧
      (∑ i,w i*(t i)^(2*s)=b)∧
      (∑ i,w i*biasedOption a (t i)=b*biasedOptionRatio p a s false y):=by
  have Y:0<y:=ha.trans_le hy
  refine ⟨fun _=>b/y^(2*s),fun _=>y,?_,fun _=>rfl,?_,?_⟩
  · intro i;positivity
  · simp;field_simp [Y.ne']
  · simp [biasedOption,biasedOptionRatio,max_eq_right (sub_nonneg.mpr hy)]
    ring
#print axioms biased_option_continuous
#print axioms biased_option_localized
#print axioms biased_option_ratio_maximum
#print axioms biased_option_affine_majorant
#print axioms biased_odd_option_atoms
#print axioms biased_even_option_atom
end
end DecisionDispatch
