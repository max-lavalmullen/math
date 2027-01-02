import MathProofs.DecisionDispatchBiasedGrid
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I:Type} [Fintype I]
def biasedMacroNode (p t:ℝ) (n:ℕ):ℝ:=biasedGridNode p n ((n:ℝ)*t)/(n:ℝ)
theorem biased_macro_error (p t:ℝ) (hp:0≤p) (hp1:p≤1) (hl: -p≤t) (hu:t≤1-p)
    (n:ℕ) (hn:0<n): |biasedMacroNode p t n-t|≤1/(n:ℝ)∧|biasedMacroNode p t n|≤1∧|t|≤1:=by
  have N:0<(n:ℝ):=by exact_mod_cast hn
  obtain ⟨l,u,k⟩:=biased_macro_grid_bounds p t n hl hu
  have K:(biasedGridIndex p n ((n:ℝ)*t):ℝ)≤(n:ℝ):=by exact_mod_cast k
  have K0:0≤(biasedGridIndex p n ((n:ℝ)*t):ℝ):=by positivity
  unfold biasedMacroNode
  constructor
  · apply abs_le.mpr
    constructor
    · have H:((biasedGridNode p n ((n:ℝ)*t))/(n:ℝ))≥t-1/(n:ℝ):=by
        apply (le_div_iff₀ N).mpr
        rw [sub_mul,div_mul_eq_mul_div,one_mul,div_self N.ne']
        linarith
      linarith
    · have H:biasedGridNode p n ((n:ℝ)*t)/(n:ℝ)≤t:=(div_le_iff₀ N).mpr (by simpa [mul_comm] using l)
      linarith [show 0≤1/(n:ℝ) by positivity]
  · refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · apply (le_div_iff₀ N).mpr
      unfold biasedGridNode
      nlinarith [mul_le_mul_of_nonneg_left hp1 N.le]
    · apply (div_le_iff₀ N).mpr
      unfold biasedGridNode
      nlinarith [mul_nonneg hp N.le]
theorem biased_macro_power_error (p t:ℝ) (hp:0≤p) (hp1:p≤1) (hl: -p≤t) (hu:t≤1-p)
    (n j:ℕ) (hn:0<n): |(biasedMacroNode p t n)^j-t^j|≤(j:ℝ)/(n:ℝ):=by
  obtain ⟨e,a,b⟩:=biased_macro_error p t hp hp1 hl hu n hn
  calc
    _≤|biasedMacroNode p t n-t| *(j:ℝ)*(max |biasedMacroNode p t n| |t|)^(j-1):=abs_pow_sub_pow_le _ _ _
    _≤(1/(n:ℝ))*(j:ℝ)*1^(j-1):=by
      have H: (max |biasedMacroNode p t n| |t|)^(j-1)≤1^(j-1):=pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) (max_le a b) _
      exact mul_le_mul (mul_le_mul_of_nonneg_right e (by positivity)) H (by positivity) (by positivity)
    _=_:=by ring
theorem biased_odd_tail_cancellation (p:ℝ) (hp:0≤p) (hp1:p≤1)
    (w t:I→ℝ) (wn:∀ i,0≤w i) (hl:∀ i,-p≤t i) (hu:∀ i,t i≤1-p)
    (j:ℕ) (balance:∑ i,w i*(t i)^j=0):
    Tendsto (fun n:ℕ=>Real.sqrt (n:ℝ)*(∑ i,w i*(biasedMacroNode p (t i) n)^j)) atTop (𝓝 0):=by
  have Z:=(inv_sqrt_nat_zero.const_mul ((j:ℝ)*(∑ i,w i)))
  rw [mul_zero] at Z
  have A:∀ᶠ n:ℕ in atTop, |Real.sqrt (n:ℝ)*(∑ i,w i*(biasedMacroNode p (t i) n)^j)|≤
      ((j:ℝ)*(∑ i,w i))*(1/Real.sqrt (n:ℝ)):=by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have N:0<(n:ℝ):=by exact_mod_cast hn
    have R:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.mpr N
    have E:(∑ i,w i*(biasedMacroNode p (t i) n)^j)=∑ i,w i*((biasedMacroNode p (t i) n)^j-(t i)^j):=by
      simp_rw [mul_sub,sum_sub_distrib,balance,sub_zero]
    rw [E,abs_mul,abs_of_pos R]
    calc
      _≤Real.sqrt (n:ℝ)*(∑ i,|w i*((biasedMacroNode p (t i) n)^j-(t i)^j)|):=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) R.le
      _≤Real.sqrt (n:ℝ)*(∑ i,w i*((j:ℝ)/(n:ℝ))):=by
        gcongr with i _
        rw [abs_mul,abs_of_nonneg (wn i)]
        exact mul_le_mul_of_nonneg_left (biased_macro_power_error p (t i) hp hp1 (hl i) (hu i) n j hn) (wn i)
      _=_:=by
        rw [←sum_mul]
        field_simp [N.ne',R.ne']
        have Q:=Real.sq_sqrt N.le
        generalize Real.sqrt (n:ℝ)=a at *
        calc
          _ = a^2*((∑ i,w i)*(j:ℝ)) := by ring
          _ = _ := by rw [Q];ring
  have L:=Z.neg
  rw [neg_zero] at L
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' L Z
    (A.mono fun n h=>(abs_le.mp h).1) (A.mono fun n h=>(abs_le.mp h).2)
#print axioms biased_macro_error
#print axioms biased_macro_power_error
#print axioms biased_odd_tail_cancellation
end
end DecisionDispatch
