import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
def roundIndex (n:ℕ) (z:ℝ):ℕ:=⌊((n:ℝ)-z)/2⌋₊
def roundMagnitude (n:ℕ) (z:ℝ):ℝ:=(n:ℝ)-2*(roundIndex n z:ℝ)
/-- Rounding upwards to the parity lattice, with a dimension-free error. -/
theorem round_magnitude_bounds (n:ℕ) (z:ℝ) (hz:0≤z) (hn:z≤(n:ℝ)):
    z≤roundMagnitude n z ∧ roundMagnitude n z<z+2 ∧
    roundIndex n z≤n ∧ roundMagnitude n z=|(n:ℝ)-2*(roundIndex n z:ℝ)|:=by
  have A:(0:ℝ)≤((n:ℝ)-z)/2:=by linarith
  have B:=Nat.floor_le A
  have C:=Nat.lt_floor_add_one (((n:ℝ)-z)/2)
  change (roundIndex n z:ℝ)≤_ at B
  change _<(roundIndex n z:ℝ)+1 at C
  have D:z≤roundMagnitude n z:=by unfold roundMagnitude;linarith
  refine ⟨D,?_,?_,?_⟩
  · unfold roundMagnitude;linarith
  · exact_mod_cast (show (roundIndex n z:ℝ)≤(n:ℝ) by linarith)
  · exact (abs_of_nonneg (hz.trans D)).symm
theorem nat_real_inv_zero : Tendsto (fun n:ℕ=>1/(n:ℝ)) atTop (𝓝 0):=by
  simpa [one_div] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop))
theorem tail_round_limit (θ:ℝ) (h0:0≤θ) (h1:θ≤1):
    Tendsto (fun n:ℕ=>roundMagnitude n (θ*(n:ℝ))/(n:ℝ)) atTop (𝓝 θ):=by
  have T:= (tendsto_const_nhds (x:=θ)).add (nat_real_inv_zero.const_mul 2)
  simp only [mul_zero,add_zero] at T
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have N:0<(n:ℝ):=by exact_mod_cast hn
    have B:=round_magnitude_bounds n (θ*(n:ℝ)) (mul_nonneg h0 N.le) (by nlinarith)
    apply (le_div_iff₀ N).mpr
    exact B.1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have N:0<(n:ℝ):=by exact_mod_cast hn
    have B:=round_magnitude_bounds n (θ*(n:ℝ)) (mul_nonneg h0 N.le) (by nlinarith)
    apply (div_le_iff₀ N).mpr
    calc
      _≤θ*(n:ℝ)+2:=B.2.1.le
      _=_:=by field_simp <;> ring
/-- The residual grid can approximate fixed normalized squared magnitudes
with the same bounded rounding error, for every dimension, not a subsequence. -/
theorem residual_round_limit (x:ℝ) (hx:0≤x):
    Tendsto (fun n:ℕ=>(roundMagnitude n (Real.sqrt ((n:ℝ)*x)))^2/(n:ℝ)) atTop (𝓝 x):=by
  have I:=nat_real_inv_zero
  have S:=Real.continuous_sqrt.continuousAt.tendsto.comp I
  simp only [Function.comp_apply,Real.sqrt_zero] at S
  have C : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have T:=C.add ((S.const_mul (4*Real.sqrt x)).add (I.const_mul 4))
  simp only [mul_zero,add_zero] at T
  obtain ⟨m,hm⟩:=exists_nat_ge x
  have E:∀ᶠ n:ℕ in atTop,0<(n:ℝ) ∧ x≤(n:ℝ):=by
    filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop m] with n hn hmn
    exact ⟨by exact_mod_cast hn,hm.trans (by exact_mod_cast hmn)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' C T ?_ ?_
  · filter_upwards [E] with n hn
    have Z:0≤Real.sqrt ((n:ℝ)*x):=Real.sqrt_nonneg _
    have Z2:=Real.sq_sqrt (mul_nonneg hn.1.le hx)
    have L:Real.sqrt ((n:ℝ)*x)≤(n:ℝ):=by
      nlinarith [mul_le_mul_of_nonneg_left hn.2 hn.1.le]
    have B:=round_magnitude_bounds n _ Z L
    apply (le_div_iff₀ hn.1).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr B.1) (add_nonneg Z (Z.trans B.1))]
  · filter_upwards [E] with n hn
    have Z:0≤Real.sqrt ((n:ℝ)*x):=Real.sqrt_nonneg _
    have Z2:=Real.sq_sqrt (mul_nonneg hn.1.le hx)
    have L:Real.sqrt ((n:ℝ)*x)≤(n:ℝ):=by
      nlinarith [mul_le_mul_of_nonneg_left hn.2 hn.1.le]
    have B:=round_magnitude_bounds n _ Z L
    have F:Real.sqrt ((n:ℝ)*x)/(n:ℝ)=Real.sqrt x*Real.sqrt (1/(n:ℝ)):=by
      rw [Real.sqrt_mul hn.1.le,Real.sqrt_div (by norm_num)]
      rw [Real.sqrt_one]
      have R:=Real.sq_sqrt hn.1.le
      have P:Real.sqrt (n:ℝ)≠0:=(Real.sqrt_pos.2 hn.1).ne'
      calc
        _=Real.sqrt x/Real.sqrt (n:ℝ):=by
          apply (div_eq_div_iff hn.1.ne' P).mpr
          nlinarith [congrArg (fun z:ℝ=>z*Real.sqrt x) R]
        _=_:=by ring
    apply (div_le_iff₀ hn.1).mpr
    have G:(roundMagnitude n (Real.sqrt ((n:ℝ)*x)))^2≤(Real.sqrt ((n:ℝ)*x)+2)^2:=by
      nlinarith [mul_nonneg (sub_nonneg.mpr B.2.1.le) (add_nonneg (Z.trans B.1) (show 0≤Real.sqrt ((n:ℝ)*x)+2 by positivity))]
    calc
      _≤(Real.sqrt ((n:ℝ)*x)+2)^2:=G
      _=_:=by
        have W:= (div_eq_iff hn.1.ne').mp F
        rw [show (Real.sqrt ((n:ℝ)*x)+2)^2=(n:ℝ)*x+4*Real.sqrt ((n:ℝ)*x)+4 by nlinarith]
        rw [W]
        change _=(x+(4*Real.sqrt x*Real.sqrt (1/(n:ℝ))+4*(1/(n:ℝ))))*(n:ℝ)
        field_simp [hn.1.ne'] <;> ring
#print axioms round_magnitude_bounds
#print axioms nat_real_inv_zero
#print axioms tail_round_limit
#print axioms residual_round_limit
end
end DecisionDispatch
