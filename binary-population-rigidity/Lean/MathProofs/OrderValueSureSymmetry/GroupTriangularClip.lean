import MathProofs.OrderValueSureSymmetry.GroupGapSum
import MathProofs.OrderValueSureSymmetry.GroupHighClip
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Exact triangular sum at the integer crossing, with the first sample
at displacement 2 rather than zero. -/
theorem triangular_clip_exact (A D:ℝ)(D0:0≤D)(k N:ℕ)(kn:k≤N)
    (lo:D*((k:ℝ)+1)≤A)(hi:A≤D*((k:ℝ)+2)):
    (∑ j∈range N,max 0 (A-D*((j:ℝ)+2))) =
      (k:ℝ)*A-D*(k:ℝ)*((k:ℝ)+3)/2:=by
  rw [show N=k+(N-k) by omega,sum_range_add]
  have H:(∑ j∈range k,max 0 (A-D*((j:ℝ)+2)))=
      (k:ℝ)*A-D*(k:ℝ)*((k:ℝ)+3)/2:=by
    calc
      _=(∑ j∈range k,(A-D*((j:ℝ)+2))):=by
        apply sum_congr rfl
        intro j hj
        have J:(j:ℝ)+1≤(k:ℝ):=by exact_mod_cast (show j+1≤k by have :=mem_range.mp hj;omega)
        rw [max_eq_right (sub_nonneg.mpr (le_trans (mul_le_mul_of_nonneg_left (show (j:ℝ)+2≤(k:ℝ)+1 by linarith) D0) lo))]
      _=_:=by
        rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,←mul_sum]
        have S:(∑ j∈range k,((j:ℝ)+2))=(k:ℝ)*((k:ℝ)+3)/2:=by
          calc
            _=∑ j∈range k,((j:ℝ)+1+1):=by apply sum_congr rfl;intros;ring
            _=_:=by rw [sum_add_distrib,sum_succ_cast,sum_const,nsmul_eq_mul,card_range];ring
        rw [S];ring
  have Z:(∑ j∈range (N-k),max 0 (A-D*(((k+j:ℕ):ℝ)+2)))=0:=by
    apply sum_eq_zero
    intro j hj
    rw [max_eq_left]
    apply sub_nonpos.mpr
    apply hi.trans
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith only [Nat.cast_nonneg (α:=ℝ) j] : (k:ℝ)+2≤(k:ℝ)+(j:ℝ)+2) D0
  rw [H,Z,add_zero]

/-- Difference from the continuous triangular area. The floor residual
is nonnegative and at most one mesh width. -/
theorem triangular_clip_area_error (A D:ℝ)(Dp:0<D)(k N:ℕ)(kn:k≤N)
    (lo:D*((k:ℝ)+1)≤A)(hi:A≤D*((k:ℝ)+2)):
    0≤A^2/(2*D)-(∑ j∈range N,max 0 (A-D*((j:ℝ)+2))) ∧
    A^2/(2*D)-(∑ j∈range N,max 0 (A-D*((j:ℝ)+2)))≤(3/2:ℝ)*A+2*D:=by
  rw [triangular_clip_exact A D Dp.le k N kn lo hi]
  have E:A^2/(2*D)-((k:ℝ)*A-D*(k:ℝ)*((k:ℝ)+3)/2)=
      (A-D*(k:ℝ))^2/(2*D)+(3/2:ℝ)*D*k:=by field_simp;ring
  rw [E]
  have h0:0≤A-D*(k:ℝ):=by nlinarith only [lo,Dp.le]
  have h1:A-D*(k:ℝ)≤2*D:=by nlinarith only [hi]
  have hh:(A-D*(k:ℝ))^2≤4*D^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (show 0≤2*D+(A-D*(k:ℝ)) by linarith)]
  have Q:(A-D*(k:ℝ))^2/(2*D)≤2*D:=(div_le_iff₀ (by positivity)).mpr (by nlinarith only [hh])
  exact ⟨by positivity,by nlinarith only [Q,h0]⟩

#print axioms triangular_clip_exact
#print axioms triangular_clip_area_error
end
end HeterogeneousSure
end OrderValue
