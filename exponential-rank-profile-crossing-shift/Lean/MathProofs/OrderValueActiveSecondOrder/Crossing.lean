import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section

/-- The arithmetic sum of positive integers through n. -/
theorem sum_positive_rank (n:ℕ): (∑ j∈range n, ((j:ℝ)+1))=(n:ℝ)*((n:ℝ)+1)/2:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [sum_range_succ,ih,Nat.cast_succ];ring

/-- Finite crossing lemma for the averaged rank profile. Only the
monotonicity of v(r)/r and envelope g(r)≤min(x,v(r)) are used. -/
theorem crossing_rank_sums (g v:ℕ→ℝ)(x:ℝ)(m t:ℕ)(hm:1≤m)(ht:1≤t)(htm:t≤m)(hx:0≤x)
    (gc:∀ r : ℕ, 1 ≤ r → r ≤ m → g r ≤ x)(gv:∀ r : ℕ, 1 ≤ r → r ≤ m → g r ≤ v r)
    (vn:∀ r : ℕ, 1 ≤ r → r ≤ m → 0 ≤ v r)
    (rank:∀ r s : ℕ, 1 ≤ r → r ≤ s → s ≤ m → (s:ℝ)*v r ≤ (r:ℝ)*v s)
    (vt:x≤v t)(pre:∀ r : ℕ, 1 ≤ r → r < t → v r ≤ x):
    (∑ j∈range m,g (j+1))≤((m:ℝ)+1-(t:ℝ)/2)*x ∧
    x/(t:ℝ)*((m:ℝ)*((m:ℝ)+1)-((t:ℝ)-1)*(t:ℝ))/2≤∑ j∈range m,v (j+1):=by
  let h:=t-1
  have htS:h+1=t:=by dsimp [h];omega
  have hmH:h≤m:=by omega
  have hcast:(h:ℝ)=(t:ℝ)-1:=by dsimp [h];rw [Nat.cast_sub ht];norm_num
  have tpos:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have splitG:(∑ j∈range m,g (j+1))=(∑ j∈range h,g (j+1))+(∑ j∈range (m-h),g (h+j+1)):=by
    have E:=sum_range_add (fun j=>g (j+1)) h (m-h)
    rw [Nat.add_sub_of_le hmH] at E
    exact E
  have splitV:(∑ j∈range m,v (j+1))=(∑ j∈range h,v (j+1))+(∑ j∈range (m-h),v (h+j+1)):=by
    have E:=sum_range_add (fun j=>v (j+1)) h (m-h)
    rw [Nat.add_sub_of_le hmH] at E
    exact E
  have splitR:(∑ j∈range m,((j:ℝ)+1))=(∑ j∈range h,((j:ℝ)+1))+(∑ j∈range (m-h),((h:ℝ)+(j:ℝ)+1)):=by
    have E:=sum_range_add (fun j:ℕ=>(j:ℝ)+1) h (m-h)
    rw [Nat.add_sub_of_le hmH] at E
    push_cast at E
    exact E
  constructor
  · by_cases ht1:t=1
    · have main:(∑ j∈range m,g (j+1))≤(m:ℝ)*x:=by
        calc
          _≤∑ j∈range m,x:=sum_le_sum (fun j hj=>gc _ (by omega) (by have I:=mem_range.mp hj;omega))
          _=_:=by simp [nsmul_eq_mul]
      rw [ht1];norm_num
      nlinarith only [main,hx]
    · have hp:0<h:=by omega
      have hpR:0<(h:ℝ):=by exact_mod_cast hp
      have A:(∑ j∈range h,g (j+1))≤((h:ℝ)+1)*x/2:=by
        calc
          _≤∑ j∈range h,(((j:ℝ)+1)*x/(h:ℝ)):=by
            apply sum_le_sum
            intro j hj
            have jr: j+1≤h :=by have I:=mem_range.mp hj;omega
            have C:=rank (j+1) h (by omega) jr hmH
            have P:=mul_le_mul_of_nonneg_left (pre h (by omega) (by omega)) (show 0≤((j+1:ℕ):ℝ) by positivity)
            apply (le_div_iff₀ hpR).mpr
            have G:=mul_le_mul_of_nonneg_left (gv (j+1) (by omega) (jr.trans hmH)) hpR.le
            push_cast at C P G
            nlinarith only [C,P,G]
          _=(x/(h:ℝ))*(∑ j∈range h,((j:ℝ)+1)):=by rw [mul_sum];apply sum_congr rfl;intro j _;ring
          _=_:=by rw [sum_positive_rank];field_simp;ring
      have B:(∑ j∈range (m-h),g (h+j+1))≤((m-h:ℕ):ℝ)*x:=by
        calc
          _≤∑ j∈range (m-h),x:=by apply sum_le_sum;intro j hj;exact gc _ (by omega) (by have I:=mem_range.mp hj;omega)
          _=_:=by simp [nsmul_eq_mul]
      rw [splitG]
      rw [Nat.cast_sub hmH,hcast] at B
      rw [hcast] at A
      nlinarith only [A,B]
  · have A:0≤∑ j∈range h,v (j+1):=by
      apply sum_nonneg
      intro j hj
      exact vn _ (by omega) (by have I:=mem_range.mp hj;omega)
    have B:(x/(t:ℝ))*(∑ j∈range (m-h),((h:ℝ)+(j:ℝ)+1))≤∑ j∈range (m-h),v (h+j+1):=by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have jr:m≥h+j+1:=by have I:=mem_range.mp hj;omega
      have tr:t≤h+j+1:=by omega
      have C:=rank t (h+j+1) ht tr jr
      have P:=mul_le_mul_of_nonneg_left vt (show 0≤((h+j+1:ℕ):ℝ) by positivity)
      push_cast at C P
      apply (mul_le_mul_right tpos).mp
      -- use multiplication by the positive denominator
      have Z:(x/(t:ℝ)*((h:ℝ)+(j:ℝ)+1))*(t:ℝ) = x*((h:ℝ)+(j:ℝ)+1):=by field_simp
      nlinarith only [C,P,Z]
    have S:(∑ j∈range (m-h),((h:ℝ)+(j:ℝ)+1))=((m:ℝ)*((m:ℝ)+1)-((t:ℝ)-1)*(t:ℝ))/2:=by
      rw [sum_positive_rank,sum_positive_rank] at splitR
      calc
        _=(m:ℝ)*((m:ℝ)+1)/2-(h:ℝ)*((h:ℝ)+1)/2:=by linarith only [splitR]
        _=_:=by rw [hcast];ring
    rw [S] at B
    rw [splitV]
    have E:x/(t:ℝ)*((m:ℝ)*((m:ℝ)+1)-((t:ℝ)-1)*(t:ℝ))/2=x/(t:ℝ)*(((m:ℝ)*((m:ℝ)+1)-((t:ℝ)-1)*(t:ℝ))/2):=by ring
    rw [E]
    exact B.trans (le_add_of_nonneg_left A)

/-- If the profile never reaches the common deficit, the gap is at most
half of the trivial cardinality bound. -/
theorem no_crossing_rank_sum (g v:ℕ→ℝ)(x:ℝ)(m:ℕ)(hm:1≤m)
    (gv:∀ r:ℕ, 1≤r → r≤m → g r≤v r)
    (rank:∀ r s:ℕ, 1≤r → r≤s → s≤m → (s:ℝ)*v r≤(r:ℝ)*v s)
    (vm:v m≤x): (∑ j∈range m,g (j+1))≤((m:ℝ)+1)*x/2:=by
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  calc
    _≤∑ j∈range m,(((j:ℝ)+1)*x/(m:ℝ)):=by
      apply sum_le_sum
      intro j hj
      have jr:j+1≤m:=by have J:=mem_range.mp hj;omega
      have P:=rank (j+1) m (by omega) jr le_rfl
      have Q:=mul_le_mul_of_nonneg_left vm (show 0≤((j+1:ℕ):ℝ) by positivity)
      have G:=mul_le_mul_of_nonneg_left (gv (j+1) (by omega) jr) mp.le
      push_cast at P Q G
      exact (le_div_iff₀ mp).mpr (by nlinarith only [P,Q,G])
    _=x/(m:ℝ)*(∑ j∈range m,((j:ℝ)+1)):=by rw [mul_sum];apply sum_congr rfl;intro j _;ring
    _=_:=by rw [sum_positive_rank];field_simp;ring

#print axioms no_crossing_rank_sum

#print axioms sum_positive_rank
#print axioms crossing_rank_sums
end
end HeterogeneousSure
end OrderValue
