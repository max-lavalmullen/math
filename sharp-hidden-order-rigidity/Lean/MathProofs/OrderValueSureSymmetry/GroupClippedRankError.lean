import MathProofs.OrderValueSureSymmetry.GroupCubicGap
import MathProofs.OrderValueSureSymmetry.GroupGapSum
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

theorem groupGap_avg_near_high (U:Finset α)(p:α→Prop)[DecidablePred p]
    (q:ℝ)(q0:0≤q)(r t:ℕ)(tp:0<t)(rt:t≤r)(hr:r≤U.card):
    q-q*((U.card:ℝ)+1)/((t:ℝ)*((groupCount p U:ℝ)+1))-
      (groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ))≤
      subsetAvg U r (groupGap q (1/(t:ℝ)) r p):=by
  have rp:0<r:=by omega
  have rpR:0<(r:ℝ):=by exact_mod_cast rp
  have tpR:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  let s:ℝ:=1/(t:ℝ)
  have s0:0≤s:=by positivity
  have rle:1≤s*(r:ℝ):=by dsimp [s];rw [one_div,mul_comm,←div_eq_mul_inv];exact (one_le_div tpR).mpr (by exact_mod_cast rt)
  have L:=subsetAvg_mono U r (fun T=>q*min 1 (s*r)-q*s*((r:ℝ)+1)/((groupCount p T:ℝ)+1)-s*(groupCount p T:ℝ)/(r:ℝ)) (groupGap q s r p)
      (fun T _=>group_min_small q s r (groupCount p T) q0 s0 rpR (Nat.cast_nonneg _))
  have M:=group_count_mean U p r hr rp
  have E1:subsetAvg U r (fun T=>s*(groupCount p T:ℝ)/(r:ℝ))=s*(groupCount p U:ℝ)/(U.card:ℝ):=by
    calc
      _=subsetAvg U r (fun T=>s*((groupCount p T:ℝ)/(r:ℝ))):=by apply subsetAvg_congr;intros;ring
      _=_:=by rw [subsetAvg_mul,M];ring
  rw [subsetAvg_sub,subsetAvg_sub,subsetAvg_const U r hr,E1,min_eq_left rle] at L
  have I:=inverse_count_average_le U p r hr
  have E:subsetAvg U r (fun T=>q*s*((r:ℝ)+1)/((groupCount p T:ℝ)+1))≤
        q*((U.card:ℝ)+1)/((t:ℝ)*((groupCount p U:ℝ)+1)):=by
    calc
      _=q*s*((r:ℝ)+1)*subsetAvg U r (fun T=>1/((groupCount p T:ℝ)+1)):=by
        rw [←subsetAvg_mul];apply subsetAvg_congr;intros;ring
      _≤q*s*((r:ℝ)+1)*(((U.card:ℝ)+1)/(((groupCount p U:ℝ)+1)*((r:ℝ)+1))):=
        mul_le_mul_of_nonneg_left I (by positivity)
      _=_:=by dsimp [s];field_simp;ring
  have E2:q*(s*(r:ℝ))=q*(r:ℝ)/(t:ℝ):=by dsimp [s];ring
  have E3:s*(groupCount p U:ℝ)/(U.card:ℝ)=(groupCount p U:ℝ)/((t:ℝ)*(U.card:ℝ)):=by dsimp [s];ring
  rw [mul_one,E3] at L
  change _≤subsetAvg U r (groupGap q s r p)
  linarith only [L,E]


/-- An inverse-square tail is bounded by the telescoping inverse product. -/
theorem inverse_square_rank_tail (k n : ℕ) :
    (∑ j ∈ range n, 1 / ((k:ℝ)+(j:ℝ)+2)^2) ≤ 1/((k:ℝ)+1) := by
  have H (j:ℕ) : 1/((k:ℝ)+(j:ℝ)+2)^2 ≤
      1/((k:ℝ)+(j:ℝ)+1)-1/((k:ℝ)+(j:ℝ)+2) := by
    have a:0<(k:ℝ)+(j:ℝ)+1:=by positivity
    have b:0<(k:ℝ)+(j:ℝ)+2:=by positivity
    have E:1/((k:ℝ)+(j:ℝ)+1)-1/((k:ℝ)+(j:ℝ)+2)=1/(((k:ℝ)+(j:ℝ)+1)*((k:ℝ)+(j:ℝ)+2)):=by field_simp [a.ne',b.ne'];ring
    rw [E]
    apply (div_le_div_iff₀ (sq_pos_of_pos b) (mul_pos a b)).mpr
    nlinarith only [mul_nonneg b.le (show 0≤((k:ℝ)+(j:ℝ)+2)-((k:ℝ)+(j:ℝ)+1) by linarith)]
  have T (N:ℕ) : (∑ j ∈ range N, (1/((k:ℝ)+(j:ℝ)+1)-1/((k:ℝ)+(j:ℝ)+2))) =
      1/((k:ℝ)+1)-1/((k:ℝ)+(N:ℝ)+1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ,ih,Nat.cast_succ]
      have E:(k:ℝ)+(N:ℝ)+1+1=(k:ℝ)+(N:ℝ)+2:=by ring
      have E2:(k:ℝ)+((N:ℝ)+1)+1=(k:ℝ)+(N:ℝ)+2:=by ring
      rw [E2];ring
  calc
    _ ≤ _ := sum_le_sum fun j _=>H j
    _ = _ := T n
    _ ≤ _ := sub_le_self _ (by positivity)

/-- Splitting the transition into k near ranks and the inverse-square
tail eliminates the logarithmic penalty. -/
theorem clipped_rank_error (P C:ℝ)(P0:0≤P)(C0:0≤C)(k n:ℕ)(kn:k≤n):
    (∑ j∈range n,min P (C/((j:ℝ)+2)^2))≤(k:ℝ)*P+C/((k:ℝ)+1):=by
  have eq:n=k+(n-k):=by omega
  conv_lhs => rw [eq,sum_range_add]
  have A:(∑ j∈range k,min P (C/((j:ℝ)+2)^2))≤(k:ℝ)*P:=by
    calc
      _≤∑ j∈range k,P:=sum_le_sum fun _ _=>min_le_left _ _
      _=_:=by simp [nsmul_eq_mul]
  have B:(∑ j∈range (n-k),min P (C/(((k+j:ℕ):ℝ)+2)^2))≤C/((k:ℝ)+1):=by
    calc
      _≤∑ j∈range (n-k),C/(((k+j:ℕ):ℝ)+2)^2:=sum_le_sum fun _ _=>min_le_right _ _
      _=C*(∑ j∈range (n-k),1/((k:ℝ)+(j:ℝ)+2)^2):=by
        rw [mul_sum];apply sum_congr rfl;intro j hj;push_cast;ring
      _≤C*(1/((k:ℝ)+1)):=mul_le_mul_of_nonneg_left (inverse_square_rank_tail k (n-k)) C0
      _=_:=by ring
  exact add_le_add A B

#print axioms groupGap_avg_near_high
#print axioms inverse_square_rank_tail
#print axioms clipped_rank_error
end
end HeterogeneousSure
end OrderValue
