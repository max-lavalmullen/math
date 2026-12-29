import MathProofs.CorrelationGapTwoSureAffineEqualCounts
namespace MathProofs.TwoSureAffineEnvelope
open Finset
noncomputable section
set_option maxHeartbeats 0

def posSum (m:ℕ)(q:ℝ):ℝ:=∑j∈range (m+1),max (q-j) 0
def aboveSum (m:ℕ)(q:ℝ):ℝ:=∑j∈range (m+1),max ((j:ℝ)-q) 0

theorem sum_id_real (m:ℕ):(∑j∈range (m+1),(j:ℝ))=(m:ℝ)*((m:ℝ)+1)/2:=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [show m+1+1=(m+1)+1 by rfl,sum_range_succ,ih]
    push_cast
    ring

theorem pos_sum_split (m:ℕ)(q:ℝ):
    posSum m q=((m:ℝ)+1)*(q-(m:ℝ)/2)+aboveSum m q:=by
  have E:posSum m q-aboveSum m q=∑j∈range (m+1),(q-(j:ℝ)):=by
    unfold posSum aboveSum
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    have H:=pos_sub_neg (q-(j:ℝ))
    unfold pos at H
    simpa only [show -(q-(j:ℝ))=(j:ℝ)-q by ring] using H
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_id_real] at E
  push_cast at E
  linarith only [E]

theorem above_sum_zero (m:ℕ)(q:ℝ)(Q:(m:ℝ) ≤ q):aboveSum m q=0:=by
  unfold aboveSum
  apply sum_eq_zero
  intro j hj
  have J:(j:ℝ) ≤ (m:ℝ):=by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
  exact max_eq_right (by linarith)

theorem above_sum_nonneg (m:ℕ)(q:ℝ):0 ≤ aboveSum m q:=sum_nonneg (fun _ _=>le_max_right _ _)

theorem pos_sum_reflect (m:ℕ)(d:ℝ):posSum m ((m:ℝ)-d)=aboveSum m d:=by
  unfold posSum aboveSum
  rw [←sum_range_reflect (fun j:ℕ=>max ((j:ℝ)-d) 0) (m+1)]
  apply sum_congr rfl
  intro j hj
  have J:j ≤ m:=Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show m+1-1-j=m-j by omega,Nat.cast_sub J]
  congr 1 <;> ring

theorem eq_mean_pos (m:ℕ)(q:ℝ):eqMean m q=(m:ℝ)+posSum m q/((m:ℝ)+1):=by
  unfold eqMean eqStage posSum
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  push_cast
  field_simp <;> ring

theorem eq_mean_ge_q (m:ℕ)(q:ℝ):q ≤ eqMean m q:=by
  have E:∑j∈range (m+1),q ≤ ∑j∈range (m+1),eqStage m q j:=by
    apply sum_le_sum
    intro j hj
    have J:(j:ℝ) ≤ (m:ℝ):=by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
    unfold eqStage
    linarith only [J,le_max_left (q-(j:ℝ)) 0]
  rw [sum_const,card_range,nsmul_eq_mul] at E
  push_cast at E
  unfold eqMean
  exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using E)

theorem eq_lower_first (m:ℕ)(u v:ℝ)(uv:u ≤ v):
    eqHidden m u v=eqMean m v ∧ eqRevealed m u v=eqMean m v:=by
  constructor
  · exact max_eq_right (uv.trans (eq_mean_ge_q m v))
  · unfold eqRevealed eqMean
    congr 1
    apply sum_congr rfl
    intro j hj
    have J:(j:ℝ) ≤ (m:ℝ):=by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
    apply max_eq_right
    unfold eqStage
    linarith only [J,uv,le_max_left (v-(j:ℝ)) 0]

theorem eq_revealed_high_first (m:ℕ)(u v:ℝ)(mv:(m:ℝ) ≤ v):
    ((m:ℝ)+1)*(eqRevealed m v u-v)=aboveSum m (v-u):=by
  have E:(∑j∈range (m+1),max v (eqStage m u j))=
      ∑j∈range (m+1),(v+max ((m:ℝ)+u-v-j) 0):=by
    apply sum_congr rfl
    intro j hj
    unfold eqStage
    by_cases Q:0 ≤ u-(j:ℝ)
    · rw [max_eq_left Q]
      by_cases H:v ≤ (m:ℝ)+u-j
      · rw [max_eq_right (by linarith only [H]),max_eq_left (by linarith only [H])]
        ring
      · rw [max_eq_left (by linarith only [H]),max_eq_right (by linarith only [H])]
        ring
    · rw [max_eq_right (show u-(j:ℝ)≤0 by linarith only [Q]),add_zero,max_eq_left mv,
        max_eq_right (by linarith only [Q,mv])]
      ring
  unfold eqRevealed
  rw [E,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  push_cast
  have Y:(∑j∈range (m+1),max ((m:ℝ)+u-v-j) 0)=posSum m ((m:ℝ)-(v-u)):=by
    unfold posSum
    apply sum_congr rfl
    intro j _
    congr 1 <;> ring
  rw [Y,pos_sum_reflect]
  field_simp <;> ring

theorem eq_hidden_high_first_main (m:ℕ)(u v:ℝ)(D:v-u ≤ u/2):
    ((m:ℝ)+1)*(eqHidden m v u-v)=
      ((m:ℝ)+1)*max ((m:ℝ)/2-(v-u)) 0+aboveSum m u:=by
  have P:0<((m:ℝ)+1):=by positivity
  have E:eqMean m u=u+(m:ℝ)/2+aboveSum m u/((m:ℝ)+1):=by
    rw [eq_mean_pos,pos_sum_split]
    field_simp
    ring
  unfold eqHidden
  rw [E]
  by_cases U:(m:ℝ) ≤ u
  · rw [above_sum_zero m u U,zero_div,add_zero,add_zero]
    rw [show u+(m:ℝ)/2=v+((m:ℝ)/2-(v-u)) by ring]
    by_cases B:0 ≤ (m:ℝ)/2-(v-u)
    · rw [max_eq_right (by linarith only [B]),max_eq_left B]
      ring
    · rw [max_eq_left (by linarith only [B]),max_eq_right (le_of_not_ge B)]
      ring
  · have B:0 ≤ (m:ℝ)/2-(v-u):=by linarith only [U,D]
    have Q:0 ≤ aboveSum m u/((m:ℝ)+1):=div_nonneg (above_sum_nonneg m u) P.le
    rw [max_eq_left B,max_eq_right (by linarith only [B,Q])]
    field_simp
    ring

#print axioms pos_sum_split
#print axioms eq_lower_first
#print axioms eq_revealed_high_first
#print axioms eq_hidden_high_first_main
end
end MathProofs.TwoSureAffineEnvelope
