import MathProofs.OrderValueActiveSecondOrder.FourthOrderLinkedData
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

/-- At the late crossing the all-miss probability is controlled by
mean divided by full-layer cap; no lower bound on individual positives. -/
theorem centered_miss_mean_bound (U:Finset α)(z:α→NNReal)(t:ℕ)(tm:t≤U.card)(hne:U.Nonempty)(M:ℝ)(Mp:0<M)
    (cap:∀ i∈U,(z i:ℝ)≤M):
    let l:=groupCount (fun i=>¬0<z i) U
    let Y:=average (fun i=>(z i:ℝ)) U
    noHitLow l U.card t≤1/(1+(t:ℝ)*(Y/M)):=by
  dsimp only
  let l:=groupCount (fun i=>¬0<z i) U
  let Y:=average (fun i=>(z i:ℝ)) U
  have mp:0<U.card:=card_pos.mpr hne
  have mR:0<(U.card:ℝ):=by exact_mod_cast mp
  have lm:l≤U.card:=by unfold l groupCount;exact card_filter_le _ _
  have E:(∑ i∈U,(z i:ℝ))≤M*(groupCount (fun i=>0<z i) U:ℝ):=by
    calc
      _≤∑ i∈U,(if 0<z i then M else 0):=by
        apply sum_le_sum;intro i hi
        split
        · exact cap i hi
        · have Z:z i=0:=le_antisymm (le_of_not_gt ‹¬0<z i›) (zero_le _)
          rw [Z,NNReal.coe_zero]
      _=_:=by
        classical
        rw [←sum_filter,sum_const,nsmul_eq_mul,groupCount,mul_comm]
  have C:groupCount (fun i=>0<z i) U+l=U.card:=groupCount_add _ U
  have R:(groupCount (fun i=>0<z i) U:ℝ)=(U.card:ℝ)-(l:ℝ):=by exact_mod_cast (show groupCount (fun i=>0<z i) U=U.card-l by omega)
  rw [R] at E
  have Y0:0≤Y:=average_nonneg _ U (fun i hi=>NNReal.coe_nonneg _)
  have EY:Y/M≤((U.card:ℝ)-(l:ℝ))/(U.card:ℝ):=by
    dsimp [Y,average]
    rw [div_div]
    apply (div_le_div_iff₀ (mul_pos mR Mp) mR).mpr
    nlinarith only [mul_le_mul_of_nonneg_right E mR.le]
  have H:=noHitLow_inverse_linear l U.card t lm tm mp
  apply H.trans
  apply one_div_le_one_div_of_le (by positivity)
  have J:=mul_le_mul_of_nonneg_left EY (Nat.cast_nonneg (α:=ℝ) t)
  linarith only [J]

variable {F:ℝ→ℝ}{c:α→NNReal}{B d:ℝ}{U:Finset α}
/-- Normalized actual top surplus on any nonempty active subset. -/
theorem normalized_top_surplus (hF:StageShape F)(dp:0<d)(active:∀ i∈U,B≤F (c i))
    (T:Finset α)(sub:T⊆U)(ne:T.Nonempty):
    let y(i:α):NNReal:=Real.toNNReal ((F (c i)-B)/d)
    top y T=(F (top c T)-B)/d:=by
  dsimp only
  let y(i:α):NNReal:=Real.toNNReal ((F (c i)-B)/d)
  obtain ⟨i,hi,H⟩:=exists_max_image T c ne
  have C:top c T=(c i:ℝ):=le_antisymm (top_le c (by positivity) (fun j hj=>by exact_mod_cast H j hj)) (le_top c hi)
  have Y:top y T=(y i:ℝ):=le_antisymm (top_le y (by positivity) (fun j hj=>by
    dsimp [y]
    exact max_le_max_right 0 (div_le_div_of_nonneg_right (sub_le_sub_right (hF.mono (by exact_mod_cast H j hj)) B) dp.le))) (le_top y hi)
  rw [C,Y]
  dsimp [y]
  exact max_eq_left (div_nonneg (sub_nonneg.mpr (active i (sub hi))) dp.le)

theorem normalized_rank_surplus (hF:StageShape F)(dp:0<d)(active:∀ i∈U,B≤F (c i))
    (r:ℕ)(rp:0<r)(rm:r≤U.card):
    let y(i:α):NNReal:=Real.toNNReal ((F (c i)-B)/d)
    subsetAvg U r (top y)=subsetAvg U r (fun T=>F (top c T)-B)/d:=by
  dsimp only
  rw [show (subsetAvg U r fun T=>F (top c T)-B)/d=subsetAvg U r (fun T=>(F (top c T)-B)/d) by simp only [div_eq_mul_inv,mul_comm _ (d⁻¹),subsetAvg_mul]]
  apply subsetAvg_congr
  intro T ht
  obtain ⟨sub,card⟩:=mem_powersetCard.mp ht
  exact normalized_top_surplus hF dp active T sub (card_pos.mp (by omega))

#print axioms centered_miss_mean_bound
#print axioms normalized_top_surplus
#print axioms normalized_rank_surplus
end
end HeterogeneousSure
end OrderValue
