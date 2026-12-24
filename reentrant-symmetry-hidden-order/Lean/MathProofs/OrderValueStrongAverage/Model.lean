import MathProofs.OrderValueStrongAverage.Certificate
import MathProofs.OrderValueActiveCounts.SortedRecurrences
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

theorem avgV_coeff {m : ℕ} {F:ℝ→ℝ}{c:Fin m→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i:Fin m,B≤F (c i))(sorted:Antitone c)(r:ℕ)(hm:r≤m):
    subsetAvg univ r (subsetV M)=
      ∑ i:Fin m,(weight m r i.val:ℝ)*surplus F B (c i):=by
  rw [averaged_V_sum M hF muB (fun i _=>act i) r (by simpa)]
  simp only [averaged_rank_max c sorted F B,weight,Rat.cast_sum,Rat.cast_div,Rat.cast_natCast,←Nat.choose_eq_fast_choose,sum_mul]
  simp only [←sum_div,div_mul_eq_mul_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_div]

theorem model_rows {m : ℕ} {F : ℝ → ℝ}{c:Fin m→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin m)),(c i:ℝ)≤B)
    (act:∀ i:Fin m,B≤F (c i))(sorted:Antitone c)
    (r:Row m)(valid:validRow r):
    rowEval r B (F B) (F 0) (fun i=>deficit F B (c i)) (fun i=>surplus F B (c i))
      (fun i=>subsetAvg univ (i.val+1) (subsetG M))≤0:=by
  cases r with
  | deficit i =>
    simp only [rowEval]
    linarith only [deficit_surplus_mu (B:=B) hF (NNReal.coe_nonneg (c i))]
  | mean i =>
    simp only [rowEval]
    linarith only [deficit_mu_B (F:=F) (B:=B) (c i:ℝ)]
  | pair i =>
    simp only [rowEval]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c i)) (bounds i (mem_univ _)) muB (act i)).2.2.1]
  | old i =>
    simp only [rowEval]
    linarith only [(active_pair_bounds hF (NNReal.coe_nonneg (c i)) (bounds i (mem_univ _)) muB (act i)).2.2.2]
  | monotone i =>
    simp only [rowEval,surplus]
    linarith only [hF.mono (bounds i (mem_univ _))]
  | strong i =>
    simp only [rowEval]
    linarith only [active_pair_strong_bound hF (NNReal.coe_nonneg (c i)) (bounds i (mem_univ _)) muB (act i)]
  | orderedX i j =>
    have H:(c j:ℝ)≤c i:=by exact_mod_cast sorted valid
    simp only [rowEval,deficit]
    linarith only [max_le_max_right (F 0) H]
  | orderedY i j =>
    have H:(c j:ℝ)≤c i:=by exact_mod_cast sorted valid
    simp only [rowEval,surplus]
    linarith only [hF.mono H]
  | gapX r =>
    have hm : r.val+1≤m:=by omega
    have H:=averaged_G_le_x M hF muB (fun i _=>act i) (r.val+1) (by omega) (by simpa)
    simp only [rowEval]
    rw [←mul_sum]
    unfold xAvg average at H
    simp only [card_univ,Fintype.card_fin] at H
    rw [one_div,mul_comm]
    exact sub_nonpos.mpr (by simpa only [div_eq_mul_inv] using H)
  | gapY r =>
    have H:=averaged_G_le_V M (r.val+1)
    rw [avgV_coeff M hF muB act sorted (r.val+1) (by omega)] at H
    exact sub_nonpos.mpr H

theorem strong_sorted_bound {m:ℕ} (hm:0<m) (loss:ℚ)(xs:List (Row m×ℚ))
    (hv:validCertificate xs)(eq:∀ k,certVector xs k=target loss k)
    {F:ℝ→ℝ}{c:Fin m→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin m)),(c i:ℝ)≤B)
    (act:∀ i:Fin m,B≤F (c i))(sorted:Antitone c):
    (1-(loss:ℝ))*M.RB univ≤M.HB univ:=by
  let g (i:Fin m):ℝ:=subsetAvg univ (i.val+1) (subsetG M)
  let y (i:Fin m):ℝ:=surplus F B (c i)
  have cert:=certificate_bound loss xs hv eq B (F B) (F 0) (fun i=>deficit F B (c i)) y g (model_rows M hF muB bounds act sorted)
  have D:=averaged_D_sum M hF muB bounds m (by simp)
  have E:=averaged_E_sum M muB m (by simp)
  have dFull:subsetAvg (univ:Finset (Fin m)) m (subsetD M)=subsetD M univ:=by simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin m)) (subsetD M)
  have eFull:subsetAvg (univ:Finset (Fin m)) m (subsetE M)=subsetE M univ:=by simpa only [card_univ,Fintype.card_fin] using subsetAvg_full (univ:Finset (Fin m)) (subsetE M)
  rw [dFull,←Fin.sum_univ_eq_sum_range] at D
  rw [eFull,←Fin.sum_univ_eq_sum_range] at E
  change subsetD M univ=∑ i:Fin m,g i at D
  have E':subsetE M univ=∑ j:Fin m,∑ i:Fin m,(weight m (j.val+1) i.val:ℝ)*y i:=by
    rw [E]
    apply sum_congr rfl
    intro j hj
    exact avgV_coeff M hF muB act sorted _ (by omega)
  rw [sum_comm] at E'
  rw [←D,←E'] at cert
  unfold subsetD subsetE base at cert
  simp only [card_univ,Fintype.card_fin,horizonN,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one] at cert
  have hp:0<((m:ℝ)+1)*((m:ℝ)+2):=by positivity
  apply (mul_le_mul_left hp).mp
  nlinarith only [cert]

#print axioms avgV_coeff
#print axioms model_rows
#print axioms strong_sorted_bound
end
end StrongAverage
end HeterogeneousSure
end OrderValue
