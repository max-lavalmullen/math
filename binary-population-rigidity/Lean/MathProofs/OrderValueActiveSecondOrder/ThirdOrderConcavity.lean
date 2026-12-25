import MathProofs.OrderValueSureSymmetry.GroupRefinedGap
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

def deleteMean (f:Finset α→ℝ)(r:ℕ)(T:Finset α):ℝ:=(∑ i∈T,f (T.erase i))/(r:ℝ)

theorem subsetAvg_deleteMean (U:Finset α)(r:ℕ)(hr:r+1≤U.card)(f:Finset α→ℝ):
    subsetAvg U (r+1) (deleteMean f (r+1))=subsetAvg U r f:=by
  have E:=subsetAvg_recurrence U r hr f (fun T=>f T-deleteMean f (r+1) T) (by
    intro T hT
    dsimp [deleteMean]
    have p:0<((r+1:ℕ):ℝ):=by positivity
    field_simp [p.ne'];ring)
  rw [subsetAvg_sub] at E
  linarith only [E]

/-- At every subset of size r+2, submodular deletion differences
imply the two-step chord inequality for deletion means. -/
theorem deletion_mean_concave (f:Finset α→ℝ)(T:Finset α)(r:ℕ)(card:T.card=r+2)
    (submod:∀ i∈T,∀ j∈T,i≠j→f T+f ((T.erase i).erase j)≤f (T.erase i)+f (T.erase j)):
    f T+deleteMean (deleteMean f (r+1)) (r+2) T≤2*deleteMean f (r+2) T:=by
  let S:ℝ:=∑ i∈T,f (T.erase i)
  let Z:ℝ:=∑ i∈T,∑ j∈T.erase i,f ((T.erase i).erase j)
  let n:ℝ:=r+2
  let k:ℝ:=r+1
  have np:0<n:=by positivity
  have kp:0<k:=by positivity
  have P:(∑ i∈T,∑ j∈T.erase i,(f T+f ((T.erase i).erase j)))≤
      ∑ i∈T,∑ j∈T.erase i,(f (T.erase i)+f (T.erase j)):=by
    apply sum_le_sum;intro i hi
    apply sum_le_sum;intro j hj
    exact submod i hi j (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1)
  have C (i:α)(hi:i∈T):(T.erase i).card=r+1:=by rw [card_erase_of_mem hi,card];omega
  have L1:(∑ i∈T,∑ j∈T.erase i,f T)=n*k*f T:=by
    calc
      _=∑ i∈T,k*f T:=by apply sum_congr rfl;intro i hi;rw [sum_const,nsmul_eq_mul,C i hi];push_cast;rfl
      _=_:=by rw [sum_const,nsmul_eq_mul,card];push_cast;dsimp [n];ring
  have L2:(∑ i∈T,∑ j∈T.erase i,f (T.erase i))=k*S:=by
    calc
      _=∑ i∈T,k*f (T.erase i):=by apply sum_congr rfl;intro i hi;rw [sum_const,nsmul_eq_mul,C i hi];push_cast;rfl
      _=_:=by rw [←mul_sum]
  have L3:(∑ i∈T,∑ j∈T.erase i,f (T.erase j))=k*S:=by
    calc
      _=∑ i∈T,(S-f (T.erase i)):=by
        apply sum_congr rfl;intro i hi
        exact sum_erase_eq_sub hi
      _=_:=by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card];push_cast;dsimp [k,S];ring
  simp only [sum_add_distrib] at P
  rw [L1,L2,L3] at P
  change n*k*f T+Z≤k*S+k*S at P
  have H:deleteMean (deleteMean f (r+1)) (r+2) T=Z/(k*n):=by
    unfold deleteMean
    push_cast
    rw [←sum_div]
    change (Z/k)/n=Z/(k*n)
    ring
  have E:deleteMean f (r+2) T=S/n:=by dsimp [deleteMean,S,n];push_cast;rfl
  rw [H,E]
  apply (mul_le_mul_right (mul_pos kp np)).mp
  have I:(f T+Z/(k*n))*(k*n)=n*k*f T+Z:=by field_simp;ring
  have J:(2*(S/n))*(k*n)=k*S+k*S:=by field_simp;ring
  rw [I,J];exact P

theorem subsetAvg_concave_of_deletion (U:Finset α)(f:Finset α→ℝ)(r:ℕ)(hr:r+2≤U.card)
    (submod:∀ T⊆U,∀ i∈T,∀ j∈T,i≠j→f T+f ((T.erase i).erase j)≤f (T.erase i)+f (T.erase j)):
    subsetAvg U (r+2) f+subsetAvg U r f≤2*subsetAvg U (r+1) f:=by
  have L:=subsetAvg_mono U (r+2) (fun T=>f T+deleteMean (deleteMean f (r+1)) (r+2) T) (fun T=>2*deleteMean f (r+2) T) (by
    intro T ht
    obtain ⟨sub,card⟩:=mem_powersetCard.mp ht
    exact deletion_mean_concave f T r card (submod T sub))
  rw [subsetAvg_add,subsetAvg_mul,subsetAvg_deleteMean U (r+1) hr,subsetAvg_deleteMean U r (by omega),subsetAvg_deleteMean U (r+1) hr] at L
  exact L

theorem top_deletion_submodular (F:ℝ→ℝ)(hF:Monotone F)(c:α→NNReal)(B:ℝ)(T:Finset α)
    (i j:α)(hi:i∈T)(hj:j∈T)(ij:i≠j):
    (F (top c T)-B)+(F (top c ((T.erase i).erase j))-B)≤
      (F (top c (T.erase i))-B)+(F (top c (T.erase j))-B):=by
  have E:max (top c (T.erase i)) (top c (T.erase j))=top c T:=by
    apply le_antisymm
    · exact max_le (top_mono c (erase_subset _ _)) (top_mono c (erase_subset _ _))
    · apply top_le c (le_trans (top_nonneg c _) (le_max_left _ _))
      intro k hk
      by_cases eq:k=i
      · exact (le_top c (mem_erase.mpr ⟨eq.trans_ne ij,hk⟩)).trans (le_max_right _ _)
      · exact (le_top c (mem_erase.mpr ⟨eq,hk⟩)).trans (le_max_left _ _)
  have U1:top c ((T.erase i).erase j)≤top c (T.erase i):=top_mono c (erase_subset _ _)
  have U2:top c ((T.erase i).erase j)≤top c (T.erase j):=by
    apply top_mono c
    intro k hk
    exact mem_erase.mpr ⟨(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).2⟩
  rcases le_total (top c (T.erase i)) (top c (T.erase j)) with h|h
  · rw [max_eq_right h] at E
    rw [←E];linarith only [hF U1]
  · rw [max_eq_left h] at E
    rw [←E];linarith only [hF U2]

theorem averaged_top_concave (U:Finset α)(F:ℝ→ℝ)(hF:Monotone F)(c:α→NNReal)(B:ℝ)
    (r:ℕ)(hr:r+2≤U.card):
    let v n:=subsetAvg U n (fun S=>F (top c S)-B)
    v (r+2)+v r≤2*v (r+1):=by
  exact subsetAvg_concave_of_deletion U _ r hr (fun T _ i hi j hj ij=>top_deletion_submodular F hF c B T i j hi hj ij)

#print axioms subsetAvg_deleteMean
#print axioms deletion_mean_concave
#print axioms subsetAvg_concave_of_deletion
#print axioms top_deletion_submodular
#print axioms averaged_top_concave
end
end HeterogeneousSure
end OrderValue
