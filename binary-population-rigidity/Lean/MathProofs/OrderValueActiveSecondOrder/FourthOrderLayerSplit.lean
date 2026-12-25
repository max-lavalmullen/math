import MathProofs.OrderValueActiveSecondOrder.FourthOrderLayerBounded
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

/-- Clipping and removing a fixed level splits every finite maximum
exactly, including the empty subset. -/
theorem top_split_height (T:Finset α)(y:α→NNReal)(s:NNReal):
    top y T=top (fun i=>min (y i) s) T+top (fun i=>y i-s) T:=by
  by_cases ne:T.Nonempty
  · obtain ⟨i,hi,H⟩:=exists_max_image T y ne
    have M:top y T=(y i:ℝ):=le_antisymm (top_le y (by positivity) (fun j hj=>by exact_mod_cast H j hj)) (le_top y hi)
    have A:top (fun j=>min (y j) s) T=((min (y i) s:NNReal):ℝ):=le_antisymm
      (top_le _ (by positivity) (fun j hj=>by exact_mod_cast min_le_min_right s (H j hj))) (le_top (fun j=>min (y j) s) hi)
    have B:top (fun j=>y j-s) T=((y i-s:NNReal):ℝ):=le_antisymm
      (top_le _ (by positivity) (fun j hj=>by exact_mod_cast tsub_le_tsub_right (H j hj) s)) (le_top (fun j=>y j-s) hi)
    rw [M,A,B]
    rcases le_total (y i) s with h|h
    · rw [min_eq_left h,tsub_eq_zero_of_le h,NNReal.coe_zero,add_zero]
    · rw [min_eq_right h,NNReal.coe_sub h]
      ring
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp [top_empty]

theorem layer_weights_full (U:Finset α)(y:α→NNReal){k:ℕ}(d:Fin k→ℝ)(l:Fin k→ℕ)
    (lm:∀ i,l i<U.card)
    (H:∀ r≤U.card,subsetAvg U r (top y)=∑ i,d i*(1-noHitLow (l i) U.card r)):
    ∑ i,d i=top y U:=by
  rw [←subsetAvg_full U (top y),H U.card le_rfl]
  apply sum_congr rfl
  intro i hi
  unfold noHitLow
  rw [Nat.choose_eq_zero_of_lt (lm i),Nat.cast_zero,zero_div,sub_zero,mul_one]

/-- Split the layer representation at a fixed physical level. Every
lower layer has at least the threshold's high-label count and every
upper layer has at most that count, with total masses exactly s and M-s.
We normalize both pieces by the full population maximum M. -/
theorem top_layer_split (U:Finset α)(y:α→NNReal)(s:NNReal)
    (ne:U.Nonempty)(sp:0<s)(sM:(s:ℝ)<top y U):
    let M:=top y U
    let L:=U.filter (fun i=>y i≤s)
    ∃ k h:ℕ,∃ w:Fin (k+h)→ℝ,∃ l:Fin (k+h)→ℕ,
      (∀ i,0≤w i) ∧ (∀ i,l i<U.card) ∧
      (∑ i,w i=1) ∧
      (∀ i:Fin k,l (Fin.castAdd h i)≤L.card) ∧
      (∀ i:Fin h,L.card≤l (Fin.natAdd k i)) ∧
      (∑ i:Fin k,w (Fin.castAdd h i))=(s:ℝ)/M ∧
      (∑ i:Fin h,w (Fin.natAdd k i))=(M-(s:ℝ))/M ∧
      (∀ r≤U.card,subsetAvg U r (top y)/M=∑ i,w i*(1-noHitLow (l i) U.card r)):=by
  dsimp only
  let M:=top y U
  let L:=U.filter (fun i=>y i≤s)
  let H:=U.filter (fun i=>s<y i)
  let ylo i:=min (y i) s
  let yhi i:=y i-s
  have Mp:0<M:=lt_trans (by exact_mod_cast sp) sM
  have Hcard:L.card+H.card=U.card:=by
    have E:=groupCount_add (fun i=>s<y i) U
    unfold groupCount at E
    rw [show (U.filter fun i=>¬s<y i)=L by ext i;simp [L,not_lt]]
      at E
    dsimp [H]
    omega
  obtain ⟨k,d,l,d0,lm,lb,G⟩:=top_layer_mixture_bounded U ∅ H ylo (empty_subset _) (filter_subset _ _) (by simp)
    (fun i hi j hj=>by
      have P:s<y i:=(mem_filter.mp hi).2
      dsimp [ylo];rw [min_eq_right P.le];exact min_le_right _ _)
  obtain ⟨h,e,j,e0,jm,jb,J⟩:=top_layer_mixture_bounded U L ∅ yhi (filter_subset _ _) (empty_subset _)
    (fun i hi=>tsub_eq_zero_of_le (mem_filter.mp hi).2) (by simp)
  have lowerM:top ylo U=(s:ℝ):=by
    obtain ⟨i,hi,I⟩:=exists_max_image U y ne
    have T:M=(y i:ℝ):=le_antisymm (top_le y (by positivity) (fun a ha=>by exact_mod_cast I a ha)) (le_top y hi)
    have sy:s≤y i:=by exact_mod_cast (show (s:ℝ)≤y i by linarith)
    apply le_antisymm (top_le _ (by positivity) (fun a ha=>by exact_mod_cast min_le_right (y a) s)) _
    have P:=le_top ylo hi
    simpa [ylo,min_eq_right sy] using P
  have upperM:top yhi U=M-(s:ℝ):=by
    have T:=top_split_height U y s
    change M=top ylo U+top yhi U at T
    rw [lowerM] at T
    linarith
  have D:=layer_weights_full U ylo d l lm G
  have E:=layer_weights_full U yhi e j jm J
  rw [lowerM] at D
  rw [upperM] at E
  let w:Fin (k+h)→ℝ:=Fin.addCases (fun i=>d i/M) (fun i=>e i/M)
  let ll:Fin (k+h)→ℕ:=Fin.addCases l j
  have wd:(∑ i:Fin k,w (Fin.castAdd h i))=(s:ℝ)/M:=by simp [w,←sum_div,D]
  have we:(∑ i:Fin h,w (Fin.natAdd k i))=(M-(s:ℝ))/M:=by simp [w,←sum_div,E]
  refine ⟨k,h,w,ll,?_,?_,?_,?_,?_,wd,we,?_⟩
  · intro i
    refine Fin.addCases (fun a=>?_) (fun a=>?_) i
    · simpa [w] using div_nonneg (d0 a) Mp.le
    · simpa [w] using div_nonneg (e0 a) Mp.le
  · intro i
    refine Fin.addCases (fun a=>?_) (fun a=>?_) i
    · simpa [ll] using lm a
    · simpa [ll] using jm a
  · rw [Fin.sum_univ_add,wd,we]
    field_simp [Mp.ne']
    <;> ring
  · intro i
    have Eq:ll (Fin.castAdd h i)=l i:=by simp [ll]
    rw [Eq]
    change l i≤L.card
    have K: l i+H.card≤U.card:=(lb i).2
    omega
  · intro i
    simpa [ll] using (jb i).1
  · intro r hr
    have Z:subsetAvg U r (top y)=subsetAvg U r (top ylo)+subsetAvg U r (top yhi):=by
      rw [←subsetAvg_add]
      apply subsetAvg_congr
      intro T ht
      exact top_split_height T y s
    rw [Z,G r hr,J r hr,Fin.sum_univ_add]
    simp [w,ll,show top y U=M by rfl]
    rw [add_div]
    congr 1 <;> rw [sum_div] <;> apply sum_congr rfl <;> intro i hi <;> ring

#print axioms top_split_height
#print axioms layer_weights_full
#print axioms top_layer_split
end
end HeterogeneousSure
end OrderValue
