import MathProofs.OrderValueActiveSecondOrder.FourthOrderLayerRepresentation
import MathProofs.OrderValueActiveSecondOrder.FourthOrderRankDeficit
import MathProofs.OrderValueActiveSecondOrder.FourthOrderTransientMoments
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

/-- Subtracting a common baseline commutes with the finite maximum up
to the event that the subset contains no positive centered surplus. -/
theorem centered_top_bounds (T:Finset α)(y:α→NNReal)(b:NNReal):
    let z (i:α):NNReal:=y i-b
    b+top z T-b*groupMiss (fun i=>0<z i) T≤top y T ∧ top y T≤b+top z T:=by
  dsimp only
  let z (i:α):NNReal:=y i-b
  by_cases ne:T.Nonempty
  · obtain ⟨i,hi,H⟩:=exists_max_image T y ne
    have M:top y T=(y i:ℝ):=le_antisymm (top_le y (by positivity) (fun j hj=>by exact_mod_cast H j hj)) (le_top y hi)
    have N:top z T=(z i:ℝ):=le_antisymm (top_le z (by positivity) (fun j hj=>by exact_mod_cast tsub_le_tsub_right (H j hj) b)) (le_top z hi)
    rw [M,N]
    by_cases I:b<y i
    · have P:0<z i:=by dsimp [z];exact tsub_pos_iff_lt.mpr I
      have C:groupCount (fun i=>0<z i) T≠0:=by unfold groupCount;exact (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,P⟩⟩).ne'
      rw [groupMiss,if_neg C]
      have E:(z i:ℝ)=(y i:ℝ)-b:=by dsimp [z];rw [NNReal.coe_sub I.le]
      rw [E];constructor <;> linarith
    · have Z:z i=0:=tsub_eq_zero_of_le (le_of_not_gt I)
      have C:groupCount (fun i=>0<z i) T=0:=by
        unfold groupCount;apply card_eq_zero.mpr;apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        have J:=mem_filter.mp hj
        have Q: z j≤z i:=tsub_le_tsub_right (H j J.1) b
        rw [Z] at Q;exact not_lt_of_ge Q J.2
      rw [groupMiss,if_pos C,Z,NNReal.coe_zero]
      constructor
      · have P:0≤(y i:ℝ):=by positivity
        linarith
      · have B:(y i:ℝ)≤b:=by exact_mod_cast (le_of_not_gt I)
        linarith
  · have E:T=∅:=not_nonempty_iff_eq_empty.mp ne
    rw [E,top_empty,top_empty]
    simp [groupMiss,groupCount,NNReal.coe_nonneg]

theorem averaged_centered_bounds (U:Finset α)(y:α→NNReal)(b:NNReal)(r:ℕ)(hr:r≤U.card):
    let z(i:α):NNReal:=y i-b
    let l:=groupCount (fun i=>¬0<z i) U
    b+subsetAvg U r (top z)-b*noHitLow l U.card r≤subsetAvg U r (top y) ∧
    subsetAvg U r (top y)≤b+subsetAvg U r (top z):=by
  dsimp only
  let z(i:α):NNReal:=y i-b
  have L:=subsetAvg_mono U r (fun T=>(b:ℝ)+top z T-(b:ℝ)*groupMiss (fun i=>0<z i) T) (top y)
    (fun T _=>(centered_top_bounds T y b).1)
  have H:=subsetAvg_mono U r (top y) (fun T=>(b:ℝ)+top z T) (fun T _=>(centered_top_bounds T y b).2)
  rw [subsetAvg_sub,subsetAvg_add,subsetAvg_const U r hr,subsetAvg_mul,miss_count_average] at L
  rw [subsetAvg_add,subsetAvg_const U r hr] at H
  exact ⟨L,H⟩

/-- Prefix deficits relative to the actual crossing slope.  Baseline loss
is restricted to a late all-miss event, rather than charged at every
early rank, and the full support maximum is not used as a cap. -/
theorem centered_rank_deficit (U:Finset α)(y:α→NNReal)(b:NNReal)(t j n:ℕ)
    (tm:t≤U.card)(jm:j<U.card)(nt:2*n≤t)(np:0<n)
    (Pp:0<subsetAvg U t (top (fun i=>y i-b))):
    let z (i:α):NNReal:=y i-b
    let P:=subsetAvg U t (top z)
    let Y:=average (fun i=>(z i:ℝ)) U
    let p:=subsetAvg U t (top y)
    let l:=groupCount (fun i=>¬0<z i) U
    P*(1-Y/P)^j-b*noHitLow l U.card t-P*((j:ℝ)*((j:ℝ)-1)/(2*(n:ℝ)^2)+(j:ℝ)^2/((U.card:ℝ)-(j:ℝ)))≤
      p-subsetAvg U j (top y):=by
  dsimp only
  let z(i:α):NNReal:=y i-b
  let P:=subsetAvg U t (top z)
  let Y:=average (fun i=>(z i:ℝ)) U
  let p:=subsetAvg U t (top y)
  let l:=groupCount (fun i=>¬0<z i) U
  have A:=(averaged_centered_bounds U y b t tm).1
  have B:=(averaged_centered_bounds U y b j jm.le).2
  have E:=arbitrary_top_rank_ratio U z t j n tm jm nt np Pp
  dsimp only at E
  change _≤p-subsetAvg U j (top y)
  change (b:ℝ)+P-(b:ℝ)*noHitLow l U.card t≤p at A
  change subsetAvg U j (top y)≤(b:ℝ)+subsetAvg U j (top z) at B
  change subsetAvg U j (top z)≤P*(iidHit (Y/P) j+(j:ℝ)*((j:ℝ)-1)/(2*(n:ℝ)^2)+(j:ℝ)^2/((U.card:ℝ)-(j:ℝ))) at E
  unfold iidHit at E
  nlinarith only [A,B,E]

/-- Monotone revealed increments give a denominator bound without the
coarse triangular relaxation used in earlier orders. -/
theorem rank_revealed_lower (a v:ℕ→ℝ)(m t:ℕ)(tm:t≤m)(tp:0<t)
    (mono:Monotone a)(veq:∀ r≤m,v r=∑ j∈range r,a j)(cross:1≤v t):
    let p:=a (t-1)
    (m:ℝ)*((m:ℝ)+1)*p/2-(m:ℝ)*(p*t-1)≤∑ j∈range m,v (j+1):=by
  dsimp only
  let p:=a (t-1)
  have E(r:ℕ)(rm:r≤m):p*(r:ℝ)-(p*t-1)≤v r:=by
    rcases le_total r t with rt|tr
    · have H:=veq t tm
      rw [show t=r+(t-r) by omega,sum_range_add,←veq r rm] at H
      have B:(∑ j∈range (t-r),a (r+j))≤((t:ℝ)-(r:ℝ))*p:=by
        calc
          _≤∑ j∈range (t-r),p:=sum_le_sum fun j hj=>mono (by have :=mem_range.mp hj;omega)
          _=_:=by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_sub rt]
      rw [Nat.add_sub_of_le rt] at H
      nlinarith only [cross,H,B]
    · have H:=veq r rm
      rw [show r=t+(r-t) by omega,sum_range_add,←veq t tm] at H
      have B:((r:ℝ)-(t:ℝ))*p≤∑ j∈range (r-t),a (t+j):=by
        calc
          _=∑ j∈range (r-t),p:=by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_sub tr]
          _≤_:=sum_le_sum fun j hj=>mono (by omega)
      rw [Nat.add_sub_of_le tr] at H
      nlinarith only [cross,H,B]
  have H:(∑ j∈range m,(p*((j+1:ℕ):ℝ)-(p*t-1)))≤∑ j∈range m,v (j+1):=sum_le_sum (fun j hj=>E (j+1) (by have :=mem_range.mp hj;omega))
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_range] at H
  have J:(∑ j∈range m,((j+1:ℕ):ℝ))=(m:ℝ)*((m:ℝ)+1)/2:=by
    simp_rw [Nat.cast_succ];exact sum_succ_cast m
  rw [J] at H
  linarith only [H]

#print axioms centered_top_bounds
#print axioms averaged_centered_bounds
#print axioms centered_rank_deficit
#print axioms rank_revealed_lower
end
end HeterogeneousSure
end OrderValue
