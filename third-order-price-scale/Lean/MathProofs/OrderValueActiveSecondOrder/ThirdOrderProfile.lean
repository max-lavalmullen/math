import MathProofs.OrderValueActiveSecondOrder.ActualSlackRigidity
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section

/-- The expected max of nonnegative surpluses in a size-r subset is bounded
by the expected sum: r times the panel mean surplus. -/
theorem top_surplus_le_sum {α:Type*}[DecidableEq α] (F:ℝ→ℝ)(c:α→NNReal)(B:ℝ)
    (hF:StageShape F)(U:Finset α)(act:∀ i∈U,B≤F (c i))(S:Finset α)(hs:S⊆U)(ne:S.Nonempty):
    F (top c S)-B≤∑ i∈S,surplus F B (c i):=by
  have t:∃ i∈S,top c S=(c i:ℝ):=by
    obtain ⟨i,hi,hm⟩:=Finset.exists_max_image S c ne
    exact ⟨i,hi,le_antisymm (top_le c (NNReal.coe_nonneg _) (fun j hj=>hm j hj)) (le_top c hi)⟩
  obtain ⟨i,hi,eq⟩:=t
  rw [eq]
  change surplus F B (c i)≤_
  exact single_le_sum (fun j hj=>sub_nonneg.mpr (act j (hs hj))) hi

theorem averaged_surplus_max_le_mean {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}
    (hF:StageShape F)(hne:U.Nonempty)(act:∀ i∈U,B≤F (c i))(r:ℕ)(rp:1≤r)(rm:r≤U.card):
    subsetAvg U r (fun T=>F (top c T)-B)≤(r:ℝ)*yAvg F B c U:=by
  change _≤(r:ℝ)*average (fun i=>surplus F B (c i)) U
  rw [←subsetAvg_sum U hne r rm (fun i=>surplus F B (c i))]
  unfold subsetAvg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum;intro T ht
  obtain ⟨hs,hc⟩:=mem_powersetCard.mp ht
  exact top_surplus_le_sum F c B hF U act T hs (card_pos.mp (by omega))

/-- Prefix budget: if a(t) is a monotone increment at a crossing where
v(t)>=x, then low early increments, bounded by j*y, must be compensated
by an overslope at the crossing. Index a is zero-based. -/
theorem crossing_overslope (a:ℕ→ℝ)(x y:ℝ)(t k:ℕ)(kt:k≤t)(tp:1≤t)(kp:1≤k)
    (mono:Monotone a)(upper:∀ j∈range k,a j≤((j:ℝ)+1)*y)
    (cross:x≤∑ j∈range t,a j):
    (k:ℝ)*x/(t:ℝ)-y*((k:ℝ)*((k:ℝ)+1)/2)≤(t:ℝ)*(a (t-1)-x/(t:ℝ)):=by
  have tpR:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have allbound:(∑ j∈range t,a j)≤(t:ℝ)*a (t-1):=by
    calc
      _≤∑ j∈range t,a (t-1):=sum_le_sum (fun j hj=>mono (by have J:=mem_range.mp hj;omega))
      _=_:=by simp [nsmul_eq_mul]
  have ax:x/(t:ℝ)≤a (t-1):=(div_le_iff₀ tpR).mpr (by nlinarith only [cross,allbound])
  have early:(∑ j∈range k,a j)≤y*((k:ℝ)*((k:ℝ)+1)/2):=by
    calc
      _≤∑ j∈range k,((j:ℝ)+1)*y:=sum_le_sum upper
      _=(∑ j∈range k,((j:ℝ)+1))*y:=by rw [sum_mul]
      _=_:=by rw [sum_positive_rank];ring
  have late:(∑ j∈range (t-k),a (k+j))≤((t:ℝ)-(k:ℝ))*a (t-1):=by
    calc
      _≤∑ j∈range (t-k),a (t-1):=sum_le_sum (fun j hj=>mono (by have J:=mem_range.mp hj;omega))
      _=_:=by simp [nsmul_eq_mul,Nat.cast_sub kt]
  have split:=sum_range_add a k (t-k)
  rw [Nat.add_sub_of_le kt] at split
  have E:(t:ℝ)*(x/(t:ℝ))=x:=by field_simp
  have K:=mul_le_mul_of_nonneg_left ax (show 0≤(k:ℝ) by positivity)
  rw [split] at cross
  rw [mul_div_assoc]
  nlinarith only [cross,early,late,K,E]

/-- All rank increments following the crossing are bounded below by the
crossing increment, giving a quantitative excess in the total revealed sum. -/
theorem revealed_overslope_budget (a v:ℕ→ℝ)(x:ℝ)(m t:ℕ)(ht:1≤t)(tm:t≤m)
    (mono:Monotone a)(veq:∀ r≤m,v r=∑ j∈range r,a j)
    (vn:∀ r≤m,0≤v r)(cross:x≤v t):
    ((m:ℝ)-(t:ℝ))*((m:ℝ)-(t:ℝ)+1)/2*(a (t-1)-x/(t:ℝ))≤
      (∑ j∈range m,v (j+1))-x*((m:ℝ)*((m:ℝ)+1)/(2*(t:ℝ))-((t:ℝ)-1)/2):=by
  let h:=t-1
  have hm:h≤m:=by omega
  have hc:(h:ℝ)=(t:ℝ)-1:=by dsimp [h];rw [Nat.cast_sub ht];norm_num
  have tp:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have V (r:ℕ)(tr:t≤r)(rm:r≤m):x+((r:ℝ)-(t:ℝ))*a (t-1)≤v r:=by
    have E:=sum_range_add a t (r-t)
    rw [Nat.add_sub_of_le tr] at E
    have W:((r:ℝ)-(t:ℝ))*a (t-1)≤∑ j∈range (r-t),a (t+j):=by
      calc
        _=∑ j∈range (r-t),a (t-1):=by simp [nsmul_eq_mul,Nat.cast_sub tr]
        _≤_:=sum_le_sum (fun j _=>mono (by omega))
    rw [veq r rm,E,←veq t tm]
    linarith only [W,cross]
  have Split:=sum_range_add (fun j=>v (j+1)) h (m-h)
  rw [Nat.add_sub_of_le hm] at Split
  have pre:0≤∑ j∈range h,v (j+1):=by
    apply sum_nonneg;intro j hj;exact vn _ (by have J:=mem_range.mp hj;omega)
  have post:(∑ j∈range (m-h), (x+(j:ℝ)*a (t-1)))≤∑ j∈range (m-h),v (h+j+1):=by
    apply sum_le_sum;intro j hj
    have J:=V (h+j+1) (by omega) (by have J:=mem_range.mp hj;omega)
    push_cast at J
    rw [hc] at J
    convert J using 1
    ring
  have sums (n:ℕ):(∑ j∈range n,(j:ℝ))=(n:ℝ)*((n:ℝ)-1)/2:=by
    have J:=sum_positive_rank n
    rw [sum_add_distrib] at J;simp only [sum_const,nsmul_eq_mul,mul_one,card_range] at J
    linarith only [J]
  rw [sum_add_distrib,←sum_mul,sums] at post
  simp only [sum_const,nsmul_eq_mul,card_range] at post
  rw [Nat.cast_sub hm,hc] at post
  rw [Split]
  have E:x*((m:ℝ)*((m:ℝ)+1)/(2*(t:ℝ))-((t:ℝ)-1)/2)=x*((m:ℝ)-(t:ℝ)+1)+x/(t:ℝ)*(((m:ℝ)-(t:ℝ))*((m:ℝ)-(t:ℝ)+1)/2):=by field_simp <;> ring
  rw [E]
  nlinarith only [pre,post]

#print axioms top_surplus_le_sum
#print axioms averaged_surplus_max_le_mean
#print axioms crossing_overslope
#print axioms revealed_overslope_budget
end
end HeterogeneousSure
end OrderValue
