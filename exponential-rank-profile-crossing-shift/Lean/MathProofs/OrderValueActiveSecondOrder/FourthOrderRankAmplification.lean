import MathProofs.OrderValueActiveSecondOrder.FourthOrderRankDeficit
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
theorem rank_prefix_deficit_amplified (a g v f:ℕ → ℝ)(p E:ℝ)(m t k:ℕ)
    (pp:0<p)(E0:0 ≤ E)(kt:k ≤ t)(tm:t ≤ m)(tp:0<t)
    (g1:∀ r:ℕ, 1 ≤ r → r ≤ m → g r ≤ 1)(gv:∀ r:ℕ, 1 ≤ r → r ≤ m → g r ≤ v r)
    (veq:∀ r:ℕ, r ≤ m → v r=∑ j∈range r,a j)(cap:∀ j:ℕ, j<t → a j ≤ p)
    (f0:∀ j:ℕ, j<k → 0 ≤ f j)
    (preB:∀ r:ℕ, r ≤ k → (∑ j∈range r,a j) ≤ p*(r:ℝ)-(∑ j∈range r,f j)+E)
    (r0 r1:ℕ)(kr:k≤r0)(rr:r0≤r1)(rt:r1≤t)
    (plat:p*(r1:ℝ)≤1+(∑ j∈range k,f j)-E)
    (cross:1 ≤ v t)
    (A0:0 ≤ 1+(∑ j∈range k,f j)-E):
    let S:ℝ:=(∑ j∈range k,f j)-E
    let A:=1+S
    (∑ j∈range m,g (j+1)) + ((r1-r0:ℕ):ℝ)*(p*(r0:ℝ)-v r0-S) ≤
        (m:ℝ)-A^2/(2*p)+A/2+(∑ j∈range k,((∑ i∈range k,f i)-(∑ i∈range (j+1),f i))):=by
  dsimp only
  let L:=∑ j∈range k,f j
  let S:=L-E
  let A:=1+S
  have Av:∀ r:ℕ, k ≤ r → r ≤ t → v r ≤ p*r-L+E:=by
    intro r kr rt
    have R:=veq r (rt.trans tm)
    have K:=preB k le_rfl
    rw [show r=k+(r-k) by omega,sum_range_add,Nat.add_sub_of_le kr] at R
    have B:(∑ j∈range (r-k),a (k+j)) ≤ ((r:ℝ)-(k:ℝ))*p:=by
      calc
        _ ≤ ∑ j∈range (r-k),p:=sum_le_sum fun j hj=>cap _ (by have :=mem_range.mp hj;omega)
        _=_:=by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_sub kr]
    change (∑ j∈range k,a j) ≤ p*k-L+E at K
    linarith only [R,K,B]
  have At:A ≤ p*t:=by
    have H:=Av t kt le_rfl
    dsimp [A,S];linarith only [H,cross]
  have Am:A ≤ p*m:=At.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast tm) pp.le)
  let W (j:ℕ):ℝ:=if j<k then L-(∑ i∈range (j+1),f i) else 0
  have W0:∀ j:ℕ, 0 ≤ W j:=by
    intro j
    unfold W
    split
    · apply sub_nonneg.mpr
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i hi _=>f0 i (mem_range.mp hi))
    · norm_num
  have H(j:ℕ)(hj:j∈range m):max 0 (A-p*((j:ℝ)+1)) ≤ 1-g (j+1)+W j:=by
    have jm:=mem_range.mp hj
    have G:=g1 (j+1) (by omega) (by omega)
    apply max_le (by linarith only [G,W0 j])
    by_cases J:j<k
    · have R:=preB (j+1) (by omega)
      have V:=veq (j+1) (by omega)
      have GV:=gv (j+1) (by omega) (by omega)
      rw [←V,Nat.cast_succ] at R
      dsimp [W];rw [if_pos J]
      dsimp [A,S,L];linarith only [R,GV]
    · rw [show W j=0 by dsimp [W];rw [if_neg J]]
      by_cases T:j<t
      · have R:=Av (j+1) (by omega) (by omega)
        have GV:=gv (j+1) (by omega) (by omega)
        rw [Nat.cast_succ] at R
        dsimp [A,S];linarith only [R,GV]
      · have Z:(t:ℝ) ≤ (j:ℝ)+1:=by exact_mod_cast (show t ≤ j+1 by omega)
        have B:=At.trans (mul_le_mul_of_nonneg_left Z pp.le)
        linarith only [B,G]
  let B0:=p*(r0:ℝ)-v r0-S
  have Bp:0≤B0:=by
    have Q:=Av r0 kr (rr.trans rt)
    dsimp [B0,S]; linarith only [Q]
  let extra (j:ℕ):ℝ:=if r0≤j ∧ j<r1 then B0 else 0
  have HH(j:ℕ)(hj:j∈range m):max 0 (A-p*((j:ℝ)+1))+extra j ≤ 1-g (j+1)+W j:=by
    by_cases J:r0≤j ∧ j<r1
    · have jr:=J.1
      have jt:j+1≤t:=by omega
      have j1:(j:ℝ)+1≤r1:=by exact_mod_cast J.2
      have K:A≥p*((j:ℝ)+1):=by
        have E:=mul_le_mul_of_nonneg_left j1 pp.le
        dsimp [A,S,L];linarith only [E,plat]
      have GV:=gv (j+1) (by omega) (by omega)
      have R:=veq (j+1) (by omega)
      have R0:=veq r0 (by omega)
      rw [show j+1=r0+(j+1-r0) by omega,sum_range_add,Nat.add_sub_of_le (by omega)] at R
      have B:(∑ i∈range (j+1-r0),a (r0+i))≤((j:ℝ)+1-r0)*p:=by
        calc
          _≤∑ i∈range (j+1-r0),p:=sum_le_sum fun i hi=>cap _ (by have :=mem_range.mp hi;omega)
          _=_:=by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_sub (by omega),Nat.cast_succ]
      dsimp [extra,W]
      rw [if_pos J,if_neg (by omega),max_eq_right (sub_nonneg.mpr K)]
      dsimp [A,B0,S,L]
      linarith only [GV,R,R0,B]
    · simpa [extra,J] using H j hj
  have Q:=sum_le_sum HH
  rw [sum_add_distrib] at Q
  have EX:(∑ j∈range m,extra j)=((r1-r0:ℕ):ℝ)*B0:=by
    rw [show m=r1+(m-r1) by omega,sum_range_add]
    have R:(∑ j∈range (m-r1),extra (r1+j))=0:=by
      apply sum_eq_zero
      intro j hj
      dsimp [extra]
      rw [if_neg (by omega)]
    rw [R,add_zero,show r1=r0+(r1-r0) by omega,sum_range_add]
    have H0:(∑ j∈range r0,extra j)=0:=by
      apply sum_eq_zero
      intro j hj
      dsimp [extra]
      rw [if_neg (by have :=mem_range.mp hj;omega)]
    rw [H0,zero_add]
    calc
      _=∑ j∈range (r1-r0),B0:=by
        apply sum_congr rfl
        intro j hj
        dsimp [extra]
        rw [if_pos (by have :=mem_range.mp hj;omega)]
      _=_:=by rw [sum_const,nsmul_eq_mul,card_range,show r0+(r1-r0)-r0=r1-r0 by omega]
  rw [EX] at Q
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at Q
  have T:=rank_triangle_lower A p (by dsimp [A,S,L];linarith only [A0]) pp m Am
  have Z:(∑ j∈range m,W j)=∑ j∈range k,(L-∑ i∈range (j+1),f i):=by
    rw [show m=k+(m-k) by omega,sum_range_add]
    have K:(∑ j∈range k,W j)=∑ j∈range k,(L-∑ i∈range (j+1),f i):=by apply sum_congr rfl;intro j hj;dsimp [W];rw [if_pos (mem_range.mp hj)]
    have R:(∑ j∈range (m-k),W (k+j))=0:=by apply sum_eq_zero;intro j hj;dsimp [W];rw [if_neg (by omega)]
    rw [K,R,add_zero]
  rw [Z] at Q
  change _ ≤ (m:ℝ)-A^2/(2*p)+A/2+_
  dsimp [B0] at Q
  linarith only [T,Q]

#print axioms rank_prefix_deficit_amplified
end
end HeterogeneousSure
end OrderValue
