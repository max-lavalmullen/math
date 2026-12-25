import MathProofs.OrderValueActiveSecondOrder.FourthOrderLayerRepresentation
import MathProofs.OrderValueSureSymmetry.GroupGapSum
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- A sharp trapezoid lower bound, including the endpoint half-weight,
for a finite decreasing triangular positive part. -/
theorem rank_triangle_lower (A p:ℝ)(A0:0 ≤ A)(pp:0<p)(m:ℕ)(hm:A ≤ p*m):
    A^2/(2*p)-A/2 ≤ ∑ j∈range m,max 0 (A-p*((j:ℝ)+1)):=by
  let k:ℕ:=⌊A/p⌋₊
  have K:(k:ℝ) ≤ A/p:=Nat.floor_le (by positivity)
  have K2:A/p<(k:ℝ)+1:=Nat.lt_floor_add_one _
  have KL:p*(k:ℝ) ≤ A:=by have J:=(le_div_iff₀ pp).mp K;linarith
  have KU:A ≤ p*((k:ℝ)+1):=by have J:=(div_lt_iff₀ pp).mp K2;linarith
  have km:k ≤ m:=by
    have I:(k:ℝ) ≤ m:=(mul_le_mul_left pp).mp (KL.trans hm)
    exact_mod_cast I
  have J:(∑ j∈range k,max 0 (A-p*((j:ℝ)+1)))=(k:ℝ)*A-p*(k:ℝ)*((k:ℝ)+1)/2:=by
    calc
      _=∑ j∈range k,(A-p*((j:ℝ)+1)):=by
        apply sum_congr rfl
        intro j hj
        have H:(j:ℝ)+1 ≤ k:=by exact_mod_cast (show j+1 ≤ k by have :=mem_range.mp hj;omega)
        rw [max_eq_right (sub_nonneg.mpr (le_trans (mul_le_mul_of_nonneg_left H pp.le) KL))]
      _=_:=by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,←mul_sum,sum_succ_cast];ring
  have E: (∑ j∈range k,max 0 (A-p*((j:ℝ)+1))) ≤ ∑ j∈range m,max 0 (A-p*((j:ℝ)+1)):=sum_le_sum_of_subset_of_nonneg (range_mono km) (fun _ _ _=>le_max_left _ _)
  have H:0 ≤ (A-p*k)*(p-(A-p*k)):=mul_nonneg (sub_nonneg.mpr KL) (by linarith only [KU])
  have F:A^2/(2*p)-A/2 ≤ (k:ℝ)*A-p*(k:ℝ)*((k:ℝ)+1)/2:=by
    apply (mul_le_mul_right (show 0<2*p by positivity)).mp
    have X:(A^2/(2*p)-A/2)*(2*p)=A^2-A*p:=by field_simp [pp.ne'];ring
    rw [X]
    nlinarith only [H]
  exact F.trans (J.symm.le.trans E)

/-- Prefix deficit controls the entire hidden rank sum. The weighted
moment term is exact, with no factor-of-two loss in the crossing. -/
theorem rank_prefix_deficit_bound (a g v f:ℕ → ℝ)(p E:ℝ)(m t k:ℕ)
    (pp:0<p)(E0:0 ≤ E)(kt:k ≤ t)(tm:t ≤ m)(tp:0<t)
    (g1:∀ r:ℕ, 1 ≤ r → r ≤ m → g r ≤ 1)(gv:∀ r:ℕ, 1 ≤ r → r ≤ m → g r ≤ v r)
    (veq:∀ r:ℕ, r ≤ m → v r=∑ j∈range r,a j)(cap:∀ j:ℕ, j<t → a j ≤ p)
    (f0:∀ j:ℕ, j<k → 0 ≤ f j)
    (preB:∀ r:ℕ, r ≤ k → (∑ j∈range r,a j) ≤ p*(r:ℝ)-(∑ j∈range r,f j)+E)
    (cross:1 ≤ v t)
    (A0:0 ≤ 1+(∑ j∈range k,f j)-E):
    let S:ℝ:=(∑ j∈range k,f j)-E
    let A:=1+S
    (∑ j∈range m,g (j+1)) ≤ (m:ℝ)-A^2/(2*p)+A/2+(∑ j∈range k,((∑ i∈range k,f i)-(∑ i∈range (j+1),f i))):=by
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
  have Q:=sum_le_sum H
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at Q
  have T:=rank_triangle_lower A p (by dsimp [A,S,L];linarith only [A0]) pp m Am
  have Z:(∑ j∈range m,W j)=∑ j∈range k,(L-∑ i∈range (j+1),f i):=by
    rw [show m=k+(m-k) by omega,sum_range_add]
    have K:(∑ j∈range k,W j)=∑ j∈range k,(L-∑ i∈range (j+1),f i):=by apply sum_congr rfl;intro j hj;dsimp [W];rw [if_pos (mem_range.mp hj)]
    have R:(∑ j∈range (m-k),W (k+j))=0:=by apply sum_eq_zero;intro j hj;dsimp [W];rw [if_neg (by omega)]
    rw [K,R,add_zero]
  rw [Z] at Q
  change _ ≤ (m:ℝ)-A^2/(2*p)+A/2+_
  linarith only [T,Q]

#print axioms rank_triangle_lower
#print axioms rank_prefix_deficit_bound
end
end HeterogeneousSure
end OrderValue
