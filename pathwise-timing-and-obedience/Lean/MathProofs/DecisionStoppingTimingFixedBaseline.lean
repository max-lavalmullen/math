import MathProofs.DecisionStoppingTimingHorizonVector
namespace DecisionStoppingTiming.Horizon
open Finset
noncomputable section

def fixedBaselineBound (d:ℕ→ℝ) (b:ℝ) (n:ℕ):ℝ:=
  ∑ k ∈ range n,max 0 (1-d (k+1))*(min (d (k+1)) (1-b)-min (d k) (1-b))

theorem fixed_baseline_cost_vector_upper (n:ℕ) (h p d:ℕ→ℝ) (b:ℝ)
    (H:∀ k,0≤h k ∧ h k≤p k) (D:∀ k,0≤d k) (D0:d 0=0)
    (DM:∀ k,d k≤d (k+1)) (B:∀ k,partialMass h k≤b+d k) (Hcap:∀ k,partialMass h k≤1) (BC:0≤b ∧ b≤1):
    partialMass h n-(∑ k ∈ range (n+1),d k*p k)-b≤fixedBaselineBound d b n:=by
  let G:=premiumMass h b
  let a:ℕ→ℝ:=fun k=>max 0 (1-d k)
  have G0:G 0=0:=by
    unfold G premiumMass
    rw [max_eq_left]
    have Q:=B 0
    linarith only [Q,D0]
  let C:=fun k=>min (d k) (1-b)
  have C0:C 0=0:=by unfold C;rw [D0,min_eq_left (by linarith [BC.2])]
  have GD (k:ℕ):G k≤C k:=le_min (max_le (D k) (by linarith [B k]))
    (max_le (by linarith [BC.2]) (by linarith [Hcap k]))
  have EN (k:ℕ):0 ≤ increment h b k ∧ increment h b k≤p (k+1):=by
    have L:=H (k+1)
    have Q:=increment_bounds h b k L.1
    exact ⟨Q.1,Q.2.trans L.2⟩
  have Cost:(∑ k ∈ range (n+1),d k*p k)≥∑ k ∈ range n,d (k+1)*increment h b k:=by
    rw [sum_range_succ']
    simp only [D0,zero_mul,add_zero]
    exact sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (EN k).2 (D _)
  have T:(∑ k ∈ range n,increment h b k)=G n:=by
    rw [show (∑ k ∈ range n,increment h b k)=G n-G 0 from telescope_increment h b n,G0,sub_zero]
  have E:(∑ k ∈ range n,(1-d (k+1))*increment h b k)=G n-(∑ k ∈ range n,d (k+1)*increment h b k):=by
    simp_rw [sub_mul,one_mul,sum_sub_distrib,T]
  have AA:∀ k,a (k+1)≤a k:=fun k=>max_le_max_left _ (by linarith [DM k])
  have AB:∀ k,0≤a k:=fun k=>le_max_left _ _
  have W: (∑ k ∈ range n,(1-d (k+1))*increment h b k)≤
      ∑ k ∈ range n,a (k+1)*increment h b k:=sum_le_sum fun k _=>
        mul_le_mul_of_nonneg_right (le_max_right _ _) (EN k).1
  have Z:=abel_dominance G C a G0 C0 GD AA AB n
  have L:0≤a n*(C n-G n):=mul_nonneg (AB _) (sub_nonneg.mpr (GD _))
  have R:partialMass h n-b≤G n:=le_max_right _ _
  unfold fixedBaselineBound
  change _ ≤ ∑ k ∈ range n,a (k+1)*(C (k+1)-C k)
  change (∑ k ∈ range n,a (k+1)*increment h b k)+_≤_ at Z
  linarith only [Cost,E,W,Z,L,R]

#print axioms fixed_baseline_cost_vector_upper
end
end DecisionStoppingTiming.Horizon
