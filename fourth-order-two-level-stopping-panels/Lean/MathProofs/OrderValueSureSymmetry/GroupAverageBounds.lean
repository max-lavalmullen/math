import MathProofs.OrderValueSureSymmetry.GroupClosedForm
import MathProofs.OrderValueSureSymmetry.MissCount
import MathProofs.OrderValueActiveCounts.AverageActiveRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α]

theorem subsetAvg_mono (U:Finset α)(r:ℕ)(f g:Finset α→ℝ)
    (h:∀ T∈U.powersetCard r,f T≤g T):subsetAvg U r f≤subsetAvg U r g:=by
  unfold subsetAvg
  exact div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem subsetAvg_congr (U:Finset α)(r:ℕ)(f g:Finset α→ℝ)
    (h:∀ T∈U.powersetCard r,f T=g T):subsetAvg U r f=subsetAvg U r g:=by
  unfold subsetAvg
  rw [sum_congr rfl h]

theorem subsetAvg_const (U:Finset α)(r:ℕ)(hr:r≤U.card)(x:ℝ):
    subsetAvg U r (fun _=>x)=x:=by
  unfold subsetAvg
  rw [sum_const,nsmul_eq_mul,card_powersetCard]
  have C:0<(U.card.choose r:ℝ):=by exact_mod_cast Nat.choose_pos hr
  field_simp

theorem subsetAvg_add (U:Finset α)(r:ℕ)(f g:Finset α→ℝ):
    subsetAvg U r (fun T=>f T+g T)=subsetAvg U r f+subsetAvg U r g:=by
  unfold subsetAvg;rw [sum_add_distrib,add_div]

theorem subsetAvg_sub (U:Finset α)(r:ℕ)(f g:Finset α→ℝ):
    subsetAvg U r (fun T=>f T-g T)=subsetAvg U r f-subsetAvg U r g:=by
  unfold subsetAvg;rw [sum_sub_distrib,sub_div]

theorem subsetAvg_mul (U:Finset α)(r:ℕ)(x:ℝ)(f:Finset α→ℝ):
    subsetAvg U r (fun T=>x*f T)=x*subsetAvg U r f:=by
  unfold subsetAvg;rw [←mul_sum,mul_div_assoc]

theorem group_count_mean (U:Finset α)(p:α→Prop)[DecidablePred p](r:ℕ)(hr:r≤U.card)(rp:0<r):
    subsetAvg U r (fun T=>(groupCount p T:ℝ)/(r:ℝ))=(groupCount p U:ℝ)/(U.card:ℝ):=by
  have ne:U.Nonempty:=card_pos.mp (by omega)
  have E:=subsetAvg_sum U ne r hr (fun i=>if p i then (1:ℝ) else 0)
  have E1 (S:Finset α):(∑ i∈S,if p i then (1:ℝ) else 0)=(groupCount p S:ℝ):=by
    simp [←sum_filter,groupCount]
  have L:subsetAvg U r (fun T=>∑ i∈T,if p i then (1:ℝ) else 0)=
      subsetAvg U r (fun T=>(groupCount p T:ℝ)):=subsetAvg_congr U r _ _ fun T _=>E1 T
  rw [L] at E
  unfold average at E
  rw [E1] at E
  have nr:0<(r:ℝ):=by exact_mod_cast rp
  have divE:subsetAvg U r (fun T=>(groupCount p T:ℝ)/(r:ℝ))=
      (1/(r:ℝ))*subsetAvg U r (fun T=>(groupCount p T:ℝ)):=by
    rw [←subsetAvg_mul]
    apply subsetAvg_congr U r
    intro T ht
    ring
  rw [divE,E]
  field_simp

/-- A pointwise estimate, with the reciprocal count penalty when the
subset is small and the no-high-label indicator when it is large. -/
theorem group_min_small (q s r i:ℝ)(q0:0≤q)(s0:0≤s)(r0 : 0 < r)(i0 : 0 ≤ i):
    q*min 1 (s*r)-q*s*(r+1)/(i+1)-s*i/r≤
      min ((r+1)*q*s*i/(i+1)) (q-s*i/r):=by
  have pos : 0 < i + 1 :=by linarith
  apply le_min
  · have H:=mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (s*r)) q0
    have X:0≤s*i/r:=by positivity
    have Y:0≤q*s:=by positivity
    have ident:q*s*(r+1)/(i+1)+(r+1)*q*s*i/(i+1)=q*s*(r+1):=by field_simp;ring
    linarith only [H,X,Y,ident]
  · have H:=mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (s*r)) q0
    have X:0≤q*s*(r+1)/(i+1):=by positivity
    linarith only [H,X]

theorem group_min_large (q s r:ℝ)(i:ℕ)(q0:0≤q)(s0:0≤s)(r0 : 0 < r)
    (rs:2≤s*r):
    q*(if i=0 then (0:ℝ) else 1)-s*(i:ℝ)/r≤
    min ((r+1)*q*s*(i:ℝ)/((i:ℝ)+1)) (q-s*(i:ℝ)/r):=by
  by_cases iz:i=0
  · simp [iz,q0]
  · rw [if_neg iz]
    have ip:1≤(i:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero iz
    have ipos:0<(i:ℝ)+1:=by positivity
    have rhs: q≤(r+1)*q*s*(i:ℝ)/((i:ℝ)+1):=by
      apply (le_div_iff₀ ipos).mpr
      have P:0≤(s*r-2)*(i:ℝ):=mul_nonneg (by linarith) (by positivity)
      have H:0≤s*(i:ℝ):=by positivity
      have K:0≤q*((r+1)*s*(i:ℝ)-((i:ℝ)+1)):=mul_nonneg q0 (by nlinarith only [P,H,ip])
      nlinarith only [K]
    exact le_min (by linarith only [rhs,show 0≤s*(i:ℝ)/r by positivity]) (by ring_nf; rfl)

#print axioms group_count_mean
#print axioms group_min_small
#print axioms group_min_large
end
end HeterogeneousSure
end OrderValue
