import MathProofs.DecisionDispatchEvenComplete
import MathProofs.DecisionDispatchOperationalDecay
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
/-- Exact operational phase classification for the last two incomplete marginal
orders, for every even n >= 4: high-channel insensitivity or isolated
reentrant roots below one-half. -/
theorem even_high_order_operational_phase (m k:ℕ) (r d:ℝ) (hn:Fintype.card J=2*m)
    (hm:2 ≤ m) (hk:2*m-2≤k) (hku:k < 2*m) (hr:0≤r) (hd:0≤d)
    (mass:d+(2*m:ℕ)*r=1):
    (∀ p:(J→Bool)→ℝ,(∀ x,0≤p x)→(∑ x,p x=1)→marginalUniform p (fun x i=>x i) k→
      ∀ (e:J→(J→Bool)→Bool) (dec:J→Bool→Bool),
      dispatchSuccess p (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun x i=>x i) e dec
        ≤ (1+iidSlice (J:=J) r d)/2) ↔
      1/2≤d+r ∨ ∃ L:ℕ,2≤L ∧ L < m ∧
        d+r=(((2*m:ℕ):ℝ)-2*(L:ℝ))/(2*(((2*m:ℕ):ℝ)-1-(L:ℝ))) := by
  rw [←even_top_coefficient_zero_iff m r d hn hm hr hd mass]
  have M:d+(Fintype.card J:ℝ)*r=1:=by rw [hn];exact mass
  have P:0<Fintype.card J:=by omega
  constructor
  · intro H
    obtain ⟨p,pn,ps,pm,e,dec,E⟩:=even_high_order_marginal_attained (J:=J) m k r d hn (by omega) hku M
    have D:=H p pn ps pm e dec
    rw [E] at D
    exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
  · intro Z p pn ps pm e dec
    have MM:= (marginal_moment_equivalence p (fun x i=>x i) k ps).mp pm
    have fair(i:J):∑ x,p x*bitSign (x i)=0:=by
      have H:=MM {i} (singleton_nonempty i) (by simp;omega)
      simpa [walsh] using H
    have mom(S:Finset J) (hS:S.Nonempty) (hU:S≠univ) (ev:Even S.card):
      ∑ x,p x*walsh S x=0:=by
      have B:S.card<Fintype.card J:=by simpa using card_lt_card (ssubset_univ_iff.mpr hU)
      obtain ⟨j,E⟩:=ev
      exact MM S hS (by omega)
    have U:=high_order_dispatch_upper p (fun x i=>x i) r d P M pn ps fair mom e dec
    rwa [Z,abs_zero,add_zero] at U
#print axioms even_high_order_operational_phase
end
end DecisionDispatch
