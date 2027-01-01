import MathProofs.DecisionDispatchFourthMoment
import MathProofs.DecisionDispatchMomentLattice
namespace DecisionDispatch
open Finset
noncomputable section
/-- Exact four-atom construction: a prescribed tail mass and three residual
nodes. The residual moments are solved by quadratic interpolation rather
than by approximate matching. -/
theorem four_atom_residual_law (n a b c t e m v w:ℝ) (ne:0<n) (ep:0≤e) (el:e<1)
    (ab:a^2/n<b^2/n) (bc:b^2/n<c^2/n)
    (mdef:(1-e)*m+e*(t^2/n)=1)
    (vdef:(1-e)*v+e*(t^2/n)^2=w/n^2)
    (pa:0≤residualWeight (a^2/n) (b^2/n) (c^2/n) m v)
    (pb:0≤residualWeight (b^2/n) (a^2/n) (c^2/n) m v)
    (pc:0≤residualWeight (c^2/n) (a^2/n) (b^2/n) m v):
    ∃ p:Fin 4→ℝ,(∀ i,0≤p i)∧(∑ i,p i=1)∧p 3=e∧
      (∑ i,p i*(![a,b,c,t] i)^2)=n∧
      (∑ i,p i*(![a,b,c,t] i)^4)=w:=by
  let A:=residualWeight (a^2/n) (b^2/n) (c^2/n) m v
  let B:=residualWeight (b^2/n) (a^2/n) (c^2/n) m v
  let C:=residualWeight (c^2/n) (a^2/n) (b^2/n) m v
  obtain ⟨H0,H1,H2⟩:=residual_three_node (a^2/n) (b^2/n) (c^2/n) m v ab bc
  change A+B+C=1 at H0
  change A*(a^2/n)+B*(b^2/n)+C*(c^2/n)=m at H1
  change A*(a^2/n)^2+B*(b^2/n)^2+C*(c^2/n)^2=v at H2
  let p:Fin 4→ℝ:=![(1-e)*A,(1-e)*B,(1-e)*C,e]
  refine ⟨p,?_,?_,rfl,?_,?_⟩
  · intro i;fin_cases i <;> simp [p] <;> first | exact ep | exact mul_nonneg (by linarith) pa | exact mul_nonneg (by linarith) pb | exact mul_nonneg (by linarith) pc
  · rw [Fin.sum_univ_four];simp [p];linear_combination (1-e)*H0
  · rw [Fin.sum_univ_four];simp [p]
    field_simp at H1 mdef
    linear_combination (1-e)*H1+mdef
  · rw [Fin.sum_univ_four];simp [p]
    field_simp at H2 vdef
    linear_combination (1-e)*H2+vdef
/-- Any choice of admissible parity-grid nodes with positive interpolation
weights realizes the prescribed four-atom law in the actual decision model,
for either four- or five-wise uniform marginals. -/
theorem four_atom_operational_attainment {J:Type} [Fintype J] [DecidableEq J]
    (k:ℕ) (hk:4 ≤ k) (hku:k ≤ 5) (hn:0 < Fintype.card J)
    (a b c t e m v r d:ℝ) (ep:0 ≤ e) (el:e < 1)
    (ab:a^2/(Fintype.card J:ℝ) < b^2/(Fintype.card J:ℝ))
    (bc:b^2/(Fintype.card J:ℝ) < c^2/(Fintype.card J:ℝ))
    (mdef:(1-e)*m+e*(t^2/(Fintype.card J:ℝ))=1)
    (vdef:(1-e)*v+e*(t^2/(Fintype.card J:ℝ))^2=
      ((Fintype.card J:ℝ)^2+4*(Nat.choose (Fintype.card J) 2:ℝ))/(Fintype.card J:ℝ)^2)
    (pa:0 ≤ residualWeight (a^2/(Fintype.card J:ℝ)) (b^2/(Fintype.card J:ℝ)) (c^2/(Fintype.card J:ℝ)) m v)
    (pb:0 ≤ residualWeight (b^2/(Fintype.card J:ℝ)) (a^2/(Fintype.card J:ℝ)) (c^2/(Fintype.card J:ℝ)) m v)
    (pc:0 ≤ residualWeight (c^2/(Fintype.card J:ℝ)) (a^2/(Fintype.card J:ℝ)) (b^2/(Fintype.card J:ℝ)) m v)
    (grid:∀ i:Fin 4,∃ j:ℕ,j ≤ Fintype.card J ∧ (![a,b,c,t] i) = |(Fintype.card J:ℝ)-2*(j:ℝ)|)
    (mass:d+(Fintype.card J:ℝ)*r=1):
    ∃ p:Fin 4→ℝ,(∀ i,0 ≤ p i)∧(∑ i,p i=1)∧p 3=e∧
      ∃ (ν:Fin 4×(Equiv.Perm J)×Bool→ℝ) (G:Fin 4×(Equiv.Perm J)×Bool→J→Bool),
      (∀ w,0 ≤ ν w)∧(∑ w,ν w=1)∧marginalUniform ν G k∧
      ∃ enc dec,dispatchSuccess ν (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) G enc dec=
        (1+∑ i,p i*sliceScore (Fintype.card J:ℝ) r d (![a,b,c,t] i))/2:=by
  obtain ⟨p,pn,ps,pe,p2,p4⟩:=four_atom_residual_law (Fintype.card J:ℝ) a b c t e m v _
    (by exact_mod_cast hn) ep el ab bc mdef vdef pa pb pc
  refine ⟨p,pn,ps,pe,?_⟩
  apply attain_magnitude_moments p (![a,b,c,t]) k pn ps grid ?_ (by omega) hn r d mass
  intro z hz ev
  have H:z=0 ∨ z=2 ∨ z=4:=by obtain ⟨j,hj⟩:=ev;omega
  rcases H with h|h|h
  · subst z;unfold iidMagnitudeMoment;simp [ps,uniform_facts_sum]
  · subst z;rw [iid_magnitude_second];exact p2
  · subst z;rw [iid_magnitude_fourth];exact p4
#print axioms four_atom_operational_attainment
#print axioms four_atom_residual_law
end
end DecisionDispatch
