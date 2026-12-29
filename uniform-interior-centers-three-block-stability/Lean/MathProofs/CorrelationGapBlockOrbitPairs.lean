import MathProofs.CorrelationGapBlockOrbit
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000

theorem swap_two_points {l:ℕ}(a b c d:Fin l)(ab:a≠b)(cd:c≠d):
    ∃σ:Equiv.Perm (Fin l),σ a=c ∧ σ b=d:=by
  let e:=Equiv.swap a c
  have E:e a=c:=Equiv.swap_apply_left a c
  have H:e b≠c:=by
    intro eq
    exact ab (e.injective (E.trans eq.symm))
  let f:=Equiv.swap (e b) d
  refine ⟨e.trans f,?_,?_⟩
  · rw [Equiv.trans_apply,E]
    exact Equiv.swap_apply_of_ne_of_ne H.symm cd
  · exact Equiv.swap_apply_left (e b) d

theorem orbit_pair_same {m l:ℕ}(S:Bundle (Ground m l))(i:Fin m)
    (a b c d:Fin l)(ab:a≠b)(cd:c≠d):
    pairMoment (orbitLaw S) (i,a) (i,b)=pairMoment (orbitLaw S) (i,c) (i,d):=by
  obtain ⟨σ,A,B⟩:=swap_two_points a b c d ab cd
  let τ:Relabel m l:=fun _=>σ
  have H:=orbit_invariant_expect S τ (fun T=>bit (T (i,a)&&T (i,b)))
  simpa [pairMoment,relabel,τ,A,B] using H.symm

theorem orbit_pair_cross_same {m l:ℕ}(S:Bundle (Ground m l))(i j:Fin m)(ij:i≠j)
    (a b c d:Fin l):
    pairMoment (orbitLaw S) (i,a) (j,b)=pairMoment (orbitLaw S) (i,c) (j,d):=by
  let τ:Relabel m l:=fun k=>if k=i then Equiv.swap a c else Equiv.swap b d
  have H:=orbit_invariant_expect S τ (fun T=>bit (T (i,a)&&T (j,b)))
  simpa [pairMoment,relabel,τ,ij.symm] using H.symm

theorem occupancy_mul_sum {m l:ℕ}(S:Bundle (Ground m l))(i j:Fin m):
    occupancy S i*occupancy S j=(1/(l:ℝ)^2)*
      ∑ a:Fin l,∑ b:Fin l,bit (S (i,a))*bit (S (j,b)):=by
  unfold occupancy
  have E:(∑ a:Fin l,bit (S (i,a)))*(∑ b:Fin l,bit (S (j,b)))=
      ∑ a:Fin l,∑ b:Fin l,bit (S (i,a))*bit (S (j,b)):=by
    rw [sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
  rw [div_mul_div_comm,E]
  ring

theorem orbit_expect_occ_mul {m l:ℕ}(S:Bundle (Ground m l))(i j:Fin m):
    expect (orbitLaw S) (fun T=>occupancy T i*occupancy T j)=
    occupancy S i*occupancy S j:=
  orbit_expect_const S _ (fun σ=>by simp_rw [occupancy_relabel])

theorem orbit_pair_cross {m l:ℕ}(hl:0<l)(S:Bundle (Ground m l))(i j:Fin m)(ij:i≠j)(a b:Fin l):
    pairMoment (orbitLaw S) (i,a) (j,b)=occupancy S i*occupancy S j:=by
  have H:=orbit_expect_occ_mul S i j
  rw [show (fun T:Bundle (Ground m l)=>occupancy T i*occupancy T j)=
      (fun T=>(1/(l:ℝ)^2)*∑ c:Fin l,∑ d:Fin l,bit (T (i,c))*bit (T (j,d))) by
      funext T;exact occupancy_mul_sum T i j] at H
  rw [expect_fn_scale,expect_fn_sum] at H
  simp_rw [expect_fn_sum,bit_product] at H
  change (1/(l:ℝ)^2)*(∑ c:Fin l,∑ d:Fin l,pairMoment (orbitLaw S) (i,c) (j,d))=
    occupancy S i*occupancy S j at H
  rw [show (∑ c:Fin l,∑ d:Fin l,pairMoment (orbitLaw S) (i,c) (j,d))=
      ∑ c:Fin l,∑ d:Fin l,pairMoment (orbitLaw S) (i,a) (j,b) by
      apply sum_congr rfl;intro c _;apply sum_congr rfl;intro d _
      exact orbit_pair_cross_same S i j ij c d a b] at H
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at H
  have L:0<(l:ℝ):=by exact_mod_cast hl
  have F:(1/(l:ℝ)^2)*((l:ℝ)*((l:ℝ)*pairMoment (orbitLaw S) (i,a) (j,b)))=
      pairMoment (orbitLaw S) (i,a) (j,b):=by field_simp [L.ne'] <;> ring
  rw [F] at H
  exact H

theorem orbit_pair_within {m l:ℕ}(hl:1<l)(S:Bundle (Ground m l))(i:Fin m)
    (a b:Fin l)(ab:a≠b):
    pairMoment (orbitLaw S) (i,a) (i,b)=
      ((l:ℝ)*(occupancy S i)^2-occupancy S i)/((l:ℝ)-1):=by
  have H:=orbit_expect_occ_mul S i i
  rw [show (fun T:Bundle (Ground m l)=>occupancy T i*occupancy T i)=
      (fun T=>(1/(l:ℝ)^2)*∑ c:Fin l,∑ d:Fin l,bit (T (i,c))*bit (T (i,d))) by
      funext T;exact occupancy_mul_sum T i i] at H
  rw [expect_fn_scale,expect_fn_sum] at H
  simp_rw [expect_fn_sum,bit_product] at H
  change (1/(l:ℝ)^2)*(∑ c:Fin l,∑ d:Fin l,pairMoment (orbitLaw S) (i,c) (i,d))=
    occupancy S i*occupancy S i at H
  have E:∀c d:Fin l,pairMoment (orbitLaw S) (i,c) (i,d)=
      if c=d then occupancy S i else pairMoment (orbitLaw S) (i,a) (i,b):=by
    intro c d
    by_cases C:c=d
    · subst d
      rw [if_pos rfl]
      unfold pairMoment
      simp_rw [Bool.and_self]
      exact orbit_marginal (by omega) S i c
    · rw [if_neg C]
      exact orbit_pair_same S i c d a b C ab
  rw [show (∑ c:Fin l,∑ d:Fin l,pairMoment (orbitLaw S) (i,c) (i,d))=
      ∑ c:Fin l,∑ d:Fin l,((if c=d then occupancy S i-pairMoment (orbitLaw S) (i,a) (i,b) else 0)+
        pairMoment (orbitLaw S) (i,a) (i,b)) by
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro d _
      rw [E c d]
      split <;> ring] at H
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at H
  have L:1<(l:ℝ):=by exact_mod_cast hl
  have Ln:(l:ℝ)≠0:=by linarith
  apply (eq_div_iff (show (l:ℝ)-1≠0 by linarith)).2
  field_simp [Ln] at H
  -- Cancel the positive size factor explicitly.
  have K:(l:ℝ)*(pairMoment (orbitLaw S) (i,a) (i,b)*((l:ℝ)-1)-
      ((l:ℝ)*(occupancy S i)^2-occupancy S i))=0:=by
    nlinarith only [H]
  exact sub_eq_zero.mp ((mul_eq_zero.mp K).resolve_left Ln)

#print axioms orbit_pair_cross
#print axioms orbit_pair_within
end
end MathProofs.CorrelationGapBlock
