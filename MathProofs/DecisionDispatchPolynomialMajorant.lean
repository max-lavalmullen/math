import MathProofs.DecisionDispatchMomentLattice
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω U:Type} [Fintype J] [DecidableEq J] [Fintype Ω] [DecidableEq Ω] [Fintype U]
/-- Any even polynomial of degree at most k which majorizes the excess
on the finite lattice gives an operational bound. In particular this
covers squared scaled Hermite polynomials when their parity allows it. -/
theorem operational_even_polynomial_majorant (k s:ℕ) (ks:2*s≤k) (k2:2≤k)
    (hn:0<Fintype.card J) (r d:ℝ) (hr:0≤r) (hd:0≤d)
    (mass:d+(Fintype.card J:ℝ)*r=1) (a:ℕ→ℝ)
    (major:∀ x:J→Bool,
      ((Fintype.card J:ℝ)-factMagnitude x)*max (r*factMagnitude x-d) 0/(Fintype.card J:ℝ)≤
      ∑ j∈range (s+1),a j*(factMagnitude x)^(2*j))
    (μ:Ω→ℝ) (F:Ω→J→Bool) (mn:∀ i,0≤μ i) (ms:∑ i,μ i=1)
    (M:marginalUniform μ F k) (t:U→KnownRows J Ω) (w:U→ℝ) (wn:∀ u,0≤w u) (ws:∑ u,w u=1):
    (∑ u,w u*knownRandomSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F (t u)) ≤
      (1+d+r+(∑ j∈range (s+1),a j*iidMagnitudeMoment (2*j) J))/2:=by
  let B:=d+r+(∑ j∈range (s+1),a j*iidMagnitudeMoment (2*j) J)
  have H:0<(Fintype.card J:ℝ):=by exact_mod_cast hn
  have T:=bound_by_magnitude_moments (U:=U) k (by omega) hn r d B mass μ F mn ms M
  have upper(p:(J→Bool)→ℝ)(pn:∀ x,0≤p x)(ps:∑ x,p x=1)
      (pm:∀ j:ℕ,j≤k→Even j→(∑ x,p x*factMagnitude x^j)=iidMagnitudeMoment j J):
      (∑ x,p x*factScore r d x)≤B:=by
    have Q:=pm 2 k2 (by decide)
    rw [iid_magnitude_second] at Q
    calc
      _ ≤ ∑ x,p x*(d+r*factMagnitude x^2/(Fintype.card J:ℝ)+
          ∑ j∈range (s+1),a j*factMagnitude x^(2*j)):=by
        apply sum_le_sum;intro x _
        apply mul_le_mul_of_nonneg_left _ (pn x)
        unfold factScore
        rw [slice_excess _ _ _ _ H hr hd (fact_magnitude_bounds x).1 (fact_magnitude_bounds x).2 mass]
        exact add_le_add_left (major x) _
      _ = B:=by
        have E(x:J→Bool):p x*(d+r*factMagnitude x^2/(Fintype.card J:ℝ)+
          ∑ j∈range (s+1),a j*factMagnitude x^(2*j))=
          p x*d+(r/(Fintype.card J:ℝ))*(p x*factMagnitude x^2)+
            ∑ j∈range (s+1),a j*(p x*factMagnitude x^(2*j)):=by
          rw [mul_add,mul_sum]
          have A:(∑ j∈range (s+1),p x*(a j*factMagnitude x^(2*j)))=
            ∑ j∈range (s+1),a j*(p x*factMagnitude x^(2*j)):=by
            apply sum_congr rfl;intro j _;ring
          rw [A];ring
        simp_rw [E,sum_add_distrib,←sum_mul,ps,one_mul,←mul_sum,Q,div_mul_cancel₀ _ H.ne']
        have W:(∑ x:J→Bool,∑ j∈range (s+1),a j*(p x*factMagnitude x^(2*j)))=
            ∑ j∈range (s+1),a j*iidMagnitudeMoment (2*j) J:=by
          rw [sum_comm]
          apply sum_congr rfl;intro j hj
          rw [←mul_sum,pm (2*j) (by have J:=mem_range.mp hj;omega) ⟨j,by omega⟩]
        rw [W]
  have V:=T upper t w wn ws
  unfold B at V
  linarith
#print axioms operational_even_polynomial_majorant
end
end DecisionDispatch
