import MathProofs.DecisionDispatchBiasedOrbit
namespace DecisionDispatch
open Finset
noncomputable section
variable {Ω:Type} [Fintype Ω]
theorem biased_orbit_marginal_of_power_match (p:ℝ) (n k:ℕ)
    (μ:Ω→ℝ) (F:Ω→Fin n→Bool)
    (powers:∀ j:ℕ,j≤k→(∑ ω,μ ω*(centeredSum p (F ω))^j)=
      ∑ x:Fin n→Bool,biasedIIDMass p x*(centeredSum p x)^j):
    (∑ w:Ω×Equiv.Perm (Fin n),biasedOrbitMass μ w=1) ∧
    biasedMarginal p (biasedOrbitMass (J:=Fin n) μ) (biasedOrbitFact F) k:=by
  let ν:=biasedOrbitMass (J:=Fin n) μ
  let G:=biasedOrbitFact F
  have P:∀ j:ℕ,j≤k→(∑ w,ν w*(centeredSum p (G w))^j)=
      ∑ x:Fin n→Bool,biasedIIDMass p x*(centeredSum p x)^j:=by
    intro j hj
    rw [show (∑ w,ν w*(centeredSum p (G w))^j)=_ from
      biased_orbit_payoff p μ F (fun z=>z^j)]
    exact powers j hj
  have mass:∑ w,ν w=1:=by
    simpa [biased_iid_mass_sum] using P 0 (Nat.zero_le k)
  refine ⟨mass,biased_moments_imply_marginal p ν G k mass ?_⟩
  intro S hS hk
  let j:=S.card
  have hj:0<j:=card_pos.mpr hS
  have hjn:j≤n:=by simpa [j] using (card_le_univ S)
  have E:=biased_polynomial_expect_match p ν G k P (biasedPoly p n j)
      ((biased_poly_natDegree p n j).trans hk)
  simp_rw [biased_poly_eval p j _ hjn] at E
  have H: (∑ x:Fin n→Bool,biasedIIDMass p x*centeredMonic p j x)=0:=by
    unfold centeredMonic centeredLevel
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero;intro T hT
    have t:T.card=j:=(mem_powersetCard.mp hT).2
    have hn:T.Nonempty:=card_pos.mp (by rw [t];exact hj)
    calc
      _=(j.factorial:ℝ)*(∑ x:Fin n→Bool,biasedIIDMass p x*centeredProduct p T x):=by
        rw [mul_sum];apply sum_congr rfl;intro x _;ring
      _=0:=by rw [biased_iid_centered_moment p T hn,mul_zero]
  rw [H] at E
  unfold centeredMonic centeredLevel at E
  simp_rw [mul_sum] at E
  rw [sum_comm] at E
  have identity(T:Finset (Fin n)) (ht:T∈(univ:Finset (Fin n)).powersetCard j):
      (∑ w,ν w*((j.factorial:ℝ)*centeredProduct p T (G w)))=
        (j.factorial:ℝ)*(∑ w,ν w*centeredProduct p S (G w)):=by
    have eq:T.card=S.card:=(mem_powersetCard.mp ht).2
    calc
      _=(j.factorial:ℝ)*(∑ w,ν w*centeredProduct p T (G w)):=by
        rw [mul_sum];apply sum_congr rfl;intro w _;ring
      _=_:=by rw [biased_orbit_invariance p μ F T S eq]
  rw [sum_congr rfl identity,sum_const,nsmul_eq_mul] at E
  have C:0<((univ:Finset (Fin n)).powersetCard j).card:=
    card_pos.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have Cr:0<(((univ:Finset (Fin n)).powersetCard j).card:ℝ):=by exact_mod_cast C
  have J:0<(j.factorial:ℝ):=by positivity
  exact (mul_eq_zero.mp ((mul_eq_zero.mp E).resolve_left Cr.ne')).resolve_left J.ne'
theorem biased_orbit_mass_nonneg {n:ℕ} (μ:Ω→ℝ) (h:∀ ω,0≤μ ω)
    (w:Ω×Equiv.Perm (Fin n)):0≤biasedOrbitMass μ w:=by
  unfold biasedOrbitMass; exact div_nonneg (h w.1) (by positivity)
#print axioms biased_orbit_marginal_of_power_match
#print axioms biased_orbit_mass_nonneg
end
end DecisionDispatch
