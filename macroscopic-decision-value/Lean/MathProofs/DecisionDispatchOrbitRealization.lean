import MathProofs.DecisionDispatchOrbitMoments
import MathProofs.DecisionDispatchOperationalDecay
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
theorem orbit_odd_power_zero (μ:Ω→ℝ) (F:Ω→J→Bool) (p:ℕ) (od:Odd p):
    (∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w*(∑ i,bitSign (orbitFact F w i))^p)=0:=by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,orbitMass]
  apply sum_eq_zero;intro ω _
  apply sum_eq_zero;intro σ _
  have E:(∑ i,bitSign (orbitFact F (ω,σ,false) i))= -(∑ i,bitSign (orbitFact F (ω,σ,true) i)):=by
    rw [←sum_neg_distrib]
    apply sum_congr rfl;intro i _
    change bitSign (!(F ω (σ i)))= -bitSign (F ω (σ i))
    exact bit_sign_not _
  rw [E,od.neg_pow];ring
theorem iid_odd_power_zero (p:ℕ) (od:Odd p):
    (∑ x:J→Bool,uniformFacts x*(∑ i,bitSign (x i))^p)=0:=by
  let g:(J→Bool)→ℝ:=fun x=>uniformFacts x*(∑ i,bitSign (x i))^p
  have H:=Equiv.sum_comp walshNeg g
  have E(x:J→Bool):g (walshNeg x)= -g x:=by
    unfold g uniformFacts walshNeg
    simp only [Equiv.coe_fn_mk]
    simp_rw [bit_sign_not,sum_neg_distrib,od.neg_pow]
    ring
  simp_rw [E,sum_neg_distrib] at H
  change - (∑ x:J→Bool,g x)=∑ x:J→Bool,g x at H
  change (∑ x:J→Bool,g x)=0
  linarith
/-- Any finite magnitude distribution on the sign lattice whose even
moments match the IID model up to k is realized by a k-wise uniform law
after uniform permutation and an independent global sign. -/
theorem realize_matching_even_moments (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ)
    (mn:∀ ω,0≤μ ω) (ms:∑ ω,μ ω=1)
    (moment:∀ p:ℕ,p≤k→Even p→
      (∑ ω,μ ω*(∑ i,bitSign (F ω i))^p)=∑ x:J→Bool,uniformFacts x*(∑ i,bitSign (x i))^p):
    (∀ w:Ω×(Equiv.Perm J)×Bool,0≤orbitMass (J:=J) μ w) ∧
    (∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w)=1 ∧
    marginalUniform (orbitMass μ) (orbitFact F) k:=by
  have ps:=orbit_mass_sum (J:=J) μ ms
  refine ⟨fun w=>div_nonneg (mn w.1) (by positivity),ps,?_⟩
  apply (marginal_moment_equivalence (orbitMass μ) (orbitFact F) k ps).mpr
  apply exchangeable_power_converse (orbitMass μ) (orbitFact F) k ps (orbit_walsh_invariance μ F)
  intro p hp
  rcases Nat.even_or_odd p with ev|od
  · rw [orbit_even_power_preserved μ F p ev,moment p hp ev]
  · rw [orbit_odd_power_zero μ F p od,iid_odd_power_zero p od]
#print axioms orbit_odd_power_zero
#print axioms iid_odd_power_zero
#print axioms realize_matching_even_moments
end
end DecisionDispatch
