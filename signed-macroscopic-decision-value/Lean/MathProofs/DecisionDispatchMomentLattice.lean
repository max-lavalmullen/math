import MathProofs.DecisionDispatchOrbitRealization
import MathProofs.DecisionDispatchMagnitudeGrid
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω] [DecidableEq Ω]
/-- Every finite law of magnitudes on the parity lattice with the requisite
even moments is realized by a valid k-wise uniform law and a deterministic
one-bit protocol. No exchangeability assumption on feasible originals
is needed. -/
theorem attain_magnitude_moments (μ:Ω→ℝ) (K:Ω→ℝ) (k:ℕ)
    (mn:∀ ω,0≤μ ω) (ms:∑ ω,μ ω=1)
    (grid:∀ ω,∃ j:ℕ,j≤Fintype.card J∧K ω=|(Fintype.card J:ℝ)-2*(j:ℝ)|)
    (moment:∀ p:ℕ,p≤k→Even p→(∑ ω,μ ω*(K ω)^p)=iidMagnitudeMoment p J)
    (kpos:1≤k) (hn:0<Fintype.card J) (r d:ℝ)
    (mass:d+(Fintype.card J:ℝ)*r=1):
    ∃ (ν:Ω×(Equiv.Perm J)×Bool→ℝ) (G:Ω×(Equiv.Perm J)×Bool→J→Bool),
      (∀ w,0≤ν w)∧(∑ w,ν w=1)∧marginalUniform ν G k∧
      ∃ e dec,dispatchSuccess ν (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) G e dec=
        (1+(∑ ω,μ ω*sliceScore (Fintype.card J:ℝ) r d (K ω)))/2:= by
  classical
  have H(ω:Ω):∃ x:J→Bool,factMagnitude x=K ω:=(fact_magnitude_lattice (J:=J) (K ω)).mpr (grid ω)
  choose F hF using H
  have M(p:ℕ)(hp:p≤k)(ev:Even p):
      (∑ ω,μ ω*(∑ i,bitSign (F ω i))^p)=∑ x:J→Bool,uniformFacts x*(∑ i,bitSign (x i))^p:=by
    have A:=moment p hp ev
    simp_rw [←hF] at A
    unfold iidMagnitudeMoment factMagnitude at A
    simp_rw [ev.pow_abs] at A
    exact A
  obtain ⟨pn,ps,mu⟩:=realize_matching_even_moments μ F k mn ms M
  let s:J→ℝ:=fun _=>1
  have hs:∀ i,s i=1∨s i= -1:=fun _=>Or.inl rfl
  have fair:∀ i,∑ w,orbitMass μ w*bitSign (orbitFact F w i)=0:=by
    exact orbit_sign_fair μ F
  refine ⟨orbitMass μ,orbitFact F,pn,ps,mu,
      bestEncoder (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (orbitFact F) s,signDecoder s,?_⟩
  rw [dispatch_success_corr _ _ _ _ _ _ ps (uniform_query_normalized hn) (symmetric_query_normalized r d mass),
      sign_formula_attained _ _ _ _ s hs fair,symmetric_envelope_slice _ _ s hs r d hn]
  simp only [s,one_mul]
  change (1+(∑ w,orbitMass μ w*factScore r d (orbitFact F w)))/2=_
  rw [orbit_score_preserved μ F r d]
  simp [factScore,hF]
/-- Conversely any universal upper bound on the scalar moment problem bounds
the full stochastic known-law model. -/
theorem bound_by_magnitude_moments {U:Type} [Fintype U]
    (k:ℕ) (kpos:1≤k) (hn:0<Fintype.card J) (r d B:ℝ)
    (mass:d+(Fintype.card J:ℝ)*r=1)
    (μ:Ω→ℝ) (F:Ω→J→Bool) (mn:∀ i,0≤μ i) (ms:∑ i,μ i=1)
    (M:marginalUniform μ F k)
    (upper:∀ (p:(J→Bool)→ℝ), (∀ x,0≤p x)→(∑ x,p x=1)→
      (∀ a:ℕ,a≤k→Even a→(∑ x,p x*factMagnitude x^a)=iidMagnitudeMoment a J)→
      (∑ x,p x*factScore r d x)≤B)
    (t:U→KnownRows J Ω) (w:U→ℝ) (wn:∀ u,0≤w u) (ws:∑ u,w u=1):
    (∑ u,w u*knownRandomSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F (t u))≤(1+B)/2:=by
  have H:WalshClass (lowFamily k) μ F:=⟨mn,ms,fun S hs=>
    (marginal_moment_equivalence μ F k ms).mp M S ((low_family_membership k S).mp hs).1 ((low_family_membership k S).mp hs).2⟩
  apply dispatch_moment_random_upper (lowFamily k) (low_family_singletons k kpos) r d B hn mass μ F H ?_ t w wn ws
  · intro p hp
    apply upper p hp.1 hp.2.1
    intro a ha ev
    exact magnitude_moment_match p (fun x i=>x i) k a hp.2.1 ((low_class_iff k p hp.1 hp.2.1).mp hp) ha ev
#print axioms attain_magnitude_moments
#print axioms bound_by_magnitude_moments
end
end DecisionDispatch
