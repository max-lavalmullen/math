import MathProofs.DecisionDispatchMomentSynthesis
import MathProofs.DecisionDispatchMomentDecay
import MathProofs.DecisionDispatchPowerMoments
import MathProofs.DecisionDispatchEvenReadout
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω U:Type} [Fintype J] [DecidableEq J] [Fintype Ω] [DecidableEq Ω] [Fintype U]
def iidMagnitudeMoment (p:ℕ) (J:Type) [Fintype J] [DecidableEq J] :ℝ:=
    ∑ x:J→Bool,uniformFacts x*(factMagnitude x)^p
theorem iid_magnitude_second : iidMagnitudeMoment 2 J=(Fintype.card J:ℝ):=by
  have H:=signed_second uniformFacts (fun (x:J→Bool) i=>x i) (fun _=>1)
    (fun _=>Or.inl rfl) uniform_facts_pair
  simpa [iidMagnitudeMoment,factMagnitude] using H
theorem magnitude_moment_match (μ:Ω→ℝ) (F:Ω→J→Bool) (k p:ℕ)
    (ps:∑ ω,μ ω=1) (M:momentsUniform μ F k) (hp:p ≤ k) (ev:Even p):
    (∑ ω,μ ω*factMagnitude (F ω)^p)=iidMagnitudeMoment p J:=by
  unfold iidMagnitudeMoment factMagnitude
  simp_rw [ev.pow_abs]
  exact low_marginal_power_match μ F k p ps M hp
/-- Finite quantitative dependence ceiling, in the actual known-law stochastic
model with arbitrary finite hidden labels and shared randomness. -/
theorem operational_higher_moment_decay (k p:ℕ) (r d:ℝ)
    (hp:2 ≤ p) (hk:p ≤ k) (ev:Even p)
    (hn:0<Fintype.card J) (hr:0 ≤ r) (hd:0<d)
    (mass:d+(Fintype.card J:ℝ)*r=1)
    (μ:Ω→ℝ) (F:Ω→J→Bool) (mn:∀ i,0 ≤ μ i) (ms:∑ i,μ i=1)
    (M:marginalUniform μ F k)
    (t:U→KnownRows J Ω) (w:U→ℝ) (wn:∀ u,0 ≤ w u) (ws:∑ u,w u=1):
    (∑ u,w u*knownRandomSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F (t u)) ≤
      (1+d+r+(d/((p:ℝ)-1))*(r/(d*(p:ℝ)/((p:ℝ)-1)))^p*iidMagnitudeMoment p J)/2 := by
  let B:=d+r+(d/((p:ℝ)-1))*(r/(d*(p:ℝ)/((p:ℝ)-1)))^p*iidMagnitudeMoment p J
  have H:WalshClass (lowFamily k) μ F:=⟨mn,ms,fun S hs=>
    (marginal_moment_equivalence μ F k ms).mp M S ((low_family_membership k S).mp hs).1 ((low_family_membership k S).mp hs).2⟩
  have LP(q:(J→Bool)→ℝ) (hq:WalshClass (lowFamily k) q (fun x i=>x i)):
      ∑ x,q x*factScore r d x ≤ B:=by
    have mq: momentsUniform q (fun x i=>x i) k:=(low_class_iff k q hq.1 hq.2.1).mp hq
    have m2:=magnitude_moment_match q (fun x i=>x i) k 2 hq.2.1 mq (by omega) (by decide)
    rw [iid_magnitude_second] at m2
    have mp:=magnitude_moment_match q (fun x i=>x i) k p hq.2.1 mq hk ev
    have V:=higher_moment_slice_bound p (Fintype.card J:ℝ) r d hp (by exact_mod_cast hn) hr hd mass
      q factMagnitude hq.1 hq.2.1 (fun x=>(fact_magnitude_bounds x).1) (fun x=>(fact_magnitude_bounds x).2) m2
    rw [mp] at V
    exact V
  have T:=dispatch_moment_random_upper (lowFamily k) (low_family_singletons k (by omega)) r d B hn mass μ F H LP t w wn ws
  change _ ≤ (1+B)/2 at T
  unfold B at T
  linarith
#print axioms iid_magnitude_second
#print axioms magnitude_moment_match
#print axioms operational_higher_moment_decay
end
end DecisionDispatch
