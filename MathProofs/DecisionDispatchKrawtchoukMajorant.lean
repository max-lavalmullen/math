import MathProofs.DecisionDispatchKrawtchoukNorm
import MathProofs.DecisionDispatchMomentLattice
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω U:Type} [Fintype J] [DecidableEq J] [Fintype Ω] [DecidableEq Ω] [Fintype U]
/-- Operational bound from a pointwise Krawtchouk-square excess majorant.
Unlike a raw 2s-power bound its cost is exactly binomial(n,s). -/
theorem operational_level_walsh_majorant (k s:ℕ) (ks:2*s≤k) (k2:2≤k)
    (hn:0<Fintype.card J) (r d A:ℝ) (hr:0≤r) (hd:0≤d)
    (mass:d+(Fintype.card J:ℝ)*r=1)
    (major:∀ x:J→Bool,
      ((Fintype.card J:ℝ)-factMagnitude x)*max (r*factMagnitude x-d) 0/(Fintype.card J:ℝ)≤
      A*(levelWalsh s x)^2)
    (μ:Ω→ℝ) (F:Ω→J→Bool) (mn:∀ i,0≤μ i) (ms:∑ i,μ i=1)
    (M:marginalUniform μ F k) (t:U→KnownRows J Ω) (w:U→ℝ) (wn:∀ u,0≤w u) (ws:∑ u,w u=1):
    (∑ u,w u*knownRandomSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F (t u)) ≤
      (1+d+r+A*(Nat.choose (Fintype.card J) s:ℝ))/2:=by
  let B:=d+r+A*(Nat.choose (Fintype.card J) s:ℝ)
  have N:0<(Fintype.card J:ℝ):=by exact_mod_cast hn
  have H:WalshClass (lowFamily k) μ F:=⟨mn,ms,fun S hs=>
    (marginal_moment_equivalence μ F k ms).mp M S ((low_family_membership k S).mp hs).1 ((low_family_membership k S).mp hs).2⟩
  have LP(p:(J→Bool)→ℝ)(hp:WalshClass (lowFamily k) p (fun x i=>x i)):
      ∑ x,p x*factScore r d x≤B:=by
    have pm:momentsUniform p (fun x i=>x i) k :=(low_class_iff k p hp.1 hp.2.1).mp hp
    have Q:=magnitude_moment_match p (fun x i=>x i) k 2 hp.2.1 pm k2 (by decide)
    rw [iid_magnitude_second] at Q
    have Z:=level_walsh_norm p (fun x i=>x i) k s hp.2.1 pm ks
    calc
      _ ≤ ∑ x,p x*(d+r*factMagnitude x^2/(Fintype.card J:ℝ)+A*(levelWalsh s x)^2):=by
        apply sum_le_sum;intro x _
        apply mul_le_mul_of_nonneg_left _ (hp.1 x)
        unfold factScore
        rw [slice_excess _ _ _ _ N hr hd (fact_magnitude_bounds x).1 (fact_magnitude_bounds x).2 mass]
        exact add_le_add_left (major x) _
      _ = B:=by
        have E(x:J→Bool):p x*(d+r*factMagnitude x^2/(Fintype.card J:ℝ)+A*(levelWalsh s x)^2)=
          p x*d+(r/(Fintype.card J:ℝ))*(p x*factMagnitude x^2)+A*(p x*(levelWalsh s x)^2):=by ring
        simp_rw [E,sum_add_distrib,←sum_mul,←mul_sum,hp.2.1,Q,Z,one_mul,div_mul_cancel₀ _ N.ne']
        rfl
  have V:=dispatch_moment_random_upper (lowFamily k) (low_family_singletons k (by omega)) r d B hn mass μ F H LP t w wn ws
  unfold B at V
  linarith
#print axioms operational_level_walsh_majorant
end
end DecisionDispatch
