import MathProofs.DecisionDispatchBiasedOption
import MathProofs.DecisionDispatchBiasedEventualUpper
import MathProofs.DecisionDispatchBiasedRealization
import MathProofs.DecisionDispatchBiasedEvenRealization
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
/-- Every distribution with the specified finite marginals is subject to
the same asymptotic full-information option value upper bound. -/
theorem biased_option_uniform_upper (p a:ℝ) (hp:0<p) (hp1:p<1) (ha:0<a) (s:ℕ)
    (odd:Bool) (y:ℝ) (hy:0<biasedOptionRatio p a (s+1) odd y)
    (maximal:∀ t∈Set.Icc a (1-p),biasedOptionRatio p a (s+1) odd t≤biasedOptionRatio p a (s+1) odd y)
    (ε:ℝ) (he:0<ε):
    ∀ᶠ n:ℕ in atTop,∀ (Ω:Type) [Fintype Ω] (μ:Ω→ℝ) (F:Ω→Fin n→Bool)
      (mn:∀ ω,0≤μ ω) (ms:∑ ω,μ ω=1)
      (M:biasedMarginal p μ F (2*(s+1)+(if odd then 1 else 0))),
      (n:ℝ)^(s+1)*(∑ ω,μ ω*biasedOption a (centeredFraction p (F ω)))≤
        biasedOptionRatio p a (s+1) odd y*((s+1).factorial:ℝ)*(p*(1-p))^(s+1)+ε:=by
  let C:=biasedOptionRatio p a (s+1) odd y
  let D:=if odd then C/p else 0
  have H:=biased_option_affine_majorant p a (s+1) odd C hp ha hy.le maximal
  exact biased_affine_eventual_upper p hp hp1 s _ odd le_rfl (biasedOption a) a C D ε ha he
    (fun h=>by simp [D,h]) (fun t l u=>(H t l u).1) (biased_option_localized a ha)
    (fun t l u _=>(H t l u).2)
/-- Any strict fraction of the optimal macroscopic option value is approachable
under exact odd-order marginal constraints, using genuine Bernoulli facts. -/
theorem biased_odd_option_lower (p a y:ℝ) (hp:0<p) (hp1:p<1) (ha:0<a)
    (hy:a≤y) (hy1:y≤1-p) (s:ℕ) (hs:0<s) (r:ℝ) (hr:0<r) (hr1:r<1)
    (ε:ℝ) (he:0<ε):
    ∀ᶠ n:ℕ in atTop,
      ∃ (μ:(SignedCenter s⊕Bool)×Equiv.Perm (Fin n)→ℝ)
        (F:((SignedCenter s⊕Bool)×Equiv.Perm (Fin n))→Fin n→Bool),
      (∀ ω,0≤μ ω)∧(∑ ω,μ ω=1)∧biasedMarginal p μ F (2*s+1)∧
        r*((s.factorial:ℝ)*(p*(1-p))^s)*biasedOptionRatio p a s true y-ε≤
          (n:ℝ)^s*(∑ ω,μ ω*biasedOption a (centeredFraction p (F ω))):=by
  let B:ℝ:=(s.factorial:ℝ)*(p*(1-p))^s
  have BP:0<B:=by unfold B;exact mul_pos (by positivity) (pow_pos (mul_pos hp (sub_pos.mpr hp1)) _)
  obtain ⟨w,t,wn,lo,up,eq,bal,val⟩:=biased_odd_option_atoms p a y (r*B) s hp ha hy (mul_pos hr BP)
  have H:∀ i,t i≤1-p:=fun i=>(up i).trans (max_le hy1 (by linarith))
  have bpos:0<∑ i,w i*(t i)^(2*s):=by rw [eq];positivity
  have blt:∑ i,w i*(t i)^(2*s)<B:=by rw [eq];nlinarith
  obtain ⟨α,A,T⟩:=biased_odd_operational_realization p hp hp1 s hs w t wn lo H bal bpos blt
  have L:=T (biasedOption a) a (biased_option_continuous a) ha (biased_option_localized a ha)
  have Z: r*B*biasedOptionRatio p a s true y-ε<∑ i,w i*biasedOption a (t i):=by rw [val];linarith
  have E:= (tendsto_const_nhds (x:=r*B*biasedOptionRatio p a s true y-ε)).eventually_lt L Z
  filter_upwards [A,E] with n h e
  exact ⟨biasedOrbitMass (J:=Fin n) (biasedSignedWeights s α w n),biasedOrbitFact (biasedSignedFacts p s t n),h.1,h.2.1,h.2.2,e.le⟩
theorem biased_even_option_lower (p a y:ℝ) (hp:0<p) (hp1:p<1) (ha:0<a)
    (hy:a≤y) (hy1:y≤1-p) (s:ℕ) (hs:0<s) (r:ℝ) (hr:0<r) (hr1:r<1)
    (ε:ℝ) (he:0<ε):
    ∀ᶠ n:ℕ in atTop,
      ∃ (μ:(SignedCenter s⊕Unit)×Equiv.Perm (Fin n)→ℝ)
        (F:((SignedCenter s⊕Unit)×Equiv.Perm (Fin n))→Fin n→Bool),
      (∀ ω,0≤μ ω)∧(∑ ω,μ ω=1)∧biasedMarginal p μ F (2*s)∧
        r*((s.factorial:ℝ)*(p*(1-p))^s)*biasedOptionRatio p a s false y-ε≤
          (n:ℝ)^s*(∑ ω,μ ω*biasedOption a (centeredFraction p (F ω))):=by
  let B:ℝ:=(s.factorial:ℝ)*(p*(1-p))^s
  have BP:0<B:=by unfold B;exact mul_pos (by positivity) (pow_pos (mul_pos hp (sub_pos.mpr hp1)) _)
  obtain ⟨w,t,wn,eqt,eq,val⟩:=biased_even_option_atom p a y (r*B) s ha hy (mul_pos hr BP)
  have lo:∀ i,-p≤t i:=fun i=>by rw [eqt];linarith
  have H:∀ i,t i≤1-p:=fun i=>by rw [eqt];exact hy1
  have bpos:0<∑ i,w i*(t i)^(2*s):=by rw [eq];positivity
  have blt:∑ i,w i*(t i)^(2*s)<B:=by rw [eq];nlinarith
  obtain ⟨α,A,T⟩:=biased_even_operational_realization p hp hp1 s hs w t wn lo H bpos blt
  have L:=T (biasedOption a) a (biased_option_continuous a) ha (biased_option_localized a ha)
  have Z:r*B*biasedOptionRatio p a s false y-ε<∑ i,w i*biasedOption a (t i):=by rw [val];linarith
  have E:=(tendsto_const_nhds (x:=r*B*biasedOptionRatio p a s false y-ε)).eventually_lt L Z
  filter_upwards [A,E] with n h e
  exact ⟨biasedOrbitMass (J:=Fin n) (biasedSignedWeights s α w n),biasedOrbitFact (biasedSignedFacts p s t n),h.1,h.2.1,h.2.2,e.le⟩
#print axioms biased_option_uniform_upper
#print axioms biased_odd_option_lower
#print axioms biased_even_option_lower
end
end DecisionDispatch
