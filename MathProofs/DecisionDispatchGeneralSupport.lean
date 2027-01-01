import MathProofs.DecisionDispatchGeneralOperational
import MathProofs.DecisionDispatchTailRegionUpper
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
theorem localized_general_support_max (s:ℕ) (f:ℝ→ℝ) (fc:Continuous f) (c:ℝ)
    (hc:0<c) (hc1:c≤1) (fz:∀ t<c,f t=0):
    ∃ θ∈Set.Icc c 1,∃ C:ℝ,0≤C ∧ C=max 0 (f θ/θ^(2*s)) ∧
      (∀ t:ℝ,0≤t→t≤1→f t≤C*t^(2*s)):=by
  have hcont:ContinuousOn (fun x:ℝ=>f x/x^(2*s)) (Set.Icc c 1):=
    fc.continuousOn.div (continuous_id.pow (2*s)).continuousOn
      (fun x hx=>pow_ne_zero _ (lt_of_lt_of_le hc hx.1).ne')
  obtain ⟨θ,hθ,hmax⟩:=isCompact_Icc.exists_isMaxOn ⟨c,le_rfl,hc1⟩ hcont
  let C:=max 0 (f θ/θ^(2*s))
  refine ⟨θ,hθ,C,le_max_left _ _,rfl,?_⟩
  intro t ht ht1
  by_cases h:t<c
  · rw [fz _ h];exact mul_nonneg (le_max_left _ _) (by positivity)
  · have tp:0<t:=hc.trans_le (le_of_not_gt h)
    have E:f t/t^(2*s)≤f θ/θ^(2*s):=hmax ⟨le_of_not_gt h,ht1⟩
    exact (div_le_iff₀ (by positivity : 0<t^(2*s))).mp (E.trans (le_max_right _ _))
/-- An exact sharp asymptotic support formula for every fixed even or
adjacent odd marginal order, for arbitrary signed continuous localized
payoffs. The lower law is operational in every sufficiently large n. -/
theorem localized_general_sharp_support (s k:ℕ) (hs:0<s) (hk:2*s≤k) (hku:k≤2*s+1)
    (f:ℝ→ℝ) (fc:Continuous f) (c:ℝ)
    (hc:0<c) (hc1:c≤1) (fz:∀ t<c,f t=0):
    ∃ θ∈Set.Icc c 1,∃ C:ℝ,C=max 0 (f θ/θ^(2*s)) ∧
      ∀ ε>0,
        (∀ᶠ n:ℕ in atTop,∀ (Ω:Type) [Fintype Ω] (μ:Ω→ℝ) (F:Ω→Fin n→Bool),
          (∀ i,0≤μ i)→(∑ i,μ i=1)→marginalUniform μ F k→
          (n:ℝ)^s*(∑ i,μ i*f (factMagnitude (F i)/(n:ℝ)))≤(s.factorial:ℝ)*C+ε) ∧
        (∀ᶠ n:ℕ in atTop,
          ∃ (ν:(((Fin s⊕Fin (s+1))⊕Unit)×(Equiv.Perm (Fin n))×Bool)→ℝ)
            (G:(((Fin s⊕Fin (s+1))⊕Unit)×(Equiv.Perm (Fin n))×Bool)→Fin n→Bool),
            (∀ i,0≤ν i)∧(∑ i,ν i=1)∧marginalUniform ν G k∧
            (s.factorial:ℝ)*C-ε≤(n:ℝ)^s*(∑ i,ν i*f (factMagnitude (G i)/(n:ℝ)))):=by
  obtain ⟨θ,hθ,C,hC,eq,bound⟩:=localized_general_support_max s f fc c hc hc1 fz
  refine ⟨θ,hθ,C,eq,?_⟩
  intro ε he
  constructor
  · have H:=tail_region_eventual_upper s k hk f c C ε hc hC he (fun t ht=>(fz t ht).le) bound
    filter_upwards [H] with n hn
    intro Ω _ μ F mn ms M
    have H:=hn Ω μ F mn ms M
    linarith
  · let B:ℝ:=s.factorial
    have Bp:0<B:=by unfold B;positivity
    let δ:=min (B/2) (ε/(2*(C+1)))
    have dp:0<δ:=lt_min (by positivity) (by positivity)
    have dB:δ≤B/2:=min_le_left _ _
    let t:=if 0<C then θ else c/2
    have tp:0<t:=by unfold t;split_ifs <;> linarith [hθ.1]
    have t1:t≤1:=by unfold t;split_ifs <;> linarith [hθ.2]
    let w:ℝ:=(B-δ)/t^(2*s)
    have wp:0<w:=div_pos (by linarith) (by positivity)
    have budget:w*t^(2*s)=B-δ:=div_mul_cancel₀ _ (pow_ne_zero _ tp.ne')
    have dC:δ*C≤ε/2:=by
      have H:=min_le_right (B/2) (ε/(2*(C+1)))
      have E:=mul_le_mul_of_nonneg_right H (show 0≤C+1 by linarith)
      have Q:ε/(2*(C+1))*(C+1)=ε/2:=by field_simp;ring
      rw [Q] at E
      nlinarith
    have wtarget:B*C-ε/2≤w*f t:=by
      by_cases P:0<C
      · have E:t=θ:=by simp [t,P]
        have rp:0<f θ/θ^(2*s):=by
          by_contra! h0
          rw [eq,max_eq_left h0] at P
          linarith
        have H:f θ/θ^(2*s)=C:=by rw [eq,max_eq_right rp.le]
        have Q:f t=C*t^(2*s):=by
          rw [E];exact (div_eq_iff (pow_ne_zero _ (hc.trans_le hθ.1).ne')).mp H
        rw [Q,show w*(C*t^(2*s))=C*(w*t^(2*s)) by ring,budget]
        nlinarith
      · have C0:C=0:=le_antisymm (le_of_not_gt P) hC
        have T:t<c:=by simp [t,P];linarith
        rw [fz t T,C0]
        linarith
    have H:=general_operational_tail_region_attain (I:=Unit) (L:=Unit) s k hs hk hku
      (fun _=>w) (fun _=>t) (fun _=>wp.le) (fun _=>tp.le) (fun _=>t1)
      (by simpa only [Fintype.sum_unique,PUnit.default_eq_unit,budget] using (show 0<B-δ by linarith))
      (by simpa only [Fintype.sum_unique,PUnit.default_eq_unit,budget] using (show B-δ<B by linarith))
      (fun _=>f) (fun _=>fc) c (ε/2) hc (by linarith) (fun _ x hx=>fz x hx)
    filter_upwards [H] with n hn
    obtain ⟨ν,G,pn,ps,M,P⟩:=hn
    refine ⟨ν,G,pn,ps,M,?_⟩
    have E:=P ()
    simp only [Fintype.sum_unique,PUnit.default_eq_unit] at E
    have Z:=neg_abs_le ((n:ℝ)^s*(∑ i,ν i*f (factMagnitude (G i)/(n:ℝ)))-w*f t)
    change B*C-ε≤_
    linarith
#print axioms localized_general_support_max
#print axioms localized_general_sharp_support
end
end DecisionDispatch
