import MathProofs.DecisionDispatchTailOperationalRegion
import MathProofs.DecisionDispatchTailRegionUpper
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
/-- The scalar support functional for a fractional-magnitude payoff
has a maximizing atom on its macroscopic support. -/
theorem localized_fourth_support_max (f:ℝ→ℝ) (fc:Continuous f) (c:ℝ)
    (hc:0<c) (hc1:c≤1) (fz:∀ t<c,f t=0):
    ∃ θ∈Set.Icc c 1,∃ C:ℝ,0≤C ∧ C=max 0 (f θ/θ^4) ∧
      (∀ t:ℝ,0≤t→t≤1→f t≤C*t^4):=by
  have hcont:ContinuousOn (fun x:ℝ=>f x/x^4) (Set.Icc c 1):=
    fc.continuousOn.div (continuous_id.pow 4).continuousOn
      (fun x hx=>pow_ne_zero _ (lt_of_lt_of_le hc hx.1).ne')
  obtain ⟨θ,hθ,hmax⟩:=isCompact_Icc.exists_isMaxOn ⟨c,le_rfl,hc1⟩ hcont
  let C:=max 0 (f θ/θ^4)
  refine ⟨θ,hθ,C,le_max_left _ _,rfl,?_⟩
  intro t ht ht1
  by_cases h:t<c
  · rw [fz _ h];exact mul_nonneg (le_max_left _ _) (by positivity)
  · have tp:0<t:=hc.trans_le (le_of_not_gt h)
    have E:f t/t^4≤f θ/θ^4:=hmax ⟨le_of_not_gt h,ht1⟩
    exact (div_le_iff₀ (by positivity : 0<t^4)).mp (E.trans (le_max_right _ _))
/-- All finite hidden models obey the upper bound, and a sequence of
actual four/five-wise independent facts reaches it, for every continuous
signed localized payoff. The law may be reselected at each dimension. -/
theorem localized_fourth_sharp_support (f:ℝ→ℝ) (fc:Continuous f) (c:ℝ)
    (hc:0<c) (hc1:c≤1) (fz:∀ t<c,f t=0)
    (k:ℕ) (hk:4≤k) (hku:k≤5):
    ∃ θ∈Set.Icc c 1,∃ C:ℝ,C=max 0 (f θ/θ^4) ∧
      ∀ ε>0,
        (∀ᶠ n:ℕ in atTop,∀ (Ω:Type) [Fintype Ω] (μ:Ω→ℝ) (F:Ω→Fin n→Bool),
          (∀ i,0≤μ i)→(∑ i,μ i=1)→marginalUniform μ F k→
          (n:ℝ)^2*(∑ i,μ i*f (factMagnitude (F i)/(n:ℝ)))≤2*C+ε) ∧
        (∀ᶠ n:ℕ in atTop,
          ∃ (ν:(Fin 3⊕Unit)×(Equiv.Perm (Fin n))×Bool→ℝ)
            (G:(Fin 3⊕Unit)×(Equiv.Perm (Fin n))×Bool→Fin n→Bool),
            (∀ i,0≤ν i)∧(∑ i,ν i=1)∧marginalUniform ν G k∧
            2*C-ε≤(n:ℝ)^2*(∑ i,ν i*f (factMagnitude (G i)/(n:ℝ)))):=by
  obtain ⟨θ,hθ,C,hC,eq,bound⟩:=localized_fourth_support_max f fc c hc hc1 fz
  refine ⟨θ,hθ,C,eq,?_⟩
  intro ε he
  constructor
  · have H:=tail_region_eventual_upper 2 k (by omega) f c C ε hc hC he
      (fun t ht=>(fz t ht).le) (by simpa using bound)
    filter_upwards [H] with n hn
    intro Ω _ μ F mn ms M
    have H:=hn Ω μ F mn ms M
    norm_num [Nat.factorial] at H
    linarith
  · let δ:=min (1:ℝ) (ε/(2*(C+1)))
    have dp:0<δ:=lt_min (by norm_num) (by positivity)
    have d1:δ≤1:=min_le_left _ _
    have tp:0<θ:=hc.trans_le hθ.1
    let w:ℝ:=if 0<C then (2-δ)/θ^4 else 0
    have wp:0≤w:=by
      unfold w
      split_ifs
      · exact div_nonneg (by linarith) (pow_nonneg tp.le _)
      · norm_num
    have budget:w*θ^4<2:=by
      unfold w
      split_ifs with h
      · rw [div_mul_cancel₀ _ (pow_ne_zero _ tp.ne')];linarith
      · norm_num
    have dC:δ*C≤ε/2:=by
      have H:=min_le_right (1:ℝ) (ε/(2*(C+1)))
      have E:=mul_le_mul_of_nonneg_right H (show 0≤C+1 by linarith)
      have Q:ε/(2*(C+1))*(C+1)=ε/2:=by field_simp;ring
      rw [Q] at E
      nlinarith
    have wtarget:2*C-ε/2≤w*f θ:=by
      unfold w
      split_ifs with h
      · have rp:0<f θ/θ^4:=by
          by_contra! h0
          rw [eq,max_eq_left h0] at h
          linarith
        have H:f θ/θ^4=C:=by rw [eq,max_eq_right rp.le]
        have E:f θ=C*θ^4:=(div_eq_iff (pow_ne_zero _ tp.ne')).mp H
        rw [E]
        calc
          _≤(2-δ)*C:=by nlinarith
          _= (2-δ)/θ^4*(C*θ^4):=by field_simp [tp.ne'];ring
      · have C0:C=0:=le_antisymm (le_of_not_gt h) hC
        rw [C0];linarith
    have H:=fourth_operational_tail_region_attain (I:=Unit) (L:=Unit) k hk hku
      (fun _=>w) (fun _=>θ) (fun _=>wp) (fun _=>tp) (fun _=>hθ.2)
      (by simpa using budget) (fun _=>f) (fun _=>fc) c (ε/2) hc (by linarith) (fun _ t ht=>fz t ht)
    filter_upwards [H] with n hn
    obtain ⟨ν,G,pn,ps,M,P⟩:=hn
    refine ⟨ν,G,pn,ps,M,?_⟩
    have E:=P ()
    simp only [Fintype.sum_unique, PUnit.default_eq_unit] at E
    have Z:=neg_abs_le ((n:ℝ)^2*(∑ i,ν i*f (factMagnitude (G i)/(n:ℝ)))-w*f θ)
    linarith
#print axioms localized_fourth_support_max
#print axioms localized_fourth_sharp_support
end
end DecisionDispatch
