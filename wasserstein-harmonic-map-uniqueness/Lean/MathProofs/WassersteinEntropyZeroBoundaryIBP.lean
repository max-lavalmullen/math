import MathProofs.WassersteinSmoothCutoffControl
import MathProofs.WassersteinEntropyTransition
import MathProofs.WassersteinWeakDerivativeMollification
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The source entropy integration by parts extends across the cutoff
zero set. Every test is genuine compact C∞ inside {f>0}; the small
transition strip is handled by one integrable majorant f |B|. -/
open Set Filter ContinuousLinearMap MeasureTheory
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem sourceDirectional_mul (e : E) {f g : E → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : E) :
    sourceDirectional e (fun y ↦ f y*g y) x =
      sourceDirectional e f x*g x+f x*sourceDirectional e g x := by
  have H := line_sourceDirectional e x (hf.mul hg) (0:ℝ)
  have K := (line_sourceDirectional e x hf (0:ℝ)).mul (line_sourceDirectional e x hg (0:ℝ))
  simpa only [zero_smul,add_zero] using (H.unique K)

theorem sourceDirectional_comp (e : E) {f : E → ℝ} {g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : E) :
    sourceDirectional e (g ∘ f) x = deriv g (f x)*sourceDirectional e f x := by
  have p := line_sourceDirectional e x hf 0
  have h : HasDerivAt g (deriv g (f x)) (f (x+(0:ℝ) • e)) := by simpa using (hg (f x)).hasDerivAt
  have H := line_sourceDirectional e x (hg.comp hf) 0
  simpa only [zero_smul,add_zero] using H.unique (h.comp 0 p)

theorem entropy_cutoff_zero_boundary_ibp {μ : Measure E} (e : E) {f B Q : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hC : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    (wB : weakDirectionalDerivative μ {x | 0 < f x} e B Q)
    {ε : ℝ} (hε : 0 ≤ ε)
    (mB : AEStronglyMeasurable B μ)
    (iB : Integrable (fun x ↦ f x*|B x|) μ)
    (iQ : Integrable (fun x ↦ sourceDirectional e (fun y ↦ ε*(f y)^2) x*Q x) μ) :
    (∫ x, sourceDirectional e (fun y ↦ ε*(f y)^2) x*Q x ∂μ) =
      -(∫ x, sourceDirectional e (sourceDirectional e (fun y ↦ ε*(f y)^2)) x*B x ∂μ) := by
  let τ (x : E) := ε*(f x)^2
  let D := sourceDirectional e τ
  let D₂ := sourceDirectional e D
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.mul (hf.pow 2)
  have Ds := sourceDirectional_smooth e hτ
  have D₂s := sourceDirectional_smooth e Ds
  have Tk : HasCompactSupport τ := hC.mono (fun x hx ↦ by
    intro h
    exact hx (by simp [τ,h]))
  have Dk : HasCompactSupport D := Tk.fderiv_apply ℝ e
  obtain ⟨M,hM,HM⟩ := nonnegative_smooth_cutoff_directional_controls e hf hC hn
  obtain ⟨L,hL,HL⟩ := squared_cutoff_second_directional_bound e hf hC hn
  obtain ⟨K,hK,HK⟩ := sourceEntropyTransition_deriv_bounded
  let δ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have δp (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have δt : Tendsto δ atTop (𝓝 0) :=
    (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  let χ (n : ℕ) (x : E) := sourceEntropyTransition (δ n) (f x)
  let P (n : ℕ) (x : E) := χ n x*D x
  let V (n : ℕ) (x : E) :=
    deriv (sourceEntropyTransition (δ n)) (f x)*sourceDirectional e f x*D x
  have χs (n : ℕ) : ContDiff ℝ ∞ (χ n) := (sourceEntropyTransition_smooth _).comp hf
  have Ps (n : ℕ) : ContDiff ℝ ∞ (P n) := (χs n).mul Ds
  have Pk (n : ℕ) : HasCompactSupport (P n) := Dk.mul_left
  have Pr (n : ℕ) : tsupport (P n) ⊆ {x | 0 < f x} := by
    have Z : tsupport (P n) ⊆ {x | δ n ≤ f x} := by
      apply closure_minimal _ (isClosed_le continuous_const hf.continuous)
      intro x hx
      by_contra nx
      change ¬δ n ≤ f x at nx
      change P n x ≠ 0 at hx
      exact hx (by dsimp [P,χ]; rw [sourceEntropyTransition_zero (δp n) (not_le.mp nx).le,zero_mul])
    exact fun x hx ↦ (δp n).trans_le (Z hx)
  have D₀ (x : E) (hx : f x = 0) : D x = 0 := by
    change sourceDirectional e (fun y ↦ ε*(f y)^2) x = 0
    rw [squared_cutoff_directional e ε hf]
    simp [hx]
  have D₂₀ (x : E) (hx : f x = 0) : D₂ x = 0 := by
    have h := HL ε hε x
    change |D₂ x| ≤ 6*ε*L*f x at h
    rw [hx,mul_zero,abs_nonpos_iff] at h
    exact h
  have ID (n : ℕ) (x : E) : sourceDirectional e (P n) x = χ n x*D₂ x + V n x := by
    unfold P
    rw [sourceDirectional_mul e ((χs n).differentiable (by simp)) (Ds.differentiable (by simp))]
    have ee : sourceDirectional e (χ n) x =
        deriv (sourceEntropyTransition (δ n)) (f x)*sourceDirectional e f x :=
      sourceDirectional_comp e (hf.differentiable (by simp))
        ((sourceEntropyTransition_smooth _).differentiable (by simp)) x
    rw [ee]
    simp only [D₂,V]
    ring
  have χp (n : ℕ) (x : E) : 0 ≤ χ n x := Real.smoothTransition.nonneg _
  have χb (n : ℕ) (x : E) : χ n x ≤ 1 := Real.smoothTransition.le_one _
  have Evt (x : E) (hx : 0 < f x) : ∀ᶠ n in atTop, 2*δ n < f x := by
    have H := (tendsto_const_nhds (x:=(2:ℝ))).mul δt
    simp only [mul_zero] at H
    exact H.eventually (Iio_mem_nhds hx)
  have VB (n : ℕ) (x : E) : |V n x| ≤ 8*ε*M*K*f x := by
    by_cases h : 2*δ n < f x
    · simp only [V,(HK _ (δp n) _).2 h,zero_mul,abs_zero]
      have := hn x; positivity
    · have hh : f x ≤ 2*δ n := not_lt.mp h
      have hD : D x = 2*ε*f x*sourceDirectional e f x := by
        change sourceDirectional e (fun y ↦ ε*(f y)^2) x = _
        rw [squared_cutoff_directional e ε hf]
      have pp : 0 ≤ 2*ε*f x := by have := hn x; positivity
      have e₀ : V n x = (deriv (sourceEntropyTransition (δ n)) (f x)) *
          (2*ε*f x*(sourceDirectional e f x)^2) := by dsimp [V]; rw [hD]; ring
      rw [e₀,abs_mul,abs_of_nonneg (mul_nonneg pp (sq_nonneg _))]
      have Bf := (HM x).1
      have c₁ : 0 ≤ K/δ n := div_nonneg hK (δp n).le
      calc
        _ ≤ (K/δ n)*(2*ε*f x*(2*M*f x)) :=
          mul_le_mul ((HK _ (δp n) _).1) (mul_le_mul_of_nonneg_left Bf pp)
            (mul_nonneg pp (sq_nonneg _)) c₁
        _ = (4*ε*M*K*f x)*(f x/δ n) := by ring
        _ ≤ (4*ε*M*K*f x)*2 := mul_le_mul_of_nonneg_left
          ((div_le_iff₀ (δp n)).2 hh) (by have := hn x; positivity)
        _ = _ := by ring
  have hI (n : ℕ) : (∫ x, B x*(χ n x*D₂ x+V n x) ∂μ) =
      -(∫ x, Q x*(χ n x*D x) ∂μ) := by
    have W := wB (P n) (Ps n) (Pk n) (Pr n)
    change (∫ x, B x*sourceDirectional e (P n) x ∂μ) = -(∫ x, Q x*P n x ∂μ) at W
    simp_rw [ID,P] at W
    exact W
  have mV (n : ℕ) : Continuous (V n) :=
    ((((sourceEntropyTransition_smooth (δ n)).continuous_deriv (by simp)).comp hf.continuous).mul
      (sourceDirectional_smooth e hf).continuous).mul Ds.continuous
  have LHS : Tendsto (fun n ↦ ∫ x, B x*(χ n x*D₂ x+V n x) ∂μ) atTop
      (𝓝 (∫ x, B x*D₂ x ∂μ)) := by
    let A := 6*ε*L+8*ε*M*K
    apply tendsto_integral_of_dominated_convergence (fun x ↦ A*(f x*|B x|))
      (fun n ↦ mB.mul (((χs n).continuous.mul D₂s.continuous).add (mV n)).aestronglyMeasurable) (iB.const_mul A)
    · intro n
      exact Eventually.of_forall fun x ↦ by
        change |B x*(χ n x*D₂ x+V n x)| ≤ A*(f x*|B x|)
        rw [abs_mul]
        have b := abs_add_le (χ n x*D₂ x) (V n x)
        rw [abs_mul,abs_of_nonneg (χp n x)] at b
        have d := HL ε hε x
        change |D₂ x| ≤ 6*ε*L*f x at d
        have H := (mul_le_of_le_one_left (abs_nonneg (D₂ x)) (χb n x)).trans d
        exact (mul_le_mul_of_nonneg_left (b.trans (add_le_add H (VB n x))) (abs_nonneg _)).trans_eq
          (by dsimp [A]; ring)
    · exact Eventually.of_forall fun x ↦ by
        change Tendsto (fun n ↦ B x*(χ n x*D₂ x+V n x)) atTop (𝓝 (B x*D₂ x))
        by_cases hf0 : f x = 0
        · have h : ∀ n, V n x = 0 := fun n ↦ by
            have H := VB n x
            rwa [hf0,mul_zero,abs_nonpos_iff] at H
          simp only [D₂₀ x hf0,h,mul_zero,add_zero,tendsto_const_nhds]
        · have hfp : 0 < f x := lt_of_le_of_ne (hn x) (Ne.symm hf0)
          refine (tendsto_const_nhds (x:=B x*D₂ x)).congr' ((Evt x hfp).mono fun n h ↦ ?_)
          have Z : V n x = 0 := by simp [V,(HK _ (δp n) _).2 h]
          have O : χ n x = 1 := sourceEntropyTransition_one (δp n) h.le
          simp [Z,O]
  have RHS : Tendsto (fun n ↦ ∫ x, Q x*(χ n x*D x) ∂μ) atTop
      (𝓝 (∫ x, Q x*D x ∂μ)) := by
    have Ix : Integrable (fun x ↦ Q x*D x) μ := by
      simpa only [mul_comm] using iQ
    have E (n : ℕ) (x : E) : Q x*(χ n x*D x) = χ n x*(Q x*D x) := by ring
    simp_rw [E]
    apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖Q x*D x‖)
      (fun n ↦ (χs n).continuous.aestronglyMeasurable.mul Ix.aestronglyMeasurable) Ix.norm
    · intro n
      exact Eventually.of_forall fun x ↦ by
        change |χ n x*(Q x*D x)| ≤ |Q x*D x|
        rw [abs_mul,abs_of_nonneg (χp n x)]
        exact mul_le_of_le_one_left (abs_nonneg _) (χb n x)
    · exact Eventually.of_forall fun x ↦ by
        by_cases hx : f x = 0
        · simp [D₀ x hx,tendsto_const_nhds]
        · refine (tendsto_const_nhds (x:=Q x*D x)).congr' ((Evt x (lt_of_le_of_ne (hn x) (Ne.symm hx))).mono ?_)
          intro n h
          have O : χ n x = 1 := sourceEntropyTransition_one (δp n) h.le
          simp [O]
  have H := tendsto_nhds_unique LHS (RHS.neg.congr (fun n ↦ (hI n).symm))
  change (∫ x, D x*Q x ∂μ) = -(∫ x, D₂ x*B x ∂μ)
  have e1 : (∫ x, D x*Q x ∂μ) = ∫ x, Q x*D x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  have e2 : (∫ x, D₂ x*B x ∂μ) = ∫ x, B x*D₂ x ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  rw [e1,e2,H,neg_neg]

#print axioms entropy_cutoff_zero_boundary_ibp
end
end WassersteinHarmonicMapUniqueness
