import MathProofs.OrderValueSureFallback.FallbackRatio
import MathProofs.OrderValueManySure.ManySureIntegral
import MathProofs.OrderValueTwoSure.TwoSureStage
namespace Fallback
open OrderValue ManySure MeasureTheory Finset
noncomputable section

theorem finite_stage_cv {n : ℕ} (X : Law n) : ConvexOn ℝ Set.univ (stop X) := by
  refine ⟨convex_univ,?_⟩
  intro u hu v hv a b ha hb hab
  simp only [smul_eq_mul]
  unfold stop
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have P : max (X.x i) (a*u+b*v)≤a*max (X.x i) u+b*max (X.x i) v := by
    apply max_le
    · have H:=mul_le_mul_of_nonneg_left (le_max_left (X.x i) u) ha
      have K:=mul_le_mul_of_nonneg_left (le_max_left (X.x i) v) hb
      nlinarith only [H,K,congrArg (fun z=>z*X.x i) hab]
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
  have J:=mul_le_mul_of_nonneg_left P (X.pp i)
  nlinarith only [J]

theorem integrable_stage_OK {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω→ℝ) (hX:Measurable X) (iX:Integrable X P)
    (nX:∀ᵐ t ∂P,0≤X t) (u v : ℝ) (huv:u≤v) :
    0≤ integralStage P X v - integralStage P X u ∧
    integralStage P X v - integralStage P X u≤v-u := by
  obtain ⟨L,hm,H⟩:=integral_stage_sharp_any_panel_ae P X hX iX nX (![u,v])
  have U:=H 0;have V:=H 1
  simp at U V
  rw [←U,←V]
  exact ⟨sub_nonneg.mpr (stop_mono L huv),by linarith [TwoSureSharp.stop_lip_right L u v huv]⟩

theorem integrable_stage_cv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω→ℝ) (hX:Measurable X) (iX:Integrable X P)
    (nX:∀ᵐ t ∂P,0≤X t) : ConvexOn ℝ Set.univ (integralStage P X) := by
  refine ⟨convex_univ,?_⟩
  intro u hu v hv a b ha hb hab
  obtain ⟨L,hm,H⟩:=integral_stage_sharp_any_panel_ae P X hX iX nX (![u,v,a*u+b*v])
  have U:=H 0;have V:=H 1;have W:=H 2
  simp at U V W
  simp only [smul_eq_mul]
  rw [←U,←V,←W]
  exact (finite_stage_cv L).2 hu hv ha hb hab

theorem sure_stage_OK (u v : ℝ) (huv:u≤v) :
    0≤sure v-sure u ∧ sure v-sure u≤v-u := by
  unfold sure
  constructor
  · exact sub_nonneg.mpr (max_le_max_left _ huv)
  · by_cases H:1≤u
    · rw [max_eq_right H,max_eq_right (H.trans huv)]
    · rw [max_eq_left (le_of_not_ge H)]
      by_cases K:1≤v
      · rw [max_eq_right K];linarith
      · rw [max_eq_left (le_of_not_ge K)];linarith

theorem sure_stage_cv : ConvexOn ℝ Set.univ sure := by
  refine ⟨convex_univ,?_⟩
  intro u hu v hv a b ha hb hab
  simp only [sure,smul_eq_mul]
  apply max_le
  · have H:=mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) u) ha
    have K:=mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) v) hb
    linarith
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

theorem integrable_uniform_fallback {n : ℕ}
    (Ω : Fin n→Type*) [∀ i,MeasurableSpace (Ω i)]
    (P : ∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (P i)]
    (X : ∀ i,Ω i→ℝ)
    (hX : ∀ i,Measurable (X i)) (iX : ∀ i,Integrable (X i) (P i))
    (nX : ∀ i,∀ᵐ t ∂P i,0≤X i t)
    (mX : ∀ i,integralStage (P i) (X i) 0=1)
    (p : Fin n→Prop) [DecidablePred p]
    (hSure : ∀ i,¬p i→integralStage (P i) (X i)=sure)
    (S : Finset (Fin n)) (hS:S.Nonempty) :
    let F (i : Fin n) := integralStage (P i) (X i)
    |baseHidden F (S.filter p)/baseRevealed F (S.filter p)-
      hiddenStage F S.card S/avg S (revealedStage F)|≤((S.filter p).card:ℝ)/(S.card:ℝ) := by
  dsimp only
  apply complete_ratio_bound
  · intro i u v huv
    exact integrable_stage_OK (P i) (X i) (hX i) (iX i) (nX i) u v huv
  · intro i
    exact integrable_stage_cv (P i) (X i) (hX i) (iX i) (nX i)
  · intro i t
    exact integral_stage_unit_ge (P i) (X i) (hX i) (iX i) (nX i) (mX i) t
  · exact hSure
  · exact hS

#print axioms integrable_uniform_fallback
end
end Fallback
