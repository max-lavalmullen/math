import MathProofs.SequentialGaussianSaddleArbitraryPrior
import MathProofs.SequentialFiniteMainConditional

open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

def compactTwoPointPrior (b w : ℝ) (hb : 0 ≤ b) (hw : w ∈ Icc (0:ℝ) 1) :
    ProbabilityMeasure (StrengthInterval b) := by
  let p₀ : StrengthInterval b := ⟨0,le_rfl,hb⟩
  let p₁ : StrengthInterval b := ⟨b,hb,le_rfl⟩
  refine ⟨ENNReal.ofReal (1-w) • Measure.dirac p₀ + ENNReal.ofReal w • Measure.dirac p₁, ⟨?_⟩⟩
  simp [← ENNReal.ofReal_add (sub_nonneg.mpr hw.2) hw.1]

theorem scaledGaussianPrior_compactTwoPoint (b w : ℝ) (hb : 0 ≤ b) (hw : w ∈ Icc (0:ℝ) 1) :
    scaledGaussianPrior (compactTwoPointPrior b w hb hw) = twoPointPrior b w := by
  have hm : Measurable (Subtype.val : StrengthInterval b → ℝ) := measurable_subtype_coe
  unfold scaledGaussianPrior compactTwoPointPrior twoPointPrior
  dsimp only [ProbabilityMeasure.coe_mk]
  rw [Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac hm, Measure.map_dirac hm]

theorem compactTwoPointPrior_band_mass (b w : ℝ) (hb : 0 < b) (hw : w ∈ Icc (0:ℝ) 1) :
    ((compactTwoPointPrior b w hb.le hw : Measure (StrengthInterval b))).real
      (scaledStrengthBand b (b/2) b) = w := by
  have hm : MeasurableSet (scaledStrengthBand b (b/2) b) :=
    measurable_subtype_coe measurableSet_Icc
  unfold compactTwoPointPrior Measure.real
  simp [Measure.dirac_apply' _ hm, scaledStrengthBand, not_le.mpr (by linarith : 0 < b/2),
    show b/2 ≤ b by linarith, ENNReal.toReal_ofReal hw.1]

/-- This assembles the exact published conclusion from the outstanding
contact certificate. In particular it adds no compact-support restriction
to the statement about limiting optimal priors. -/
theorem publishedMainClaim_of_verified_shape {b w s l r R D m₁ m₂ : ℝ}
    (hbB : b ∈ Ioo (2211/1000 : ℝ) (2212/1000))
    (hwW : w ∈ Ioo (47865/100000 : ℝ) (47877/100000))
    (hroot : rootEquations b w)
    (hrootUnique : ∀ b' w' : ℝ, b' ∈ Ioo (2211/1000 : ℝ) (2212/1000) →
      w' ∈ Ioo (47865/100000 : ℝ) (47877/100000) → rootEquations b' w' → b'=b ∧ w'=w)
    (hDecimal : J 0 b w ∈ Ioo (2850/100000 : ℝ) (2857/100000))
    (hbound : ∀ a ≥ 0, J a b w ≤ J 0 b w)
    (hstrict : ∀ a ≥ 0, a ≠ 0 → a ≠ b → J a b w < J 0 b w)
    (hs : 0 < s) (hsD : s < D) (hl : 0 < l) (hb : b ∈ Ioo l r) (hr : r < R)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (g₁ g₂ : ℝ → ℝ)
    (hg₁ : ∀ t ∈ Icc 0 D ∪ Icc l R, HasDerivAt (fun x ↦ J x b w) (g₁ t) t)
    (hg₂ : ∀ t ∈ Icc l R, HasDerivAt g₁ (g₂ t) t)
    (hS : ∀ t ∈ Icc 0 D, g₁ t ≤ -m₁) (hC : ∀ t ∈ Icc l R, g₂ t ≤ -m₂) :
    publishedMainClaim := by
  have hb₀ : 0 < b := hl.trans hb.1
  have hw : w ∈ Ioo (0:ℝ) 1 :=
    ⟨(by norm_num : (0:ℝ) < 47865/100000).trans hwW.1,
      hwW.2.trans (by norm_num)⟩
  have hw' : w ∈ Icc (0:ℝ) 1 := ⟨hw.1.le,hw.2.le⟩
  let ν := compactTwoPointPrior b w hb₀.le hw'
  let V := J 0 b w
  have hV : 0 < V := (by norm_num : (0:ℝ) < 2850/100000).trans hDecimal.1
  have hRep : scaledGaussianPrior ν = twoPointPrior b w :=
    scaledGaussianPrior_compactTwoPoint b w hb₀.le hw'
  have hm : w ≤ (ν : Measure _).real (scaledStrengthBand b (b/2) b) :=
    (compactTwoPointPrior_band_mass b w hb₀ hw').ge
  have hopt := gaussianOptimalPrior_unique_of_contact_design hb₀ hw hroot.1 hbound hstrict
  obtain ⟨hG,hLim⟩ := gaussian_joint_upper_of_contact_design hb₀ hw hroot.1 hbound
  have hBayes : gaussianBayesValue (scaledGaussianPrior ν) = V := by
    change gaussianBayesValue (scaledGaussianPrior ν) = J 0 b w
    rw [hRep, ← hG]
    exact ((hopt _).mpr rfl).2
  have hForecast : gaussianBayes (scaledGaussianPrior ν) = saddleForecast b w := by
    rw [hRep]
    exact funext (fun s ↦ funext (fun z ↦ gaussianBayes_twoPointPrior b w s z hw.1 hw.2))
  have hU (a : ℝ) : gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) = J a b w := by
    rw [hForecast]; rfl
  have hBd (a : ℝ) (ha : a ≥ 0) :
      gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) ≤ V :=
    (hU a).trans_le (hbound a ha)
  have hStr (a : ℝ) (ha : a ≥ 0) (h₀ : a ≠ 0) (h₁ : a ≠ b) :
      gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) < V :=
    (hU a).trans_lt (hstrict a ha h₀ h₁)
  have hUn (μ : Measure ℝ) (hP : Prior μ) (h : gaussianBayesValue μ = V) :
      μ = scaledGaussianPrior ν := by
    rw [hRep]
    exact (hopt μ).mp ⟨hP,h.trans hG.symm⟩
  have hg₁' (t : ℝ) (ht : t ∈ Icc 0 D ∪ Icc l R) :
      HasDerivAt (fun x ↦ gaussianRisk x (gaussianBayes (scaledGaussianPrior ν))) (g₁ t) t := by
    simp_rw [hU]
    exact hg₁ t ht
  have hFinite := finiteValue_tendsto_of_compact_gaussian_saddle ν (half_pos hb₀)
    hw.1 hm hV hBayes hBd
  have hAtom := finite_twoAtom_and_tendsto_of_gaussian_shape ν (half_pos hb₀)
    hw.1 hm hV hBayes hBd hStr hUn hRep hw hs hsD hl hb hr hm₁ hm₂ g₁ g₂ hg₁' hg₂ hS hC
  letI : IsProbabilityMeasure (twoPointPrior b w) := (prior_twoPointPrior hb₀.le hw').1
  refine ⟨by rw [hG]; exact hFinite, by rw [hG]; exact hDecimal, b,w,hbB,hwW,hroot,hrootUnique,hopt,
    hLim.trans hG.symm, gaussianBayes_admissible _, ?_, hAtom⟩
  intro a ha
  rw [hG, ← hRep]
  exact hBd a ha

#print axioms publishedMainClaim_of_verified_shape
end
end MathProofs.SequentialRobustLearning

