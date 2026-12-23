import MathProofs.WassersteinGaussianLabelSourceLimit

/-! Joint source/time/target measurability of the actual positive
Gaussian label statistics and coordinate derivatives. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def realHeatDensityTargetJet {q : ℕ} (μ : Measure (HeatCoord q)) (t : ℝ)
    (j : Fin q) (z : HeatCoord q) : ℝ :=
  ∫ y, -(z j-y j)/(2*t)*gaussianRealHeatKernel t y z ∂μ

theorem realHeatDensityTargetJet_eq_deriv {q : ℕ} (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (j : Fin q) (z : HeatCoord q) :
    realHeatDensityTargetJet μ t j z =
      deriv (fun u ↦ realHeatDensity μ t (Function.update z j u)) (z j) := by
  let s := Real.toNNReal t
  have hs : s ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  have eqs : (s:ℝ) = t := Real.coe_toNNReal _ ht.le
  simp_rw [realHeatDensity_eq_observation μ ht]
  have D := (gaussian_convolution_hasDerivAt_target hs μ z j).deriv
  simpa only [← gaussianRealHeatKernel_agrees,eqs,realHeatDensityTargetJet] using D.symm

theorem realHeatDensity_joint_measurable {d q : ℕ} (κ : Kernel (Coord d) (Coord q))
    [IsMarkovKernel κ] :
    Measurable (fun p : (Coord d × ℝ) × Coord q ↦ realHeatDensity (κ p.1.1) p.1.2 p.2) ∧
    ∀ j : Fin q, Measurable (fun p : (Coord d × ℝ) × Coord q ↦
      realHeatDensityTargetJet (κ p.1.1) p.1.2 j p.2) := by
  let A := (Coord d × ℝ) × Coord q
  let B := A × Coord q
  let fromX : A → Coord d := fun p ↦ p.1.1
  have mX : Measurable fromX := measurable_fst.comp measurable_fst
  let t : B → ℝ := fun p ↦ p.1.1.2
  have mt : Measurable t := measurable_snd.comp (measurable_fst.comp measurable_fst)
  let dd (j : Fin q) (p : B) := p.1.2 j-p.2 j
  have md (j : Fin q) : Measurable (dd j) :=
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).sub
      ((measurable_pi_apply j).comp measurable_snd)
  let G (p : B) := gaussianRealHeatKernel (t p) p.2 p.1.2
  have mG : Measurable G := by
    unfold G gaussianRealHeatKernel heatNormalizingConstant
    exact (((mt.const_mul (4*Real.pi)).sqrt).inv.pow_const _).mul
      (((Finset.measurable_sum _ fun j _ ↦ (md j).pow_const 2).neg.div (mt.const_mul 4)).exp)
  let η := κ.comap fromX mX
  have aux {F : B → ℝ} (mF : Measurable F) : Measurable (fun p : A ↦ ∫ y, F (p,y) ∂η p) :=
    (StronglyMeasurable.integral_kernel_prod_right (κ:=η) (f:=fun p y ↦ F (p,y)) mF.stronglyMeasurable).measurable
  refine ⟨?_,?_⟩
  · simpa only [η,Kernel.comap_apply,fromX,G,t,realHeatDensity] using aux mG
  · intro j
    simpa only [η,Kernel.comap_apply,fromX,G,t,dd,realHeatDensityTargetJet] using
      aux (((md j).neg.div (mt.const_mul 2)).mul mG)

theorem realHeatLabelStatistic_joint_measurable {d q : ℕ} (μ ν : Kernel (Coord d) (Coord q))
    [IsMarkovKernel μ] [IsMarkovKernel ν] :
    Measurable (fun p : Coord d × ℝ ↦ realHeatLabelStatistic (μ p.1) (ν p.1) p.2) := by
  have mA := (realHeatDensity_joint_measurable μ).1
  have mB := (realHeatDensity_joint_measurable (equalKernel μ ν)).1
  have M := (((mA.const_mul (1/2:ℝ)).pow_const 2).div mB).stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure (Coord q))) |>.measurable
  simpa only [equalKernel_apply,realHeatLabelStatistic] using M

def realHeatLabelDissipationQuotient {d q : ℕ} (μ ν : Kernel (Coord d) (Coord q))
    (x : Coord d) (t : ℝ) : ℝ :=
  let M := equalMixture (μ x) (ν x)
  let r := realHeatDensity M t
  let h := realHeatLabelRatio (μ x) (ν x) t
  ∑ j : Fin q, ∫ z,r z*(((1/2:ℝ)*realHeatDensityTargetJet (μ x) t j z-
    h z*realHeatDensityTargetJet M t j z)/r z)^2

theorem realHeatLabelDissipationQuotient_measurable {d q : ℕ}
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν] :
    Measurable (fun p : Coord d × ℝ ↦ realHeatLabelDissipationQuotient μ ν p.1 p.2) := by
  obtain ⟨mA,mD⟩ := realHeatDensity_joint_measurable μ
  obtain ⟨mB,mE⟩ := realHeatDensity_joint_measurable (equalKernel μ ν)
  have mH := (mA.const_mul (1/2:ℝ)).div mB
  apply Finset.measurable_sum
  intro j _
  have K0 := mB.mul (((((mD j).const_mul (1/2:ℝ)).sub (mH.mul (mE j))).div mB).pow_const 2)
  have K := (K0.stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure (Coord q)))).measurable
  simpa only [realHeatLabelDissipationQuotient,realHeatLabelRatio,equalKernel_apply] using K

theorem realHeatLabelDissipationQuotient_agrees {d q : ℕ}
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν]
    (x : Coord d) {t : ℝ} (ht : 0 < t) :
    realHeatLabelDissipationQuotient μ ν x t = realHeatLabelDissipation (μ x) (ν x) t := by
  let M := equalMixture (μ x) (ν x)
  let r := realHeatDensity M t
  let p (z : HeatCoord q) := (1/2:ℝ)*realHeatDensity (μ x) t z
  let h := realHeatLabelRatio (μ x) (ν x) t
  unfold realHeatLabelDissipationQuotient realHeatLabelDissipation
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    let s := Real.toNNReal t
    have hs : s ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
    let k := gaussianHeatObservation (q:=q) s hs
    have Pa : realHeatDensity (μ x) t = observationDensity k (μ x) :=
      funext fun y ↦ realHeatDensity_eq_observation (μ x) ht y
    have Rb : r = observationDensity k M :=
      funext fun y ↦ realHeatDensity_eq_observation M ht y
    have G := gaussian_convolution_hasDerivAt_target hs (μ x) z j
    have F := gaussian_convolution_hasDerivAt_target hs M z j
    have Rp : 0 < r z := realHeatDensity_pos M ht z
    have A : HasDerivAt (fun u ↦ p (Function.update z j u))
        ((1/2:ℝ)*realHeatDensityTargetJet (μ x) t j z) (z j) := by
      rw [realHeatDensityTargetJet_eq_deriv (μ x) ht]
      dsimp only [p]
      rw [Pa]
      exact (G.congr_deriv G.deriv.symm).const_mul (1/2:ℝ)
    have B : HasDerivAt (fun u ↦ r (Function.update z j u))
        (realHeatDensityTargetJet M t j z) (z j) := by
      rw [realHeatDensityTargetJet_eq_deriv M ht]
      change HasDerivAt (fun u ↦ r (Function.update z j u))
        (deriv (fun u ↦ r (Function.update z j u)) (z j)) (z j)
      rw [Rb]
      exact F.congr_deriv F.deriv.symm
    have H := A.div B (by rw [Function.update_eq_self]; exact Rp.ne')
    rw [Function.update_eq_self] at H
    change r z*(((1/2:ℝ)*realHeatDensityTargetJet (μ x) t j z-
      h z*realHeatDensityTargetJet M t j z)/r z)^2 =
      r z*(deriv (fun u ↦ h (Function.update z j u)) (z j))^2
    have J : deriv (fun u ↦ h (Function.update z j u)) (z j) =
        ((1/2:ℝ)*realHeatDensityTargetJet (μ x) t j z*r z-
          p z*realHeatDensityTargetJet M t j z)/r z^2 := H.deriv
    rw [J]
    change r z*((((1/2:ℝ)*realHeatDensityTargetJet (μ x) t j z)-
      (p z/r z)*realHeatDensityTargetJet M t j z)/r z)^2 = _
    have E : (((1/2:ℝ)*realHeatDensityTargetJet (μ x) t j z)-
      (p z/r z)*realHeatDensityTargetJet M t j z)/r z =
      ((1/2:ℝ)*realHeatDensityTargetJet (μ x) t j z*r z-
          p z*realHeatDensityTargetJet M t j z)/r z^2 := by
      field_simp [Rp.ne'] <;> (first | (left; ring) | ring)
    rw [E]

#print axioms realHeatLabelStatistic_joint_measurable
#print axioms realHeatLabelDissipationQuotient_measurable
#print axioms realHeatLabelDissipationQuotient_agrees
end
end WassersteinHarmonicMapUniqueness
