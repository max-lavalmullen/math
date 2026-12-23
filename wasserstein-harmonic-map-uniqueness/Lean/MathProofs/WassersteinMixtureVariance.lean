import MathProofs.WassersteinTraceLabel

/-! Exact variance of the flux barycenter for two finite phase laws. -/
open MeasureTheory Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MeasurableSpace X]
variable (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]

abbrev mixWeight (a b : Measure X) (x : X) := (a.rnDeriv (a+b) x).toReal

theorem mixWeight_add : ∀ᵐ x ∂(a+b), mixWeight a b x + (b.rnDeriv (a+b) x).toReal = 1 := by
  have ha : a ≤ a+b := by intro s; simp
  have hb : b ≤ a+b := by intro s; simp
  filter_upwards [Measure.rnDeriv_add a b (a+b), Measure.rnDeriv_self (a+b),
    Measure.rnDeriv_le_one_of_le ha, Measure.rnDeriv_le_one_of_le hb] with x hs hu hx hy
  rw [← ENNReal.toReal_add (hx.trans_lt ENNReal.one_lt_top).ne (hy.trans_lt ENNReal.one_lt_top).ne]
  change (a+b).rnDeriv (a+b) x = a.rnDeriv (a+b) x + b.rnDeriv (a+b) x at hs
  rw [← hs, hu, ENNReal.toReal_one]

theorem mixWeight_bounds : ∀ᵐ x ∂(a+b), mixWeight a b x ∈ Icc 0 1 := by
  filter_upwards [mixWeight_add a b] with x hx
  exact ⟨ENNReal.toReal_nonneg, by linarith [ENNReal.toReal_nonneg (a := b.rnDeriv (a+b) x)]⟩

theorem mixWeight_integral {f : X → ℝ} (hf : Integrable f a) :
    Integrable (fun x ↦ mixWeight a b x * f x) (a+b) ∧
      (∫ x, mixWeight a b x * f x ∂(a+b)) = ∫ x, f x ∂a := by
  have ha : a ≤ a+b := by intro s; simp
  have hac := Measure.absolutelyContinuous_of_le ha
  exact ⟨by simpa only [smul_eq_mul] using (integrable_rnDeriv_smul_iff hac).mpr hf,
    by simpa only [smul_eq_mul] using (integral_rnDeriv_smul (f := f) hac)⟩

theorem mixCompl_integral {f : X → ℝ} (hf : Integrable f b) :
    Integrable (fun x ↦ (1 - mixWeight a b x) * f x) (a+b) ∧
      (∫ x, (1 - mixWeight a b x) * f x ∂(a+b)) = ∫ x, f x ∂b := by
  have hb : b ≤ a+b := by intro s; simp
  have hbc := Measure.absolutelyContinuous_of_le hb
  have h : (fun x ↦ (b.rnDeriv (a+b) x).toReal * f x) =ᵐ[a+b]
      (fun x ↦ (1 - mixWeight a b x) * f x) := by
    filter_upwards [mixWeight_add a b] with x hx
    rw [show (b.rnDeriv (a+b) x).toReal = 1 - mixWeight a b x by linarith]
  exact ⟨(show Integrable (fun x ↦ (b.rnDeriv (a+b) x).toReal * f x) (a+b) by
      simpa only [smul_eq_mul] using (integrable_rnDeriv_smul_iff hbc).mpr hf).congr h,
    (integral_congr_ae h.symm).trans (by
      simpa only [smul_eq_mul] using (integral_rnDeriv_smul (f := f) hbc))⟩

def mixVelocity (u v : X → ℝ) (x : X) :=
  mixWeight a b x * u x + (1 - mixWeight a b x) * v x

theorem mixVariance {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hU : Integrable (fun x ↦ u x ^ 2) a) (hV : Integrable (fun x ↦ v x ^ 2) b) :
    Integrable (fun x ↦ (mixVelocity a b u v x)^2) (a+b) ∧
    Integrable (fun x ↦ mixWeight a b x * (1 - mixWeight a b x) * (u x - v x)^2) (a+b) ∧
    (∫ x, (mixVelocity a b u v x)^2 ∂(a+b)) +
       (∫ x, mixWeight a b x * (1 - mixWeight a b x) * (u x - v x)^2 ∂(a+b)) =
       (∫ x, u x ^ 2 ∂a) + (∫ x, v x ^ 2 ∂b) := by
  have hA := mixWeight_integral a b hU
  have hB := mixCompl_integral a b hV
  have hm : Measurable (mixWeight a b) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  let lhs := fun x ↦ (mixVelocity a b u v x)^2
  let err := fun x ↦ mixWeight a b x * (1 - mixWeight a b x) * (u x - v x)^2
  let rhs := fun x ↦ mixWeight a b x * u x ^ 2 + (1 - mixWeight a b x) * v x ^ 2
  have htotal (x : X) : lhs x + err x = rhs x := by dsimp [lhs, err, rhs, mixVelocity]; ring
  have hi : Integrable rhs (a+b) := hA.1.add hB.1
  have hl : Integrable lhs (a+b) := by
    apply hi.mono' (((hm.mul hu).add ((measurable_const.sub hm).mul hv)).pow_const 2).aestronglyMeasurable
    filter_upwards [mixWeight_bounds a b] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← htotal]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (sq_nonneg _))
  have he : Integrable err (a+b) := by
    apply hi.mono' (((hm.mul (measurable_const.sub hm)).mul ((hu.sub hv).pow_const 2))).aestronglyMeasurable
    filter_upwards [mixWeight_bounds a b] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
      (sq_nonneg _)), ← htotal]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact ⟨hl, he, (integral_add hl he).symm.trans ((integral_congr_ae
    (Eventually.of_forall htotal)).trans ((integral_add hA.1 hB.1).trans
      (congrArg₂ (·+·) hA.2 hB.2)))⟩

theorem agreement_of_zero_mixVariance {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hU : Integrable (fun x ↦ u x ^ 2) a) (hV : Integrable (fun x ↦ v x ^ 2) b)
    (hE : (∫ x, (mixVelocity a b u v x)^2 ∂(a+b)) =
      (∫ x, u x ^ 2 ∂a) + (∫ x, v x ^ 2 ∂b)) :
    mixVelocity a b u v =ᵐ[a] u ∧ mixVelocity a b u v =ᵐ[b] v := by
  have ha : a ≤ a+b := by intro s; simp
  have hb : b ≤ a+b := by intro s; simp
  have hVa := mixVariance a b hu hv hU hV
  have hzero : (∫ x, mixWeight a b x * (1 - mixWeight a b x) * (u x - v x)^2 ∂(a+b)) = 0 := by
    linarith [hVa.2.2]
  have hnn : 0 ≤ᵐ[a+b] (fun x ↦ mixWeight a b x * (1 - mixWeight a b x) * (u x - v x)^2) := by
    filter_upwards [mixWeight_bounds a b] with x hx
    exact mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (sq_nonneg _)
  have hvan := (integral_eq_zero_iff_of_nonneg_ae hnn hVa.2.1).mp hzero
  have hdec : ∀ᵐ x ∂(a+b), mixWeight a b x = 0 ∨ 1 - mixWeight a b x = 0 ∨ u x = v x := hvan.mono (fun x hx ↦ by
    change mixWeight a b x * (1 - mixWeight a b x) * (u x - v x)^2 = 0 at hx
    rcases mul_eq_zero.mp hx with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (sub_eq_zero.mp (pow_eq_zero h))))
  have hposA : ∀ᵐ x ∂a, 0 < mixWeight a b x := by
    filter_upwards [Measure.rnDeriv_pos (Measure.absolutelyContinuous_of_le ha),
      (ae_mono ha) (Measure.rnDeriv_lt_top a (a+b))] with x hp hf
    exact (ENNReal.toReal_pos_iff).mpr ⟨hp,hf⟩
  have hposB : ∀ᵐ x ∂b, 0 < 1 - mixWeight a b x := by
    filter_upwards [Measure.rnDeriv_pos (Measure.absolutelyContinuous_of_le hb),
      (ae_mono hb) (Measure.rnDeriv_lt_top b (a+b)), (ae_mono hb) (mixWeight_add a b)] with x hp hf hx
    have hp' : 0 < (b.rnDeriv (a+b) x).toReal := ENNReal.toReal_pos_iff.mpr ⟨hp,hf⟩
    linarith
  constructor
  · filter_upwards [(ae_mono ha) hdec,hposA] with x hx hp
    rcases hx with h | h | h
    · exact (hp.ne' h).elim
    · have he : mixWeight a b x = 1 := by linarith
      simp [mixVelocity, he]
    · simp [mixVelocity, h]; ring
  · filter_upwards [(ae_mono hb) hdec,hposB] with x hx hp
    rcases hx with h | h | h
    · simp [mixVelocity, h]
    · exact (hp.ne' h).elim
    · simp [mixVelocity, h]; ring

#print axioms agreement_of_zero_mixVariance
#print axioms mixVariance
end
end WassersteinHarmonicMapUniqueness
