import MathProofs.SequentialGaussianMovableShoulders
import MathProofs.SequentialGaussianRootBoxAssembly
import MathProofs.SequentialPublishedMainAssembly
import MathProofs.SequentialDyadicShortCertified

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

private abbrev bBox := Icc (2211/1000 : ℝ) (2212/1000)
private abbrev wBox := Icc (47865/100000 : ℝ) (47877/100000)

private theorem continuous_jet_fixed (i : Fin 3) (b w : ℝ) (hw : w ∈ Ioo 0 1) :
    Continuous (fun a ↦ integratedSaddleJet i a b w) := by
  rw [continuous_iff_continuousAt]
  intro a
  have hI := continuousAt_integratedSaddleJet_parameters i (a,b,w) hw
  let f : ℝ → ℝ × ℝ × ℝ := fun x ↦ (x,b,w)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  exact ContinuousAt.comp (f := f) (x := a) hI hf.continuousAt

private theorem exists_uniform_negative_of_compact {g : ℝ → ℝ} {X : Set ℝ}
    (hc : IsCompact X) (hne : X.Nonempty) (hg : ContinuousOn g X) (hneg : ∀ a ∈ X, g a < 0) :
    ∃ m > 0, ∀ a ∈ X, g a ≤ -m := by
  obtain ⟨a,ha,hm⟩ := hc.exists_isMaxOn hne hg
  exact ⟨-g a,neg_pos.mpr (hneg a ha), fun x hx ↦ by simpa using hm hx⟩

/-- Exact reduction to the remaining numerical signs, with the already checked
zero-action enclosure inlined. This does not assert any of those signs. -/
theorem publishedMainClaim_of_movable_numeric_signs {L M N : ℝ}
    (hL : L ≤ (285010:ℝ)/10^7)
    (hM : 1/5 ≤ M) (hM' : M ≤ 18/10) (hN : 13/5 ≤ N) (hN' : N ≤ 11/2)
    (hwide₀ : ∀ b ∈ bBox, 0 < contactDifference b (47865/100000))
    (hwide₁ : ∀ b ∈ bBox, contactDifference b (47877/100000) < 0)
    (hs₀ : 0 < contactSlope ⟨2211/1000,by norm_num⟩)
    (hs₁ : contactSlope ⟨2212/1000,by norm_num⟩ < 0)
    (hNear : ∀ b ∈ bBox, ∀ w ∈ wBox, ∀ a ∈ Ioc (0:ℝ) (1/5), integratedSaddleJet 1 a b w < 0)
    (hCurv : ∀ b ∈ bBox, ∀ w ∈ wBox, ∀ a ∈ Ioo (18/10:ℝ) (13/5), integratedSaddleJet 2 a b w < 0)
    (hLeft : ∀ b ∈ bBox, ∀ w ∈ wBox, ∀ a ∈ Ioo M (18/10), 0 < integratedSaddleJet 1 a b w)
    (hRight : ∀ b ∈ bBox, ∀ w ∈ wBox, ∀ a ∈ Ioo (13/5:ℝ) N, integratedSaddleJet 1 a b w < 0)
    (hFar : ∀ b ∈ bBox, ∀ w ∈ wBox, ∀ a ∈ Icc (1/5:ℝ) M ∪ Icc N (11/2), J a b w < L)
    (hTail : ∀ b ∈ bBox, ∀ w ∈ wBox, saddleStateError (11/2) b w < L) :
    publishedMainClaim := by
  have hIn (w : ℝ) (hw : w ∈ wBox) : w ∈ Ioo (0:ℝ) 1 :=
    ⟨(by norm_num : (0:ℝ) < 47865/100000).trans_le hw.1,
      hw.2.trans_lt (by norm_num)⟩
  have hStrict (b : ℝ) (hb : b ∈ Ioo (2211/1000:ℝ) (2212/1000))
      (w : ℝ) (hw : w ∈ Ioo (47865/100000:ℝ) (47877/100000))
      (he : rootEquations b w) :
      ∀ a ≥ 0, a ≠ 0 → a ≠ b → J a b w < J 0 b w := by
    have hb' : b ∈ bBox := ⟨hb.1.le,hb.2.le⟩
    have hw' : w ∈ wBox := ⟨hw.1.le,hw.2.le⟩
    exact gaussian_contact_exclusion_of_movable_shoulders
      ⟨(by norm_num : (18/10:ℝ) ≤ 2211/1000).trans hb'.1,
        hb'.2.trans (by norm_num)⟩ (hIn w hw') he hM hM' hN hN'
      (hL.trans (ShortLiterals.zero_trial_risk_certified hb' hw').1.le)
      (hNear b hb' w hw') (hCurv b hb' w hw') (hLeft b hb' w hw')
      (hRight b hb' w hw') (hFar b hb' w hw') (hTail b hb' w hw')
  obtain ⟨b,hb,w,hw,he,hUnique⟩ := gaussian_root_box_of_signs_and_uniform_shape
    (by norm_num : (0:ℝ) < 2211/1000) (by norm_num : (0:ℝ) < 2212/1000)
    (by norm_num) (by norm_num : (47865/100000:ℝ) ∈ Ioo 0 1)
    (by norm_num : (47877/100000:ℝ) ∈ Ioo 0 1) hwide₀ hwide₁ hs₀ hs₁ hStrict
  have hb' : b ∈ bBox := ⟨hb.1.le,hb.2.le⟩
  have hw' : w ∈ wBox := ⟨hw.1.le,hw.2.le⟩
  have hwI := hIn w hw'
  have hb₀ := (by norm_num : (0:ℝ) < 2211/1000).trans hb.1
  have hZ := ShortLiterals.zero_trial_risk_certified hb' hw'
  have hDecimal : J 0 b w ∈ Ioo (2850/100000:ℝ) (2857/100000) :=
    ⟨(by norm_num : (2850/100000:ℝ) < 285010/10^7).trans hZ.1,
      hZ.2.trans (by norm_num)⟩
  have hStr := hStrict b hb w hw he
  have hBound (a : ℝ) (ha : 0 ≤ a) : J a b w ≤ J 0 b w := by
    by_cases hz : a = 0
    · simp [hz]
    by_cases hbb : a = b
    · simpa only [hbb] using he.1.le
    exact (hStr a ha hz hbb).le
  let g₁ := fun a ↦ integratedSaddleJet 1 a b w
  let g₂ := fun a ↦ integratedSaddleJet 2 a b w
  have hG₁ (a : ℝ) : HasDerivAt (fun x ↦ J x b w) (g₁ a) a := hasDerivAt_J_eval a b w hwI
  have hG₂ (a : ℝ) : HasDerivAt g₁ (g₂ a) a := by
    have heq : g₁ = deriv (fun x ↦ J x b w) := funext (fun t ↦ (hG₁ t).deriv.symm)
    rw [heq]
    exact hasDerivAt_deriv_J_eval a b w hwI
  have hn₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/5)) : g₁ t < 0 := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, ← (hG₁ 0).deriv]
      exact gaussian_contactSlope_at_zero_neg hb₀ hwI
    · exact hNear b hb' w hw' t ⟨h,ht.2⟩
  have hn₂ (t : ℝ) (ht : t ∈ Icc (2:ℝ) (5/2)) : g₂ t < 0 :=
    hCurv b hb' w hw' t ⟨(by norm_num : (18/10:ℝ) < 2).trans_le ht.1,
      ht.2.trans_lt (by norm_num)⟩
  obtain ⟨m₁,hm₁,hNeg₁⟩ := exists_uniform_negative_of_compact isCompact_Icc
    ⟨0,by norm_num⟩ (continuous_jet_fixed 1 b w hwI).continuousOn hn₁
  obtain ⟨m₂,hm₂,hNeg₂⟩ := exists_uniform_negative_of_compact isCompact_Icc
    ⟨2,by norm_num⟩ (continuous_jet_fixed 2 b w hwI).continuousOn hn₂
  have hbI : b ∈ Ioo (2:ℝ) (23/10) :=
    ⟨(by norm_num : (2:ℝ) < 2211/1000).trans hb.1,
      hb.2.trans (by norm_num)⟩
  exact publishedMainClaim_of_verified_shape hb hw he hUnique hDecimal hBound hStr
    (s := 1/10) (by norm_num) (by norm_num) (by norm_num) hbI (by norm_num)
    hm₁ hm₂ g₁ g₂ (fun t _ ↦ hG₁ t) (fun t _ ↦ hG₂ t) hNeg₁ hNeg₂

#print axioms publishedMainClaim_of_movable_numeric_signs
end
end MathProofs.SequentialRobustLearning

