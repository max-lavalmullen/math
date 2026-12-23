import MathProofs.OrderValueSharpGlobal.Core.ShoulderIff
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory Filter Topology
noncomputable section

def shoulderBStar : ℝ := 1-optimalA/2
def shoulderCStar : ℝ := 1+optimalA/2

theorem shoulder_fixed_support :
    0≤optimalA ∧ optimalA<shoulderCStar ∧
    0≤shoulderBStar ∧
    shoulderQStar*(shoulderCStar-optimalA)=shoulderBStar-optimalA := by
  have A := candidate_opt_interval
  change (542998588:ℝ)/1000000000≤optimalA ∧ optimalA≤542998590/1000000000 at A
  have d : shoulderCStar-optimalA≠0 := by unfold shoulderCStar; linarith only [A.2]
  have E : (shoulderBStar-optimalA)/(shoulderCStar-optimalA)=shoulderQStar := shoulder_qstar_eq
  refine ⟨by linarith only [A.1],?_,?_,?_⟩
  · unfold shoulderCStar; linarith only [A.2]
  · unfold shoulderBStar; linarith only [A.2]
  · exact ((div_eq_iff d).1 E).symm

theorem shoulder_middle_limit_identities :
    shoulderG 0=shoulderBStar ∧
    2*shoulderG optimalA-2*shoulderG ((optimalA+shoulderCStar)/2)+
      2*shoulderG shoulderCStar-shoulderG 0-shoulderCStar=0 := by
  let a:=optimalA
  let c:=shoulderCStar
  let q:=shoulderQStar
  let m:=(a+c)/2
  have B := shoulder_fixed_support
  have a0 : 0≤a := B.1
  have ac : a<c := B.2.1
  have c0 : 0≤c := a0.trans ac.le
  have am : a≤m := by dsimp [m]; linarith only [ac]
  have mc : m≤c := by dsimp [m]; linarith only [ac]
  have E0 : shoulderG 0=shoulderBStar := by
    change (1-q)*max a 0+q*max c 0=_
    rw [max_eq_left a0,max_eq_left c0]
    linarith only [B.2.2.2]
  have Ea : shoulderG a=shoulderBStar := by
    change (1-q)*max a a+q*max c a=_
    rw [max_self,max_eq_left ac.le]
    linarith only [B.2.2.2]
  have Em : shoulderG m=(1-q)*m+q*c := by
    change (1-q)*max a m+q*max c m=_
    rw [max_eq_right am,max_eq_left mc]
  have Ec : shoulderG c=c := by
    change (1-q)*max a c+q*max c c=_
    rw [max_eq_right ac.le,max_self]
    ring
  refine ⟨E0,?_⟩
  change 2*shoulderG a-2*shoulderG m+2*shoulderG c-shoulderG 0-c=0
  rw [Ea,Em,Ec,E0]
  dsimp [m,q,a,c] at *
  linarith only [B.2.2.2]

/-- The entire near-extremizer classification reduces to five scalar
statistics: two means, the low capped mean, the middle distance to the
fixed binary support, and the high absolute deviation. -/
theorem normalized_integrable_shoulder_five_statistics_iff
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : ℕ→Ω→ℝ) (Y : ℕ→Ξ→ℝ) (Z : ℕ→Γ→ℝ)
    (hx : ∀ i, Measurable (X i)) (hy : ∀ i, Measurable (Y i)) (hz : ∀ i, Measurable (Z i))
    (ix : ∀ i, Integrable (X i) P) (iy : ∀ i, Integrable (Y i) Q) (iz : ∀ i, Integrable (Z i) S)
    (px : ∀ i, ∀ᵐ x ∂P, 0≤X i x) (py : ∀ i, ∀ᵐ y ∂Q, 0≤Y i y) (pz : ∀ i, ∀ᵐ z ∂S, 0≤Z i z)
    (hab : ∀ i, integralStage P (X i) 0 ≤ integralStage Q (Y i) 0)
    (hbc : ∀ i, integralStage Q (Y i) 0 ≤ integralStage S (Z i) 0)
    (hc : ∀ i, integralStage S (Z i) 0=1)
    (hR : ∀ i, 0<rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)))
    (root : FlexibleCoverBox unit) :
    Tendsto (fun i => hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i)))
      atTop (𝓝 ((267+4*Real.sqrt 102)/321)) ↔
    Tendsto (fun i => integralStage P (X i) 0) atTop (𝓝 optimalA) ∧
    Tendsto (fun i => integralStage Q (Y i) 0) atTop (𝓝 shoulderBStar) ∧
    Tendsto (fun i => ∫ x,min (X i x) 1 ∂P) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ y,min |Y i y-optimalA| |Y i y-shoulderCStar| ∂Q) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ z,|Z i z-1| ∂S) atTop (𝓝 0) := by
  let a:=optimalA
  let c:=shoulderCStar
  let b:=shoulderBStar
  let m:=(a+c)/2
  have B := shoulder_fixed_support
  have a0 : 0≤a := B.1
  have ac : a<c := B.2.1
  have c0 : 0≤c := a0.trans ac.le
  have m0 : 0≤m := by dsimp [m]; linarith
  have I := shoulder_middle_limit_identities
  have iff' := normalized_integrable_shoulder_stoploss_iff P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc hR root
  constructor
  · intro l
    obtain ⟨F,G,J⟩ := iff'.1 l
    have F0 : Tendsto (fun i => integralStage P (X i) 0) atTop (𝓝 a) := by
      simpa only [shoulderF,add_zero] using F 0 le_rfl
    have G0 : Tendsto (fun i => integralStage Q (Y i) 0) atTop (𝓝 b) := by
      simpa only [I.1] using G 0 le_rfl
    refine ⟨F0,G0,?_,?_,?_⟩
    · have L := (F0.add_const 1).sub (F 1 zero_le_one)
      have V : a+1-shoulderF 1=0 := by simp [a,shoulderF]
      rw [V] at L
      simp_rw [integral_truncation_identity P _ (ix _) (px _)]
      exact L
    · have L := ((((G a a0).const_mul 2).sub ((G m m0).const_mul 2)).add
        ((G c c0).const_mul 2)).sub (G 0 le_rfl)
      have T := L.sub_const c
      change Tendsto _ atTop (𝓝 (2*shoulderG a-2*shoulderG m+2*shoulderG c-shoulderG 0-c)) at T
      rw [I.2] at T
      have E (i : ℕ) := integral_middle_distance_stage Q (Y i) (iy i) (py i) ac
      change Tendsto (fun i => ∫ y,min |Y i y-a| |Y i y-c| ∂Q) atTop (𝓝 0)
      simp_rw [E]
      exact T
    · have L := ((J 1 zero_le_one).sub_const 1).const_mul 2
      have V : 2*(shoulderJ 1-1)=0 := by norm_num [shoulderJ]
      rw [V] at L
      have E (i : ℕ) := integral_shoulder_abs_deviation S (Z i) (iz i) (pz i) (hc i)
      simp_rw [E]
      exact L
  · rintro ⟨F0,G0,p,D,L⟩
    apply iff'.2
    refine ⟨?_,?_,?_⟩
    · intro t t0
      have E (i : ℕ) := integral_shoulder_low_stage_bound P (X i) (ix i) (px i) t t0
      have el : Tendsto (fun i => integralStage P (X i) 0+t-integralStage P (X i) t) atTop (𝓝 0) :=
        squeeze_zero (fun i => (E i).1) (fun i => (E i).2)
          (by simpa only [mul_zero] using p.const_mul (max t 1))
      simpa only [sub_sub_cancel,sub_zero,shoulderF] using (F0.add_const t).sub el
    · intro t t0
      let q i:=(integralStage Q (Y i) 0-a)/(c-a)
      have ne : c-a≠0 := sub_ne_zero.mpr ac.ne'
      have ql : Tendsto q atTop (𝓝 shoulderQStar) := by
        have T := (G0.sub_const a).div_const (c-a)
        have E : (b-a)/(c-a)=shoulderQStar := shoulder_qstar_eq
        rwa [E] at T
      have vlim : Tendsto (fun i => (1-q i)*max a t+q i*max c t) atTop (𝓝 (shoulderG t)) :=
        ((tendsto_const_nhds.sub ql).mul_const (max a t)).add (ql.mul_const (max c t))
      have el : Tendsto (fun i => 2*(∫ y,min |Y i y-a| |Y i y-c| ∂Q)) atTop (𝓝 0) :=
        by simpa only [mul_zero] using D.const_mul 2
      apply shoulder_real_tendsto_of_eventual_error vlim el
      filter_upwards with i
      have H := integral_shoulder_interpolation Q (Y i) (hy i) (iy i) ac (fun y => max y t) (max_test_lip t)
      have E : (∫ y,Y i y ∂Q)=integralStage Q (Y i) 0 := by
        unfold integralStage
        apply integral_congr_ae
        filter_upwards [py i] with y h
        exact (max_eq_left h).symm
      dsimp only at H
      rw [E] at H
      exact H
    · intro t t0
      apply shoulder_real_tendsto_of_eventual_error (v := fun _ => max 1 t) tendsto_const_nhds L
      exact Eventually.of_forall (fun i => integral_shoulder_high_stage_bound S (Z i) (iz i) t)

#print axioms shoulder_fixed_support
#print axioms shoulder_middle_limit_identities
#print axioms normalized_integrable_shoulder_five_statistics_iff
end
end SharpIntervals
