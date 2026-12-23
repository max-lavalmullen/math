import MathProofs.OrderValueManySure.ManySureIntegral
import MathProofs.OrderValueExactTransfer
namespace ManySure
open OrderValue MeasureTheory Set Filter Topology
noncomputable section

def actualLoss (m : ℕ) (A B : ℝ→ℝ) :=
  ((m:ℝ)+1)*(1-hiddenOrder (maps (0:Fin (m+2)) 1 A B)/
    revealedOrder (maps (0:Fin (m+2)) 1 A B))

theorem actual_loss_formula (m : ℕ) (A B : ℝ→ℝ) (hA0 : A 0=1) (hB0 : B 0=1)
    (hA : ∀ t,1≤A t) (hB : ∀ t,1≤B t) :
    actualLoss m A B=((m:ℝ)+1)*(1-hidden m A B (A 1-1) (B 1-1)/
      revealed m A B (A 1-1) (B 1-1)) := by
  have H : (0:Fin (m+2))≠1 := by
    intro E
    have H := congrArg Fin.val E
    simp at H
  unfold actualLoss
  rw [actual_hidden_formula m 0 1 A B H hA0 hB0 hA hB,
    actual_revealed_formula m 0 1 A B H hA0 hB0 hA hB]

theorem finite_actual_formula {n p : ℕ} (m : ℕ) (X : Law n) (Y : Law p) (mx : mu X=1) (my : mu Y=1) :
    actualLoss m (stop X) (stop Y)=((m:ℝ)+1)*(1-hidden m (stop X) (stop Y) (stop X 1-1) (stop Y 1-1)/
      revealed m (stop X) (stop Y) (stop X 1-1) (stop Y 1-1)) := by
  apply actual_loss_formula m (stop X) (stop Y) ((TwoSureSharp.stop_at_zero X).trans mx) ((TwoSureSharp.stop_at_zero Y).trans my)
  · intro t; rw [←mx]; exact stop_ge_mu X t
  · intro t; rw [←my]; exact stop_ge_mu Y t

theorem finite_actual_rate {n p : ℕ} (m : ℕ) (X : Law n) (Y : Law p) (mx : mu X=1) (my : mu Y=1) :
    actualLoss m (stop X) (stop Y)≤c := by
  rw [finite_actual_formula m X Y mx my]
  exact finite_rate X Y mx my

theorem integrable_actual_exact {ΩA ΩB : Type*} [MeasurableSpace ΩA] [MeasurableSpace ΩB]
    (PA : Measure ΩA) (PB : Measure ΩB) [IsProbabilityMeasure PA] [IsProbabilityMeasure PB]
    (XA : ΩA→ℝ) (XB : ΩB→ℝ) (hA : Measurable XA) (hB : Measurable XB)
    (iA : Integrable XA PA) (iB : Integrable XB PB) (nA : ∀ᵐ t ∂PA,0≤XA t) (nB : ∀ᵐ t ∂PB,0≤XB t)
    (m : ℕ) (ma : integralStage PA XA 0=1) (mb : integralStage PB XB 0=1) :
    ∃ (n p : ℕ) (X : Law n) (Y : Law p),mu X=1 ∧ mu Y=1 ∧
      actualLoss m (integralStage PA XA) (integralStage PB XB)=actualLoss m (stop X) (stop Y) := by
  obtain ⟨n,p,X,Y,mx,my,H,R⟩:=integral_scalar_exact PA PB XA XB hA hB iA iB nA nB m ma mb
  refine ⟨n,p,X,Y,mx,my,?_⟩
  rw [actual_loss_formula m _ _ ma mb (integral_stage_unit_ge PA XA hA iA nA ma)
      (integral_stage_unit_ge PB XB hB iB nB mb),finite_actual_formula m X Y mx my,H,R]

theorem integrable_actual_rate {ΩA ΩB : Type*} [MeasurableSpace ΩA] [MeasurableSpace ΩB]
    (PA : Measure ΩA) (PB : Measure ΩB) [IsProbabilityMeasure PA] [IsProbabilityMeasure PB]
    (XA : ΩA→ℝ) (XB : ΩB→ℝ) (hA : Measurable XA) (hB : Measurable XB)
    (iA : Integrable XA PA) (iB : Integrable XB PB) (nA : ∀ᵐ t ∂PA,0≤XA t) (nB : ∀ᵐ t ∂PB,0≤XB t)
    (m : ℕ) (ma : integralStage PA XA 0=1) (mb : integralStage PB XB 0=1) :
    actualLoss m (integralStage PA XA) (integralStage PB XB)≤c := by
  obtain ⟨n,p,X,Y,mx,my,H⟩ := integrable_actual_exact PA PB XA XB hA hB iA iB nA nB m ma mb
  rw [H]
  exact finite_actual_rate m X Y mx my

def integralLosses (m : ℕ) : Set ℝ := {r | ∃ (PA PB : Measure ℝ) (A B : ℝ→ℝ),
  IsProbabilityMeasure PA ∧ IsProbabilityMeasure PB ∧ Measurable A ∧ Measurable B ∧
  Integrable A PA ∧ Integrable B PB ∧ (∀ᵐ t ∂PA,0≤A t) ∧ (∀ᵐ t ∂PB,0≤B t) ∧
  integralStage PA A 0=1 ∧ integralStage PB B 0=1 ∧
  r=actualLoss m (integralStage PA A) (integralStage PB B)}

theorem exact_loss_sets (m : ℕ) : integralLosses m=losses m := by
  ext r
  constructor
  · rintro ⟨PA,PB,A,B,hPA,hPB,hA,hB,iA,iB,nA,nB,ma,mb,rfl⟩
    letI := hPA
    letI := hPB
    obtain ⟨n,p,X,Y,mx,my,H⟩ := integrable_actual_exact PA PB A B hA hB iA iB nA nB m ma mb
    exact ⟨n,p,X,Y,mx,my,H.trans (finite_actual_formula m X Y mx my)⟩
  · rintro ⟨n,p,X,Y,mx,my,rfl⟩
    refine ⟨atomicMeasure X,atomicMeasure Y,nonnegId,nonnegId,inferInstance,inferInstance,
      measurable_id.max measurable_const,measurable_id.max measurable_const,
      integrable_atomic X _,integrable_atomic Y _,Eventually.of_forall (fun t=>le_max_right t 0),
      Eventually.of_forall (fun t=>le_max_right t 0),?_,?_,?_⟩
    · rw [atomic_nonnegId_stage,TwoSureSharp.stop_at_zero,mx]
    · rw [atomic_nonnegId_stage,TwoSureSharp.stop_at_zero,my]
    · have hX : integralStage (atomicMeasure X) nonnegId=stop X := atomic_nonnegId_stage X
      have hY : integralStage (atomicMeasure Y) nonnegId=stop Y := atomic_nonnegId_stage Y
      rw [hX,hY,finite_actual_formula m X Y mx my]

theorem integrable_sharp_asymptotic :
    Tendsto (fun m=>sSup (integralLosses m)) atTop (𝓝 (Real.sqrt 11-3)) := by
  simpa only [exact_loss_sets,lossSup,c] using lossSup_limit

theorem integrable_uniform_bound (m : ℕ) (r : ℝ) (hr : r∈integralLosses m) :
    r≤Real.sqrt 11-3 := by
  rw [exact_loss_sets] at hr
  obtain ⟨n,p,X,Y,mx,my,rfl⟩:=hr
  exact finite_rate X Y mx my

#print axioms finite_actual_rate
#print axioms integrable_actual_rate
#print axioms exact_loss_sets
#print axioms integrable_sharp_asymptotic
#print axioms integrable_uniform_bound
end
end ManySure
