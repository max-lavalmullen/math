import MathProofs.EqualMeansFrontier.EqualMeansStrictGlobal
namespace OrderValue
noncomputable section
private theorem strict_unit_decode {a b c : ℝ} (ha : 0≤a) (hab : a≤b) (hbc : b≤c) (hc : c≤1) :
    ∃ y z : ℝ, 0≤y ∧ y≤1 ∧ 0≤z ∧ z≤1 ∧ eqMidB a y=b ∧ eqMidC a y z=c := by
  let y := (b-a)/(1-a)
  let z := (c-b)/(1-b)
  have ab : a≤1 := hab.trans (hbc.trans hc)
  have bb : b≤1 := hbc.trans hc
  have ln (x w : ℝ) (h : x≤w) (h' : w≤1) :
      0≤(w-x)/(1-x) ∧ (w-x)/(1-x)≤1 ∧ x+(1-x)*((w-x)/(1-x))=w := by
    by_cases e : x=1
    · have ew : w=1 := by linarith
      simp [e,ew]
    have pos : 0<1-x := by
      have : x<1 := lt_of_le_of_ne (h.trans h') e
      linarith
    refine ⟨div_nonneg (sub_nonneg.mpr h) pos.le,(div_le_iff₀ pos).2 (by linarith),?_⟩
    field_simp [pos.ne']
    <;> ring
  obtain ⟨y0,y1,Y⟩ := ln a b hab bb
  obtain ⟨z0,z1,Z⟩ := ln b c hbc hc
  have Y' : eqMidB a y=b := Y
  exact ⟨y,z,y0,y1,z0,z1,Y',by simpa only [eqMidC,Y'] using Z⟩


theorem equal_mean_classification_from_tensor
    (cov : BernsteinCover frontierAnalytic frontierUnitBox frontierTensor) :
    EqualMeanClassifies := by
  intro a b c ha hab hbc hc
  obtain ⟨y,z,y0,y1,z0,z1,Y,Z⟩ := strict_unit_decode ha hab hbc hc
  have h := cov a y z ha (hab.trans (hbc.trans hc)) y0 y1 z0 z1
  rcases h with H | ⟨j,J⟩
  · left
    simpa [frontierAnalytic,frontierUnitBox,BernsteinBox.value,Y,Z] using H
  · right
    rw [frontier_tensor_identity,Y,Z] at J
    exact ⟨j,nonneg_of_mul_nonneg_right J (frontier_tensor_scale_pos j)⟩

#print axioms equal_mean_classification_from_tensor
end
end OrderValue
