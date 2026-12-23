import MathProofs.OrderValueBernsteinRoot

namespace OrderValue
noncomputable section

def frontierUnitBox : BernsteinBox := ⟨0,1,0,1,0,1⟩
def frontierAnalytic (p : ℝ × ℝ × ℝ) :=
  equalFrontierBox p.1 (eqMidB p.1 p.2.1) (eqMidC p.1 p.2.1 p.2.2)

private theorem unit_decode {a b c : ℝ} (ha : 0≤a) (hab : a≤b) (hbc : b≤c) (hc : c≤1) :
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

theorem frontier_sorted_from_tensor
    (cov : BernsteinCover frontierAnalytic frontierUnitBox frontierTensor)
    {a b c : ℝ} (ha : 0≤a) (hab : a≤b) (hbc : b≤c) (hc : c≤1) :
    0≤equalStageEnvelope (4*equalFrontierLambda) a (1+b) (1+c)+
      equalStageEnvelope (4*equalFrontierLambda) b (1+a) (1+c)+
      equalStageEnvelope (4*equalFrontierLambda) c (1+a) (1+b) := by
  apply equal_frontier_sorted_of_cover _ ha hab hbc hc
  intro a b c ha hab hbc hc
  obtain ⟨y,z,y0,y1,z0,z1,Y,Z⟩ := unit_decode ha hab hbc hc
  have h := cov a y z ha (hab.trans (hbc.trans hc)) y0 y1 z0 z1
  rcases h with H | ⟨j,J⟩
  · left
    simpa [frontierAnalytic,frontierUnitBox,BernsteinBox.value,Y,Z] using H
  · right
    rw [frontier_tensor_identity,Y,Z] at J
    exact ⟨j,nonneg_of_mul_nonneg_right J (frontier_tensor_scale_pos j)⟩

def symFrontierSum (a b c : ℝ) :=
  equalStageEnvelope (4*equalFrontierLambda) a (1+min b c) (1+max b c)+
  equalStageEnvelope (4*equalFrontierLambda) b (1+min c a) (1+max c a)+
  equalStageEnvelope (4*equalFrontierLambda) c (1+min a b) (1+max a b)

theorem sym_frontier_swap12 (a b c : ℝ) : symFrontierSum a b c=symFrontierSum b a c := by
  unfold symFrontierSum
  rw [min_comm c a,max_comm c a,min_comm b a,max_comm b a,min_comm c b,max_comm c b]
  ring

theorem sym_frontier_swap23 (a b c : ℝ) : symFrontierSum a b c=symFrontierSum a c b := by
  unfold symFrontierSum
  rw [min_comm c b,max_comm c b,min_comm b a,max_comm b a,min_comm c a,max_comm c a]
  ring

theorem frontier_general_from_tensor
    (cov : BernsteinCover frontierAnalytic frontierUnitBox frontierTensor)
    {a b c : ℝ} (a0 : 0≤a) (a1 : a≤1) (b0 : 0≤b) (b1 : b≤1) (c0 : 0≤c) (c1 : c≤1) :
    0≤symFrontierSum a b c := by
  have S {x y z : ℝ} (h0 : 0≤x) (hxy : x≤y) (hyz : y≤z) (h1 : z≤1) : 0≤symFrontierSum x y z := by
    unfold symFrontierSum
    rw [min_eq_left hyz,max_eq_right hyz,min_eq_right (hxy.trans hyz),max_eq_left (hxy.trans hyz),
      min_eq_left hxy,max_eq_right hxy]
    exact frontier_sorted_from_tensor cov h0 hxy hyz h1
  rcases le_total a b with ab | ba
  · rcases le_total b c with bc | cb
    · exact S a0 ab bc c1
    · rcases le_total a c with ac | ca
      · rw [sym_frontier_swap23]
        exact S a0 ac cb b1
      · rw [sym_frontier_swap23, sym_frontier_swap12]
        exact S c0 ca ab b1
  · rcases le_total a c with ac | ca
    · rw [sym_frontier_swap12]
      exact S b0 ba ac c1
    · rcases le_total b c with bc | cb
      · rw [sym_frontier_swap12,sym_frontier_swap23]
        exact S b0 bc ca a1
      · rw [sym_frontier_swap12,sym_frontier_swap23,sym_frontier_swap12]
        exact S c0 cb ba a1

#print axioms frontier_general_from_tensor
end
end OrderValue
