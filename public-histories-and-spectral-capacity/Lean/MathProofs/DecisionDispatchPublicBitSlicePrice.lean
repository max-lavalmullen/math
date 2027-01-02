import MathProofs.DecisionDispatchPersuasionJointDual
namespace DecisionDispatch
open Set Finset
noncomputable section
/-- Allow a branch to have a zero shadow price. Otherwise scale the
ordinary signed support by the branch's positive even price. -/
theorem public_bit_slice_price (p q C D:ℝ) (m:ℕ) (y:ℝ)
    (hp:0<p) (hq:0<q) (H:∀ t∈Icc (-p) q,0≤C+D*t)
    (z:ℝ×ℝ) (hz:z∈persuasionSlice p q m y)
    (mn:∀ x∈persuasionSlice p q m y,C*z.2+D*z.1≤C*x.2+D*x.1)
    (ε:ℝ) (ep:0<ε):
    ∃ A L:ℝ,(∀ t∈Icc (-p) q,A*t+L≤(C+D*t)*t^m)∧
      C*z.2+D*z.1-ε<A*y+L:=by
  have Cn:0≤C:=by simpa using H 0 ⟨by linarith,hq.le⟩
  by_cases Cp:0<C
  · let d:=D/C
    have minz:∀ x∈persuasionSlice p q m y,z.2+d*z.1≤x.2+d*x.1:=by
      intro x hx
      apply (le_of_mul_le_mul_left _ Cp)
      have E:C*d=D:=by unfold d;field_simp [Cp.ne']
      nlinarith [mn x hx,congrArg (fun a:ℝ=>a*x.1) E,congrArg (fun a:ℝ=>a*z.1) E]
    obtain ⟨A,L,dom,low⟩:=persuasion_slice_support p q m y d hp.le hq.le z hz minz (ε/C) (div_pos ep Cp)
    have E:C*d=D:=by unfold d;field_simp [Cp.ne']
    refine ⟨C*A,C*L,?_,?_⟩
    · intro x hx
      have V:=mul_le_mul_of_nonneg_left (dom x hx) Cp.le
      nlinarith [congrArg (fun a:ℝ=>a*x*x^m) E]
    · have V:=mul_lt_mul_of_pos_left low Cp
      have Q:C*(ε/C)=ε:=by field_simp [Cp.ne']
      nlinarith [congrArg (fun a:ℝ=>a*z.1) E]
  · have E:C=0:=le_antisymm (le_of_not_gt Cp) Cn
    have A:=H (-p) ⟨le_rfl,by linarith⟩
    have B:=H q ⟨by linarith,le_rfl⟩
    rw [E,zero_add] at A B
    have D0:D=0:=by
      have U:0≤D:=nonneg_of_mul_nonneg_left B hq
      have V:D≤0:=nonpos_of_mul_nonneg_left A (by linarith)
      linarith
    refine ⟨0,0,?_,?_⟩
    · intro t _;simp [E,D0]
    · simp [E,D0,ep]
#print axioms public_bit_slice_price
end
end DecisionDispatch
