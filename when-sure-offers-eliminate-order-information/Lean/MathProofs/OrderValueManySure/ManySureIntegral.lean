import MathProofs.OrderValueManySure.ManySureAsymptotic
import MathProofs.OrderValueManySure.ManySureRevealedAverage
import MathProofs.OrderValueSharpExpressionCompression
namespace ManySure
open OrderValue MeasureTheory Set
open scoped BigOperators
noncomputable section

def pairPanel (m : ℕ) (y : ℝ) : Finset ℝ :=
  insert 1 (insert (1+y) ((Finset.range m).image (fun j=>cutoff j y)))

theorem integral_pair_panel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω→ℝ) (hX : Measurable X) (iX : Integrable X P)
    (nX : ∀ᵐ t ∂P,0≤X t) (m : ℕ) (y : ℝ) :
    ∃ (n : ℕ) (L : Law n),mu L=integralStage P X 0 ∧
      ∀ t∈pairPanel m y,stop L t=integralStage P X t := by
  let Q := (pairPanel m y).toList
  obtain ⟨L,hm,H⟩:=integral_stage_sharp_any_panel_ae P X hX iX nX (fun i : Fin Q.length=>Q.get i)
  refine ⟨_,L,hm,fun t ht=>?_⟩
  have E : t∈Q := by simpa [Q] using ht
  obtain ⟨i,hi⟩:=List.mem_iff_get.1 E
  rw [←hi]
  exact H i

theorem integral_stage_unit_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω→ℝ) (hX : Measurable X) (iX : Integrable X P)
    (nX : ∀ᵐ t ∂P,0≤X t) (h0 : integralStage P X 0=1) (t : ℝ) :
    1 ≤ integralStage P X t := by
  obtain ⟨L,hm,H⟩:=integral_stage_sharp_any_panel_ae P X hX iX nX (fun _ : Fin 1=>t)
  rw [←H 0,←h0,←hm]
  exact stop_ge_mu L t

theorem integral_scalar_exact {ΩA ΩB : Type*} [MeasurableSpace ΩA] [MeasurableSpace ΩB]
    (PA : Measure ΩA) (PB : Measure ΩB) [IsProbabilityMeasure PA] [IsProbabilityMeasure PB]
    (XA : ΩA→ℝ) (XB : ΩB→ℝ) (hA : Measurable XA) (hB : Measurable XB)
    (iA : Integrable XA PA) (iB : Integrable XB PB) (nA : ∀ᵐ t ∂PA,0≤XA t) (nB : ∀ᵐ t ∂PB,0≤XB t)
    (m : ℕ) (ma : integralStage PA XA 0=1) (mb : integralStage PB XB 0=1) :
    let A := integralStage PA XA
    let B := integralStage PB XB
    ∃ (n p : ℕ) (X : Law n) (Y : Law p),mu X=1 ∧ mu Y=1 ∧
      hidden m A B (A 1-1) (B 1-1)=hidden m (stop X) (stop Y) (stop X 1-1) (stop Y 1-1) ∧
      revealed m A B (A 1-1) (B 1-1)=revealed m (stop X) (stop Y) (stop X 1-1) (stop Y 1-1) := by
  dsimp only
  let A := integralStage PA XA
  let B := integralStage PB XB
  let x := A 1-1
  let y := B 1-1
  obtain ⟨n,X,mX,hX⟩:=integral_pair_panel PA XA hA iA nA m y
  obtain ⟨p,Y,mY,hY⟩:=integral_pair_panel PB XB hB iB nB m x
  have X1 : stop X 1=A 1 := hX 1 (by simp [pairPanel])
  have Y1 : stop Y 1=B 1 := hY 1 (by simp [pairPanel])
  refine ⟨n,p,X,Y,mX.trans ma,mY.trans mb,?_,?_⟩
  · change hidden m A B x y=_
    rw [X1,Y1]
    unfold hidden hn
    have H : (∑ j∈Finset.range m,weight j*(stop X (cutoff j y)+stop Y (cutoff j x))) =
      ∑ j∈Finset.range m,weight j*(A (cutoff j y)+B (cutoff j x)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hX _ (by unfold pairPanel; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj))),
        hY _ (by unfold pairPanel; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)))]
    change _ = (2+x+y+_)/_
    rw [H]
  · change revealed m A B x y=_
    rw [X1,Y1]
    unfold revealed rn
    change _ = (2+x+y+(m:ℝ)/2*(stop X (1+y)+stop Y (1+x)))/_
    rw [hX _ (by simp [pairPanel]),hY _ (by simp [pairPanel])]

#print axioms integral_scalar_exact
end
end ManySure
