import MathProofs.OrderValueSharpGlobal.Core.ShoulderMiddleDistance
import MathProofs.OrderValueSharpGlobal.Core.ShoulderInterpolation
import MathProofs.OrderValueThreeExactIntegrable
import MathProofs.OrderValueRareShiftAENonneg
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory
open scoped BigOperators
open Finset
noncomputable section
theorem integral_three_exact_finite_with_middle_panel
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ x, 0≤X x) (py : ∀ y, 0≤Y y) (pz : ∀ z, 0≤Z z) (a c : ℝ) :
    ∃ n m k : ℕ, ∃ A : Law n, ∃ B : Law m, ∃ C : Law k,
      mu A=integralStage P X 0 ∧ mu B=integralStage Q Y 0 ∧ mu C=integralStage S Z 0 ∧
      stop B a=integralStage Q Y a ∧ stop B c=integralStage Q Y c ∧
      stop B ((a+c)/2)=integralStage Q Y ((a+c)/2) ∧
      hF (stop A) (stop B) (stop C)=
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z) ∧
      rF (stop A) (stop B) (stop C)=
        rF (integralStage P X) (integralStage Q Y) (integralStage S Z) := by
  let F := integralStage P X
  let G := integralStage Q Y
  let J := integralStage S Z
  obtain ⟨n,A,am,_,_,_,h1,r1⟩ := integral_middle_exact_stage P X hx ix px G J 0 0
  obtain ⟨m,B,bm,ba,bc,bd,h2,r2⟩ := integral_middle_exact_stage Q Y hy iy py (stop A) J a c
  obtain ⟨k,C,cm,_,_,_,h3,r3⟩ := integral_middle_exact_stage S Z hz iz pz (stop A) (stop B) 0 0
  refine ⟨n,m,k,A,B,C,?_,?_,?_,ba,bc,bd,?_,?_⟩
  · rwa [stop_zero_eq] at am
  · rwa [stop_zero_eq] at bm
  · rwa [stop_zero_eq] at cm
  · change _ = hF F G J
    calc
      _ = hF (stop A) (stop C) (stop B) := hF_swap23 _ _ _
      _ = hF (stop A) J (stop B) := h3
      _ = hF (stop A) (stop B) J := hF_swap23 _ _ _
      _ = hF (stop A) G J := h2
      _ = hF G (stop A) J := hF_swap12 _ _ _
      _ = hF G F J := h1
      _ = _ := hF_swap12 _ _ _
  · change _ = rF F G J
    calc
      _ = rF (stop A) (stop C) (stop B) := rF_swap23 _ _ _
      _ = rF (stop A) J (stop B) := r3
      _ = rF (stop A) (stop B) J := rF_swap23 _ _ _
      _ = rF (stop A) G J := r2
      _ = rF G (stop A) J := rF_swap12 _ _ _
      _ = rF G F J := r1
      _ = _ := rF_swap12 _ _ _


theorem integral_three_exact_finite_with_middle_panel_ae
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z)
    (a c : ℝ) :
    ∃ n m k : ℕ, ∃ A : Law n, ∃ B : Law m, ∃ C : Law k,
      mu A=integralStage P X 0 ∧ mu B=integralStage Q Y 0 ∧ mu C=integralStage S Z 0 ∧
      stop B a=integralStage Q Y a ∧ stop B c=integralStage Q Y c ∧
      stop B ((a+c)/2)=integralStage Q Y ((a+c)/2) ∧
      hF (stop A) (stop B) (stop C)=hF (integralStage P X) (integralStage Q Y) (integralStage S Z) ∧
      rF (stop A) (stop B) (stop C)=rF (integralStage P X) (integralStage Q Y) (integralStage S Z) := by
  have H := integral_three_exact_finite_with_middle_panel P Q S
    (fun x => max (X x) 0) (fun y => max (Y y) 0) (fun z => max (Z z) 0)
    (hx.max measurable_const) (hy.max measurable_const) (hz.max measurable_const)
    (integrable_stage_max P ix 0) (integrable_stage_max Q iy 0) (integrable_stage_max S iz 0)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) a c
  rwa [integralStage_nonneg_version P X px,integralStage_nonneg_version Q Y py,
    integralStage_nonneg_version S Z pz] at H

theorem finite_middle_distance_stage {n : ℕ} (X : Law n) {a c : ℝ} (h : a<c) :
    (∑ i,X.p i*min |X.x i-a| |X.x i-c|)=
    2*stop X a-2*stop X ((a+c)/2)+2*stop X c-mu X-c := by
  simp_rw [shoulder_distance_stage_point h]
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,mul_assoc,←sum_mul,X.mass,one_mul]
  have E (t : ℝ) : (∑ i,X.p i*(2*max (X.x i) t))=2*stop X t := by
    have H (i : Fin n) : X.p i*(2*max (X.x i) t)=2*(X.p i*max (X.x i) t) := by ring
    simp_rw [H]
    rw [←mul_sum]
    rfl
  rw [E,E,E]
  rfl

theorem integral_middle_distance_stage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω→ℝ)
    (iy : Integrable Y P) (py : ∀ᵐ y ∂P, 0≤Y y) {a c : ℝ} (h : a<c) :
    (∫ y,min |Y y-a| |Y y-c| ∂P)=
      2*integralStage P Y a-2*integralStage P Y ((a+c)/2)+
        2*integralStage P Y c-integralStage P Y 0-c := by
  have H : integralStage P Y 0=(∫ y,Y y ∂P) := by
    unfold integralStage
    apply integral_congr_ae
    filter_upwards [py] with y q
    exact max_eq_left q
  let A : Ω→ℝ := fun y => 2*max (Y y) a
  let B : Ω→ℝ := fun y => 2*max (Y y) ((a+c)/2)
  let C : Ω→ℝ := fun y => 2*max (Y y) c
  have ia : Integrable A P := (integrable_stage_max P iy a).const_mul 2
  have ib : Integrable B P := (integrable_stage_max P iy ((a+c)/2)).const_mul 2
  have ic : Integrable C P := (integrable_stage_max P iy c).const_mul 2
  have E : (fun y => min |Y y-a| |Y y-c|) =
    ((A-B)+C-Y)-(fun _ : Ω => c) := by
    funext y
    simpa only [A,B,C,Pi.sub_apply,Pi.add_apply] using shoulder_distance_stage_point (t:=Y y) h
  rw [E]
  change (∫ y, ((A-B)+C-Y) y-(fun _ : Ω => c) y ∂P)=_
  rw [integral_sub (((ia.sub ib).add ic).sub iy) (integrable_const c)]
  simp only [Pi.sub_apply,Pi.add_apply]
  have F := integral_sub ((ia.sub ib).add ic) iy
  simp only [Pi.sub_apply,Pi.add_apply] at F
  rw [F]
  have G := integral_add (ia.sub ib) ic
  simp only [Pi.sub_apply,Pi.add_apply] at G
  rw [G,integral_sub ia ib]
  dsimp [A,B,C]
  rw [integral_const_mul,integral_const_mul,integral_const_mul,←H,integral_const]
  have i1 : P.real Set.univ=1 := by simp [measureReal_def]
  rw [i1,one_smul]
  rfl

#print axioms integral_three_exact_finite_with_middle_panel
#print axioms integral_three_exact_finite_with_middle_panel_ae
#print axioms finite_middle_distance_stage
#print axioms integral_middle_distance_stage
end
end SharpIntervals
