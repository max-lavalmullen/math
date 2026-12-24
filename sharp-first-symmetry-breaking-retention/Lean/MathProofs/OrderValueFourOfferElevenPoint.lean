import MathProofs.OrderValueFourOfferCompression
import MathProofs.OrderValueKnotMixture
import Mathlib.Data.Fin.Tuple.Sort
namespace OrderValue
open MeasureTheory
noncomputable section

/-- Pool adjacent knots; every panel hinge is affine between each pair. -/
theorem twentyone_knots_pool_eleven (g w : Fin 21 → ℝ)
    (hg : Monotone g) (h0 : 0≤g 0) (hw : ∀ i,0≤w i) (hm : ∑ i,w i=1) :
    ∃ X : Law 11, ∀ j, stop X (g j)=∑ k,w k*max (g k) (g j) := by
  let l : Fin 11 → Fin 21 := ![0,2,4,6,8,10,12,14,16,18,20]
  let r : Fin 11 → Fin 21 := ![1,3,5,7,9,11,13,15,17,19,20]
  let v : Fin 11 → ℝ := ![w 1,w 3,w 5,w 7,w 9,w 11,w 13,w 15,w 17,w 19,0]
  have mass : ∑ i, (w (l i)+v i)=1 := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at hm ⊢
    dsimp [l,v,Fin.succ]
    change w 0+(w 1+(w 2+(w 3+(w 4+(w 5+(w 6+(w 7+(w 8+(w 9+(w 10+(w 11+(w 12+(w 13+(w 14+(w 15+(w 16+(w 17+(w 18+(w 19+(w 20+(0)))))))))))))))))))))=1 at hm
    change (w 0+w 1)+((w 2+w 3)+((w 4+w 5)+((w 6+w 7)+((w 8+w 9)+((w 10+w 11)+((w 12+w 13)+((w 14+w 15)+((w 16+w 17)+((w 18+w 19)+((w 20+0)+(0)))))))))))=1
    linarith
  obtain ⟨X,H⟩ := hinge_pair_array_pool (g ∘ l) (g ∘ r) (w ∘ l) v
    (fun i => h0.trans (hg (Fin.zero_le _))) (fun i => hg (by fin_cases i <;> decide))
    (fun i => hw _) (fun i => by fin_cases i <;> first | exact hw _ | exact le_rfl) mass
  refine ⟨X,fun j => ?_⟩
  rw [H]
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Function.comp_apply]
    dsimp [l,r,v,Fin.succ]
    ring
  · intro i
    by_cases h : j≤l i
    · exact Or.inl (hg h)
    · right
      apply hg
      have h' : l i<j := lt_of_not_ge h
      change (l i).val < j.val at h'
      change (r i).val ≤ j.val
      fin_cases i <;> simp [l,r] at h' ⊢ <;> omega

/-- Eleven support values suffice for a mean plus nineteen cutoffs. -/
theorem finite_law_eleven_point_panel {n : ℕ} (X : Law n)
    (t : Fin 19 → ℝ) (tn : ∀ j,0≤t j) :
    ∃ Y : Law 11, stop Y 0=stop X 0 ∧ ∀ j,stop Y (t j)=stop X (t j) := by
  let s := Tuple.sort t
  let u : Fin 19 → ℝ := t ∘ s
  have hu : Monotone u := Tuple.monotone_sort t
  let B := max (u 18) (∑ i,X.x i)
  let g : Fin 21 → ℝ := ![0,u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,u 9,u 10,u 11,u 12,u 13,u 14,u 15,u 16,u 17,u 18,B]
  have hm : Monotone g := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact tn _
    · exact hu (by decide : (0:Fin 19)≤1)
    · exact hu (by decide : (1:Fin 19)≤2)
    · exact hu (by decide : (2:Fin 19)≤3)
    · exact hu (by decide : (3:Fin 19)≤4)
    · exact hu (by decide : (4:Fin 19)≤5)
    · exact hu (by decide : (5:Fin 19)≤6)
    · exact hu (by decide : (6:Fin 19)≤7)
    · exact hu (by decide : (7:Fin 19)≤8)
    · exact hu (by decide : (8:Fin 19)≤9)
    · exact hu (by decide : (9:Fin 19)≤10)
    · exact hu (by decide : (10:Fin 19)≤11)
    · exact hu (by decide : (11:Fin 19)≤12)
    · exact hu (by decide : (12:Fin 19)≤13)
    · exact hu (by decide : (13:Fin 19)≤14)
    · exact hu (by decide : (14:Fin 19)≤15)
    · exact hu (by decide : (15:Fin 19)≤16)
    · exact hu (by decide : (16:Fin 19)≤17)
    · exact hu (by decide : (17:Fin 19)≤18)
    · exact le_max_left _ _
  have hx (i : Fin n) : X.x i≤g (Fin.last 20) :=
    (Finset.single_le_sum (f:=X.x) (fun j _ => X.xp j) (Finset.mem_univ i)).trans (le_max_right _ _)
  obtain ⟨w,hw,wt,he⟩ := finite_law_on_knots X g hm rfl hx
  obtain ⟨Y,hY⟩ := twentyone_knots_pool_eleven g w hm (by change (0:ℝ)≤0; exact le_rfl) hw wt
  have hp (i : Fin 21) : stop Y (g i)=stop X (g i) := (hY i).trans (he i)
  refine ⟨Y,hp 0,?_⟩
  intro j
  have hj (i : Fin 19) : g ⟨i.val+1,by omega⟩=t (s i) := by
    fin_cases i <;> rfl
  simpa only [hj,Equiv.apply_symm_apply] using hp ⟨(s.symm j).val+1,by omega⟩

theorem integral_stage_eleven_point_panel_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω→ℝ)
    (hy : Measurable Y) (iy : Integrable Y P) (py : ∀ᵐ y ∂P,0≤Y y)
    (t : Fin 19→ℝ) (tn : ∀ j,0≤t j) :
    ∃ X : Law 11, mu X=integralStage P Y 0 ∧
      ∀ j, stop X (t j)=integralStage P Y (t j) := by
  obtain ⟨M,m,H⟩ := integral_stage_exact_linear_panel_ae P Y hy iy py t
  obtain ⟨X,e0,E⟩ := finite_law_eleven_point_panel M t tn
  rw [stop_zero_eq,stop_zero_eq] at e0
  exact ⟨X,e0.trans m,fun j => (E j).trans (H j)⟩

theorem fourPanel_nonneg (A B C : ℝ→ℝ)
    (a : ∀ t≥0,0≤A t) (b : ∀ t≥0,0≤B t) (c : ∀ t≥0,0≤C t) :
    ∀ j,0≤fourPanel A B C j := by
  have P {F G : ℝ→ℝ} (f : ∀ t≥0,0≤F t) (g : ∀ t≥0,0≤G t) :
      0≤pairF F G := f _ (g 0 le_rfl)
  have V {F G : ℝ→ℝ} (f : ∀ t≥0,0≤F t) (g : ∀ t≥0,0≤G t) :
      0≤avgF F G := by unfold avgF; linarith only [P f g,P g f]
  intro j
  fin_cases j
  · exact a 0 le_rfl
  · exact b 0 le_rfl
  · exact c 0 le_rfl
  · exact P a b
  · exact P a c
  · exact P b a
  · exact P b c
  · exact P c a
  · exact P c b
  · exact V a b
  · exact V a c
  · exact V b c
  · exact a _ (P b c)
  · exact a _ (P c b)
  · exact b _ (P a c)
  · exact b _ (P c a)
  · exact c _ (P a b)
  · exact c _ (P b a)
  · change 0≤hF A B C
    unfold hF
    linarith only [a _ (V b c),b _ (V c a),c _ (V a b)]

theorem stage_at_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω→ℝ) :
    ∀ t≥0,0 ≤ integralStage P Y t := by
  intro t ht; exact integral_nonneg (fun _ => ht.trans (le_max_right _ _))

/-- Four-offer exact finite reduction with eleven points per marginal.
The proof preserves all four means and both optimal payoff values. -/
theorem integral_four_exact_eleven_point
    {Ω0 Ω1 Ω2 Ω3 : Type*}
    [MeasurableSpace Ω0] [MeasurableSpace Ω1] [MeasurableSpace Ω2] [MeasurableSpace Ω3]
    (M0 : Measure Ω0) (M1 : Measure Ω1) (M2 : Measure Ω2) (M3 : Measure Ω3)
    [IsProbabilityMeasure M0] [IsProbabilityMeasure M1] [IsProbabilityMeasure M2] [IsProbabilityMeasure M3]
    (X0 : Ω0→ℝ) (X1 : Ω1→ℝ) (X2 : Ω2→ℝ) (X3 : Ω3→ℝ)
    (h0 : Measurable X0) (h1 : Measurable X1) (h2 : Measurable X2) (h3 : Measurable X3)
    (i0 : Integrable X0 M0) (i1 : Integrable X1 M1) (i2 : Integrable X2 M2) (i3 : Integrable X3 M3)
    (p0 : ∀ᵐ x ∂M0,0≤X0 x) (p1 : ∀ᵐ x ∂M1,0≤X1 x)
    (p2 : ∀ᵐ x ∂M2,0≤X2 x) (p3 : ∀ᵐ x ∂M3,0≤X3 x) :
    let F0:=integralStage M0 X0
    let F1:=integralStage M1 X1
    let F2:=integralStage M2 X2
    let F3:=integralStage M3 X3
    ∃ A B C D : Law 11, mu A=F0 0 ∧ mu B=F1 0 ∧ mu C=F2 0 ∧ mu D=F3 0 ∧
      h4F (stop A) (stop B) (stop C) (stop D)=h4F F0 F1 F2 F3 ∧
      r4F (stop A) (stop B) (stop C) (stop D)=r4F F0 F1 F2 F3 := by
  dsimp only
  let F0:=integralStage M0 X0
  let F1:=integralStage M1 X1
  let F2:=integralStage M2 X2
  let F3:=integralStage M3 X3
  obtain ⟨A,m0,q0⟩ := integral_stage_eleven_point_panel_ae M0 X0 h0 i0 p0
    (fourPanel F1 F2 F3)
    (fourPanel_nonneg F1 F2 F3 (stage_at_nonneg M1 X1) (stage_at_nonneg M2 X2) (stage_at_nonneg M3 X3))
  obtain ⟨B,m1,q1⟩ := integral_stage_eleven_point_panel_ae M1 X1 h1 i1 p1
    (fourPanel F0 F2 F3)
    (fourPanel_nonneg F0 F2 F3 (stage_at_nonneg M0 X0) (stage_at_nonneg M2 X2) (stage_at_nonneg M3 X3))
  obtain ⟨C,m2,q2⟩ := integral_stage_eleven_point_panel_ae M2 X2 h2 i2 p2
    (fourPanel F0 F1 F3)
    (fourPanel_nonneg F0 F1 F3 (stage_at_nonneg M0 X0) (stage_at_nonneg M1 X1) (stage_at_nonneg M3 X3))
  obtain ⟨D,m3,q3⟩ := integral_stage_eleven_point_panel_ae M3 X3 h3 i3 p3
    (fourPanel F0 F1 F2)
    (fourPanel_nonneg F0 F1 F2 (stage_at_nonneg M0 X0) (stage_at_nonneg M1 X1) (stage_at_nonneg M2 X2))
  have E := four_panel_matches F0 F1 F2 F3 (stop A) (stop B) (stop C) (stop D)
    (by rw [stop_zero_eq]; exact m0) (by rw [stop_zero_eq]; exact m1) (by rw [stop_zero_eq]; exact m2) (by rw [stop_zero_eq]; exact m3)
    q0 q1 q2 q3
  exact ⟨A,B,C,D,m0,m1,m2,m3,E.1,E.2⟩

#print axioms twentyone_knots_pool_eleven
#print axioms finite_law_eleven_point_panel
#print axioms integral_stage_eleven_point_panel_ae
#print axioms fourPanel_nonneg
#print axioms integral_four_exact_eleven_point
end
end OrderValue
