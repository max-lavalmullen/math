import MathProofs.OrderValueKnotMixture
import Mathlib.Data.Fin.Tuple.Sort

namespace OrderValue
open MeasureTheory
noncomputable section

theorem seven_knots_pool_four (g w : Fin 7 → ℝ)
    (hg : Monotone g) (h0 : 0≤g 0) (hw : ∀ i,0≤w i) (hm : ∑ i,w i=1) :
    ∃ X : Law 4, ∀ j, stop X (g j)=∑ k,w k*max (g k) (g j) := by
  let l : Fin 4 → Fin 7 := ![0,2,4,6]
  let r : Fin 4 → Fin 7 := ![1,3,5,6]
  let v : Fin 4 → ℝ := ![w 1,w 3,w 5,0]
  have mass : ∑ i, (w (l i)+v i)=1 := by
    rw [Fin.sum_univ_succ] at hm
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hm ⊢
    dsimp [l,v,Fin.succ]
    change w 0+(w 1+(w 2+(w 3+(w 4+(w 5+(w 6+0))))))=1 at hm
    change w 0+w 1+(w 2+w 3+(w 4+w 5+(w 6+0+0)))=1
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

/-- Four atoms suffice to match the mean and five nonnegative hinges. -/
theorem finite_law_four_point_panel {n : ℕ} (X : Law n)
    (t : Fin 5 → ℝ) (tn : ∀ j,0≤t j) :
    ∃ Y : Law 4, stop Y 0=stop X 0 ∧ ∀ j,stop Y (t j)=stop X (t j) := by
  let s := Tuple.sort t
  let u : Fin 5 → ℝ := t ∘ s
  have hu : Monotone u := Tuple.monotone_sort t
  let B := max (u 4) (∑ i,X.x i)
  let g : Fin 7 → ℝ := ![0,u 0,u 1,u 2,u 3,u 4,B]
  have hm : Monotone g := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact tn _
    · exact hu (by decide : (0:Fin 5)≤1)
    · exact hu (by decide : (1:Fin 5)≤2)
    · exact hu (by decide : (2:Fin 5)≤3)
    · exact hu (by decide : (3:Fin 5)≤4)
    · exact le_max_left _ _
  have hx (i : Fin n) : X.x i≤g (Fin.last 6) :=
    (Finset.single_le_sum (f:=X.x) (fun j _ => X.xp j) (Finset.mem_univ i)).trans (le_max_right _ _)
  obtain ⟨w,hw,wt,he⟩ := finite_law_on_knots X g hm rfl hx
  obtain ⟨Y,hY⟩ := seven_knots_pool_four g w hm (by change (0:ℝ)≤0; exact le_rfl) hw wt
  have hp (i : Fin 7) : stop Y (g i)=stop X (g i) := (hY i).trans (he i)
  refine ⟨Y,hp 0,?_⟩
  intro j
  have hj (i : Fin 5) : g ⟨i.val+1,by omega⟩=t (s i) := by
    fin_cases i <;> rfl
  simpa only [hj,Equiv.apply_symm_apply] using hp ⟨(s.symm j).val+1,by omega⟩

theorem integral_stage_four_point_panel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hy : Measurable Y) (iy : Integrable Y P) (py : ∀ x, 0≤Y x)
    (t : Fin 5 → ℝ) (tn : ∀ j,0≤t j) :
    ∃ X : Law 4, stop X 0=integralStage P Y 0 ∧
      ∀ j,stop X (t j)=integralStage P Y (t j) := by
  obtain ⟨M,m,H⟩ := integral_stage_bounded_exact_panel P Y hy iy py t
  obtain ⟨X,e0,E⟩ := finite_law_four_point_panel M t tn
  exact ⟨X,e0.trans m,fun j => (E j).trans (H j)⟩

#print axioms integral_stage_four_point_panel
end
end OrderValue
