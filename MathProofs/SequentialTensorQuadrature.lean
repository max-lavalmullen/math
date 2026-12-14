import MathProofs.SequentialCompositeQuadrature
import Mathlib.MeasureTheory.Integral.Prod

/-! Tensorize the certified panel errors without differentiating a
numerically integrated function. Positive weights preserve the inner error. -/
open scoped Topology BigOperators
open MeasureTheory Set Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem compositePanelRule_sub (a b : ℝ) (n : ℕ) (f g : ℝ → ℝ) :
    compositePanelRule a b n f-compositePanelRule a b n g =
      compositePanelRule a b n (fun x ↦ f x-g x) := by
  unfold compositePanelRule affinePanelRule rationalPanelRule
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [←mul_sub,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem compositePanelRule_const (a b v : ℝ) {n : ℕ} (hn : 0 < n) :
    compositePanelRule a b n (fun _ ↦ v) = (b-a)*v := by
  unfold compositePanelRule affinePanelRule rationalPanelRule
  have hW : (∑ k : Fin 10, positivePanelWeight k*(v+v)) = v+v := by
    rw [←Finset.sum_mul,positivePanelWeight_sum,one_mul]
  simp only [hW,Finset.sum_const,Finset.card_range,nsmul_eq_mul,panelStep]
  have hN : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

theorem compositePanelRule_mono {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n)
    {f g : ℝ → ℝ} (h : ∀ x ∈ Icc a b, f x ≤ g x) :
    compositePanelRule a b n f ≤ compositePanelRule a b n g := by
  unfold compositePanelRule affinePanelRule rationalPanelRule
  have hs : 0 ≤ panelStep a b n/2 :=
    div_nonneg (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)) (by norm_num)
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ hs
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left (add_le_add
    (h _ (panelNode_mem hab hn (Finset.mem_range.mp hj) (positivePanelNode_mem k)))
    (h _ (panelNode_mem hab hn (Finset.mem_range.mp hj) (negativePanelNode_mem k))))
    (positivePanelWeight_pos k).le

theorem compositePanelRule_diff_le {a b ε : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n)
    {f g : ℝ → ℝ} (h : ∀ x ∈ Icc a b, |f x-g x| ≤ ε) :
    |compositePanelRule a b n f-compositePanelRule a b n g| ≤ (b-a)*ε := by
  rw [compositePanelRule_sub,abs_le]
  have H₁ := compositePanelRule_mono hab hn (f := fun _ ↦ -ε) (g := fun x ↦ f x-g x)
    (fun x hx ↦ (abs_le.mp (h x hx)).1)
  have H₂ := compositePanelRule_mono hab hn (g := fun _ ↦ ε) (f := fun x ↦ f x-g x)
    (fun x hx ↦ (abs_le.mp (h x hx)).2)
  rw [compositePanelRule_const _ _ _ hn] at H₁ H₂
  exact ⟨by linarith only [H₁],H₂⟩

theorem continuous_compositePanelRule_param {f : ℝ → ℝ → ℝ}
    {a b : ℝ} {n : ℕ} (hf : ∀ y, Continuous fun x ↦ f x y) :
    Continuous fun x ↦ compositePanelRule a b n (f x) := by
  unfold compositePanelRule affinePanelRule rationalPanelRule
  fun_prop

theorem integral_compositePanelRule_comm {f : ℝ → ℝ → ℝ}
    (a b c d : ℝ) (n : ℕ) (hf : ∀ y, Continuous fun x ↦ f x y) :
    (∫ x in a..b, compositePanelRule c d n (f x)) =
      compositePanelRule c d n (fun y ↦ ∫ x in a..b, f x y) := by
  unfold compositePanelRule affinePanelRule rationalPanelRule
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finset_sum]
    · congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add]
      all_goals try exact (hf _).intervalIntegrable _ _
    · intro k _
      exact (continuous_const.mul ((hf _).add (hf _))).intervalIntegrable _ _
  · intro j _
    exact (continuous_const.mul (continuous_finset_sum _ fun k _ ↦
      continuous_const.mul ((hf _).add (hf _)))).intervalIntegrable _ _

theorem intervalIntegrable_iterated_of_continuous {f : ℝ × ℝ → ℝ}
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hf : Continuous f) :
    IntervalIntegrable (fun x ↦ ∫ y in c..d, f (x,y)) volume a b := by
  let S := Ioc a b
  let T := Ioc c d
  have hc : IntegrableOn f (Icc a b ×ˢ Icc c d) ((volume : Measure ℝ).prod volume) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h : Integrable f ((volume.restrict S).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict,←IntegrableOn]
    exact hc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hcd]
  exact h.integral_prod_left

def compositeNode (a b : ℝ) (n : ℕ) (p : Fin n × Fin 10 × Bool) : ℝ :=
  panelCenter a b n p.1 + panelStep a b n/2 *
    (if p.2.2 then positivePanelNode p.2.1 else -positivePanelNode p.2.1)

def compositeWeight (a b : ℝ) (n : ℕ) (p : Fin n × Fin 10 × Bool) : ℝ :=
  panelStep a b n/2*positivePanelWeight p.2.1

theorem compositePanelRule_eq_sum (a b : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    compositePanelRule a b n f =
      ∑ p : Fin n × Fin 10 × Bool, compositeWeight a b n p*f (compositeNode a b n p) := by
  unfold compositePanelRule affinePanelRule rationalPanelRule
  rw [Fintype.sum_prod_type,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  simp [compositeWeight,compositeNode,Fintype.sum_bool]
  ring

theorem tensorPanelRule_error {a b c d Mx My : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hMx : 0 ≤ Mx) (hMy : 0 ≤ My) {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hx : ∀ y ∈ Icc c d, ∀ j < nx,
      HasPanelExtension (fun x ↦ f (x,y)) (panelCenter a b nx j) (panelStep a b nx/2) Mx)
    (hy : ∀ x ∈ Icc a b, ∀ j < ny,
      HasPanelExtension (fun y ↦ f (x,y)) (panelCenter c d ny j) (panelStep c d ny/2) My) :
    |(∫ x in a..b, ∫ y in c..d, f (x,y)) -
      compositePanelRule a b nx (fun x ↦ compositePanelRule c d ny (fun y ↦ f (x,y)))| ≤
      (b-a)*(d-c)*(Mx+My)/(2*10^13) := by
  let g (x y : ℝ) := f (x,y)
  let I₁ (x : ℝ) := ∫ y in c..d, g x y
  let T₁ (x : ℝ) := compositePanelRule c d ny (g x)
  let I₂ (y : ℝ) := ∫ x in a..b, g x y
  let T₂ (y : ℝ) := compositePanelRule a b nx (fun x ↦ g x y)
  have hGx (y : ℝ) : Continuous (fun x ↦ g x y) := hf.comp (continuous_id.prodMk continuous_const)
  have hGy (x : ℝ) : Continuous (g x) := hf.comp (continuous_const.prodMk continuous_id)
  have hT : Continuous T₁ := continuous_compositePanelRule_param hGx
  have hbound (x : ℝ) (hx' : x ∈ Icc a b) :
      |I₁ x-T₁ x| ≤ (d-c)*My/(2*10^13) :=
    compositePanelRule_error hcd hMy hny (hGy x) (hy x hx')
  have hbound' (y : ℝ) (hy' : y ∈ Icc c d) :
      |I₂ y-T₂ y| ≤ (b-a)*Mx/(2*10^13) :=
    compositePanelRule_error hab hMx hnx (hGx y) (hx y hy')
  have H₀ : |(∫ x in a..b, I₁ x)-(∫ x in a..b,T₁ x)| ≤
      (d-c)*My/(2*10^13)*(b-a) := by
    rw [←intervalIntegral.integral_sub (intervalIntegrable_iterated_of_continuous hab hcd hf)
      (hT.intervalIntegrable _ _)]
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (f := fun x ↦ I₁ x-T₁ x) (C := (d-c)*My/(2*10^13))
      (fun x hx' ↦ by
        rw [uIoc_of_le hab] at hx'
        rw [Real.norm_eq_abs]
        exact hbound x ⟨hx'.1.le,hx'.2⟩)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using H
  have H₁ : |(∫ x in a..b,T₁ x)-compositePanelRule a b nx T₁| ≤
      (d-c)*((b-a)*Mx/(2*10^13)) := by
    rw [show (∫ x in a..b,T₁ x) = compositePanelRule c d ny I₂ from
      integral_compositePanelRule_comm _ _ _ _ _ hGx]
    have hEq : compositePanelRule a b nx T₁ = compositePanelRule c d ny T₂ := by
      unfold T₁ T₂
      simp_rw [compositePanelRule_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro jy _
      apply Finset.sum_congr rfl
      intro jx _
      ring
    rw [hEq]
    exact compositePanelRule_diff_le hcd hny hbound'
  change |(∫ x in a..b,I₁ x)-compositePanelRule a b nx T₁| ≤ _
  rw [show (∫ x in a..b,I₁ x)-compositePanelRule a b nx T₁ =
    ((∫ x in a..b,I₁ x)-(∫ x in a..b,T₁ x)) +
    ((∫ x in a..b,T₁ x)-compositePanelRule a b nx T₁) by ring]
  exact (abs_add_le ..).trans ((add_le_add H₀ H₁).trans_eq (by ring))

#print axioms tensorPanelRule_error
end
end MathProofs.SequentialRobustLearning
