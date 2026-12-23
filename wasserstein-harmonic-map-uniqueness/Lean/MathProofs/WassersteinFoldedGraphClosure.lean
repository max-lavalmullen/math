import MathProofs.WassersteinFoldedSobolevEstimates
import MathProofs.WassersteinZeroDirichletSupport

/-! A sequence convergent in the interior Sobolev graph admits a
jointly convergent folded extension, by the quantitative bounds. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology InnerProductSpace ContDiff ENNReal NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

theorem w_sob_cut_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set E} (m : MeasurableSet S) (u : Lp H 2 ℒ) :
    ‖vectorLpCut m u‖^2 = ∫ x in S, ‖u x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  calc
    _ = ∫ x : E, S.indicator (fun y ↦ ‖u y‖^2) x := by
      apply integral_congr_ae
      filter_upwards [vectorLpCut_coe m u] with x hx
      rw [hx,real_inner_self_eq_norm_sq]
      by_cases h : x ∈ S <;> simp [h]
    _ = _ := integral_indicator m

theorem gradient_sub_lipschitz_ae {u v : E → ℝ} {C D : ℝ≥0}
    (hu : LipschitzWith C u) (hv : LipschitzWith D v) :
    gradient (u-v) =ᵐ[ℒ] fun x ↦ gradient u x-gradient v x := by
  filter_upwards [hu.ae_differentiableAt (μ := ℒ),hv.ae_differentiableAt (μ := ℒ)] with x h₁ h₂
  unfold gradient
  rw [fderiv_sub h₁ h₂,map_sub]

theorem folded_compact_graph_difference {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    {S : Set E} (mS : MeasurableSet S) (mapF : (ℒ).map F = (2:ℝ≥0∞) • (ℒ).restrict S)
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hd : HasCompactSupport g)
    (hcF : HasCompactSupport (f ∘ F)) (hdF : HasCompactSupport (g ∘ F))
    (af : MemLp (f ∘ F) 2 ℒ) (bf : MemLp (gradient (f ∘ F)) 2 ℒ)
    (ag : MemLp (g ∘ F) 2 ℒ) (bg : MemLp (gradient (g ∘ F)) 2 ℒ) :
    dist (af.toLp _) (ag.toLp _) ^ 2 =
      2*dist (vectorLpCut mS ((smooth_test_l2 hf hc).toLp f))
        (vectorLpCut mS ((smooth_test_l2 hg hd).toLp g)) ^ 2 ∧
    dist (bf.toLp _) (bg.toLp _) ^ 2 ≤
      2*(K:ℝ)^2*dist (vectorLpCut mS ((smooth_gradient_l2 hf hc).toLp (gradient f)))
        (vectorLpCut mS ((smooth_gradient_l2 hg hd).toLp (gradient g))) ^ 2 := by
  let m₀ := (smooth_test_l2 hf hc).sub (smooth_test_l2 hg hd)
  let m₁ := (smooth_gradient_l2 hf hc).sub (smooth_gradient_l2 hg hd)
  have exact₀ (x : E) : gradient (fun y ↦ f y-g y) x = gradient f x-gradient g x := by
    change gradient (f-g) x = gradient f x-gradient g x
    unfold gradient
    rw [fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),map_sub]
  obtain ⟨C,lF⟩ := smooth_compact_lipschitz hf hc
  obtain ⟨D,lG⟩ := smooth_compact_lipschitz hg hd
  have aeF := gradient_sub_lipschitz_ae (lF.comp hF) (lG.comp hF)
  obtain ⟨a,b,_,H,J⟩ := folded_compact_smooth_graph hF mapF (hf.sub hg) (hc.sub hd) (hcF.sub hdF)
  have aeq : a.toLp ((f-g) ∘ F) = af.toLp _-ag.toLp _ := by rw [← MemLp.toLp_sub]; rfl
  have beq : b.toLp (gradient ((f-g) ∘ F)) = bf.toLp _-bg.toLp _ := by
    rw [← MemLp.toLp_sub]
    exact b.toLp_congr _ aeF
  change ‖a.toLp ((f-g) ∘ F)‖^2 = _ at H
  change ‖b.toLp (gradient ((f-g) ∘ F))‖^2 ≤ _ at J
  rw [aeq] at H
  rw [beq] at J
  have e₀ : vectorLpCut mS ((smooth_test_l2 hf hc).toLp f) -
      vectorLpCut mS ((smooth_test_l2 hg hd).toLp g) = vectorLpCut mS (m₀.toLp _) := by
    rw [MemLp.toLp_sub]
    exact (vectorLpCut_sub mS _ _).symm
  have e₁ : vectorLpCut mS ((smooth_gradient_l2 hf hc).toLp (gradient f)) -
      vectorLpCut mS ((smooth_gradient_l2 hg hd).toLp (gradient g)) = vectorLpCut mS (m₁.toLp _) := by
    rw [MemLp.toLp_sub]
    exact (vectorLpCut_sub mS _ _).symm
  simp only [dist_eq_norm]
  rw [e₀,e₁,w_sob_cut_norm_sq,w_sob_cut_norm_sq]
  have ae₀ : ∀ᵐ x ∂(ℒ).restrict S, m₀.toLp (f-g) x = f x-g x := ae_mono (Measure.restrict_le_self (s := S)) m₀.coeFn_toLp
  have ae₁ : ∀ᵐ x ∂(ℒ).restrict S, m₁.toLp (gradient f-gradient g) x = gradient f x-gradient g x := ae_mono (Measure.restrict_le_self (s := S)) m₁.coeFn_toLp
  rw [integral_congr_ae (ae₀.mono (fun _ h ↦ congrArg (fun z : ℝ ↦ ‖z‖^2) h)),
    integral_congr_ae (ae₁.mono (fun _ h ↦ congrArg (fun z : E ↦ ‖z‖^2) h))]
  simp only [Real.norm_eq_abs,sq_abs]
  exact ⟨H,by simpa only [exact₀,Pi.sub_apply] using J⟩

theorem cauchySeq_of_sq_dist_control {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {u : ℕ → A} {v : ℕ → B} {K : ℝ} (hK : 0 ≤ K)
    (c : CauchySeq u) (h : ∀ n m, dist (v n) (v m)^2 ≤ K * dist (u n) (u m)^2) :
    CauchySeq v := by
  refine Metric.cauchySeq_iff.mpr fun ε e₀ ↦ ?_
  let r := ε/(Real.sqrt K+1)
  have r₀ : 0 < r := div_pos e₀ (by positivity)
  obtain ⟨N,H⟩ := Metric.cauchySeq_iff.mp c r r₀
  refine ⟨N,fun n hn m hm ↦ ?_⟩
  have D := H n hn m hm
  have B : dist (v n) (v m) ≤ Real.sqrt K * dist (u n) (u m) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,Real.sq_sqrt hK]
    exact h n m
  have L : (Real.sqrt K+1) * dist (u n) (u m) < ε := by
    dsimp [r] at D
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).1 D
  exact B.trans_lt ((mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt L)

theorem folded_graph_limit_of_interior_cauchy {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    {S : Set E} (mS : MeasurableSet S) (mapF : (ℒ).map F = (2:ℝ≥0∞) • (ℒ).restrict S)
    {f : ℕ → E → ℝ} (sm : ∀ n, ContDiff ℝ ∞ (f n)) (cp : ∀ n, HasCompactSupport (f n))
    (fc : ∀ n, HasCompactSupport (f n ∘ F))
    (cl : CauchySeq (fun n ↦ vectorLpCut mS ((smooth_test_l2 (sm n) (cp n)).toLp (f n))))
    (cg : CauchySeq (fun n ↦ vectorLpCut mS ((smooth_gradient_l2 (sm n) (cp n)).toLp (gradient (f n))))) :
    ∃ (a : ∀ n, MemLp (f n ∘ F) 2 ℒ) (b : ∀ n, MemLp (gradient (f n ∘ F)) 2 ℒ)
      (w : zeroDirichletGraph (Set.univ : Set E)),
      Tendsto (fun n ↦ ((a n).toLp _,(b n).toLp _)) atTop (𝓝 w.val) := by
  choose a b h _ _ using (fun n ↦ folded_compact_smooth_graph hF mapF (sm n) (cp n) (fc n))
  have dist (n m : ℕ) := folded_compact_graph_difference hF mS mapF (sm n) (cp n) (sm m) (cp m)
    (fc n) (fc m) (a n) (b n) (a m) (b m)
  have c₀ := cauchySeq_of_sq_dist_control (by norm_num : (0:ℝ) ≤ 2) cl (fun n m ↦ (dist n m).1.le)
  have c₁ := cauchySeq_of_sq_dist_control (show 0 ≤ 2*(K:ℝ)^2 by positivity) cg (fun n m ↦ (dist n m).2)
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete c₀
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete c₁
  have L := hu.prodMk_nhds hv
  exact ⟨a,b,⟨(u,v),(zeroDirichletGraph_closed (Set.univ : Set E)).mem_of_tendsto L
    (Eventually.of_forall h)⟩,L⟩

theorem sobLpCut_congr_on {H : Type*} [NormedAddCommGroup H]
    {S : Set E} (m : MeasurableSet S) {u v : Lp H 2 ℒ} (h : u =ᵐ[(ℒ).restrict S] v) :
    vectorLpCut m u = vectorLpCut m v := by
  rw [← sub_eq_zero, ← vectorLpCut_sub, vectorLpCut_eq_zero_iff]
  filter_upwards [h,ae_mono (Measure.restrict_le_self (s := S)) (Lp.coeFn_sub u v)] with x hx ev
  rw [ev,Pi.sub_apply,hx]
  exact sub_self _

theorem folded_graph_extension_of_interior_limit {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F)
    {S : Set E} (oS : IsOpen S) (mapF : (ℒ).map F = (2:ℝ≥0∞) • (ℒ).restrict S)
    (idF : ∀ x ∈ S, F x = x)
    {f : ℕ → E → ℝ} (sm : ∀ n, ContDiff ℝ ∞ (f n)) (cp : ∀ n, HasCompactSupport (f n))
    (fc : ∀ n, HasCompactSupport (f n ∘ F))
    {u : U} {v : V}
    (cl : Tendsto (fun n ↦ vectorLpCut oS.measurableSet ((smooth_test_l2 (sm n) (cp n)).toLp (f n)))
      atTop (𝓝 (vectorLpCut oS.measurableSet u)))
    (cg : Tendsto (fun n ↦ vectorLpCut oS.measurableSet ((smooth_gradient_l2 (sm n) (cp n)).toLp
      (gradient (f n)))) atTop (𝓝 (vectorLpCut oS.measurableSet v))) :
    ∃ w : zeroDirichletGraph (Set.univ : Set E),
      vectorLpCut oS.measurableSet w.val.1 = vectorLpCut oS.measurableSet u ∧
      vectorLpCut oS.measurableSet w.val.2 = vectorLpCut oS.measurableSet v := by
  let mS := oS.measurableSet
  obtain ⟨a,b,w,L⟩ := folded_graph_limit_of_interior_cauchy hF mS mapF sm cp fc cl.cauchySeq cg.cauchySeq
  have eq (n : ℕ) (x : E) (hx : x ∈ S) : (f n ∘ F) =ᶠ[𝓝 x] f n := by
    have H : ∀ᶠ y in 𝓝 x, y ∈ S := oS.mem_nhds hx
    exact H.mono fun y hy ↦ by rw [Function.comp_apply,idF y hy]
  have e₀ (n : ℕ) : vectorLpCut mS ((a n).toLp (f n ∘ F)) =
      vectorLpCut mS ((smooth_test_l2 (sm n) (cp n)).toLp (f n)) := by
    apply sobLpCut_congr_on mS
    apply (ae_restrict_iff' mS).mpr
    filter_upwards [(a n).coeFn_toLp,(smooth_test_l2 (sm n) (cp n)).coeFn_toLp]
      with x h₁ h₂ hx
    exact h₁.trans ((eq n x hx).eq_of_nhds.trans h₂.symm)
  have e₁ (n : ℕ) : vectorLpCut mS ((b n).toLp (gradient (f n ∘ F))) =
      vectorLpCut mS ((smooth_gradient_l2 (sm n) (cp n)).toLp (gradient (f n))) := by
    apply sobLpCut_congr_on mS
    apply (ae_restrict_iff' mS).mpr
    filter_upwards [(b n).coeFn_toLp,(smooth_gradient_l2 (sm n) (cp n)).coeFn_toLp]
      with x h₁ h₂ hx
    exact h₁.trans ((congrArg ((InnerProductSpace.toDual ℝ E).symm)
      (eq n x hx).fderiv_eq).trans h₂.symm)
  have A := ((vectorLpCut_continuous mS).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp L))
  have B := ((vectorLpCut_continuous mS).continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp L))
  exact ⟨w,tendsto_nhds_unique A (cl.congr fun n ↦ (e₀ n).symm),
    tendsto_nhds_unique B (cg.congr fun n ↦ (e₁ n).symm)⟩

#print axioms folded_compact_graph_difference
#print axioms folded_graph_limit_of_interior_cauchy
#print axioms folded_graph_extension_of_interior_limit
end
end WassersteinHarmonicMapUniqueness
