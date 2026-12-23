import MathProofs.WassersteinGraphWeakH2NormalComponent
import MathProofs.WassersteinActualFlatFluxIdentities
import MathProofs.WassersteinProjectedTraceMomentLimits

/-! Apply the quadratic trace limit to the exact cutoff Rellich field
in a graph chart. -/
open Set Filter Metric MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "P" => X × ℝ
local notation "E" => SourceEuclidean (d+1)
local notation "ℒX" => (volume : Measure X)
local notation "e" => EuclideanSpace.basisFun (Fin (d+1)) ℝ

theorem flatChart_height_add (i : Fin (d+1)) {g : X → ℝ} (gc : Continuous g) (x : X) (t : ℝ) :
    flatChart i g gc (x,t) = flatChart i g gc (x,0) + t • graphVertical i := by
  let A := rellichVerticalSplit i
  change A (x,t+g x) = A (x,0+g x)+t • A (0,1)
  rw [← A.map_smul,← A.map_add]
  congr 1
  ext <;> simp [add_comm]

theorem inward_physical_cutoff_weight (i : Fin (d+1)) {g : X → ℝ} (gc : Continuous g)
    {χ : E → ℝ} (cs : ContDiff ℝ 1 χ) (cc : HasCompactSupport χ) :
    ∃ (B : ℝ) (δ : ℝ → ℝ),
      (∀ x, ‖χ (flatChart i g gc (x,0))‖ ≤ B) ∧
      (∀ t, Measurable (fun x => χ (flatChart i g gc (x,t)))) ∧
      Tendsto δ (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      (∀ t x, ‖χ (flatChart i g gc (x,t))-χ (flatChart i g gc (x,0))‖ ≤ δ t) := by
  let T := flatChart i g gc
  obtain ⟨B,bb⟩ := cc.exists_bound_of_continuous cs.continuous
  obtain ⟨K,k⟩ := ContDiff.lipschitzWith_of_hasCompactSupport cc cs (by norm_num)
  let δ (t : ℝ) := (K:ℝ)*(‖t‖*‖graphVertical i‖)
  have hz : Continuous δ := continuous_const.mul (continuous_id.norm.mul continuous_const)
  have L : Tendsto δ (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [δ,norm_zero,zero_mul,mul_zero] using
      (hz.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  refine ⟨B,δ,fun x => bb _,?_,L,?_⟩
  · intro t
    exact (cs.continuous.comp (T.continuous.comp (continuous_id.prodMk continuous_const))).measurable
  · intro t x
    have H := k.dist_le_mul (T (x,t)) (T (x,0))
    rw [dist_eq_norm,dist_eq_norm,show T (x,t) = T (x,0)+t • graphVertical i from
      flatChart_height_add i gc x t,add_sub_cancel_left,norm_smul] at H
    simpa only [δ,T,flatChart_height_add i gc x t] using H

set_option maxHeartbeats 2300000 in
theorem actual_cutoff_rellich_inward_moment (i : Fin (d+1)) {g : X → ℝ}
    (gs : ContDiff ℝ ∞ g) {u χ : E → ℝ} (cs : ContDiff ℝ 1 χ) (cc : HasCompactSupport χ)
    {B : Set X} (hB : MeasurableSet B) {T : ℝ} (T0 : 0 < T)
    {L : ℝ} (L0 : 0 ≤ L) (slope : ∀ x, ‖gradient g x‖ ≤ L)
    (us : ∀ x ∈ B, ∀ t ∈ Ioo (0:ℝ) T, DifferentiableAt ℝ u (flatChart i g gs.continuous (x,t)))
    (out : ∀ x ∉ B, ∀ t ∈ Ioo (0:ℝ) T, χ (flatChart i g gs.continuous (x,t)) = 0)
    (G : Fin (d+1) → ℝ → Lp ℝ 2 ((ℒX).restrict B))
    (G0 : Lp ℝ 2 ((ℒX).restrict B))
    (rep : ∀ j t, t ∈ Ioo (0:ℝ) T → (⇑(G j t)) =ᵐ[((ℒX).restrict B)]
      (fun x => inner ℝ (gradient (u ∘ euclideanGraphChart i g gs.continuous)
        (rellichVerticalSplit i (x,t))) (e j)))
    (gt : ∀ j : Fin d, Tendsto (G (i.succAbove j)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (gv : Tendsto (G i) (𝓝[>] (0:ℝ)) (𝓝 G0)) :
    Tendsto (fun t : ℝ => ∫ x : X, (flatPhysicalFlux i g
        (cutoffRellichField u χ (graphVertical i)) (x,t)).2)
      (𝓝[>] (0:ℝ)) (𝓝 (-(∫ x in B, χ (flatChart i g gs.continuous (x,0))*
        (1+‖gradient g x‖^2)*(G0 x)^2))) := by
  let A := rellichVerticalSplit i
  let C := euclideanGraphChart i g gs.continuous
  let S := flatChart i g gs.continuous
  let F := flatPhysicalFlux i g (cutoffRellichField u χ (graphVertical i))
  let ρ := (ℒX).restrict B
  let w (t : ℝ) (x : X) := χ (S (x,t))
  let q (x : X) := 1+‖gradient g x‖^2
  obtain ⟨M,δ,wb,wm,δ0,dif⟩ := inward_physical_cutoff_weight i gs.continuous cs cc
  have cg : Continuous (gradient g) := (InnerProductSpace.toDual ℝ X).symm.continuous.comp
    (gs.continuous_fderiv (by simp))
  have qm : AEStronglyMeasurable q ρ := (continuous_const.add (cg.norm.pow 2)).aestronglyMeasurable
  have qb (x : X) : ‖q x‖ ≤ 1+L^2 := by
    rw [Real.norm_of_nonneg (by dsimp [q]; positivity)]
    exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (slope x) 2) _
  have H := projected_rellich_moment_limit gt gv ((wm 0).aestronglyMeasurable (μ:=ρ))
    wb (fun t => (wm t).aestronglyMeasurable) δ0 (Eventually.of_forall dif) qm
    (by positivity : 0 ≤ 1+L^2) qb
  refine H.congr' ?_
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0:ℝ) T := Ioo_mem_nhdsGT T0
  filter_upwards [ht] with t ht
  have eF : (∫ x : X, (F (x,t)).2) = ∫ x in B, (F (x,t)).2 := by
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    apply Eventually.of_forall
    intro x hx
    have h := flatPhysicalFlux_second i gs.continuous (F := cutoffRellichField u χ (graphVertical i))
      (x,t)
    change (F (x,t)).2 = _
    rw [h]
    simp [cutoffRellichField,out x hx t ht,graphPoissonProjected]
  rw [eF]
  apply integral_congr_ae
  have eqs := ae_all_iff.mpr (fun j => rep j t ht)
  filter_upwards [eqs,ae_restrict_mem hB] with x hx hB'
  let v := A.symm (gradient (u ∘ C) (A (x,t)))
  have vT (j : Fin d) : G (i.succAbove j) t x = v.1 j := by
    calc
      _ = gradient (u ∘ C) (A (x,t)) (i.succAbove j) :=
        (hx (i.succAbove j)).trans (euclidean_gradient_coordinate_inner _ _)
      _ = v.1 j := (rellichVerticalSplit_fst_coord i _ j).symm
  have vV : G i t x = v.2 := by
    calc
      _ = gradient (u ∘ C) (A (x,t)) i := (hx i).trans (euclidean_gradient_coordinate_inner _ _)
      _ = v.2 := (rellichVerticalSplit_snd_coord i _).symm
  have p : ∑ j : Fin d, (v.1 j)^2 = ‖v.1‖^2 := by
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    simp [RCLike.inner_apply,pow_two]
  change w t x*((∑ j : Fin d, (G (i.succAbove j) t x)^2)-q x*(G i t x)^2) = (F (x,t)).2
  simp_rw [vT,vV,p]
  exact (flat_cutoffRellich_second i gs (x,t) (us x hB' t ht)).symm

#print axioms actual_cutoff_rellich_inward_moment
end
end WassersteinHarmonicMapUniqueness
