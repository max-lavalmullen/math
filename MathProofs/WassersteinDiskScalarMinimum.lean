import MathProofs.WassersteinDiskZeroApproachGraph
import MathProofs.WassersteinLocalClassicalGradient

/-! The exact scalar comparison for the disk, for weak competitors
with the prescribed a.e. vertical endpoint representatives. -/
open MeasureTheory MeasureTheory.Measure Set Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
local notation "E" => SourceEuclidean 2
local notation "Ω" => (Metric.ball (0:E) 1)
local notation "K" => (Metric.closedBall (0:E) 1)
local notation "X" => (Fin 1 → ℝ)
local notation "ℒ" => (volume : Measure E)
local notation "ρ" => (Measure.restrict ℒ Ω)

theorem diskCollarInward_tendsto_closed (k : Fin 2 × Bool) {x : X} (hx : x ∈ diskCollarBase) :
    Tendsto (fun t ↦ diskCollarInward k (x,t)) (𝓝[Ioc 0 (1/4:ℝ)] 0)
      (𝓝[K] (diskCollarInward k (x,0))) := by
  let A (t : ℝ) := diskCollarInward k (x,t)
  have hA : Continuous A := by
    have eq : ∀ t, A t = diskCollarChart k.1 k.2 (x,0) +
        (t+diskCollarEdge x) • diskCollarIsometry k.2 (EuclideanSpace.single k.1 1) :=
      fun t ↦ (diskCollarInward_apply k _).trans (diskCollarChart_line k.1 k.2 x _)
    rw [show A = _ from funext eq]
    exact continuous_const.add ((continuous_id.add continuous_const).smul continuous_const)
  have xy : MapsTo A (Ioc 0 (1/4:ℝ)) K := fun t ht ↦
    Metric.ball_subset_closedBall (by
      simpa only [A,diskCollarInward_apply] using diskCollarChart_inward k.1 k.2 hx ht)
  exact (hA.continuousWithinAt).tendsto_nhdsWithin xy

theorem diskCollarInward_endpoint_frontier (k : Fin 2 × Bool) {x : X} (hx : x ∈ diskCollarBase) :
    diskCollarInward k (x,0) ∈ frontier Ω := by
  rw [frontier_ball _ (by norm_num)]
  simpa only [diskCollarInward_apply,zero_add] using diskCollarChart_boundary k.1 k.2 hx

theorem diskCollarInward_scalar_continuousWithin {u : E → ℝ} (cu : ContinuousOn u K)
    (k : Fin 2 × Bool) {x : X} (hx : x ∈ diskCollarBase) :
    Tendsto (fun t ↦ u (diskCollarInward k (x,t))) (𝓝[Ioc 0 (1/4:ℝ)] 0)
      (𝓝 (u (diskCollarInward k (x,0)))) := by
  have h : diskCollarInward k (x,0) ∈ K :=
    Metric.sphere_subset_closedBall (Metric.frontier_ball_subset_sphere (diskCollarInward_endpoint_frontier k hx))
  exact (cu _ h).tendsto.comp (diskCollarInward_tendsto_closed k hx)

theorem diskWeak_sub_indicator {w u : E → ℝ} {G : E → E}
    (mw : MemLp w 2 ρ) (mu : MemLp u 2 ρ) (mG : MemLp G 2 ρ)
    (muG : MemLp (gradient u) 2 ρ) (cu : ContDiffOn ℝ 1 u Ω)
    (hw : ∀ z, weakDirectionalDerivative ℒ Ω z w (directionGrad G z)) :
    ∀ z, weakDirectionalDerivative ℒ Ω z ((Ω).indicator (w-u))
      (directionGrad ((Ω).indicator (G-gradient u)) z) := by
  intro z ψ ps pc pΩ
  let dψ := fun x ↦ fderiv ℝ ψ x z
  let W := fun x ↦ w x * dψ x
  let U := fun x ↦ u x * dψ x
  let Q := fun x ↦ directionGrad G z x * ψ x
  let R := fun x ↦ directionGrad (gradient u) z x * ψ x
  have dc : Continuous dψ := (ps.continuous_fderiv (by simp)).clm_apply continuous_const
  have dm : MemLp dψ 2 ℒ := dc.memLp_of_hasCompactSupport (pc.fderiv_apply ℝ z)
  have d : MemLp dψ 2 ρ := dm.mono_measure Measure.restrict_le_self
  have mψ : MemLp ψ 2 ρ := (smooth_test_l2 ps pc).mono_measure Measure.restrict_le_self
  have iW : Integrable W ρ := mw.integrable_mul d
  have iU : Integrable U ρ := mu.integrable_mul d
  have iQ : Integrable Q ρ := (mG.inner_const (𝕜:=ℝ) z).integrable_mul mψ
  have iR : Integrable R ρ := (muG.inner_const (𝕜:=ℝ) z).integrable_mul mψ
  have L := hw z ψ ps pc pΩ
  have J := local_smooth_weakDirectionalDerivative (μ:=ℒ) Metric.isOpen_ball cu z ψ ps pc pΩ
  simp_rw [← gradient_inner_eq_fderiv u] at J
  have zψ (x : E) (hx : x ∉ Ω) : ψ x = 0 ∧ dψ x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (fun h ↦ hx (pΩ h)),
      by dsimp [dψ]; rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (pΩ h))]; rfl⟩
  have LP : (∫ x in Ω, W x) = -(∫ x in Ω, Q x) := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero (Eventually.of_forall fun x hx ↦
      show W x = 0 by simp [W,(zψ x hx).2]),
      setIntegral_eq_integral_of_ae_compl_eq_zero (Eventually.of_forall fun x hx ↦
        show Q x = 0 by simp [Q,(zψ x hx).1])]
    exact L
  have RP : (∫ x in Ω, U x) = -(∫ x in Ω, R x) := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero (Eventually.of_forall fun x hx ↦
      show U x = 0 by simp [U,(zψ x hx).2]),
      setIntegral_eq_integral_of_ae_compl_eq_zero (Eventually.of_forall fun x hx ↦
        show R x = 0 by simp [R,(zψ x hx).1])]
    exact J
  have LHS : (fun x ↦ (Ω).indicator (w-u) x * fderiv ℝ ψ x z) = (Ω).indicator (W-U) := by
    funext x
    by_cases h : x ∈ Ω <;> simp [h,W,U,dψ,sub_mul]
  have RHS : (fun x ↦ directionGrad ((Ω).indicator (G-gradient u)) z x * ψ x) = (Ω).indicator (Q-R) := by
    funext x
    by_cases h : x ∈ Ω <;> simp [h,Q,R,directionGrad,inner_sub_left,sub_mul]
  rw [LHS,RHS,integral_indicator Metric.isOpen_ball.measurableSet,
    integral_indicator Metric.isOpen_ball.measurableSet]
  simp only [Pi.sub_apply]
  rw [integral_sub iW iU,integral_sub iQ iR,LP,RP]
  ring

theorem disk_scalar_dirichlet_defect {w u : E → ℝ} {G : E → E}
    (mw : MemLp w 2 ρ) (mu : MemLp u 2 ρ) (mG : MemLp G 2 ρ)
    (muG : MemLp (gradient u) 2 ρ) (cu : ContDiffOn ℝ 1 u Ω)
    (cc : ContinuousOn u K)
    (hw : ∀ z, weakDirectionalDerivative ℒ Ω z w (directionGrad G z))
    (ortho : ∀ b : zeroDirichletGraph Ω, (∫ x in Ω, inner ℝ (gradient u x) (b.val.2 x)) = 0)
    (tr : ∀ k : Fin 2 × Bool, ∀ᵐ x ∂(volume : Measure X).restrict diskCollarBase,
      ∃ v : ℝ → ℝ, v =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 (1/4:ℝ))]
        (fun t ↦ w (diskCollarInward k (x,t))) ∧
        Tendsto v (𝓝[Ioc 0 (1/4:ℝ)] 0) (𝓝 (u (diskCollarInward k (x,0))))) :
    (∫ x in Ω, ‖G x‖^2) =
      (∫ x in Ω, ‖gradient u x‖^2) + ∫ x in Ω, ‖G x-gradient u x‖^2 := by
  let f := (Ω).indicator (w-u)
  let A := (Ω).indicator (G-gradient u)
  have o := Metric.isOpen_ball (x:=(0:E)) (ε:=(1:ℝ))
  have mf : MemLp f 2 ℒ := (memLp_indicator_iff_restrict o.measurableSet).mpr (mw.sub mu)
  have mA : MemLp A 2 ℒ := (memLp_indicator_iff_restrict o.measurableSet).mpr (mG.sub muG)
  have bmem := disk_weak_zero_representative_dirichlet mf mA
    (Eventually.of_forall (fun x hx ↦ ⟨indicator_of_notMem hx _,indicator_of_notMem hx _⟩))
    (diskWeak_sub_indicator mw mu mG muG cu hw)
    (fun k ↦ by
      filter_upwards [tr k,ae_restrict_mem (μ:=volume) diskCollarBase_measurable] with x ⟨v,ve,vl⟩ hx
      refine ⟨fun t ↦ v t-u (diskCollarInward k (x,t)),?_,?_⟩
      · filter_upwards [ve,ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) (1/4)))]
          with t he ht
        rw [he]
        have hm : diskCollarInward k (x,t) ∈ Ω := by
          rw [diskCollarInward_apply]
          exact diskCollarChart_inward k.1 k.2 hx ht
        simp [f,hm]
      · have L := vl.sub (diskCollarInward_scalar_continuousWithin cc k hx)
        rw [show u (diskCollarInward k (x,0))-u (diskCollarInward k (x,0)) = 0 by ring] at L
        exact L)
  let b : zeroDirichletGraph Ω := ⟨(mf.toLp f,mA.toLp A),bmem⟩
  have az : (∫ x in Ω, inner ℝ (gradient u x) (G x-gradient u x)) = 0 := by
    refine (integral_congr_ae ?_).trans (ortho b)
    filter_upwards [ae_mono Measure.restrict_le_self mA.coeFn_toLp, ae_restrict_mem o.measurableSet]
      with x ex hx
    change inner ℝ (gradient u x) (G x-gradient u x) = inner ℝ (gradient u x) (mA.toLp A x)
    rw [ex]
    simp [A,hx]
  have ib : Integrable (fun x ↦ inner ℝ (gradient u x) (G x-gradient u x)) ρ := by
    apply (L2.integrable_inner (𝕜:=ℝ) (muG.toLp (gradient u)) ((mG.sub muG).toLp (G-gradient u))).congr
    filter_upwards [muG.coeFn_toLp,(mG.sub muG).coeFn_toLp] with x hu hg
    rw [hu,hg]
    rfl
  have ig := muG.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have ih : Integrable (fun x ↦ ‖G x-gradient u x‖^2) ρ :=
    (mG.sub muG).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have ib2 : Integrable (fun x ↦ 2*inner ℝ (gradient u x) (G x-gradient u x)) ρ :=
    ib.const_mul 2
  have ib3 : Integrable (fun x ↦ ‖gradient u x‖^2 + 2*inner ℝ (gradient u x) (G x-gradient u x)) ρ :=
    ig.add ib2
  calc
    _ = ∫ x in Ω, (‖gradient u x‖^2 + 2*inner ℝ (gradient u x) (G x-gradient u x))+
        ‖G x-gradient u x‖^2 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by
        change ‖G x‖^2 = (‖gradient u x‖^2 + 2*inner ℝ (gradient u x) (G x-gradient u x))+
          ‖G x-gradient u x‖^2
        rw [← norm_add_sq_real, show gradient u x + (G x-gradient u x) = G x by abel]
    _ = _ := by
      rw [integral_add ib3 ih, integral_add ig ib2,
        integral_const_mul,az,mul_zero,add_zero]

#print axioms diskCollarInward_tendsto_closed
#print axioms diskCollarInward_endpoint_frontier
#print axioms diskCollarInward_scalar_continuousWithin
#print axioms diskWeak_sub_indicator
#print axioms disk_scalar_dirichlet_defect
end
end WassersteinHarmonicMapUniqueness
