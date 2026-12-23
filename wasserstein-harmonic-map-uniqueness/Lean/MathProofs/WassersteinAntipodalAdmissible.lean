import MathProofs.WassersteinAntipodalAction

/-! The two labelled atoms solve the ambient continuity equations for
exactly the explicit graph velocity, without a density assumption. -/
open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2000000

theorem phase_test_graph_zero {d q : ℕ} {Ω : Set (Coord d)}
    {b : Coord d → Coord q} (hb : ContDiff ℝ 1 b) (e : Coord d)
    {ψ : Phase d q → ℝ} (hψ : ContDiff ℝ 1 ψ) (hC : HasCompactSupport ψ)
    (hS : tsupport ψ ⊆ Ω ×ˢ univ) :
    let F (x : Coord d) := fderiv ℝ ψ (x,b x) (e,fderiv ℝ b x e)
    Integrable F (volume.restrict Ω) ∧ (∫ x in Ω,F x) = 0 := by
  intro F
  let G (x : Coord d) := ψ (x,b x)
  have gS : tsupport G ⊆ Prod.fst '' tsupport ψ := by
    apply closure_minimal _ (hC.isCompact.image continuous_fst).isClosed
    intro x hx
    exact ⟨(x,b x),subset_closure hx,rfl⟩
  have K : HasCompactSupport G :=
    (hC.isCompact.image continuous_fst).of_isClosed_subset (isClosed_tsupport G) gS
  have B : tsupport G ⊆ Ω := fun x hx ↦
    let ⟨w,hw,E⟩ := gS hx
    E ▸ (hS hw).1
  have D : ContDiff ℝ 1 G := hψ.comp (contDiff_id.prodMk hb)
  have dE (x : Coord d) : fderiv ℝ G x e = F x := by
    have h1 := (hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hb.differentiable le_rfl x).hasFDerivAt
    have h2 := (hψ.differentiable le_rfl (x,b x)).hasFDerivAt.comp x h1
    change fderiv ℝ (ψ ∘ fun x ↦ (id x,b x)) x e = _
    rw [h2.fderiv]
    rfl
  have H : Continuous (fun x ↦ fderiv ℝ G x e) :=
    (D.continuous_fderiv le_rfl).clm_apply continuous_const
  have S : HasCompactSupport (fun x ↦ fderiv ℝ G x e) :=
    (K.fderiv ℝ).comp_left (g:=fun A : Coord d →L[ℝ] ℝ ↦ A e) (by simp)
  have EE : F = fun x ↦ fderiv ℝ G x e := funext fun x ↦ (dE x).symm
  rw [EE]
  refine ⟨(H.integrable_of_hasCompactSupport S).mono_measure Measure.restrict_le_self,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
    change fderiv ℝ G x e = 0
    rw [fderiv_of_notMem_tsupport ℝ (fun z ↦ hx (B z)),zero_apply])]
  exact compact_directional_integral_zero D K e

theorem atomVelocity_admissible {d q : ℕ} {Ω : Set (Coord d)} (hΩ : MeasurableSet Ω)
    {a : Coord d → Coord q} (ha : ContDiff ℝ 1 a) (sep : ∀ x∈Ω, a x ≠ -a x)
    (fin : (∫⁻ x in Ω,ENNReal.ofReal (atomPathDensity a x)) < ⊤) :
    AdmissibleVelocity Ω (antipodalKernel a ha.continuous.measurable) (atomVelocity a) := by
  refine ⟨fun i ↦ (atomVelocity_measurable ha i).aestronglyMeasurable,?_ ,?_⟩
  · rw [exact_antipodal_kineticAction hΩ ha sep]
    exact ENNReal.mul_lt_top (by norm_num) fin
  · intro i ψ hψ hC hS
    let e : Coord d := Pi.single i 1
    let F (p : Phase d q) := fderiv ℝ ψ p (e,atomVelocity a i p)
    let V := (volume : Measure (Coord d)).restrict Ω
    let b (x : Coord d) := -a x
    let gp (x : Coord d) := (x,a x)
    let gn (x : Coord d) := (x,b x)
    have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have hB : ContDiff ℝ 1 b := ha.neg
    have C (p : Phase d q) : fderiv ℝ ψ p (e,0) + fderiv ℝ ψ p (0,atomVelocity a i p) = F p := by
      simp only [← map_add,Prod.mk_add_mk,add_zero,zero_add,F]
    have MF : Measurable F := by
      let EV (p : (Phase d q →L[ℝ] ℝ) × Phase d q) := p.1 p.2
      have cEV : Continuous EV := continuous_fst.clm_apply continuous_snd
      exact cEV.measurable.comp
        (((h1.continuous_fderiv le_rfl).measurable).prodMk
          (measurable_const.prodMk (atomVelocity_measurable ha i)))
    have mpg : Measurable gp := measurable_id.prodMk ha.continuous.measurable
    have mng : Measurable gn := measurable_id.prodMk hB.continuous.measurable
    obtain ⟨HP,JP⟩ := phase_test_graph_zero (Ω:=Ω) ha e h1 hC hS
    obtain ⟨HN,JN⟩ := phase_test_graph_zero (Ω:=Ω) hB e h1 hC hS
    have P : F ∘ gp = fun x ↦ fderiv ℝ ψ (x,a x) (e,fderiv ℝ a x e) := by
      funext x
      simp [F,gp,atomVelocity_pos,e]
    have N : F ∘ gn =ᵐ[V] fun x ↦ fderiv ℝ ψ (x,b x) (e,fderiv ℝ b x e) := by
      filter_upwards [ae_restrict_mem hΩ] with x hx
      change fderiv ℝ ψ (x,-a x) (e,atomVelocity a i (x,-a x)) =
        fderiv ℝ ψ (x,-a x) (e,fderiv ℝ (fun t ↦ -a t) x e)
      rw [atomVelocity_neg _ _ _ (sep x hx),show (fun t ↦ -a t) = -a from rfl,fderiv_neg]
      rfl
    have IP : Integrable F (V.map gp) :=
      (integrable_map_measure MF.aestronglyMeasurable mpg.aemeasurable).mpr (by rw [P]; exact HP)
    have IN : Integrable F (V.map gn) :=
      (integrable_map_measure MF.aestronglyMeasurable mng.aemeasurable).mpr (HN.congr N.symm)
    change (∫ p,fderiv ℝ ψ p (e,0)+fderiv ℝ ψ p (0,atomVelocity a i p)
      ∂phaseMeasure Ω (antipodalKernel a ha.continuous.measurable)) = 0
    simp_rw [C]
    rw [antipodal_phase_two_graphs]
    change (∫ p,F p ∂((1/2:ℝ≥0∞) • V.map gp + (1/2:ℝ≥0∞) • V.map gn)) = 0
    rw [integral_add_measure (IP.smul_measure (by norm_num)) (IN.smul_measure (by norm_num)),
      integral_smul_measure,integral_smul_measure,integral_map mpg.aemeasurable MF.aestronglyMeasurable,
      integral_map mng.aemeasurable MF.aestronglyMeasurable]
    change (1/2:ℝ≥0∞).toReal • (∫ x,(F ∘ gp) x ∂V) +
      (1/2:ℝ≥0∞).toReal • (∫ x,(F ∘ gn) x ∂V) = _
    rw [P,integral_congr_ae N,JP,JN]
    simp

#print axioms phase_test_graph_zero
#print axioms atomVelocity_admissible
end
end WassersteinHarmonicMapUniqueness
