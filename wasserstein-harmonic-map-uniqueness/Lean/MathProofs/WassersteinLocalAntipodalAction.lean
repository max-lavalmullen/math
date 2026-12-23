import MathProofs.WassersteinAntipodalAdmissible
import MathProofs.WassersteinLocalClassicalGradient
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff BigOperators Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1200000

theorem atomVelocity_measurable_of_measurable {d q : ℕ} {a : Coord d → Coord q}
    (ma : Measurable a) (i : Fin d) : Measurable (atomVelocity a i) := by
  let b (x : Coord d) := fderiv ℝ a x (Pi.single i 1)
  have mb : Measurable (fun p : Phase d q ↦ b p.1) :=
    (measurable_fderiv_apply_const ℝ a (Pi.single i 1)).comp measurable_fst
  exact mb.ite (measurableSet_eq_fun measurable_snd (ma.comp measurable_fst)) mb.neg

theorem exact_antipodal_kineticAction_measurable {d q : ℕ} {Ω : Set (Coord d)} (hΩ : MeasurableSet Ω)
    {a : Coord d → Coord q} (ma : Measurable a) (sep : ∀ x∈Ω, a x ≠ -a x) :
    kineticAction Ω (antipodalKernel a ma) (atomVelocity a) =
      (1/2 : ℝ≥0∞) * ∫⁻ x in Ω,ENNReal.ofReal (atomPathDensity a x) := by
  let F (p : Phase d q) := ENNReal.ofReal (∑ i : Fin d, ∑ j : Fin q, (atomVelocity a i p j)^2)
  have MF : Measurable F := (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    (((measurable_pi_apply j).comp (atomVelocity_measurable_of_measurable ma i)).pow_const 2)).ennreal_ofReal
  have A (x : Coord d) : F (x,a x) = ENNReal.ofReal (atomPathDensity a x) := by
    simp [F,atomPathDensity,atomVelocity_pos]
  have B : ∀ᵐ x ∂volume.restrict Ω, F (x,-a x) = ENNReal.ofReal (atomPathDensity a x) := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    simp [F,atomPathDensity,atomVelocity_neg _ _ _ (sep x hx),neg_sq]
  change (1/2:ℝ≥0∞) * (∫⁻ p,F p ∂phaseMeasure Ω (antipodalKernel a ma)) = _
  rw [antipodal_phase_two_graphs,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure]
  have mp : Measurable (fun x : Coord d ↦ (x,a x)) := measurable_id.prodMk ma
  have mn : Measurable (fun x : Coord d ↦ (x,-a x)) := measurable_id.prodMk ma.neg
  rw [lintegral_map MF mp,lintegral_map MF mn]
  simp_rw [A,lintegral_congr_ae B,smul_eq_mul,← add_mul]
  have E : (1/2:ℝ≥0∞)+1/2=1 := by
    rw [← two_mul,div_eq_mul_inv,one_mul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  rw [E,one_mul]

theorem phase_test_graph_zero_local {d q : ℕ} {Ω : Set (Coord d)} (oΩ : IsOpen Ω)
    {b : Coord d → Coord q} (hb : ContDiffOn ℝ 1 b Ω) (e : Coord d)
    {ψ : Phase d q → ℝ} (hψ : ContDiff ℝ 1 ψ) (hC : HasCompactSupport ψ)
    (hS : tsupport ψ ⊆ Ω ×ˢ univ) :
    let F (x : Coord d) := fderiv ℝ ψ (x,b x) (e,fderiv ℝ b x e)
    Integrable F (volume.restrict Ω) ∧ (∫ x in Ω,F x) = 0 := by
  intro F
  let K := Prod.fst '' tsupport ψ
  have Kc : IsCompact K := hC.isCompact.image continuous_fst
  have KS : K ⊆ Ω := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hS hp).1
  obtain ⟨δ,d0,S⟩ := Kc.exists_cthickening_subset_open oΩ KS
  obtain ⟨χ,χs,_,χSupp,_,χ1⟩ := compact_exists_smooth_plateau Kc.cthickening oΩ S
  let a (x : Coord d) := χ x • b x
  have hsa : Function.support a ⊆ Function.support χ := by
    intro x hx hz
    exact hx (show a x = 0 by simp [a,show χ x = 0 from hz])
  have sa : tsupport a ⊆ Ω := (closure_mono hsa).trans χSupp
  have da : ContDiff ℝ 1 a :=
    contDiff_of_open_of_tsupport oΩ ((contDiff_infty.mp χs 1).contDiffOn.smul hb) sa
  obtain ⟨A,J⟩ := phase_test_graph_zero (Ω:=Ω) da e hψ hC hS
  have EQ (x : Coord d) : fderiv ℝ ψ (x,a x) (e,fderiv ℝ a x e) = F x := by
    by_cases hx : x ∈ K
    · have N : Metric.thickening δ K ∈ 𝓝 x :=
        Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening d0 _ hx)
      have ev : a =ᶠ[𝓝 x] b := Filter.mem_of_superset N (fun y hy ↦ by
        change χ y • b y = b y
        rw [χ1 y (Metric.thickening_subset_cthickening _ _ hy),one_smul])
      dsimp only [F]
      rw [ev.eq_of_nhds,ev.fderiv_eq]
    · have H (y : Coord q) : (x,y) ∉ tsupport ψ := fun h ↦ hx ⟨(x,y),h,rfl⟩
      dsimp only [F]
      simp only [fderiv_of_notMem_tsupport ℝ (H _),zero_apply]
  have EE : (fun x ↦ fderiv ℝ ψ (x,a x) (e,fderiv ℝ a x e)) = F := funext EQ
  rw [EE] at A J
  exact ⟨A,J⟩

theorem atomVelocity_admissible_local {d q : ℕ} {Ω : Set (Coord d)} (hΩ : IsOpen Ω)
    {a : Coord d → Coord q} (ma : Measurable a) (ha : ContDiffOn ℝ 1 a Ω) (sep : ∀ x∈Ω, a x ≠ -a x)
    (fin : (∫⁻ x in Ω,ENNReal.ofReal (atomPathDensity a x)) < ⊤) :
    AdmissibleVelocity Ω (antipodalKernel a ma) (atomVelocity a) := by
  refine ⟨fun i ↦ (atomVelocity_measurable_of_measurable ma i).aestronglyMeasurable,?_ ,?_⟩
  · rw [exact_antipodal_kineticAction_measurable hΩ.measurableSet ma sep]
    exact ENNReal.mul_lt_top (by norm_num) fin
  · intro i ψ hψ hC hS
    let e : Coord d := Pi.single i 1
    let F (p : Phase d q) := fderiv ℝ ψ p (e,atomVelocity a i p)
    let V := (volume : Measure (Coord d)).restrict Ω
    let b (x : Coord d) := -a x
    let gp (x : Coord d) := (x,a x)
    let gn (x : Coord d) := (x,b x)
    have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have hB : ContDiffOn ℝ 1 b Ω := ha.neg
    have C (p : Phase d q) : fderiv ℝ ψ p (e,0) + fderiv ℝ ψ p (0,atomVelocity a i p) = F p := by
      simp only [← map_add,Prod.mk_add_mk,add_zero,zero_add,F]
    have MF : Measurable F := by
      let EV (p : (Phase d q →L[ℝ] ℝ) × Phase d q) := p.1 p.2
      have cEV : Continuous EV := continuous_fst.clm_apply continuous_snd
      exact cEV.measurable.comp
        (((h1.continuous_fderiv le_rfl).measurable).prodMk
          (measurable_const.prodMk (atomVelocity_measurable_of_measurable ma i)))
    have mpg : Measurable gp := measurable_id.prodMk ma
    have mng : Measurable gn := measurable_id.prodMk ma.neg
    obtain ⟨HP,JP⟩ := phase_test_graph_zero_local hΩ ha e h1 hC hS
    obtain ⟨HN,JN⟩ := phase_test_graph_zero_local hΩ hB e h1 hC hS
    have P : F ∘ gp = fun x ↦ fderiv ℝ ψ (x,a x) (e,fderiv ℝ a x e) := by
      funext x
      simp [F,gp,atomVelocity_pos,e]
    have N : F ∘ gn =ᵐ[V] fun x ↦ fderiv ℝ ψ (x,b x) (e,fderiv ℝ b x e) := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      change fderiv ℝ ψ (x,-a x) (e,atomVelocity a i (x,-a x)) =
        fderiv ℝ ψ (x,-a x) (e,fderiv ℝ (fun t ↦ -a t) x e)
      rw [atomVelocity_neg _ _ _ (sep x hx),show (fun t ↦ -a t) = -a from rfl,fderiv_neg]
      rfl
    have IP : Integrable F (V.map gp) :=
      (integrable_map_measure MF.aestronglyMeasurable mpg.aemeasurable).mpr (by rw [P]; exact HP)
    have IN : Integrable F (V.map gn) :=
      (integrable_map_measure MF.aestronglyMeasurable mng.aemeasurable).mpr (HN.congr N.symm)
    change (∫ p,fderiv ℝ ψ p (e,0)+fderiv ℝ ψ p (0,atomVelocity a i p)
      ∂phaseMeasure Ω (antipodalKernel a ma)) = 0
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

#print axioms atomVelocity_measurable_of_measurable
#print axioms exact_antipodal_kineticAction_measurable
#print axioms phase_test_graph_zero_local
#print axioms atomVelocity_admissible_local
end
end WassersteinHarmonicMapUniqueness
