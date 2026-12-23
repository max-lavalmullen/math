import MathProofs.WassersteinActualPoissonShift
import MathProofs.WassersteinConcretePoissonLimits
import MathProofs.WassersteinPoissonLiminfReduction
import MathProofs.WassersteinKineticRepresentative
import MathProofs.WassersteinNonpositiveWeakTest

/-! Remove the two time parameters in the manuscript comparison with
the actual Markov shifts as competitors. The canonical harmonic
measure's surface absolute continuity is still explicit. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter InnerProductSpace
open scoped ENNReal Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 3200000
variable {d q : ℕ} {K : Set (Coord q)}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K
local notation "T" => phaseCoordinatesToEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "Ent" => confinedPowerEnergy (K:=K) (confinedManuscriptβ q)

theorem actual_poisson_smooth_test_comparison {Ω : Set X} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (neqΩ : (euclidSourceDomain Ω)ᶜ.Nonempty)
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    {R : ℝ} (r0 : 0 ≤ R) (sub : euclidSourceDomain Ω ⊆ Metric.closedBall 0 R)
    {κ : Kernel X Y} [IsMarkovKernel κ] (finE : dirichletEnergy Ω κ < ⊤)
    (hq : 0 < q) (hK : IsCompact K) (neK : K.Nonempty) (cK : Convex ℝ K)
    {a g : E → P} (ma : Measurable a) (mg : Measurable g)
    (law : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel κ x = confinedLaw (a x))
    (tr : MetricTraceOnBilipPlaques (euclidSourceDomain Ω) κ (fun x ↦ ambientProbabilityLaw (g x)))
    (minimal : ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      ((∀ᵐ x ∂(volume : Measure X).restrict Ω, σ x Kᶜ = 0) ∧
        MetricTraceOnBilipPlaques (euclidSourceDomain Ω) σ (fun x ↦ ambientProbabilityLaw (g x))) →
      dirichletEnergy Ω κ ≤ dirichletEnergy Ω σ)
    {harmK : Kernel (euclidSourceDomain Ω) (frontier (euclidSourceDomain Ω))} [IsMarkovKernel harmK]
    (rep : CanonicalWeakLiftKernel harmK)
    (ac : ∀ x, ambientHarmonicFiber harmK x ≪ sourceSurface (euclidSourceDomain Ω))
    {ψ : E → ℝ} (ms : ContDiff ℝ ∞ ψ) (cp : HasCompactSupport ψ) (ps : ∀ x, 0 ≤ ψ x) :
    (∫ x : euclidSourceDomain Ω, ψ x * (Ent (a x) -
      ∫ y, Ent (g y) ∂ambientHarmonicKernel harmK x) ∂(ℒ).comap Subtype.val) ≤ 0 := by
  let D := euclidSourceDomain Ω
  have oD := euclidSourceDomain_open oΩ
  have law' (x : E) (hx : x ∈ D) : κ ((T).symm x) = confinedLaw (a x) := law x hx
  have mem (x : X) (hx : x ∈ Ω) : T x ∈ D := hx
  have finiteD : ℒ D < ⊤ := (measure_mono sub).trans_lt
    (isCompact_closedBall (0:E) R).measure_lt_top
  letI : IsFiniteMeasure ((volume : Measure X).restrict Ω) := by
    rw [← euclidSource_restrict_map oΩ.measurableSet]
    letI : IsFiniteMeasure ((ℒ).restrict D) :=
      ⟨by simpa only [restrict_apply_univ] using finiteD⟩
    infer_instance
  obtain ⟨b0,b1,_⟩ := confinedManuscriptβ_bounds hq
  have hE := confined_powerEntropy_lowerSemicontinuous b0 b1 hK
  let M := ((volume : Measure Y).real K)^(1-confinedManuscriptβ q)
  have m0 : 0 ≤ M := Real.rpow_nonneg measureReal_nonneg _
  have bound (z : P) : -M ≤ Ent z ∧ Ent z ≤ 0 := confinedPowerEnergy_bounds b0 b1 hK z
  have osc (x y : P) : Ent x-Ent y ≤ M := by linarith [(bound x).2,(bound y).1]
  have bd (x : P) : ‖Ent x‖ ≤ M := by
    rw [Real.norm_of_nonpos (bound x).2]
    linarith [(bound x).1]
  obtain ⟨S,ξ,φ₀,mφ₀,eφ₀,nφ₀,cs,sz,evi,ct,sg,dec,hw,shift⟩ :=
    actual_positive_poisson_shift_comparison oΩ bΩ ch r0 sub finE hq hK neK cK a law ms cp ps
  let ψtime (ell : ℝ) (x : E) := ell*φ₀ x
  have mtime (ell : ℝ) : Measurable (ψtime ell) := measurable_const.mul mφ₀
  let η (ell δ : ℝ) := variableShiftKernel hK neK cs ct ma (mtime ell) δ
  have mk (ell δ : ℝ) : IsMarkovKernel (η ell δ) :=
    variable_shift_kernel_markov hK neK cs ct ma (mtime ell) δ
  have ηlaw (ell δ : ℝ) (x : E) :
      euclidSourceKernel (η ell δ) x = confinedLaw (S (max (δ+ell*φ₀ x) 0) (a x)) := by
    change euclidSourceKernel (variableShiftKernel hK neK cs ct ma (mtime ell) δ) x = _
    unfold variableShiftKernel
    rw [euclid_confinedMapKernel]
  have cfg (ell : ℝ) (l0 : 0 ≤ ell) :
      ψtime ell =ᵐ[ℒ] (⇑((ell • ξ).val.1)) ∧ (∀ x, 0 ≤ ψtime ell x) ∧
      ∀ δ > 0, dirichletEnergy Ω (η ell δ) < ⊤ ∧
        (dirichletEnergy Ω (η ell δ)).toReal+ell*shiftedPoissonCross harmK ψ S Ent a g φ₀ ell δ ≤
          (dirichletEnergy Ω κ).toReal := by
    obtain ⟨φ,eqφ,mφ,eφ,nφ,δshift⟩ := shift ell l0
    have eq : φ = ψtime ell := funext eqφ
    subst φ
    refine ⟨eφ,nφ,?_⟩
    intro δ δ0
    obtain ⟨σ,v,f,H,u,c,h,mσ,mv,mf,if',iH,hv,df,uf,uH,cor,hh,he,finσ,leσ⟩ := δshift δ δ0
    letI := mk ell δ
    have eqK : η ell δ =ᵐ[(volume : Measure X).restrict Ω] σ := by
      filter_upwards [ae_restrict_mem oΩ.measurableSet] with x hx
      have p := mem x hx
      change euclidSourceKernel (η ell δ) (T x) = euclidSourceKernel σ (T x)
      rw [ηlaw,max_eq_left (add_nonneg δ0.le (nφ (T x))), (hv (T x) p).2.1, (hv (T x) p).1]
    have ea := dirichletEnergy_congr_kernel_ae eqK
    have ef (x : E) (hx : x ∈ D) : f x = Ent (S (δ+ψtime ell x) (a x)) :=
      (hv x hx).2.2.trans (congrArg Ent (hv x hx).1)
    have bf : ∀ᵐ x ∂(ℒ).restrict D, ‖f x‖ ≤ M := by
      filter_upwards [ae_restrict_mem oD.measurableSet] with x hx
      rw [ef x hx]
      exact bd _
    have hrep := actual_positive_shift_harmonic_boundary_rep oD bΩ neqΩ ch r0 sub
      hK neK mg law' tr cs evi hE dec ct sg m0 osc δ0 (ell • ξ)
      eφ nφ if' iH ef df m0 bf uf uH cor hh he rep ac
    have ec : shiftedPoissonCross harmK ψ S Ent a g φ₀ ell δ = ∫ x in D, ψ x*(f x-h x) := by
      rw [shiftedPoissonCross,← integral_subtype_comap oD.measurableSet]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change ψ x * (Ent (S (max (δ+ψtime ell x) 0) (a x)) -
        ∫ y, Ent (S (max δ 0) (g y)) ∂ambientHarmonicKernel harmK x) = ψ x*(f x-h x)
      rw [ambientHarmonicKernel_apply,max_eq_left δ0.le,← hrep x,
        max_eq_left (add_nonneg δ0.le (nφ x)),ef x x.property]
    exact ⟨ea.trans_lt finσ,by rwa [ea,ec]⟩
  have iψ : IntegrableOn ψ D ℒ := ((ms.continuous).integrable_of_hasCompactSupport cp).integrableOn
  obtain ⟨limδ,limell⟩ := actual_poisson_cross_two_right_limits oD.measurableSet hK neK
    cs ct hE dec ma mg mφ₀ nφ₀ iψ bd (harmK:=harmK)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have test : shiftedPoissonCross harmK ψ S Ent a g φ₀ 0 0 ≤ 0 := by
    apply poisson_kinetic_scalar_comparison
      (A:=fun ell δ ↦ dirichletEnergy Ω (η ell δ))
      (A₀:=fun ell ↦ dirichletEnergy Ω (η ell 0))
      (b:=shiftedPoissonCross harmK ψ S Ent a g φ₀)
      (B:=fun ell ↦ shiftedPoissonCross harmK ψ S Ent a g φ₀ ell 0)
      (C:=(dirichletEnergy Ω κ).toReal)
    · intro ell _
      exact actual_shift_removal_kinetic_liminf hK neK cs ct ma (mtime ell)
    · exact fun ell l0 ↦ pos.mono fun δ δ0 ↦ ((cfg ell l0.le).2.2 δ δ0).1
    · exact fun ell l0 ↦ limδ ell l0.le
    · exact limell
    · exact fun ell l0 ↦ pos.mono fun δ δ0 ↦ ((cfg ell l0.le).2.2 δ δ0).2
    · intro ell l0 fin
      letI := mk ell 0
      apply ENNReal.toReal_mono fin.ne
      apply minimal
      refine ⟨ae_of_all _ (fun x ↦ ?_),?_⟩
      · change confinedLaw _ Kᶜ = 0
        exact confined_law_compl_zero hK _
      · exact actual_zero_regularization_preserves_metric_trace oD hK neK ma law' tr
          cs sz evi hE dec ct sg m0 osc (ell • ξ) (mtime ell) (cfg ell l0.le).1 (cfg ell l0.le).2.1
  simpa only [shiftedPoissonCross,zero_mul,add_zero,max_self,sz] using test

theorem actual_poisson_ae_entropy_envelope {Ω : Set X} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (neqΩ : (euclidSourceDomain Ω)ᶜ.Nonempty)
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    {R : ℝ} (r0 : 0 ≤ R) (sub : euclidSourceDomain Ω ⊆ Metric.closedBall 0 R)
    {κ : Kernel X Y} [IsMarkovKernel κ] (finE : dirichletEnergy Ω κ < ⊤)
    (hq : 0 < q) (hK : IsCompact K) (neK : K.Nonempty) (cK : Convex ℝ K)
    {a g : E → P} (ma : Measurable a) (mg : Measurable g)
    (law : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel κ x = confinedLaw (a x))
    (tr : MetricTraceOnBilipPlaques (euclidSourceDomain Ω) κ (fun x ↦ ambientProbabilityLaw (g x)))
    (minimal : ∀ (σ : Kernel X Y) [IsMarkovKernel σ],
      ((∀ᵐ x ∂(volume : Measure X).restrict Ω, σ x Kᶜ = 0) ∧
        MetricTraceOnBilipPlaques (euclidSourceDomain Ω) σ (fun x ↦ ambientProbabilityLaw (g x))) →
      dirichletEnergy Ω κ ≤ dirichletEnergy Ω σ)
    {harmK : Kernel (euclidSourceDomain Ω) (frontier (euclidSourceDomain Ω))} [IsMarkovKernel harmK]
    (rep : CanonicalWeakLiftKernel harmK)
    (ac : ∀ x, ambientHarmonicFiber harmK x ≪ sourceSurface (euclidSourceDomain Ω))
    : ∀ᵐ x : E ∂(ℒ).restrict (euclidSourceDomain Ω),
      ∀ hx : x ∈ euclidSourceDomain Ω,
        Ent (a x) ≤ ∫ y, Ent (g y) ∂ambientHarmonicKernel harmK ⟨x,hx⟩ := by
  classical
  let D := euclidSourceDomain Ω
  have oD := euclidSourceDomain_open oΩ
  letI : OpensMeasurableSpace P := compact_probability_opensMeasurable hK neK
  obtain ⟨b0,b1,_⟩ := confinedManuscriptβ_bounds hq
  have hE := confined_powerEntropy_lowerSemicontinuous b0 b1 hK
  let M := ((volume : Measure Y).real K)^(1-confinedManuscriptβ q)
  have m0 : 0 ≤ M := Real.rpow_nonneg measureReal_nonneg _
  have bd (x : P) : ‖Ent x‖ ≤ M := by
    have b := confinedPowerEnergy_bounds b0 b1 hK x
    rw [Real.norm_of_nonpos b.2]
    exact neg_le.mp b.1
  let p (x : D) := ∫ y, Ent (g y) ∂ambientHarmonicKernel harmK x
  have mp : Measurable p := ((hE.measurable.comp mg).stronglyMeasurable.integral_kernel
    (κ:=ambientHarmonicKernel harmK)).measurable
  have bp (x : D) : ‖p x‖ ≤ M := by
    simpa only [p,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=ambientHarmonicKernel harmK x) (ae_of_all _ fun y ↦ bd (g y))
  let F (x : E) : ℝ := if hx : x ∈ D then Ent (a x)-p ⟨x,hx⟩ else 0
  have mF : Measurable F := Measurable.dite
    (((hE.measurable.comp ma).comp measurable_subtype_coe).sub mp) measurable_const oD.measurableSet
  have loc : LocallyIntegrable F ℒ := (locallyIntegrable_const (μ:=ℒ) (2*M)).mono
    mF.aestronglyMeasurable (ae_of_all _ (fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2*M)]
      dsimp only [F]
      split_ifs with hx
      · exact (norm_sub_le _ _).trans (by linarith [bd (a x),bp ⟨x,hx⟩])
      · norm_num; positivity))
  have tests (ψ : E → ℝ) (ms : ContDiff ℝ ∞ ψ) (cp : HasCompactSupport ψ)
      (_ : tsupport ψ ⊆ D) (ps : ∀ x, 0 ≤ ψ x) : (∫ x,F x*ψ x) ≤ 0 := by
    have L := actual_poisson_smooth_test_comparison oΩ bΩ neqΩ ch r0 sub finE hq hK neK cK
      ma mg law tr minimal rep ac ms cp ps
    have z : ∀ᵐ x ∂ℒ, x ∉ D → F x*ψ x = 0 := ae_of_all _ (fun x hx ↦ by
      simp [F,hx])
    have eq : (∫ x : D,F x*ψ x ∂(ℒ).comap Subtype.val) =
        ∫ x : D, ψ x*(Ent (a x)-p x) ∂(ℒ).comap Subtype.val := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      have e : F x = Ent (a x)-p x := dif_pos x.property
      change F x*ψ x = ψ x*(Ent (a x)-p x)
      rw [e,mul_comm]
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero z,
      ← integral_subtype_comap oD.measurableSet,eq]
    exact L
  filter_upwards [ae_nonpositive_of_smooth_tests oD loc tests] with x hx h
  have hxD : x ∈ D := h
  have hxF : F x = Ent (a x)-p ⟨x,hxD⟩ := dif_pos hxD
  rw [hxF] at hx
  exact sub_nonpos.mp hx

#print axioms actual_poisson_smooth_test_comparison
#print axioms actual_poisson_ae_entropy_envelope
end
end WassersteinHarmonicMapUniqueness
