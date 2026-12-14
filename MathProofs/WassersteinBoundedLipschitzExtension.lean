import MathProofs.WassersteinSmoothChartCover

/-! Global scalar H¹ extension for a bounded open source with
locally rigid Lipschitz epigraph charts, in its concrete L² form. -/
open MeasureTheory MeasureTheory.Measure Set
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

def HasRigidLipschitzBoundaryCharts (Ω : Set E) : Prop :=
  ∀ x ∈ closure Ω, x ∉ Ω →
  ∃ (W : Set E) (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (c : E)
    (g : (Fin d → ℝ) → ℝ) (K : NNReal),
    x ∈ W ∧ IsOpen W ∧ LipschitzWith K g ∧ Ω ∩ W = sobRigidEpigraph i R c g ∩ W

theorem hasRigidLipschitzBoundaryCharts_of_local {Ω : Set E}
    (localCharts : ∀ x ∈ closure Ω, x ∉ Ω →
      ∃ (W : Set E) (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (c : E)
        (g : (Fin d → ℝ) → ℝ) (K : NNReal) (T : Set (Fin d → ℝ)),
        x ∈ W ∧ IsOpen W ∧ LipschitzOnWith K g T ∧
        (∀ y ∈ W, ((sobRigidChart i R c).symm y).1 ∈ T) ∧
        Ω ∩ W = sobRigidEpigraph i R c g ∩ W) :
    HasRigidLipschitzBoundaryCharts Ω := by
  intro x hx hx'
  obtain ⟨W,i,R,c,g,K,T,hW,oW,l,TW,e⟩ := localCharts x hx hx'
  obtain ⟨g',lg,eq⟩ := l.extend_real
  refine ⟨W,i,R,c,g',K,hW,oW,lg,e.trans ?_⟩
  ext y
  change ((g ((sobRigidChart i R c).symm y).1 < ((sobRigidChart i R c).symm y).2) ∧ y ∈ W) ↔
    ((g' ((sobRigidChart i R c).symm y).1 < ((sobRigidChart i R c).symm y).2) ∧ y ∈ W)
  constructor
  · rintro ⟨h,hW⟩
    exact ⟨by rw [← eq (TW y hW)]; exact h,hW⟩
  · rintro ⟨h,hW⟩
    exact ⟨by rw [eq (TW y hW)]; exact h,hW⟩

theorem bounded_lipschitz_global_weak_extension {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (charts : HasRigidLipschitzBoundaryCharts Ω)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (w : ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z)) :
    ∃ b : zeroDirichletGraph (Set.univ : Set E),
      (∀ᵐ x ∂(ℒ).restrict Ω, b.val.1 x = f x) ∧
      (∀ᵐ x ∂(ℒ).restrict Ω, b.val.2 x = G x) := by
  apply weak_extension_of_compact_chart_cover oΩ bΩ _ mf mg w
  intro x hx
  by_cases ix : x ∈ Ω
  · obtain ⟨r,r₀,sub⟩ := Metric.isOpen_iff.mp oΩ x ix
    let W := Metric.ball x r
    have bW : Bornology.IsBounded W := Metric.isBounded_ball
    have h : Ω ∩ W = (Set.univ : Set E) ∩ W := by
      rw [inter_eq_right.mpr sub,univ_inter]
    exact ⟨⟨W,Metric.isOpen_ball,bW,univ,h,weakChartExtension_univ⟩,Metric.mem_ball_self r₀⟩
  · obtain ⟨W,i,R,c,g,K,hw,ow,lg,eq⟩ := charts x hx ix
    let V := Metric.ball x 1
    let U := W ∩ V
    have bU : Bornology.IsBounded U := Metric.isBounded_ball.subset inter_subset_right
    have h : Ω ∩ U = sobRigidEpigraph i R c g ∩ U := by
      unfold U
      simp only [← inter_assoc,eq]
    exact ⟨⟨U,ow.inter Metric.isOpen_ball,bU,_,h,weakChartExtension_rigid_epigraph i R c lg⟩,
      ⟨hw,Metric.mem_ball_self (by norm_num)⟩⟩

#print axioms hasRigidLipschitzBoundaryCharts_of_local
#print axioms bounded_lipschitz_global_weak_extension
end
end WassersteinHarmonicMapUniqueness
