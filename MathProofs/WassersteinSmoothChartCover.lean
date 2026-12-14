import MathProofs.WassersteinFiniteWeakGlue
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth cutoffs and compact reduction for the bounded chart cover. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology ContDiff BigOperators Manifold
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem compact_smooth_plateau {K W : Set E} (hk : IsClosed K) (ow : IsOpen W)
    (bw : Bornology.IsBounded W) (s : K ⊆ W) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ W ∧
      ∀ x ∈ K, η =ᶠ[𝓝 x] 1 := by
  have ds : Disjoint Wᶜ K := Set.disjoint_left.mpr fun x a b ↦ a (s b)
  obtain ⟨η,h0,h1,_⟩ := exists_smooth_zero_one_nhds_of_isClosed 𝓘(ℝ, E) ow.isClosed_compl hk ds
  have sub : tsupport (⇑η) ⊆ W := by
    intro x hx
    by_contra N
    exact (notMem_tsupport_iff_eventuallyEq.mpr ((nhds_le_nhdsSet (show x ∈ Wᶜ from N)) h0)) hx
  have cp : HasCompactSupport (⇑η) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,bw.subset sub⟩
  exact ⟨η,η.contMDiff.contDiff,cp,sub,fun x hx ↦ (nhds_le_nhdsSet hx) h1⟩

structure SobolevSourceChart (Ω : Set E) where
  W : Set E
  openW : IsOpen W
  boundedW : Bornology.IsBounded W
  D : Set E
  agree : Ω ∩ W = D ∩ W
  extension : weakChartExtension D

theorem weak_extension_of_finite_chart_cover {I : Type*} [Fintype I] {Ω : Set E}
    (oΩ : IsOpen Ω) (a : I → SobolevSourceChart Ω) (co : closure Ω ⊆ ⋃ i, (a i).W)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (w : ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z)) :
    ∃ b : zeroDirichletGraph (Set.univ : Set E),
      (∀ᵐ x ∂(ℒ).restrict Ω, b.val.1 x = f x) ∧
      (∀ᵐ x ∂(ℒ).restrict Ω, b.val.2 x = G x) := by
  obtain ⟨χ,sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E)
    (s := closure Ω) isClosed_closure (fun i ↦ (a i).W) (fun i ↦ (a i).openW) co
  have sm (i : I) : ContDiff ℝ ∞ (⇑(χ i)) := (χ i).contMDiff.contDiff
  have cp (i : I) : HasCompactSupport (⇑(χ i)) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,(a i).boundedW.subset (sub i)⟩
  choose η smη cpη subη oneη using fun i ↦ compact_smooth_plateau
    (K := tsupport (χ i)) isClosed_closure (a i).openW (a i).boundedW (sub i)
  have one (x : E) (hx : x ∈ Ω) : (fun y ↦ ∑ i,χ i y) =ᶠ[𝓝 x] 1 := by
    have H : ∀ᶠ y in 𝓝 x, y ∈ Ω := oΩ.mem_nhds hx
    exact H.mono fun y hy ↦ by
      change (∑ i,χ i y) = 1
      simpa only [finsum_eq_sum_of_fintype] using χ.sum_eq_one (subset_closure hy)
  exact finite_weak_chart_gluing oΩ.measurableSet (fun i ↦ (a i).W) (fun i ↦ (a i).D)
    (fun i ↦ (a i).agree) (fun i ↦ (a i).extension)
    (fun i ↦ χ i) η sm cp sub smη cpη subη oneη one mf mg w

theorem weak_extension_of_compact_chart_cover {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    (cover : ∀ x ∈ closure Ω, ∃ a : SobolevSourceChart Ω, x ∈ a.W)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (w : ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z)) :
    ∃ b : zeroDirichletGraph (Set.univ : Set E),
      (∀ᵐ x ∂(ℒ).restrict Ω, b.val.1 x = f x) ∧
      (∀ᵐ x ∂(ℒ).restrict Ω, b.val.2 x = G x) := by
  classical
  have K : IsCompact (closure Ω) := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure,bΩ.closure⟩
  choose a hA using fun x : closure Ω ↦ cover x x.2
  have h : closure Ω ⊆ ⋃ i : closure Ω,(a i).W := fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hA ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := K.elim_finite_subcover (fun i : closure Ω ↦ (a i).W) (fun i ↦ (a i).openW) h
  apply weak_extension_of_finite_chart_cover oΩ (fun i : s ↦ a i) _ mf mg w
  intro x hx
  rcases mem_iUnion.mp (hs hx) with ⟨i,hi⟩
  rcases mem_iUnion.mp hi with ⟨his,hix⟩
  exact mem_iUnion.mpr ⟨⟨i,his⟩,hix⟩

#print axioms compact_smooth_plateau
#print axioms weak_extension_of_finite_chart_cover
#print axioms weak_extension_of_compact_chart_cover
end
end WassersteinHarmonicMapUniqueness
