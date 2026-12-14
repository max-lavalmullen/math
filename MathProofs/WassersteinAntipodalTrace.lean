import MathProofs.WassersteinAntipodalKernel
import MathProofs.WassersteinRMSProjectedEnergy
import MathProofs.WassersteinSegmentMinimizers

/-! The explicit atom laws have the intended metric trace, and the RMS
projection retains the trace for any compactly supported competitor. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem antipodalLaw_continuous_trace {I : Type*} {F : Filter I}
    {q : ℕ} {p : I → Coord q} {z : Coord q} (T : Tendsto p F (𝓝 z)) :
    Tendsto (fun i ↦ wassersteinSquared (antipodalLaw (p i)) (antipodalLaw z)) F (𝓝 0) := by
  let J (a : Coord q) : ℝ := ∑ j : Fin q,(a j-z j)^2
  have J0 : J z = 0 := by simp [J]
  have cJ : Continuous J :=
    continuous_finset_sum _ fun j _ ↦ ((continuous_apply j).sub continuous_const).pow 2
  have nJ := (ENNReal.continuous_ofReal.comp cJ).continuousAt.tendsto.comp T
  rw [show (ENNReal.ofReal ∘ J) z = 0 by simp [Function.comp_apply,J0]] at nJ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds nJ
    (fun _ ↦ zero_le _) (fun i ↦ antipodalLaw_wasserstein_upper (p i) z)

theorem coordinateRMS_segmentClass_trace {d q : ℕ} {I : Type*}
    {Ω : Set (Coord d)} {S : Set (Coord q)} (hS : IsCompact S)
    {F : Filter I} {path : Coord d → I → Coord d}
    {g κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel g] [IsMarkovKernel κ]
    (h : SegmentClass Ω S F path g κ) (sκ : ∀ x, κ x Sᶜ = 0)
    (sg : ∀ x, g x Sᶜ = 0) :
    ∀ᵐ ξ ∂boundarySurface Ω, ∀ j : Fin q,
      Tendsto (fun n ↦ coordinateRMS (κ (path ξ n)) j) F (𝓝 (coordinateRMS (g ξ) j)) := by
  filter_upwards [h.2] with ξ T
  intro j
  exact coordinateRMS_preserves_trace_limit
    (fun n k ↦ compact_support_coordinate_memLp (κ (path ξ n)) hS (sκ (path ξ n)) k)
    (fun k ↦ compact_support_coordinate_memLp (g ξ) hS (sg ξ) k) T j

theorem antipodal_kernel_segmentTrace {d q : ℕ} {I : Type*}
    {Ω : Set (Coord d)} {F : Filter I} {p : Coord d → I → Coord d}
    {a b : Coord d → Coord q} (ha : Continuous a) (mb : Measurable b)
    (path : ∀ᵐ ξ ∂boundarySurface Ω, Tendsto (p ξ) F (𝓝 ξ))
    (htrace : ∀ᵐ ξ ∂boundarySurface Ω, antipodalLaw (a ξ) = antipodalLaw (b ξ)) :
    ∀ᵐ ξ ∂boundarySurface Ω, Tendsto
      (fun n ↦ wassersteinSquared (antipodalKernel a ha.measurable (p ξ n))
        (antipodalKernel b mb ξ)) F (𝓝 0) := by
  filter_upwards [path,htrace] with ξ hp ht
  simp_rw [antipodalKernel_apply,← ht]
  exact antipodalLaw_continuous_trace (ha.continuousAt.tendsto.comp hp)

#print axioms coordinateRMS_segmentClass_trace
#print axioms antipodal_kernel_segmentTrace
end
end WassersteinHarmonicMapUniqueness
