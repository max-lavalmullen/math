import MathProofs.WassersteinConfinedBaseInterpolation

/-! Extend a convexity inequality for regular common-base triples to
arbitrary compact laws. No recovery of the base energy is needed:
it never occurs in the energy inequality. One limit triple works
at every interpolation time. -/
open MeasureTheory Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}

theorem OptimalCommonBaseTriple.of_tendsto {I : Type*} {l : Filter I} [l.NeBot]
    {p : I → ProbabilityMeasure (ConfinedTriple K)} {a x y : I → ProbabilityMeasure K}
    {P : ProbabilityMeasure (ConfinedTriple K)} {A X Y : ProbabilityMeasure K}
    (hK : IsCompact K) (k0 : K.Nonempty)
    (hp : Tendsto p l (𝓝 P)) (ha : Tendsto a l (𝓝 A)) (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y))
    (H : ∀ᶠ n in l, OptimalCommonBaseTriple (p n) (a n) (x n) (y n)) :
    OptimalCommonBaseTriple P A X Y := by
  have aE := H.mono fun _ e ↦ e.1
  have xE := H.mono fun _ e ↦ e.2.1
  have yE := H.mono fun _ e ↦ e.2.2.1
  have lE := H.mono fun _ e ↦ e.2.2.2.1
  have rE := H.mono fun _ e ↦ e.2.2.2.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((tripleMarginal_cont tripleBase tripleBase_continuous).continuousAt.tendsto.comp hp) ha aE
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((tripleMarginal_cont tripleLeft tripleLeft_continuous).continuousAt.tendsto.comp hp) hx xE
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((tripleMarginal_cont tripleRight tripleRight_continuous).continuousAt.tendsto.comp hp) hy yE
  · have A₀ := (tripleQuad_cont hK tripleLeft tripleBase tripleLeft_continuous tripleBase_continuous).continuousAt.tendsto.comp hp
    have A₁ := ((confinedProbabilityDist_cont hK k0).continuousAt.tendsto.comp (hx.prodMk_nhds ha)).pow 2
    exact tendsto_nhds_unique_of_eventuallyEq A₀ A₁ lE
  · have A₀ := (tripleQuad_cont hK tripleBase tripleRight tripleBase_continuous tripleRight_continuous).continuousAt.tendsto.comp hp
    have A₁ := ((confinedProbabilityDist_cont hK k0).continuousAt.tendsto.comp (ha.prodMk_nhds hy)).pow 2
    exact tendsto_nhds_unique_of_eventuallyEq A₀ A₁ rE

theorem lsc_bound_of_comparison_limit {S : Type*} [TopologicalSpace S]
    (E : S → ℝ) (lsc : LowerSemicontinuous E) {I : Type*} {l : Filter I} [l.NeBot]
    {u : I → S} {u₀ : S} (hu : Tendsto u l (𝓝 u₀))
    {v : I → ℝ} {v₀ : ℝ} (hv : Tendsto v l (𝓝 v₀))
    (ineq : ∀ᶠ i in l, E (u i) ≤ v i) : E u₀ ≤ v₀ := by
  by_contra! hn
  obtain ⟨r,hr₁,hr₂⟩ := exists_between hn
  have low : ∀ᶠ i in l, r < E (u i) := hu.eventually (lsc u₀ r hr₂)
  have hi := hv.eventually_lt_const hr₁
  have none : ∀ᶠ _ in l, False := by
    filter_upwards [low,ineq,hi] with i h₁ h₂ h₃
    exact (not_lt_of_ge h₂) (h₃.trans h₁)
  exact none.exists.elim fun _ h ↦ h

def TripleEntropyBound (cK : Convex ℝ K) (E : ProbabilityMeasure K → ℝ)
    (p : ProbabilityMeasure (ConfinedTriple K)) (x y : ProbabilityMeasure K) : Prop :=
  ∀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1),
    E (tripleInterpolatedLaw p cK ht) ≤ (1-t)*E x + t*E y

theorem optimal_triple_entropy_of_regular_recovery
    (hK : IsCompact K) (k0 : K.Nonempty) (cK : Convex ℝ K)
    (E : ProbabilityMeasure K → ℝ) (lsc : LowerSemicontinuous E)
    (RegularLaw : ProbabilityMeasure K → Prop)
    (regular_convex : ∀ a x y, RegularLaw a → RegularLaw x → RegularLaw y →
      ∃ p, OptimalCommonBaseTriple p a x y ∧ TripleEntropyBound cK E p x y)
    {a x y : ProbabilityMeasure K} {a' x' y' : ℕ → ProbabilityMeasure K}
    (ha : Tendsto a' atTop (𝓝 a)) (hx : Tendsto x' atTop (𝓝 x)) (hy : Tendsto y' atTop (𝓝 y))
    (ra : ∀ n, RegularLaw (a' n)) (rx : ∀ n, RegularLaw (x' n)) (ry : ∀ n, RegularLaw (y' n))
    (ex : Tendsto (E ∘ x') atTop (𝓝 (E x))) (ey : Tendsto (E ∘ y') atTop (𝓝 (E y))) :
    ∃ p, OptimalCommonBaseTriple p a x y ∧ TripleEntropyBound cK E p x y := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompactSpace (ProbabilityMeasure (ConfinedTriple K)) := compactSpace_weak_probability
  choose p hp he using fun n ↦ regular_convex (a' n) (x' n) (y' n) (ra n) (rx n) (ry n)
  obtain ⟨P,φ,hφ,hp0⟩ := CompactSpace.tendsto_subseq p
  have fL := hφ.tendsto_atTop
  refine ⟨P,OptimalCommonBaseTriple.of_tendsto hK k0 hp0 (ha.comp fL) (hx.comp fL) (hy.comp fL)
    (Eventually.of_forall fun n ↦ hp (φ n)),?_⟩
  intro t ht
  have V := ((ex.comp fL).const_mul (1-t)).add ((ey.comp fL).const_mul t)
  exact lsc_bound_of_comparison_limit E lsc
    ((tripleInterpolatedLaw_cont cK ht).continuousAt.tendsto.comp hp0) V
    (Eventually.of_forall fun n ↦ he (φ n) t ht)

theorem confined_power_common_base_of_regular_recovery {β : ℝ} (b0 : 0 < β) (b1 : β < 1)
    (hK : IsCompact K) (k0 : K.Nonempty) (cK : Convex ℝ K)
    (reg_conv : ∀ a x y : ProbabilityMeasure K,
      confinedLaw a ≪ volume → confinedLaw x ≪ volume → confinedLaw y ≪ volume →
      ∃ p, OptimalCommonBaseTriple p a x y ∧ TripleEntropyBound cK (confinedPowerEnergy β) p x y)
    (recover : ∀ a : ProbabilityMeasure K, ∃ a' : ℕ → ProbabilityMeasure K,
      (∀ n, confinedLaw (a' n) ≪ volume) ∧ Tendsto a' atTop (𝓝 a) ∧
        Tendsto (confinedPowerEnergy β ∘ a') atTop (𝓝 (confinedPowerEnergy β a))) :
    @HasCommonBaseSquaredConvexity (ProbabilityMeasure K) (confinedWassersteinMetric hK k0)
      (confinedPowerEnergy β) := by
  intro a x y t ht
  obtain ⟨a',ra,ha,_⟩ := recover a
  obtain ⟨x',rx,hx,ex⟩ := recover x
  obtain ⟨y',ry,hy,ey⟩ := recover y
  have L : LowerSemicontinuous (confinedPowerEnergy (K:=K) β) :=
    confined_powerEntropy_lowerSemicontinuous b0 b1 hK
  obtain ⟨p,hp,he⟩ := optimal_triple_entropy_of_regular_recovery hK k0 cK (confinedPowerEnergy β) L
    (fun a : ProbabilityMeasure K ↦ confinedLaw a ≪ volume) reg_conv ha hx hy ra rx ry ex ey
  refine ⟨tripleInterpolatedLaw p cK ht,he t ht,?_⟩
  exact optimal_common_base_triple_mix_dist hK k0 hp cK ht

#print axioms OptimalCommonBaseTriple.of_tendsto
#print axioms lsc_bound_of_comparison_limit
#print axioms optimal_triple_entropy_of_regular_recovery
#print axioms confined_power_common_base_of_regular_recovery
end
end WassersteinHarmonicMapUniqueness
