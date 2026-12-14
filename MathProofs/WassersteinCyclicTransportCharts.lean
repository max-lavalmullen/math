import MathProofs.WassersteinCyclicGraph
import MathProofs.WassersteinTransportCharts

/-! Compactly supported cyclic couplings with AC marginals yield actual
measurable transport maps and a.e. full-rank chart derivatives with the
exact Radon--Nikodym identity. No smoothness assumption on the laws. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsAddHaarMeasure m]

theorem cyclic_transport_charts
    {π : Measure (E × E)} [IsProbabilityMeasure π] {G : Set (E × E)}
    (hG : IsCompact G) (supp : ∀ᵐ p ∂π, p ∈ G) (cyc : CyclicMonotoneCouplingSet G)
    (ac₁ : π.map Prod.fst ≪ m) (ac₂ : π.map Prod.snd ≪ m) :
    ∃ (T : E → E) (S : ℕ → Set E) (D : E → E →L[ℝ] E),
      Measurable T ∧ (π.map Prod.fst).map T = π.map Prod.snd ∧
      (π.map Prod.fst).map (fun x ↦ (x,T x)) = π ∧
      (∀ i, IsCompact (S i)) ∧ (∀ᵐ x ∂π.map Prod.fst, x ∈ ⋃ i, S i) ∧
      InjOn T (⋃ i, S i) ∧
      CyclicMonotoneCouplingSet ((fun x ↦ (x,T x)) '' (⋃ i, S i)) ∧
      (∀ x ∈ ⋃ i, S i, ∀ y ∈ ⋃ i, S i, x ≠ y → 0 < ⟪x-y,T x-T y⟫_ℝ) ∧
      (∀ i, ∀ x ∈ S i, HasFDerivWithinAt T (D x) (S i) x ∧ (D x).det ≠ 0) ∧
      (∀ᵐ x ∂π.map Prod.fst, (π.map Prod.snd).rnDeriv m (T x) *
        ENNReal.ofReal |(D x).det| = (π.map Prod.fst).rnDeriv m x) := by
  have nG : G.Nonempty := nonempty_of_mem supp
  obtain ⟨C,hC⟩ := hG.isBounded.exists_norm_le
  let c : ℝ≥0 := ⟨max 0 C,le_max_left _ _⟩
  have b (p : E × E) (hp : p ∈ G) : ‖p.1‖ ≤ c ∧ ‖p.2‖ ≤ c := by
    have B := (hC p hp).trans (le_max_right 0 C)
    rw [Prod.norm_def] at B
    exact ⟨(le_max_left _ _).trans B,(le_max_right _ _).trans B⟩
  obtain ⟨T,R,B,mT,mR,mB,sub,aB,inv,strict,mapT,mapR,graph⟩ :=
    cyclic_graph_maps supp nG c b cyc ac₁ ac₂
  have mono : MonotoneCouplingSet G := by
    intro p hp q hq
    have h := cyc p hp [q] (by intro k hk; simpa using (List.mem_singleton.mp hk).symm ▸ hq)
    simp only [cyclicPathScore,inner_sub_left,inner_sub_right] at h ⊢
    linarith
  obtain ⟨X,Y,di,lX,lY,mX,mY⟩ := minty_chart mono hG
  have msum : Measurable (mintySum : E × E → E) := measurable_fst.add measurable_snd
  let ρ := π.map mintySum
  haveI : IsProbabilityMeasure ρ := ⟨by rw [show ρ = _ from rfl, Measure.map_apply msum MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have eX : ρ.map X = π.map Prod.fst := by
    rw [show ρ = _ from rfl,Measure.map_map mX msum]
    apply Measure.map_congr
    filter_upwards [supp] with p hp using (di p hp).1
  have eY : ρ.map Y = π.map Prod.snd := by
    rw [show ρ = _ from rfl,Measure.map_map mY msum]
    apply Measure.map_congr
    filter_upwards [supp] with p hp using (di p hp).2
  have mImage := (hG.image
    (show Continuous (mintySum : E × E → E) from continuous_fst.add continuous_snd)).measurableSet
  have sr : ∀ᵐ z ∂ρ, z ∈ mintySum '' G := by
    apply (ae_map_iff msum.aemeasurable mImage).2
    filter_upwards [supp] with p hp using mem_image_of_mem _ hp
  have aX : ρ.map X ≪ m := eX ▸ ac₁
  have aY : ρ.map Y ≪ m := eY ▸ ac₂
  obtain ⟨SX,sX,mSX,aSX,dX⟩ := chart_ae_invertible_projection mX lX sr aX
  obtain ⟨SY,sY,mSY,aSY,dY⟩ := chart_ae_invertible_projection mY lY sr aY
  let good : Set E := {z | (X z,Y z) ∈ B} ∩ (SX ∩ SY)
  have mg : MeasurableSet good := (mB.preimage (mX.prodMk mY)).inter (mSX.inter mSY)
  have aP : ∀ᵐ z ∂ρ, (X z,Y z) ∈ B := by
    apply (ae_map_iff msum.aemeasurable (mB.preimage (mX.prodMk mY))).2
    filter_upwards [aB] with p hp
    rw [(di p (sub hp)).1,(di p (sub hp)).2]
    exact hp
  have ag : ∀ᵐ z ∂ρ, z ∈ good := aP.and (aSX.and aSY)
  have invX (z) (hz : z ∈ good) : mintySum (X z,Y z) = z := by
    obtain ⟨p,hp,rfl⟩ := sX hz.2.1
    rw [(di p hp).1,(di p hp).2]
  have eq (z) (hz : z ∈ good) : T (X z) = Y z := (inv _ hz.1).1
  have rx (z) (hz : z ∈ good) : R (Y z) = X z := (inv _ hz.1).2
  have iXY {x y} (hx : x ∈ good) (hy : y ∈ good)
      (a : X x = X y) (b : Y x = Y y) : x = y := by
    rw [← invX x hx,← invX y hy,a,b]
  have iX : InjOn X good := fun x hx y hy h ↦ iXY hx hy h ((eq x hx).symm.trans (h ▸ eq y hy))
  have iY : InjOn Y good := fun x hx y hy h ↦ iXY hx hy ((rx x hx).symm.trans (h ▸ rx y hy)) h
  haveI : InnerRegularCompactLTTop ρ := inferInstance
  obtain ⟨S,D,cS,aS,iS,dd,_,rn⟩ := chart_transport_density mg ag mX mT aX iX iY eq
    (fun z hz ↦ ⟨(dX z hz.2.1).1.mono (fun _ h ↦ h.2.1),(dX z hz.2.1).2⟩)
    (fun z hz ↦ ⟨(dY z hz.2.2).1.mono (fun _ h ↦ h.2.2),(dY z hz.2.2).2⟩)
  -- Trim the chart family to where both inverse graphs are valid.
  -- Every chart may be restricted without changing its differential.
  let F : Set E := {x | (x,T x) ∈ B}
  have mF : MeasurableSet F := mB.preimage (measurable_id.prodMk mT)
  have aF : ∀ᵐ x ∂π.map Prod.fst, x ∈ F := by
    apply ae_of_ae_map (f:=fun x ↦ (x,T x)) (p:=fun p ↦ p ∈ B)
      (measurable_id.prodMk mT).aemeasurable
    rwa [graph]
  haveI : InnerRegularCompactLTTop (π.map Prod.fst) := inferInstance
  have aUS : ∀ᵐ x ∂π.map Prod.fst, x ∈ ⋃ i, S i := eX ▸ aS
  have aS' : ∀ᵐ x ∂π.map Prod.fst, x ∈ (⋃ i, S i) ∩ F := aUS.and aF
  obtain ⟨K,cK,kK,aK⟩ := finite_measure_ae_compact_cover (π.map Prod.fst)
    ((MeasurableSet.iUnion (fun i ↦ (cS i).measurableSet)).inter mF) aS'
  let C (j : ℕ×ℕ) := K j.1 ∩ S j.2
  have Cb (j) : IsCompact (C j) := (cK j.1).inter_right (cS j.2).isClosed
  have ca : ∀ᵐ x ∂π.map Prod.fst, x ∈ ⋃ j, C j := by
    filter_upwards [aK,aUS] with x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  -- A surjective enumeration of the countable product preserves coverage.
  let P (i : ℕ) := C (Nat.unpair i)
  have cp : (⋃ i, P i) = ⋃ j, C j := by
    ext x
    simp only [mem_iUnion,P]
    exact ⟨fun ⟨i,hi⟩ ↦ ⟨Nat.unpair i,hi⟩,fun ⟨⟨a,b⟩,h⟩ ↦
      ⟨Nat.pair a b,by simpa only [Nat.unpair_pair] using h⟩⟩
  rw [eX,mapT] at rn
  refine ⟨T,P,D,mT,mapT,graph,fun i ↦ Cb _,cp.symm ▸ ca,?_,?_,?_,?_,rn⟩
  · apply iS.mono
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨_,hi.2⟩
  · have sub' : ((fun x ↦ (x,T x)) '' (⋃ i, P i)) ⊆ G := by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact sub (kK _ hi.1).2
    exact fun p hp L hL ↦ cyc p (sub' hp) L (fun q hq ↦ sub' (hL q hq))
  · intro x hx y hy hxy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact strict (x,T x) (kK _ hi.1).2 (y,T y) (kK _ hj.1).2 hxy
  · intro i x hx
    exact ⟨(dd _ x hx.2).1.mono inter_subset_right,(dd _ x hx.2).2⟩

#print axioms cyclic_transport_charts
end
end WassersteinHarmonicMapUniqueness
