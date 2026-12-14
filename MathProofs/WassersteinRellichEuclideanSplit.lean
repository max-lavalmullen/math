import MathProofs.WassersteinRellichGraphFlux
import MathProofs.WassersteinEuclideanGraphFold

/-! Exact transport between projected epigraph coordinates and the
Euclidean source. The product carries its product norm for calculus
and the split Euclidean inner product for flux. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure InnerProductSpace ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "P" => X × ℝ
local notation "ν" => (Measure.prod (volume : Measure X) (volume : Measure ℝ))

def rellichVerticalSplit (i : Fin (d+1)) : P ≃L[ℝ] E :=
  ((PiLp.continuousLinearEquiv 2 ℝ (β:=fun _ : Fin d ↦ ℝ)).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).trans
    (euclideanVerticalLinearEquiv i).toContinuousLinearEquiv

theorem rellichVerticalSplit_preserving (i : Fin (d+1)) :
    MeasurePreserving (rellichVerticalSplit i) ν (volume : Measure E) := by
  have h : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hp : MeasurePreserving (Prod.map (@WithLp.ofLp 2 (Fin d → ℝ)) (@id ℝ)) ν
      ((volume : Measure (Fin d → ℝ)).prod volume) := by
    refine ⟨h.measurable.prodMap measurable_id,?_⟩
    rw [← Measure.map_prod_map _ _ h.measurable measurable_id,h.map_eq,Measure.map_id]
  exact (vertical_coord_measurePreserving i).comp hp

theorem rellichVerticalSplit_coord_i (i : Fin (d+1)) (z : P) :
    rellichVerticalSplit i z i = z.2 := by
  change Fin.insertNth (α:=fun _ : Fin (d+1) ↦ ℝ) i z.2 (⇑z.1) i = z.2
  simp

theorem rellichVerticalSplit_coord_succAbove (i : Fin (d+1)) (z : P) (j : Fin d) :
    rellichVerticalSplit i z (i.succAbove j) = z.1 j := by
  change Fin.insertNth (α:=fun _ : Fin (d+1) ↦ ℝ) i z.2 (⇑z.1) (i.succAbove j) = z.1 j
  simp [Fin.insertNth_apply_succAbove]

theorem rellichVerticalSplit_inner (i : Fin (d+1)) (z w : P) :
    inner ℝ (rellichVerticalSplit i z) (rellichVerticalSplit i w) =
      inner ℝ z.1 w.1 + z.2*w.2 := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  rw [Fin.sum_univ_succAbove _ i]
  simp_rw [rellichVerticalSplit_coord_i,rellichVerticalSplit_coord_succAbove]
  rw [add_comm]
  congr 1
  ring

theorem rellichVerticalSplit_vertical (i : Fin (d+1)) :
    rellichVerticalSplit i (0,1) = EuclideanSpace.basisFun (Fin (d+1)) ℝ i := by
  rw [EuclideanSpace.basisFun_apply]
  ext j
  by_cases h : j = i
  · subst j
    rw [rellichVerticalSplit_coord_i]
    simp
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    rw [rellichVerticalSplit_coord_succAbove]
    simp [Fin.succAbove_ne]

theorem rellichVerticalSplit_horizontal (i : Fin (d+1)) (j : Fin d) :
    rellichVerticalSplit i (EuclideanSpace.basisFun (Fin d) ℝ j,0) =
      EuclideanSpace.basisFun (Fin (d+1)) ℝ (i.succAbove j) := by
  rw [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply]
  ext k
  by_cases h : k = i
  · subst k
    rw [rellichVerticalSplit_coord_i]
    simp [Fin.succAbove_ne]
  · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
    rw [rellichVerticalSplit_coord_succAbove]
    by_cases h' : l = j
    · subst l
      simp
    · have ne : i.succAbove l ≠ i.succAbove j := fun q ↦ h' (Fin.succAbove_right_injective q)
      simp [h',ne,Ne.symm h',Ne.symm ne]

theorem rellichVerticalSplit_fst_coord (i : Fin (d+1)) (z : E) (j : Fin d) :
    ((rellichVerticalSplit i).symm z).1 j = z (i.succAbove j) := by
  have h := rellichVerticalSplit_coord_succAbove i ((rellichVerticalSplit i).symm z) j
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem rellichVerticalSplit_snd_coord (i : Fin (d+1)) (z : E) :
    ((rellichVerticalSplit i).symm z).2 = z i := by
  have h := rellichVerticalSplit_coord_i i ((rellichVerticalSplit i).symm z)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

set_option maxHeartbeats 1600000 in
theorem rellichVerticalSplit_divergence_transport (i : Fin (d+1)) {F : E → E} {z : P}
    (fd : DifferentiableAt ℝ F (rellichVerticalSplit i z)) :
    productFluxDivergence (fun w ↦ (rellichVerticalSplit i).symm (F (rellichVerticalSplit i w))) z =
      sourceTraceDivergence F (rellichVerticalSplit i z) := by
  let A := rellichVerticalSplit i
  let Q (w : P) := A.symm (F (A w))
  have QD : HasFDerivAt Q
      (A.symm.toContinuousLinearMap.comp ((fderiv ℝ F (A z)).comp A.toContinuousLinearMap)) z :=
    A.symm.toContinuousLinearMap.hasFDerivAt.comp z
      (fd.hasFDerivAt.comp z A.toContinuousLinearMap.hasFDerivAt)
  have qd (w : P) : fderiv ℝ Q z w = A.symm (fderiv ℝ F (A z) (A w)) := by
    rw [QD.fderiv]
    rfl
  let b := EuclideanSpace.basisFun (Fin (d+1)) ℝ
  have fH (j : Fin d) :
      fderiv ℝ (fun w ↦ inner ℝ (Q w).1 (EuclideanSpace.basisFun (Fin d) ℝ j)) z
          (EuclideanSpace.basisFun (Fin d) ℝ j,0) =
        inner ℝ (fderiv ℝ F (A z) (b (i.succAbove j))) (b (i.succAbove j)) := by
    simp_rw [EuclideanSpace.inner_basisFun_real]
    let J : P →L[ℝ] ℝ := (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d ↦ ℝ) j).comp (ContinuousLinearMap.fst ℝ X ℝ)
    change fderiv ℝ (J ∘ Q) z (EuclideanSpace.basisFun (Fin d) ℝ j,0) = _
    rw [(J.hasFDerivAt.comp z QD).fderiv]
    change ((A.symm (fderiv ℝ F (A z) (A (EuclideanSpace.basisFun (Fin d) ℝ j,0)))).1) j = _
    rw [rellichVerticalSplit_horizontal,rellichVerticalSplit_fst_coord]
    simp only [b,EuclideanSpace.inner_basisFun_real]
  have fV :
      fderiv ℝ (fun w ↦ (Q w).2) z (0,1) =
        inner ℝ (fderiv ℝ F (A z) (b i)) (b i) := by
    rw [EuclideanSpace.inner_basisFun_real]
    let J : P →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ X ℝ
    change fderiv ℝ (J ∘ Q) z (0,1) = _
    rw [(J.hasFDerivAt.comp z QD).fderiv]
    change (A.symm (fderiv ℝ F (A z) (A (0,1)))).2 = _
    rw [rellichVerticalSplit_vertical,rellichVerticalSplit_snd_coord]
  change productFluxDivergence Q z = _
  unfold productFluxDivergence sourceTraceDivergence
  simp_rw [fH,fV]
  rw [Fin.sum_univ_succAbove _ i,add_comm]

#print axioms rellichVerticalSplit_preserving
#print axioms rellichVerticalSplit_inner
#print axioms rellichVerticalSplit_divergence_transport
end
end WassersteinHarmonicMapUniqueness
