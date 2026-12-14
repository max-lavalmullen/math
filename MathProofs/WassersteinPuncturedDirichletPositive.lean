import MathProofs.WassersteinSmoothHarmonicMean

/-! Strict positivity for a smooth harmonic Dirichlet function with a
positive blow-up at an interior pole. Clipping the singularity
permits compactness and a strong-minimum argument on the original
connected source, without assuming the punctured source is connected. -/
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped ENNReal Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

set_option maxHeartbeats 3300000 in
theorem smooth_punctured_dirichlet_positive {Ω : Set E} (oΩ : IsOpen Ω)
    (con : IsPreconnected Ω) (K : IsCompact (closure Ω))
    {p : E} (pΩ : p ∈ Ω) {u : E → ℝ}
    (su : ContDiffOn ℝ ∞ u (Ω \ {p})) (hu : HarmonicOnNhd u (Ω \ {p}))
    (boundary : ∀ y ∈ frontier Ω, Tendsto u (𝓝[Ω \ {p}] y) (𝓝 0))
    (pole : Tendsto u (𝓝[Ω \ {p}] p) atTop) :
    ∀ x ∈ Ω \ {p}, 0 < u x := by
  classical
  let D : Set E := Ω \ {p}
  have oD : IsOpen D := oΩ.sdiff isClosed_singleton
  have uc : ContinuousOn u D := su.continuousOn
  have minLocal (m : ℝ) (nonneg : ∀ z ∈ D, m ≤ u z)
      (x : E) (hx : x ∈ D) (E0 : u x = m) :
      ∃ r > 0, ball x r ⊆ D ∧ ∀ z ∈ ball x r, u z = m := by
    obtain ⟨r,r0,sub⟩ := Metric.isOpen_iff.mp oD x hx
    let W := ball x r
    have he : HasInteriorRadialMean W u :=
      smooth_harmonic_hasInteriorRadialMean isOpen_ball (su.mono sub) (hu.mono sub)
    have F : ∀ z ∈ W, u z-m = 0 := by
      apply radial_strong_minimum isOpen_ball (convex_ball x r).isPreconnected
        ((uc.mono sub).sub continuousOn_const)
        (he.sub isOpen_ball (uc.mono sub) continuousOn_const (HasInteriorRadialMean.const W m))
        (fun z hz ↦ sub_nonneg.mpr (nonneg z (sub hz))) (mem_ball_self r0)
      rw [E0,sub_self]
    exact ⟨r,r0,sub,fun z hz ↦ sub_eq_zero.mp (F z hz)⟩
  have pasting (v : E → ℝ) (x : E) {a : ℝ}
      (inD : Tendsto v (𝓝[D] x) (𝓝 a))
      (outD : Tendsto v (𝓝[Dᶜ] x) (𝓝 a)) :
      Tendsto v (𝓝 x) (𝓝 a) := by
    rw [← nhdsWithin_univ x,← union_compl_self D,nhdsWithin_union,tendsto_sup]
    exact ⟨inD,outD⟩
  let v (z : E) := if z ∈ D then min (u z) 0 else 0
  have vD (z : E) (hz : z ∈ D) : v z = min (u z) 0 := if_pos hz
  have vOut (z : E) (hz : z ∉ D) : v z = 0 := if_neg hz
  have pOut : p ∉ D := fun q ↦ q.2 (mem_singleton _)
  have cv : ContinuousOn v (closure Ω) := by
    intro y hy
    by_cases hyD : y ∈ D
    · have T : ContinuousAt (fun z ↦ min (u z) 0) y :=
        ((uc y hyD).continuousAt (oD.mem_nhds hyD)).min continuousAt_const
      exact (T.congr ((show ∀ᶠ z in 𝓝 y, z ∈ D from oD.mem_nhds hyD).mono fun z hz ↦ (vD z hz).symm)).continuousWithinAt
    · have vo : Tendsto v (𝓝[Dᶜ] y) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (vOut z hz).symm
      have vi : Tendsto v (𝓝[D] y) (𝓝 0) := by
        by_cases e : y = p
        · subst y
          apply tendsto_const_nhds.congr'
          filter_upwards [self_mem_nhdsWithin,pole.eventually_ge_atTop 0] with a ha ge
          exact (by rw [vD a ha,min_eq_right ge])
        · have fy : y ∈ frontier Ω := by
            rw [frontier,oΩ.interior_eq]
            refine ⟨hy,fun h ↦ hyD ⟨h,e⟩⟩
          have t := (boundary y fy).min (tendsto_const_nhds (x:=(0:ℝ)))
          rw [min_self] at t
          refine t.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          exact (vD z hz).symm
      have t := pasting v y vi vo
      change Tendsto v (𝓝[closure Ω] y) (𝓝 (v y))
      rw [vOut y hyD]
      exact t.mono_left nhdsWithin_le_nhds
  have u0 : ∀ x ∈ D, 0 ≤ u x := by
    intro x hx
    by_contra! hneg
    have ne : (closure Ω).Nonempty := ⟨p,subset_closure pΩ⟩
    obtain ⟨a,ha,ham⟩ := K.exists_isMinOn ne cv
    let m := v a
    have mneg : m < 0 := by
      apply lt_of_le_of_lt (ham (subset_closure hx.1))
      rw [vD x hx,min_eq_left hneg.le]
      exact hneg
    have aD : a ∈ D := by
      by_contra h
      exact (ne_of_lt mneg) (vOut a h)
    have uv (z : E) (hz : z ∈ D) : m ≤ u z :=
      (ham (subset_closure hz.1)).trans (by rw [vD z hz]; exact min_le_left ..)
    let S : Set Ω := {b | v b = m}
    letI : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp con
    have Sc : IsClosed S := isClosed_eq
      (continuousOn_iff_continuous_restrict.mp (cv.mono subset_closure)) continuous_const
    have So : IsOpen S := by
      apply isOpen_iff_mem_nhds.mpr
      intro b hb
      have vb : v b = m := hb
      have bD : (b:E) ∈ D := by
        by_contra h
        exact (ne_of_lt mneg) (vb.symm.trans (vOut b h))
      have b0 : u b < 0 := by
        by_contra! h
        rw [vD b bD,min_eq_right h] at vb
        exact (ne_of_lt mneg) vb.symm
      have ub : u b = m := by rw [vD b bD,min_eq_left b0.le] at vb; exact vb
      obtain ⟨r,r0,rD,eq⟩ := minLocal m uv b bD ub
      refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (ball_mem_nhds (b:E) r0)) ?_
      intro w hw
      have h := eq w hw
      change v w = m
      rw [vD w (rD hw),h,min_eq_left mneg.le]
    have all : S = univ := IsClopen.eq_univ ⟨Sc,So⟩ ⟨⟨a,aD.1⟩,rfl⟩
    have hP : v p = m := show (⟨p,pΩ⟩ : Ω) ∈ S from all ▸ mem_univ _
    rw [vOut p pOut] at hP
    exact (ne_of_lt mneg) hP.symm
  let w (z : E) := if z ∈ D then min (u z) 1 else 1
  have wD (z : E) (hz : z ∈ D) : w z = min (u z) 1 := if_pos hz
  have wO (z : E) (hz : z ∉ D) : w z = 1 := if_neg hz
  have cw : ContinuousOn w Ω := by
    intro y hy
    by_cases hyD : y ∈ D
    · have T : ContinuousAt (fun z ↦ min (u z) 1) y :=
        ((uc y hyD).continuousAt (oD.mem_nhds hyD)).min continuousAt_const
      exact (T.congr ((show ∀ᶠ z in 𝓝 y, z ∈ D from oD.mem_nhds hyD).mono fun z hz ↦ (wD z hz).symm)).continuousWithinAt
    · have eq : y = p := by by_contra e; exact hyD ⟨hy,e⟩
      subst y
      have wo : Tendsto w (𝓝[Dᶜ] p) (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (wO z hz).symm
      have wi : Tendsto w (𝓝[D] p) (𝓝 1) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin,pole.eventually_ge_atTop 1] with z hz ge
        rw [wD z hz,min_eq_right ge]
      change Tendsto w (𝓝[Ω] p) (𝓝 (w p))
      rw [wO p pOut]
      exact (pasting w p wi wo).mono_left nhdsWithin_le_nhds
  intro x hx
  by_contra! bad
  have x0 := le_antisymm bad (u0 x hx)
  letI : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp con
  let Z := {z : Ω | w z = 0}
  have Zc : IsClosed Z := isClosed_eq
    (continuousOn_iff_continuous_restrict.mp cw) continuous_const
  have Zo : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro b hb
    have wb : w b = 0 := hb
    have bD : (b:E) ∈ D := by
      by_contra h
      rw [wO b h] at wb
      norm_num at wb
    have ub : u b = 0 := by
      rw [wD b bD] at wb
      rcases le_total (u b) 1 with e|e
      · rwa [min_eq_left e] at wb
      · rw [min_eq_right e] at wb; norm_num at wb
    obtain ⟨r,r0,rD,eq⟩ := minLocal 0 u0 b bD ub
    refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (b:E) r0)) ?_
    intro z hz
    change w z = 0
    rw [wD z (rD hz),eq z hz,min_eq_left zero_le_one]
  have all : Z = univ := IsClopen.eq_univ ⟨Zc,Zo⟩ ⟨⟨x,hx.1⟩,by
    change w x = 0
    rw [wD x hx,x0,min_eq_left zero_le_one]⟩
  have hP : w p = 0 := show (⟨p,pΩ⟩ : Ω) ∈ Z from all ▸ mem_univ _
  rw [wO p pOut] at hP
  norm_num at hP

#print axioms smooth_punctured_dirichlet_positive
end
end WassersteinHarmonicMapUniqueness
