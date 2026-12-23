import MathProofs.WassersteinSmoothHarmonicMean

/-! A bounded-domain maximum principle for boundary limsup data. The
source may be disconnected, and the compared functions need not have
boundary values at the edge of a cap. -/
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

set_option maxHeartbeats 1250000 in
theorem smooth_harmonic_nonpositive_of_boundary_limsup {D : Set E} (oD : IsOpen D)
    (K : IsCompact (closure D)) (hproper : D ≠ univ) {u : E → ℝ}
    (us : ContDiffOn ℝ ∞ u D) (uh : HarmonicOnNhd u D)
    (bdy : ∀ y ∈ frontier D, ∀ ε > (0:ℝ), ∀ᶠ x in 𝓝[D] y, u x ≤ ε) :
    ∀ x ∈ D, u x ≤ 0 := by
  classical
  intro x hx
  by_contra! xp
  let a := u x/2
  have a0 : 0 < a := by dsimp [a]; positivity
  let v (y : E) := if y ∈ D then max (u y-a) 0 else 0
  have ve (y : E) (hy : y ∈ D) : v y = max (u y-a) 0 := if_pos hy
  have vz (y : E) (hy : y ∉ D) : v y = 0 := if_neg hy
  have vc : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ D
    · have c := (((us y hy).continuousWithinAt.continuousAt (oD.mem_nhds hy)).sub
          (continuousAt_const (y:=a))).max (continuousAt_const (y:=(0:ℝ)))
      exact ContinuousAt.congr c ((show ∀ᶠ z in 𝓝 y, z ∈ D from oD.mem_nhds hy).mono fun z hz ↦ (ve z hz).symm)
    · change Tendsto v (𝓝 y) (𝓝 (v y))
      rw [vz y hy]
      by_cases yc : y ∈ closure D
      · have yb : y ∈ frontier D := by rw [frontier,oD.interior_eq]; exact ⟨yc,hy⟩
        have inside : Tendsto v (𝓝[D] y) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin,bdy y yb a a0] with z hz hh
          rw [ve z hz,max_eq_right (sub_nonpos.mpr hh)]
        have outside : Tendsto v (𝓝[Dᶜ] y) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          exact (vz z hz).symm
        rw [← nhdsWithin_univ y,← union_compl_self D,nhdsWithin_union,tendsto_sup]
        exact ⟨inside,outside⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds yc] with z hz
        exact (vz z (fun hh ↦ hz (subset_closure hh))).symm
  obtain ⟨y,yK,ymax⟩ := K.exists_isMaxOn (show (closure D).Nonempty from ⟨x,subset_closure hx⟩) vc.continuousOn
  let m := v y
  have m0 : 0 < m := by
    have h : v x ≤ m := ymax (subset_closure hx)
    rw [ve x hx] at h
    exact (show 0 < u x-a by dsimp [a]; linarith).trans_le ((le_max_left _ _).trans h)
  have bound (z : E) (hz : z ∈ D) : u z ≤ m+a := by
    have h : v z ≤ m := ymax (subset_closure hz)
    rw [ve z hz] at h
    exact (sub_le_iff_le_add.mp ((le_max_left _ _).trans h))
  let S : Set E := {z | v z = m}
  have Sc : IsClosed S := isClosed_eq vc continuous_const
  have So : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro b hb
    have hV : v b = m := hb
    have bD : b ∈ D := by
      by_contra hh
      exact m0.ne' (hV.symm.trans (vz b hh))
    have e : u b = m+a := by
      have pos : 0 < u b-a := by
        by_contra! h
        rw [ve b bD,max_eq_right h] at hV
        exact m0.ne' hV.symm
      rw [ve b bD,max_eq_left pos.le] at hV
      linarith
    obtain ⟨r,r0,sub⟩ := isOpen_iff.mp oD b bD
    let W := ball b r
    have H : HasInteriorRadialMean W u :=
      smooth_harmonic_hasInteriorRadialMean isOpen_ball (us.mono sub) (uh.mono sub)
    have Z : ∀ z ∈ W, m+a-u z = 0 := by
      have C := us.continuousOn.mono sub
      apply radial_strong_minimum isOpen_ball (convex_ball b r).isPreconnected
        (continuousOn_const.sub C)
        ((HasInteriorRadialMean.const W (m+a)).sub isOpen_ball continuousOn_const C H)
        (fun z hz ↦ sub_nonneg.mpr (bound z (sub hz))) (mem_ball_self r0)
      rw [e,sub_self]
    filter_upwards [ball_mem_nhds b r0] with z hz
    have J := sub_eq_zero.mp (Z z hz)
    change v z = m
    rw [ve z (sub hz),← J,add_sub_cancel_right,max_eq_left m0.le]
  have all : S = univ := IsClopen.eq_univ ⟨Sc,So⟩ ⟨y,rfl⟩
  have out : ∃ z : E, z ∉ D := by
    by_contra! h
    exact hproper (eq_univ_of_forall h)
  obtain ⟨z,hz⟩ := out
  have hm : v z = m := show z ∈ S from all ▸ mem_univ _
  exact m0.ne' (hm.symm.trans (vz z hz))

#print axioms smooth_harmonic_nonpositive_of_boundary_limsup
end
end WassersteinHarmonicMapUniqueness
