import MathProofs.PersuasionRationalFacetCrossing

/-! The fixed template can use one common rational seed, rather than
independently chosen starting points for its facet chords. -/
open scoped Topology
namespace JointPriorBiasPersuasion
open Set Metric Filter
noncomputable section
variable {I : Type*} [Fintype I]

theorem rational_chord_from_common_seed (f : (I → ℝ) →L[ℝ] ℝ)
    (seed : I → ℚ) (p : I → ℝ) (hsp : f (ratVector seed) < f p)
    (U : Set (I → ℝ)) (hU : IsOpen U) (hp : p ∈ U) {d : ℝ} (hd : 0 < d) :
    ∃ q : I → ℚ, ratVector q ∈ U ∧ f p < f (ratVector q) ∧
      (∃! s : ℝ, s ∈ Ioo (0:ℝ) 1 ∧ f (chord (ratVector seed) (ratVector q) s) = f p) ∧
      ∃ s ∈ Ioo (0:ℝ) 1, f (chord (ratVector seed) (ratVector q) s) = f p ∧
        chord (ratVector seed) (ratVector q) s ∈ U ∩ ball p d := by
  let S := ratVector seed
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU p hp
  let t := r/(2*(‖p-S‖+1))
  let q := p+t • (p-S)
  have ht : 0 < t := div_pos hr (by positivity)
  have hq : q ∈ U := by
    apply hrU
    rw [mem_ball,dist_eq_norm,show q-p = t • (p-S) by dsimp [q]; abel,
      norm_smul,Real.norm_of_nonneg ht.le]
    dsimp [t]
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity : 0 < 2*(‖p-S‖+1))).2
      (by nlinarith [mul_nonneg hr.le (norm_nonneg (p-S))])
  have hqf : f q = f p+t*(f p-f S) := by
    dsimp [q]
    simp
  have hdiff : 0 < f p-f S := sub_pos.mpr hsp
  have hfq : f p < f q := by rw [hqf]; linarith [mul_pos ht hdiff]
  let β (z : I → ℝ) := (f p-f S)/(f z-f S)
  let P (z : I → ℝ) := chord S z (β z)
  have hβq : β q = 1/(1+t) := by
    unfold β
    rw [hqf,show f p+t*(f p-f S)-f S = (1+t)*(f p-f S) by ring]
    field_simp [(show 0 < 1+t by linarith).ne',hdiff.ne']
    ring
  have hPq : P q = p := by
    unfold P
    rw [hβq]
    funext i
    change (1-1/(1+t))*S i + (1/(1+t))*(p i+t*(p i-S i)) = p i
    field_simp [(show 0 < 1+t by linarith).ne']
    ring
  have hβ : ContinuousAt β q :=
    continuousAt_const.div (f.continuous.continuousAt.sub continuousAt_const)
      (sub_ne_zero.mpr ((hsp.trans hfq).ne'))
  have hP : ContinuousAt P q := by
    unfold P chord
    exact (continuousAt_const.sub hβ).smul continuousAt_const |>.add (hβ.smul continuousAt_id)
  have hset : U ∩ ({z | f p < f z} ∩ P ⁻¹' (U ∩ ball p d)) ∈ 𝓝 q := by
    apply inter_mem (hU.mem_nhds hq)
    apply inter_mem ((isOpen_lt continuous_const f.continuous).mem_nhds hfq)
    exact hP.preimage_mem_nhds ((hU.inter isOpen_ball).mem_nhds
      (by rw [hPq]; exact ⟨hp, mem_ball_self hd⟩))
  have hdense : DenseRange (ratVector (I:=I)) :=
    DenseRange.piMap (fun _ : I ↦ Rat.denseRange_cast)
  obtain ⟨z,hz⟩ := hdense.mem_nhds hset
  have hzf : f p < f (ratVector z) := hz.2.1
  have hb : 0 < f (ratVector z)-f S := sub_pos.mpr (hsp.trans hzf)
  have hBs : β (ratVector z) ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hdiff hb, (div_lt_one hb).2 (by linarith)⟩
  have hLin (s : ℝ) : f (chord S (ratVector z) s) = (1-s)*f S+s*f (ratVector z) := by
    simp [chord]
  have hEq : f (P (ratVector z)) = f p := by
    unfold P
    rw [hLin]
    dsimp [β]
    field_simp [hb.ne']
    ring
  refine ⟨z,hz.1,hzf,⟨β (ratVector z),⟨hBs,hEq⟩,?_⟩,
    β (ratVector z),hBs,hEq,hz.2.2⟩
  intro k hk
  have he := hk.2
  change f (chord S (ratVector z) k) = f p at he
  rw [hLin] at he
  exact (eq_div_iff hb.ne').2 (by linarith)

#print axioms rational_chord_from_common_seed
end
end JointPriorBiasPersuasion
