import MathProofs.WassersteinEVIIntegratedFamily
import MathProofs.WassersteinEVIMeshStability
import MathProofs.WassersteinConfinedBaseRecovery

/-! The limiting resolvent family contracts and is a semigroup.
Mesh stability controls the shifted chain even when its starting law
converges rather than being identical to the desired initial law. -/
open MeasureTheory Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MetricSpace X] [CompactSpace X]

theorem compact_common_base_has_EVI_semigroup {E : X → ℝ}
    (gc : HasCommonBaseSquaredConvexity E) (lsc : LowerSemicontinuous E)
    {R : ℝ} (R0 : 0 ≤ R) (spread : ∀ x y, E x-E y ≤ R) :
    ∃ S : ℝ → X → X,
      (∀ a, Continuous (fun t ↦ S t a)) ∧ (∀ a, S 0 a = a) ∧
      IntegratedEVI (fun a b ↦ dist a b^2) E S ∧
      (∀ t ≥ (0:ℝ), ∀ a b, dist (S t a) (S t b) ≤ dist a b) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ a, S (s+t) a = S s (S t a)) ∧
      ∀ a, AntitoneOn (fun t ↦ E (S t a)) (Ici 0) := by
  have lb (a : X) : BddBelow (range E) := by
    refine ⟨E a-R,?_⟩
    rintro _ ⟨z,rfl⟩
    linarith only [spread a z]
  choose S cS zero _ all using fun a : X ↦ entropy_minimizing_movement_curve gc lsc (lb a) R0 spread a
  let L (t : ℝ) : Set.Ici (0:ℝ) := ⟨max t 0,mem_Ici.mpr (le_max_right _ _)⟩
  have lC : Continuous L := (continuous_id.max continuous_const).subtype_mk _
  let U (t : ℝ) (a : X) := S a (L t)
  have UC (a : X) : Continuous (fun t ↦ U t a) := (cS a).comp lC
  have UL0 : L 0 = ⟨0,mem_Ici.mpr (le_rfl : (0:ℝ) ≤ 0)⟩ := by
    apply Subtype.ext
    exact max_self _
  let h (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have h0 (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hL : Tendsto h atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add
      (tendsto_const_nhds (x:=(1:ℝ))))
  choose x ix st using fun (a : X) (n : ℕ) ↦ entropy_resolvent_chain_exists lsc (lb a) (h0 n) a
  let I (t : ℝ) (n : ℕ) : ℕ := ⌈t/h n⌉₊
  have clocks (t : ℝ) (t0 : 0 ≤ t) : Tendsto (fun n ↦ (I t n:ℝ)*h n) atTop (𝓝 t) :=
    resolvent_right_grid_tendsto h0 hL t0
  have general (a : X) {t : ℝ} (t0 : 0 ≤ t) (J : ℕ → ℕ)
      (tl : Tendsto (fun n ↦ (J n:ℝ)*h n) atTop (𝓝 t)) :
      Tendsto (fun n ↦ x a n (J n)) atTop (𝓝 (U t a)) :=
    all a (L t) h h0 hL (x a) (ix a) (st a) J (by simpa only [L,max_eq_left t0] using tl)
  have lim (a : X) (t : ℝ) (t0 : 0 ≤ t) :
      Tendsto (fun n ↦ resolventRightStep (h n) (x a n) t) atTop (𝓝 (U t a)) :=
    general a t0 (I t) (clocks t t0)
  have evi : IntegratedEVI (fun a b : X ↦ dist a b^2) E U :=
    fun a y r s r0 rs ↦ entropy_resolvent_integrated_EVI_at_one_start gc lsc R0 spread h0 hL (x a)
      (st a) (fun t ↦ U t a) (UC a) (lim a) y r0 rs
  have contr (t : ℝ) (t0 : 0 ≤ t) (a b : X) : dist (U t a) (U t b) ≤ dist a b := by
    have ini : Tendsto (fun n ↦ dist (x a n 0) (x b n 0)) atTop (𝓝 (dist a b)) := by
      simpa only [ix] using (tendsto_const_nhds (x:=dist a b) (f:= (atTop : Filter ℕ)))
    exact entropy_resolvent_equal_time_limit_stability gc R0 spread h0 h0 hL hL (x a) (x b)
      (st a) (st b) dist_nonneg ini (I t) (I t) (clocks t t0) (clocks t t0) (lim a t t0) (lim b t t0)
  have semi (s t : ℝ) (s0 : 0 ≤ s) (t0 : 0 ≤ t) (a : X) :
      U (s+t) a = U s (U t a) := by
    let w := U t a
    let shifted (n j : ℕ) := x a n (I t n+j)
    have st' (n j : ℕ) : IsEntropyResolvent E (h n) (shifted n j) (shifted n (j+1)) := by
      simpa only [shifted,Nat.add_assoc] using st a n (I t n+j)
    have ini : Tendsto (fun n ↦ dist (shifted n 0) (x w n 0)) atTop (𝓝 0) := by
      have H := (lim a t t0).dist (tendsto_const_nhds (x:=w))
      simpa only [shifted,Nat.add_zero,ix,dist_self,resolventRightStep,I,w] using H
    have clk : Tendsto (fun n ↦ ((I t n+I s n:ℕ):ℝ)*h n) atTop (𝓝 (s+t)) := by
      simpa only [Nat.cast_add,add_mul,add_comm s t] using (clocks t t0).add (clocks s s0)
    have shiftedLim : Tendsto (fun n ↦ shifted n (I s n)) atTop (𝓝 (U (s+t) a)) :=
      general a (add_nonneg s0 t0) (fun n ↦ I t n+I s n) clk
    have D := entropy_resolvent_equal_time_limit_stability gc R0 spread h0 h0 hL hL shifted (x w)
      st' (st w) le_rfl ini (I s) (I s) (clocks s s0) (clocks s s0) shiftedLim (lim w s s0)
    exact dist_eq_zero.mp (le_antisymm D dist_nonneg)
  have down (a : X) (t : ℝ) (t0 : 0 ≤ t) : E (U t a) ≤ E a := by
    refine lsc_bound_of_comparison_limit E lsc (lim a t t0) tendsto_const_nhds
      (Eventually.of_forall fun n ↦ ?_)
    have H := (entropy_resolvent_chain_energy_antitone (h0 n) (x a n) (st a n)) (Nat.zero_le (I t n))
    simpa only [Function.comp_apply,ix,resolventRightStep,I] using H
  refine ⟨U,UC,fun a ↦ (congrArg (S a) UL0).trans (zero a),evi,contr,semi,?_⟩
  intro a r hr s hs rs
  have r0 : 0 ≤ r := hr
  have d0 : 0 ≤ s-r := sub_nonneg.mpr rs
  have eq := semi (s-r) r d0 r0 a
  rw [sub_add_cancel] at eq
  change E (U s a) ≤ E (U r a)
  rw [eq]
  exact down (U r a) (s-r) d0

#print axioms compact_common_base_has_EVI_semigroup
end
end WassersteinHarmonicMapUniqueness
