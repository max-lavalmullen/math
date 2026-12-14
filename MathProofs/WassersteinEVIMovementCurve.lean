import MathProofs.WassersteinEVIMeshLimit

/-! On a compact metric space with common-base squared-distance convexity,
bounded lower-semicontinuous energy has a continuous minimizing-movement
curve. The integrated EVI and semigroup law remain separate statements. -/
open Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Y : Type*} [MetricSpace Y] [CompactSpace Y]

theorem entropy_resolvent_chain_exists {E : Y → ℝ} (lsc : LowerSemicontinuous E)
    (b : BddBelow (range E)) {h : ℝ} (hp : 0 < h) (a : Y) :
    ∃ x : ℕ → Y, x 0 = a ∧ ∀ n, IsEntropyResolvent E h (x n) (x (n+1)) := by
  choose s hs using fun u : Y ↦ compact_entropy_resolvent_exists lsc b hp u
  exact ⟨fun n ↦ s^[n] a, rfl, fun n ↦ by simpa only [Function.iterate_succ_apply'] using hs (s^[n] a)⟩

theorem entropy_minimizing_movement_curve {E : Y → ℝ} (gc : HasCommonBaseSquaredConvexity E)
    (lsc : LowerSemicontinuous E) (b : BddBelow (range E))
    {R : ℝ} (R0 : 0 ≤ R) (spread : ∀ x y, E x-E y ≤ R) (a : Y) :
    ∃ S : Set.Ici (0:ℝ) → Y, Continuous S ∧ S ⟨0,mem_Ici.mpr (le_rfl : (0:ℝ) ≤ 0)⟩ = a ∧
      (∀ t s, dist (S t) (S s)^2 ≤ 2*R*|(t:ℝ)-(s:ℝ)|) ∧
      ∀ (t : Set.Ici (0:ℝ)) (h : ℕ → ℝ), (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
        ∀ (x : ℕ → ℕ → Y), (∀ n, x n 0 = a) →
          (∀ n i, IsEntropyResolvent E (h n) (x n i) (x n (i+1))) →
          ∀ (I : ℕ → ℕ), Tendsto (fun n ↦ (I n:ℝ)*h n) atTop (𝓝 (t:ℝ)) →
            Tendsto (fun n ↦ x n (I n)) atTop (𝓝 (S t)) := by
  have chooseData (t : Set.Ici (0:ℝ)) :
      ∃ (h : ℕ → ℝ) (x : ℕ → ℕ → Y) (I : ℕ → ℕ),
        (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧ (∀ n, x n 0 = a) ∧
        (∀ n i, IsEntropyResolvent E (h n) (x n i) (x n (i+1))) ∧
        Tendsto (fun n ↦ (I n:ℝ)*h n) atTop (𝓝 (t:ℝ)) := by
    let H := if (t:ℝ) = 0 then 1 else t.val
    have H0 : 0 < H := by
      dsimp [H]
      split_ifs with e
      · norm_num
      · exact lt_of_le_of_ne t.property (fun h ↦ e h.symm)
    let h (n : ℕ) := H/((n:ℝ)+1)
    have h0 (n : ℕ) : 0 < h n := div_pos H0 (by positivity)
    have hL : Tendsto h atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add
        (tendsto_const_nhds (x:=(1:ℝ))))
    choose x ini step using fun n ↦ entropy_resolvent_chain_exists lsc b (h0 n) a
    let I (n : ℕ) := if (t:ℝ) = 0 then 0 else n+1
    refine ⟨h,x,I,h0,hL,ini,step,?_⟩
    have eq (n : ℕ) : (I n:ℝ)*h n = t.val := by
      by_cases e : (t:ℝ) = 0
      · rw [show I n = 0 from if_pos e,Nat.cast_zero,zero_mul]; exact e.symm
      · rw [show I n = n+1 from if_neg e]
        simp only [h,H,if_neg e,Nat.cast_add,Nat.cast_one]
        field_simp
    simpa only [eq] using (tendsto_const_nhds (x:=t.val) (f:= (atTop : Filter ℕ)))
  choose h x I hp hL ini step tL using chooseData
  choose S hS using fun t ↦ entropy_resolvent_time_limit_exists gc R0 spread a
    (hp t) (hL t) (x t) (ini t) (step t) (I t) (tL t)
  have U (t s : Set.Ici (0:ℝ)) : dist (S t) (S s)^2 ≤ 2*R*|(t:ℝ)-(s:ℝ)| :=
    entropy_resolvent_time_limit_bound gc R0 spread (hp t) (hp s) (hL t) (hL s) (x t) (x s)
      (fun n ↦ (ini t n).trans (ini s n).symm) (step t) (step s) (I t) (I s) (tL t) (tL s) (hS t) (hS s)
  have all (t : Set.Ici (0:ℝ)) (h' : ℕ → ℝ) (hp' : ∀ n, 0 < h' n) (hL' : Tendsto h' atTop (𝓝 0))
      (x' : ℕ → ℕ → Y) (ini' : ∀ n, x' n 0 = a)
      (step' : ∀ n i, IsEntropyResolvent E (h' n) (x' n i) (x' n (i+1)))
      (I' : ℕ → ℕ) (tL' : Tendsto (fun n ↦ (I' n:ℝ)*h' n) atTop (𝓝 (t:ℝ))) :
      Tendsto (fun n ↦ x' n (I' n)) atTop (𝓝 (S t)) := by
    obtain ⟨v,hv⟩ := entropy_resolvent_time_limit_exists gc R0 spread a hp' hL' x' ini' step' I' tL'
    have he := entropy_resolvent_time_limit_unique_among_meshes gc R0 spread hp' (hp t) hL' (hL t)
      x' (x t) (fun n ↦ (ini' n).trans (ini t n).symm) step' (step t) I' (I t) tL' (tL t) hv (hS t)
    exact he ▸ hv
  have z : S ⟨0,mem_Ici.mpr (le_rfl : (0:ℝ) ≤ 0)⟩ = a := by
    let zt : Set.Ici (0:ℝ) := ⟨0,mem_Ici.mpr (le_rfl : (0:ℝ) ≤ 0)⟩
    have zeroTime : Tendsto (fun n ↦ ((0:ℕ):ℝ)*h zt n) atTop (𝓝 zt.val) := by
      simpa only [Nat.cast_zero,zero_mul] using (tendsto_const_nhds (x:=(0:ℝ)) (f:= (atTop : Filter ℕ)))
    have r := all zt (h zt) (hp zt) (hL zt) (x zt) (ini zt) (step zt) (fun _ ↦ 0) zeroTime
    have s : Tendsto (fun _ : ℕ ↦ a) atTop (𝓝 (S zt)) := by simpa only [ini] using r
    exact (tendsto_nhds_unique s tendsto_const_nhds)
  refine ⟨S,?_,z,U,all⟩
  rw [continuous_iff_continuousAt]
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε e0
  let δ := ε^2/(2*R+1)
  have denom : 0 < 2*R+1 := by linarith
  have d0 : 0 < δ := div_pos (sq_pos_of_pos e0) denom
  refine ⟨δ,d0,?_⟩
  intro s ds
  have H := U s t
  change dist s.val t.val < δ at ds
  rw [Real.dist_eq] at ds
  have hD : 2*R*δ < ε^2 := by
    have posD : 2*R < 2*R+1 := by linarith
    change 2*R*(ε^2/(2*R+1)) < ε^2
    rw [← mul_div_assoc,div_lt_iff₀ denom]
    simpa only [mul_comm] using mul_lt_mul_of_pos_right posD (sq_pos_of_pos e0)
  have dd := H.trans_lt ((mul_le_mul_of_nonneg_left ds.le (by positivity : 0 ≤ 2*R)).trans_lt hD)
  exact lt_of_not_ge (fun neg ↦ (not_le_of_gt dd) (pow_le_pow_left₀ e0.le neg _))

#print axioms entropy_resolvent_chain_exists
#print axioms entropy_minimizing_movement_curve
end
end WassersteinHarmonicMapUniqueness
