import MathProofs.BetaPublishedEquality
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Exact geometric bound for the lower binomial tail in the floor-trial
regime; it proves the sharpness limit used in the manuscript. -/

namespace BetaTails
open Set Filter
open scoped Topology
noncomputable section

private theorem exists_binomial_decay_base {t p : ℝ} (htp : t < p) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ 1-p+p*c < c ^ t := by
  let f : ℝ → ℝ := fun x => 1-p+p*x-x^t
  have hl : HasDerivAt (fun x : ℝ => 1-p+p*x) p 1 := by
    simpa using ((hasDerivAt_id (1:ℝ)).const_mul p).const_add (1-p)
  have hr : HasDerivAt (fun x : ℝ => x^t) t 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).rpow_const (p := t) (Or.inl one_ne_zero)
  have hd : HasDerivAt f (p-t) 1 := hl.sub hr
  have hsub : 𝓝[<] (1:ℝ) ≤ 𝓝[≠] (1:ℝ) := nhdsWithin_mono _ (by
    intro x hx
    exact ne_of_lt hx)
  have H := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left hsub).eventually_const_lt
    (sub_pos.mpr htp)
  have H0 : ∀ᶠ x in 𝓝[<] (1:ℝ), 0 < x :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have H1 : ∀ᶠ x in 𝓝[<] (1:ℝ), x < 1 := self_mem_nhdsWithin
  obtain ⟨c, hs, hc0, hc1⟩ := (H.and (H0.and H1)).exists
  have hf : f 1 = 0 := by simp [f]
  rw [slope_def_field, hf, sub_zero] at hs
  have hfc : f c < 0 := by
    by_contra! h
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr hc1.le))) hs
  exact ⟨c, hc0, hc1, by dsimp [f] at hfc; linarith⟩

private theorem binomial_weight_sum (n : ℕ) (p c : ℝ) :
    ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * p^i * (1-p)^(n-i) * c^i =
      (1-p+p*c)^n := by
  rw [add_comm (1-p), add_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow]
  ring

private theorem binomial_tail_deficit_bound {t p c : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1)
    {j : ℕ} (hj : 0 < j) :
    let n := ⌊(j:ℝ)/t⌋₊
    0 ≤ 1 - binomialUpperTail n j p ∧
      1 - binomialUpperTail n j p ≤ ((1-p+p*c)/c^t)^n := by
  dsimp
  let n := ⌊(j:ℝ)/t⌋₊
  change 0 ≤ 1 - binomialUpperTail n j p ∧
    1 - binomialUpperTail n j p ≤ ((1-p+p*c)/c^t)^n
  have hjn : j ≤ n := (Nat.le_floor_iff (by positivity)).2
    ((le_div_iff₀ ht).2 (mul_le_of_le_one_right (by positivity) ht1))
  let w : ℕ → ℝ := fun i => (n.choose i : ℝ) * p^i * (1-p)^(n-i)
  have hw (i : ℕ) : 0 ≤ w i := by dsimp [w]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)) (pow_nonneg (sub_nonneg.mpr hp1) _)
  have htotal : ∑ i ∈ Finset.range (n+1), w i = 1 := by
    have H := binomial_weight_sum n p 1
    have hsum : 1-p+p*1 = 1 := by ring
    simpa [w,hsum] using H
  have heq : Finset.Icc j n = Finset.Ico j (n+1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hdecomp : 1 - binomialUpperTail n j p = ∑ i ∈ Finset.range j, w i := by
    unfold binomialUpperTail
    rw [heq]
    change 1 - (∑ i ∈ Finset.Ico j (n+1), w i) = _
    linarith [Finset.sum_range_add_sum_Ico w (show j ≤ n+1 by omega)]
  rw [hdecomp]
  refine ⟨Finset.sum_nonneg (fun i _ => hw i), ?_⟩
  have hcut : (j:ℝ)-1 ≤ t*n := by
    have H := (div_lt_iff₀ ht).1 (Nat.lt_floor_add_one ((j:ℝ)/t))
    change (j:ℝ) < ((n:ℝ)+1)*t at H
    nlinarith
  have hpow : (c^t)^n = c^(t*(n:ℝ)) := by
    rw [Real.rpow_mul hc.le, Real.rpow_natCast]
  have H : (∑ i ∈ Finset.range j, w i) * (c^t)^n ≤ (1-p+p*c)^n := calc
    _ = ∑ i ∈ Finset.range j, w i * (c^t)^n := Finset.sum_mul ..
    _ ≤ ∑ i ∈ Finset.range j, w i * c^i := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i)
      rw [hpow, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_ge hc hc1
      have hi' : (i:ℝ)+1 ≤ j := by
        exact_mod_cast (show i+1 ≤ j from Finset.mem_range.mp hi)
      linarith
    _ ≤ ∑ i ∈ Finset.range (n+1), w i * c^i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intro i _ _
      exact mul_nonneg (hw i) (pow_nonneg hc.le _)
    _ = _ := binomial_weight_sum n p c
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos hc _) _)).2 H

theorem published_equal_stakes_sharpness_limit {t p : ℝ} (ht : 0 < t) (htp : t < p)
    (hp1 : p < 1) :
    Tendsto (fun j : ℕ => binomialUpperTail ⌊(j:ℝ)/t⌋₊ j p) atTop (𝓝 1) := by
  obtain ⟨c,hc,hc1,hcfit⟩ := exists_binomial_decay_base htp
  let q := (1-p+p*c)/c^t
  have hp : 0 < p := ht.trans htp
  have hq : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (by linarith [mul_pos hp hc]) (Real.rpow_nonneg hc.le _)
  have hq1 : q < 1 := (div_lt_one (Real.rpow_pos_of_pos hc _)).2 hcfit
  have hf : Tendsto (fun j : ℕ => ⌊(j:ℝ)/t⌋₊) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro m
    refine ⟨m, fun j hj => le_trans hj ((Nat.le_floor_iff (by positivity)).2 ?_)⟩
    exact (le_div_iff₀ ht).2 (mul_le_of_le_one_right (by positivity) (by linarith))
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).comp hf
  have hpos : ∀ᶠ j : ℕ in atTop, 0 < j := eventually_gt_atTop 0
  have hdef : Tendsto (fun j : ℕ => 1-binomialUpperTail ⌊(j:ℝ)/t⌋₊ j p) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (hpos.mono fun _ hj => (binomial_tail_deficit_bound ht (by linarith) hp.le hp1.le hc hc1.le hj).1)
      (hpos.mono fun _ hj => (binomial_tail_deficit_bound ht (by linarith) hp.le hp1.le hc hc1.le hj).2)
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub hdef
  simpa only [sub_zero, sub_sub_cancel] using h

theorem published_nonreciprocal_uniform_range_sharp {b : ℕ} {p : ℝ}
    (hb : 0 < b) (hp : 1 / ((b:ℝ)+1) < p) (hp1 : p < 1) :
    ∃ t : ℝ, 1 / ((b:ℝ)+1) < t ∧ t < 1 / (b:ℝ) ∧ t < p ∧
      ⌊(1:ℝ)/t⌋₊ = b ∧ ∃ j : ℕ, 0 < j ∧
        1-(1-p)^b < binomialUpperTail ⌊(j:ℝ)/t⌋₊ j p := by
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hr := one_div_lt_one_div_of_lt hbR (show (b:ℝ) < (b:ℝ)+1 by linarith)
  obtain ⟨t, hlt, hhi⟩ := exists_between (lt_min hr hp)
  have ht : 0 < t := (by positivity : (0:ℝ) < 1 / ((b:ℝ)+1)).trans hlt
  have htR : t < 1 / (b:ℝ) := hhi.trans_le (min_le_left ..)
  have htp : t < p := hhi.trans_le (min_le_right ..)
  have hfloor : ⌊(1:ℝ)/t⌋₊ = b := by
    refine (Nat.floor_eq_iff (by positivity)).2 ⟨?_,?_⟩
    · exact (le_div_iff₀ ht).2 (by
        have := (lt_div_iff₀ hbR).1 htR
        simpa only [mul_comm] using this.le)
    · exact (div_lt_iff₀ ht).2 (by
        have := (div_lt_iff₀ (by positivity : (0:ℝ) < (b:ℝ)+1)).1 hlt
        rwa [mul_comm])
  have hbound : 1-(1-p)^b < 1 := sub_lt_self _ (pow_pos (sub_pos.mpr hp1) _)
  have h := (published_equal_stakes_sharpness_limit ht htp hp1).eventually_const_lt hbound
  obtain ⟨j, hj, hh⟩ := ((eventually_gt_atTop (0:ℕ)).and h).exists
  exact ⟨t,hlt,htR,htp,hfloor,j,hj,hh⟩

theorem published_equal_stakes_zero_endpoint {t : ℝ} {j : ℕ} (hj : 0 < j) :
    binomialUpperTail ⌊(j:ℝ)/t⌋₊ j 0 = 1-(1-(0:ℝ))^⌊(1:ℝ)/t⌋₊ := by
  rw [binomialUpperTail_zero hj]
  simp

theorem published_equal_stakes_one_endpoint (j : ℕ) :
    binomialUpperTail ⌊(j:ℝ)/1⌋₊ j 1 = 1-(1-(1:ℝ))^⌊(1:ℝ)/1⌋₊ := by
  simpa using (binomialUpperTail_one (n := j) (j := j) le_rfl)

#print axioms published_equal_stakes_sharpness_limit
#print axioms published_nonreciprocal_uniform_range_sharp
#print axioms published_equal_stakes_zero_endpoint
#print axioms published_equal_stakes_one_endpoint
end
end BetaTails
