import MathProofs.BetaBinomialIdentity

/-! Exact transfer of an endpoint binomial comparison to smaller probabilities. -/
namespace BetaTails
open Set
noncomputable section

theorem endpoint_transfer {F G q g : ℝ → ℝ} {p₀ p : ℝ}
    (hp : 0 ≤ p) (hpe : p ≤ p₀) (hF : F 0 = G 0) (hE : F p₀ ≤ G p₀)
    (hC : Continuous (fun x => F x - G x))
    (hD : ∀ x ∈ Ioo 0 p₀, HasDerivAt (fun x => F x - G x) (g x*(q x-1)) x)
    (hg : ∀ x ∈ Ioo 0 p₀, 0 ≤ g x) (hq : MonotoneOn q (Ioo 0 p₀)) :
    F p ≤ G p := by
  rcases hp.eq_or_lt with h | hpL
  · simpa only [← h] using hF.le
  rcases hpe.eq_or_lt with h | hpU
  · simpa only [h] using hE
  let H := fun x : ℝ => F x - G x
  have hpM : p ∈ Ioo 0 p₀ := ⟨hpL,hpU⟩
  by_cases hs : q p ≤ 1
  · have hAnti : AntitoneOn H (Icc 0 p) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 p) hC.continuousOn
      · intro x hx
        rw [interior_Icc] at hx
        exact (hD x ⟨hx.1,hx.2.trans_le hpe⟩).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hX : x ∈ Ioo 0 p₀ := ⟨hx.1,hx.2.trans_le hpe⟩
        exact mul_nonpos_of_nonneg_of_nonpos (hg x hX)
          (sub_nonpos.mpr ((hq hX hpM hx.2.le).trans hs))
    exact sub_nonpos.mp ((hAnti ⟨le_rfl,hp⟩ ⟨hp,le_rfl⟩ hp).trans (sub_nonpos.mpr hF.le))
  · have hMono : MonotoneOn H (Icc p p₀) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p p₀) hC.continuousOn
      · intro x hx
        rw [interior_Icc] at hx
        exact (hD x ⟨hp.trans_lt hx.1,hx.2⟩).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hX : x ∈ Ioo 0 p₀ := ⟨hp.trans_lt hx.1,hx.2⟩
        exact mul_nonneg (hg x hX)
          (sub_nonneg.mpr ((le_of_not_ge hs).trans (hq hpM hX hx.1.le)))
    exact sub_nonpos.mp ((hMono ⟨le_rfl,hpe⟩ ⟨hpe,le_rfl⟩ hpe).trans (sub_nonpos.mpr hE))

theorem envelope_power_monotone {u v : ℕ} {p₀ : ℝ} (hp₀ : p₀ ≤ 1)
    (he : (↑u+↑v)*p₀ = (u : ℝ)) :
    MonotoneOn (fun x : ℝ => x^u*(1-x)^v) (Icc 0 p₀) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 p₀)
  · fun_prop
  · fun_prop
  · intro x hx
    rw [interior_Icc] at hx
    have hx₁ : x < 1 := hx.2.trans_le hp₀
    have h₁ : HasDerivAt (fun y : ℝ => y^u) (u*x^(u-1)) x := by
      simpa using (hasDerivAt_id x).pow u
    have h₂ : HasDerivAt (fun y : ℝ => (1-y)^v) (-(v:ℝ)*(1-x)^(v-1)) x := by
      convert ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow v using 1 <;> simp
    have hD : HasDerivAt (fun x : ℝ => x^u*(1-x)^v) _ x := h₁.mul h₂
    rw [hD.deriv]
    have hpw (z : ℝ) (l : ℕ) : (l:ℝ)*z^(l-1)*z = l*z^l := by
      cases l with
      | zero => simp
      | succ l => rw [pow_succ]; simp [mul_assoc]
    have hs : 0 ≤ (u:ℝ)*(1-x)-(v:ℝ)*x := by
      rw [show (u:ℝ)*(1-x)-(v:ℝ)*x = (u+v)*(p₀-x) by linear_combination -he]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hx.2.le)
    apply nonneg_of_mul_nonneg_left _ (mul_pos hx.1 (sub_pos.mpr hx₁))
    calc
      _ = (x^u*(1-x)^v)*((u:ℝ)*(1-x)-(v:ℝ)*x) := by
        have h₁' := hpw x u
        have h₂' := hpw (1-x) v
        linear_combination ((1-x)^v*(1-x))*h₁' - (x^u*x)*h₂'
      _ ≥ 0 := mul_nonneg (mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr hx₁.le) _)) hs


theorem binomial_envelope_transfer {n j b : ℕ} {p p₀ : ℝ}
    (hj : 0 < j) (hb : 0 < b) (hn : b-1 ≤ n-j) (hjn : j ≤ n)
    (hp : 0 ≤ p) (hpe : p ≤ p₀) (hp₀ : p₀ ≤ 1)
    (he : ((n:ℝ)-b)*p₀ = (j:ℝ)-1)
    (hE : binomialUpperTail n j p₀ ≤ binomialUpperTail b 1 p₀) :
    binomialUpperTail n j p ≤ binomialUpperTail b 1 p := by
  let q := fun x : ℝ => ((j:ℝ)*(n.choose j : ℝ)/b) * (x^(j-1)*(1-x)^(n-j-(b-1)))
  let g := binomialFlux b 1
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
  have hC : Continuous (fun x => binomialUpperTail n j x - binomialUpperTail b 1 x) := by
    exact Continuous.sub
      (continuous_iff_continuousAt.2 fun x => (binomialUpperTail_hasDerivAt hjn x).continuousAt)
      (continuous_iff_continuousAt.2 fun x => (binomialUpperTail_hasDerivAt hb x).continuousAt)
  refine endpoint_transfer (q := q) (g := g) hp hpe ?_ hE hC ?_ ?_ ?_
  · rw [binomialUpperTail_zero hj,binomialUpperTail_zero Nat.zero_lt_one]
  · intro x _
    refine ((binomialUpperTail_hasDerivAt hjn x).sub (binomialUpperTail_hasDerivAt hb x)).congr_deriv ?_
    have hpow : b-1+(n-j-(b-1)) = n-j := by omega
    have hg : g x = b * (1-x)^(b-1) := by simp [g,binomialFlux]
    have hpwr : (1-x)^(n-j) = (1-x)^(b-1)*(1-x)^(n-j-(b-1)) := by
      rw [← pow_add,hpow]
    rw [show binomialFlux b 1 x = g x from rfl,hg]
    unfold q binomialFlux
    rw [hpwr]
    field_simp [hbR.ne']
    <;> ring
  · intro x hx
    have h : 0 ≤ 1-x := sub_nonneg.mpr (hx.2.le.trans hp₀)
    simp only [g,binomialFlux,Nat.cast_one,Nat.choose_one_right,Nat.sub_self,pow_zero,
      one_mul,mul_one]
    positivity
  · have H : (((j-1 : ℕ):ℝ)+((n-j-(b-1) : ℕ):ℝ))*p₀ = ((j-1 : ℕ):ℝ) := by
      rw [Nat.cast_sub hj,Nat.cast_sub hn,Nat.cast_sub hjn,Nat.cast_sub hb,Nat.cast_one]
      convert he using 1
      ring
    have H' := envelope_power_monotone hp₀ H
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (H' ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ hxy) (by positivity)


theorem binomialUpperTail_trial_succ {n j : ℕ} {p : ℝ}
    (hj : 0 < j) (hn : j ≤ n) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    binomialUpperTail n j p ≤ binomialUpperTail (n+1) j p := by
  have hn' : j ≤ n+1 := by omega
  let g := binomialFlux (n+1) j
  let c : ℝ := (n.choose j : ℝ)/((n+1).choose j : ℝ)
  let q := fun x : ℝ => c/(1-x)
  have hc : 0 < c := div_pos (by exact_mod_cast Nat.choose_pos hn)
    (by exact_mod_cast Nat.choose_pos hn')
  have hcoef : ((n+1).choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn').ne'
  have hC : Continuous (fun x => binomialUpperTail n j x - binomialUpperTail (n+1) j x) :=
    Continuous.sub
      (continuous_iff_continuousAt.2 fun x => (binomialUpperTail_hasDerivAt hn x).continuousAt)
      (continuous_iff_continuousAt.2 fun x => (binomialUpperTail_hasDerivAt hn' x).continuousAt)
  refine endpoint_transfer (q := q) (g := g) hp hp₁ ?_ ?_ hC ?_ ?_ ?_
  · rw [binomialUpperTail_zero hj,binomialUpperTail_zero hj]
  · rw [binomialUpperTail_one hn,binomialUpperTail_one hn']
  · intro x hx
    refine ((binomialUpperTail_hasDerivAt hn x).sub (binomialUpperTail_hasDerivAt hn' x)).congr_deriv ?_
    unfold g q c binomialFlux
    rw [show n+1-j = n-j+1 by omega,pow_succ]
    field_simp [(sub_pos.mpr hx.2).ne',hcoef]
    <;> ring
  · intro x hx
    have hz := sub_nonneg.mpr hx.2.le
    have hx' := hx.1.le
    dsimp [g,binomialFlux]
    positivity
  · intro x hx y hy hxy
    exact div_le_div_of_nonneg_left hc.le (sub_pos.mpr hy.2) (sub_le_sub_left hxy 1)

theorem binomialUpperTail_trial_mono {m n j : ℕ} {p : ℝ}
    (hj : 0 < j) (hm : j ≤ m) (hmn : m ≤ n) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    binomialUpperTail m j p ≤ binomialUpperTail n j p := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact ih.trans (binomialUpperTail_trial_succ hj (hm.trans hn) hp hp₁)

theorem binomialUpperTail_one_success {b : ℕ} (hb : 0 < b) (p : ℝ) :
    binomialUpperTail b 1 p = 1-(1-p)^b := by
  let D := fun x : ℝ => binomialUpperTail b 1 x - (1-(1-x)^b)
  have hD (x : ℝ) : HasDerivAt D 0 x := by
    have h₁ := binomialUpperTail_hasDerivAt hb x
    have h₂ : HasDerivAt (fun y : ℝ => (1-y)^b) (-(b:ℝ)*(1-x)^(b-1)) x := by
      convert ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow b using 1 <;> simp
    apply (h₁.sub ((hasDerivAt_const x (1:ℝ)).sub h₂)).congr_deriv
    simp [binomialFlux]
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := p) (fun x _ => hD x) (intervalIntegrable_const (c := (0:ℝ)))
  simp only [intervalIntegral.integral_zero] at H
  have hx : D 0 = 0 := by simp [D,binomialUpperTail_zero Nat.zero_lt_one]
  have he : D p = 0 := sub_eq_zero.mp H.symm |>.trans hx
  exact sub_eq_zero.mp he

#print axioms endpoint_transfer
#print axioms envelope_power_monotone
#print axioms binomial_envelope_transfer
#print axioms binomialUpperTail_trial_mono
#print axioms binomialUpperTail_one_success
end
end BetaTails
