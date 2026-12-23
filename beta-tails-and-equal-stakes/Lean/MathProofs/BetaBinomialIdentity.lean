import MathProofs.BetaTails

/-! Exact differentiation and incomplete-beta representation of the binomial tail. -/
namespace BetaTails
open Set MeasureTheory
open scoped BigOperators
noncomputable section

def binomialFlux (n i : ℕ) (p : ℝ) : ℝ :=
  i * (n.choose i : ℝ) * p ^ (i-1) * (1-p) ^ (n-i)

theorem binomial_choose_neighbor (n i : ℕ) :
    (n-i) * n.choose i = (i+1) * n.choose (i+1) := by
  cases n with
  | zero => simp
  | succ n =>
    calc
      _ = n.choose i * (n+1) := by
        rw [Nat.choose_mul_succ_eq n i]
        ac_rfl
      _ = _ := by
        rw [Nat.mul_comm (n.choose i),Nat.succ_mul_choose_eq]
        exact Nat.mul_comm _ _

theorem binomial_mass_derivative (n i : ℕ) (p : ℝ) :
    HasDerivAt (fun x : ℝ => (n.choose i : ℝ) * x^i * (1-x)^(n-i))
      (binomialFlux n i p - binomialFlux n (i+1) p) p := by
  have h₁ : HasDerivAt (fun x : ℝ => x^i) (i * p^(i-1)) p := by
    simpa using (hasDerivAt_id p).pow i
  have h₂ : HasDerivAt (fun x : ℝ => (1-x)^(n-i))
      (-(n-i : ℕ) * (1-p)^(n-i-1)) p := by
    convert ((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)).pow (n-i) using 1 <;> simp [id_eq]
  apply ((h₁.const_mul (n.choose i : ℝ)).mul h₂).congr_deriv
  have hC : ((n-i : ℕ) : ℝ) * (n.choose i : ℝ) = ((i+1 : ℕ) : ℝ) * (n.choose (i+1) : ℝ) := by
    exact_mod_cast binomial_choose_neighbor n i
  simp only [binomialFlux,show i+1-1=i by omega,show n-i-1=n-(i+1) by omega]
  linear_combination (-(p^i * (1-p)^(n-(i+1)))) * hC

theorem binomialUpperTail_hasDerivAt {n j : ℕ} (hj : j ≤ n) (p : ℝ) :
    HasDerivAt (binomialUpperTail n j) (binomialFlux n j p) p := by
  unfold binomialUpperTail
  refine (HasDerivAt.fun_sum (u := Finset.Icc j n)
    (fun i _ => binomial_mass_derivative n i p)).congr_deriv ?_
  have hc : Finset.Icc j n = Finset.Ico j (n+1) := by
    ext i
    simp [Finset.mem_Icc,Finset.mem_Ico,Nat.lt_succ_iff]
  rw [hc]
  have ht := Finset.sum_Ico_sub (fun i => -binomialFlux n i p)
    (hj.trans (Nat.le_succ n))
  have htop : binomialFlux n (n+1) p = 0 := by
    simp [binomialFlux]
  change (∑ i ∈ Finset.Ico j (n+1), (-binomialFlux n (i+1) p - -binomialFlux n i p)) =
    -binomialFlux n (n+1) p - -binomialFlux n j p at ht
  rw [htop,neg_zero,zero_sub,neg_neg] at ht
  convert ht using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem binomialUpperTail_zero {n j : ℕ} (hj : 0 < j) :
    binomialUpperTail n j 0 = 0 := by
  unfold binomialUpperTail
  apply Finset.sum_eq_zero
  intro i hi
  have hpos := hj.trans_le (Finset.mem_Icc.mp hi).1
  simp [zero_pow hpos.ne']

theorem binomialUpperTail_one {n j : ℕ} (hj : j ≤ n) :
    binomialUpperTail n j 1 = 1 := by
  unfold binomialUpperTail
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hn
    have hpos : 0 < n-i := Nat.sub_pos_of_lt (lt_of_le_of_ne (Finset.mem_Icc.mp hi).2 hn)
    simp [zero_pow hpos.ne']
  · exact fun h => False.elim (h (Finset.mem_Icc.mpr ⟨hj,le_rfl⟩))

theorem binomialFlux_eq_betaKernel {n j : ℕ} (hj : 0 < j) (p : ℝ) :
    binomialFlux n j p = (j * (n.choose j : ℝ)) *
      betaKernel j ((n-j : ℕ) + 1) p := by
  unfold binomialFlux betaKernel
  rw [show (j : ℝ) - 1 = ((j-1 : ℕ) : ℝ) by simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (show 1 ≤ j from hj)).symm,
    show (((n-j : ℕ) : ℝ)+1)-1 = ((n-j : ℕ) : ℝ) by ring,
    Real.rpow_natCast,Real.rpow_natCast]
  ring

theorem binomialUpperTail_eq_betaCDF {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) (p : ℝ) :
    binomialUpperTail n j p = betaCDF j ((n-j : ℕ)+1) p := by
  let c : ℝ := j * (n.choose j : ℝ)
  have hc : 0 < c := mul_pos (by exact_mod_cast hj) (by exact_mod_cast Nat.choose_pos hjn)
  have hcont : Continuous (binomialFlux n j) := by
    unfold binomialFlux
    fun_prop
  have h (x : ℝ) : c * (∫ y in (0:ℝ)..x, betaKernel j ((n-j : ℕ)+1) y) =
      binomialUpperTail n j x := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := x) (fun y _ => binomialUpperTail_hasDerivAt hjn y)
      (hcont.intervalIntegrable 0 x)
    rw [binomialUpperTail_zero hj,sub_zero] at H
    rw [← intervalIntegral.integral_const_mul, ← H]
    apply intervalIntegral.integral_congr
    intro y _
    exact (binomialFlux_eq_betaKernel (n := n) hj y).symm
  have hd : c * (∫ y in (0:ℝ)..1, betaKernel j ((n-j : ℕ)+1) y) = 1 :=
    (h 1).trans (binomialUpperTail_one hjn)
  have hd' : (∫ y in (0:ℝ)..1, betaKernel j ((n-j : ℕ)+1) y) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hd
    norm_num at hd
  rw [← h p]
  unfold betaCDF
  apply (eq_div_iff hd').2
  rw [mul_comm c, mul_assoc,hd,mul_one]

#print axioms binomialUpperTail_hasDerivAt
#print axioms binomialUpperTail_eq_betaCDF
end
end BetaTails
