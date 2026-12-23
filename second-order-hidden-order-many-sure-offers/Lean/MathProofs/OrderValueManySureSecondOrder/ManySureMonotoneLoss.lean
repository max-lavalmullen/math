import MathProofs.OrderValueManySureFinite.ManySureFiniteRelease
namespace ManySure
open Finset Set
noncomputable section

/-- Abstract loss at a fixed weighted-quantile endpoint. -/
def lossAt (m : ℕ) (P E D C : ℝ) :=
  ((m:ℝ)*P-E)/(((m:ℝ)+1)*(D+(m:ℝ)*C/2))

theorem lossAt_step (m : ℕ) (hm : 0<m) (P E D C : ℝ)
    (p0 : 0≤P) (e0 : 0≤E) (d0 : 0<D) (dc : D≤C)
    (he : E≤((m:ℝ)-1)*P/2) :
    lossAt (m+1) P E D C≤lossAt m P E D C := by
  have c0:=d0.le.trans dc
  have M : 0≤(m:ℝ) := by positivity
  have A : 0<((m:ℝ)+1)*(D+(m:ℝ)*C/2) := by positivity
  have B : 0<((m:ℝ)+2)*(D+((m:ℝ)+1)*C/2) := by positivity
  unfold lossAt
  push_cast
  rw [show (m:ℝ)+1+1=(m:ℝ)+2 by ring]
  apply (div_le_div_iff₀ B A).2
  have L : ((m:ℝ)*P-E)*((m:ℝ)+2)*(D+((m:ℝ)+1)*C/2)-
        (((m:ℝ)+1)*P-E)*((m:ℝ)+1)*(D+(m:ℝ)*C/2) =
      (((m:ℝ)-1)*P/2-E)*(D+C*((m:ℝ)+1))+P*((m:ℝ)+1)/2*(C-D) := by ring
  have H : 0≤(((m:ℝ)-1)*P/2-E)*(D+C*((m:ℝ)+1))+P*((m:ℝ)+1)/2*(C-D) := by
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr he) (by positivity)) (mul_nonneg (by positivity) (sub_nonneg.mpr dc))
  linarith only [L,H]

theorem lossAt_step_strict (m : ℕ) (hm : 0<m) (P E D C : ℝ)
    (p0 : 0<P) (e0 : 0≤E) (d0 : 0<D) (dc : D<C)
    (he : E≤((m:ℝ)-1)*P/2) :
    lossAt (m+1) P E D C<lossAt m P E D C := by
  have c0:=d0.le.trans dc.le
  have M : 0≤(m:ℝ) := by positivity
  have A : 0<((m:ℝ)+1)*(D+(m:ℝ)*C/2) := by positivity
  have B : 0<((m:ℝ)+2)*(D+((m:ℝ)+1)*C/2) := by positivity
  unfold lossAt
  push_cast
  rw [show (m:ℝ)+1+1=(m:ℝ)+2 by ring]
  apply (div_lt_div_iff₀ B A).2
  have L : ((m:ℝ)*P-E)*((m:ℝ)+2)*(D+((m:ℝ)+1)*C/2)-
        (((m:ℝ)+1)*P-E)*((m:ℝ)+1)*(D+(m:ℝ)*C/2) =
      (((m:ℝ)-1)*P/2-E)*(D+C*((m:ℝ)+1))+P*((m:ℝ)+1)/2*(C-D) := by ring
  have H : 0<(((m:ℝ)-1)*P/2-E)*(D+C*((m:ℝ)+1))+P*((m:ℝ)+1)/2*(C-D) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr he) (by positivity)) (mul_pos (by positivity) (sub_pos.mpr dc))
  linarith only [L,H]

theorem common_quantile_previous (m : ℕ) (hm : 2≤m) (x y ka kb : ℝ)
    (H : feasible x y ka kb) (hL : 0≤lossEnv (m+1) x y ka kb) :
    ∃ r<m, lossEnv (m+1) x y ka kb≤qLoss (m+1) r x y := by
  let lam:=lossEnv (m+1) x y ka kb
  have lc : lam≤c := (loss_env_le_sup (m+1) x y ka kb H).trans (sup_upper _)
  have lc1 : lam≤1 := lc.trans (by unfold c;nlinarith [Real.sq_sqrt (show (0:ℝ)≤11 by norm_num),Real.sqrt_nonneg 11])
  let p:=((m+1:ℕ):ℝ)+lam*((m+1:ℕ):ℝ)/2
  have p0 : 0≤p := by dsimp [p,lam];positivity
  have hp : p≤∑ j∈range m,weight j := by
    rw [sum_weight]
    have M : (2:ℝ)≤m := by exact_mod_cast hm
    dsimp [p];push_cast
    nlinarith [mul_nonneg (show 0≤(m:ℝ)+1 by positivity) (sub_nonneg.mpr lc1),
       mul_nonneg (sub_nonneg.mpr M) (show 0≤(m:ℝ)+2 by positivity)]
  obtain ⟨r,hr,h1,h2⟩:=exists_quantile m (by omega) p p0 hp
  exact ⟨r,hr,quantile_ratio_improve (m+1) x y ka kb H r (by omega) h1 h2⟩

#print axioms lossAt_step
#print axioms lossAt_step_strict
#print axioms common_quantile_previous
end
end ManySure
