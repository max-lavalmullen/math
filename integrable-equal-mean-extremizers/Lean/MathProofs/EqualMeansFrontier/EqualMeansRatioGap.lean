import MathProofs.EqualMeansFrontier.EqualMeansEscapeLimit
import MathProofs.OrderValueScale
namespace OrderValue
open Filter Topology
noncomputable section

theorem equal_unit_revealed_range {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1) :
    1≤rF (stop X) (stop Y) (stop Z) ∧ rF (stop X) (stop Y) (stop Z)≤3 := by
  constructor
  · have E {n : ℕ} (W : Law n) (mw : mu W=1) (s : ℝ) : 1≤stop W s := mw ▸ stop_ge_mu W s
    unfold rF
    linarith only [E X mx (pairF (stop Y) (stop Z)),E X mx (pairF (stop Z) (stop Y)),
      E Y my (pairF (stop Z) (stop X)),E Y my (pairF (stop X) (stop Z)),
      E Z mz (pairF (stop X) (stop Y)),E Z mz (pairF (stop Y) (stop X))]
  · rw [rF_stop,revealedThree_value]
    simpa only [mx,my,mz,show (1:ℝ)+1+1=3 by norm_num] using r3_le_μsum X Y Z

theorem equal_unit_ratio_gap_bound {n m t : ℕ} (X : Law n) (Y : Law m) (Z : Law t)
    (mx : mu X=1) (my : mu Y=1) (mz : mu Z=1) :
    |equalUnitGap X Y Z| ≤ 9*(4*equalFrontierLambda+1)*
      |hF (stop X) (stop Y) (stop Z)/rF (stop X) (stop Y) (stop Z)-(26+8*Real.sqrt 34)/75| := by
  let R := rF (stop X) (stop Y) (stop Z)
  let H := hF (stop X) (stop Y) (stop Z)
  let K := 4*equalFrontierLambda
  have K0 : 0≤K := by dsimp [K]; linarith [equalFrontier_lambda_range.1]
  have range := equal_unit_revealed_range X Y Z mx my mz
  have R0 : 0<R := by dsimp [R]; linarith only [range.1]
  have E : equalUnitGap X Y Z=3*(K+1)*R*(H/R-(K/(K+1))) := by
    unfold equalUnitGap
    change 3*((K+1)*H-K*R)=_
    field_simp [R0.ne',show K+1≠0 by linarith] <;> ring
  rw [E,abs_mul,abs_of_nonneg (by positivity : 0≤3*(K+1)*R)]
  have C : K/(K+1)=(26+8*Real.sqrt 34)/75 := equal_frontier_retention_constant
  rw [C]
  change 3*(K+1)*R*|H/R-(26+8*Real.sqrt 34)/75|≤9*(K+1)*|H/R-(26+8*Real.sqrt 34)/75|
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have L := mul_le_mul_of_nonneg_left range.2 (by positivity : 0≤3*(K+1))
  change 3*(K+1)*R≤3*(K+1)*3 at L
  linarith only [L]

theorem equal_unit_gap_tendsto_of_ratio
    {n m t : ℕ → ℕ} (X : (i : ℕ) → Law (n i)) (Y : (i : ℕ) → Law (m i)) (Z : (i : ℕ) → Law (t i))
    (mx : ∀ i, mu (X i)=1) (my : ∀ i, mu (Y i)=1) (mz : ∀ i, mu (Z i)=1)
    (lim : Tendsto (fun i => hF (stop (X i)) (stop (Y i)) (stop (Z i))/
      rF (stop (X i)) (stop (Y i)) (stop (Z i))) atTop (𝓝 ((26+8*Real.sqrt 34)/75))) :
    Tendsto (fun i => |equalUnitGap (X i) (Y i) (Z i)|) atTop (𝓝 0) := by
  have L := lim.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => (26+8*Real.sqrt 34)/75) atTop (𝓝 ((26+8*Real.sqrt 34)/75)))
  have P := L.abs
  have Q := P.const_mul (9*(4*equalFrontierLambda+1))
  simp only [sub_self,abs_zero,mul_zero] at Q
  exact squeeze_zero (fun _ => abs_nonneg _) (fun i => equal_unit_ratio_gap_bound (X i) (Y i) (Z i) (mx i) (my i) (mz i)) Q

#print axioms equal_unit_ratio_gap_bound
#print axioms equal_unit_gap_tendsto_of_ratio
end
end OrderValue
