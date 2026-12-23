import MathProofs.EqualMeansIntegrable.IntegrableUniformTail
namespace OrderValue
open MeasureTheory Filter Topology
noncomputable section

def TestLip (f : ℝ → ℝ) : Prop := ∀ x y, |f x-f y|≤|x-y|

structure TestAverage where
  avg : (ℝ → ℝ) → ℝ
  contract : ∀ (f g : ℝ → ℝ), TestLip f → TestLip g → ∀ r : ℝ,
    (∀ x, |f x-g x|≤r) → |avg f-avg g|≤r

def lawAverage {n : ℕ} (X : Law n) : TestAverage where
  avg := lawTest X
  contract := fun f g _ _ r h => law_test_abs_diff_const X f g r (fun x _ => h x)

def integralAverage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hm : Measurable X) (hi : Integrable X P) : TestAverage where
  avg := fun f => ∫ ω,f (X ω) ∂P
  contract := by
    intro f g hf hg r h
    have I := lipschitz_test_integrable P hm hi f hf
    have J := lipschitz_test_integrable P hm hi g hg
    rw [←integral_sub I J]
    calc
      _ ≤ ∫ ω,|f (X ω)-g (X ω)| ∂P := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f:=fun ω => f (X ω)-g (X ω)) (μ:=P)
      _ ≤ ∫ _ : Ω,r ∂P := integral_mono (I.sub J).abs (integrable_const r) (fun ω => h (X ω))
      _ = r := by simp [measureReal_def]

theorem TestAverage.coordinate (A : TestAverage) (f : ℝ → ℝ → ℝ)
    (hx : ∀ s t y, |f s y-f t y|≤|s-t|)
    (hy : ∀ x, TestLip (f x)) : TestLip (fun x => A.avg (f x)) :=
  fun s t => A.contract (f s) (f t) (hy s) (hy t) _ (hx s t)

def jointAverage (A B C : TestAverage) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  A.avg (fun x => B.avg (fun y => C.avg (f x y)))

theorem jointAverage_approx (A B C A' B' C' : TestAverage) (f : ℝ → ℝ → ℝ → ℝ)
    {e : ℝ}
    (a : ∀ g, TestLip g → |A.avg g-A'.avg g|≤e)
    (b : ∀ g, TestLip g → |B.avg g-B'.avg g|≤e)
    (c : ∀ g, TestLip g → |C.avg g-C'.avg g|≤e)
    (hx : ∀ s t y z, |f s y z-f t y z|≤|s-t|)
    (hy : ∀ x s t z, |f x s z-f x t z|≤|s-t|)
    (hz : ∀ x y s t, |f x y s-f x y t|≤|s-t|) :
    |jointAverage A B C f-jointAverage A' B' C' f|≤3*e := by
  let F (c : TestAverage) (x y : ℝ) := c.avg (f x y)
  let G (b c : TestAverage) (x : ℝ) := b.avg (F c x)
  have FX (c : TestAverage) (s t y : ℝ) : |F c s y-F c t y|≤|s-t| :=
    c.contract _ _ (hz s y) (hz t y) _ (hx s t y)
  have FY (c : TestAverage) (x : ℝ) : TestLip (F c x) :=
    fun s t => c.contract _ _ (hz x s) (hz x t) _ (hy x s t)
  have GX (b c : TestAverage) : TestLip (G b c) :=
    b.coordinate (F c) (FX c) (FY c)
  have D1 : |jointAverage A B C f-jointAverage A B C' f|≤e := by
    apply A.contract _ _ (GX B C) (GX B C')
    intro x
    exact B.contract _ _ (FY C x) (FY C' x) e (fun y => c _ (hz x y))
  have D2 : |jointAverage A B C' f-jointAverage A B' C' f|≤e :=
    A.contract _ _ (GX B C') (GX B' C') e (fun x => b _ (FY C' x))
  have D3 : |jointAverage A B' C' f-jointAverage A' B' C' f|≤e :=
    a _ (GX B' C')
  have E := abs_sub_le (jointAverage A B C f) (jointAverage A B C' f) (jointAverage A' B' C' f)
  have E' := abs_sub_le (jointAverage A B C' f) (jointAverage A B' C' f) (jointAverage A' B' C' f)
  linarith only [D1,D2,D3,E,E']

theorem equal_integrable_extremizers_joint
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : ℕ → Ω → ℝ) (Y : ℕ → Ξ → ℝ) (Z : ℕ → Γ → ℝ)
    (hx : ∀ i, Measurable (X i)) (hy : ∀ i, Measurable (Y i)) (hz : ∀ i, Measurable (Z i))
    (ix : ∀ i, Integrable (X i) P) (iy : ∀ i, Integrable (Y i) Q) (iz : ∀ i, Integrable (Z i) S)
    (px : ∀ i ω, 0≤X i ω) (py : ∀ i ω, 0≤Y i ω) (pz : ∀ i ω, 0≤Z i ω)
    (mx : ∀ i, ∫ ω,X i ω ∂P=1) (my : ∀ i, ∫ ω,Y i ω ∂Q=1)
    (mz : ∀ i, ∫ ω,Z i ω ∂S=1)
    (xy : ∀ i, integralStage P (X i) 1 ≤ integralStage Q (Y i) 1)
    (yz : ∀ i, integralStage Q (Y i) 1 ≤ integralStage S (Z i) 1)
    (lim : Tendsto (fun i => hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))) atTop
      (𝓝 ((26+8*Real.sqrt 34)/75))) :
    ∀ f : ℝ → ℝ → ℝ → ℝ,
      (∀ s t y z, |f s y z-f t y z|≤|s-t|) →
      (∀ x s t z, |f x s z-f x t z|≤|s-t|) →
      (∀ x y s t, |f x y s-f x y t|≤|s-t|) →
      (∀ x y z, |f x y z|≤1) →
      Tendsto (fun i => ∫ x, (∫ y, (∫ z, f (X i x) (Y i y) (Z i z) ∂S) ∂Q) ∂P)
        atTop (𝓝 (equalLimitJoint f)) := by
  let e (i : ℕ) : ℝ := 1/((i:ℝ)+1)
  have ep (i : ℕ) : 0<e i := by dsimp [e]; positivity
  have el : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose n A am av a a' atest using fun i => unit_law_approx_exact_stage P (X i) (hx i) (ix i) (px i) (mx i) (ep i)
  choose m B bm bv b b' btest using fun i => unit_law_approx_exact_stage Q (Y i) (hy i) (iy i) (py i) (my i) (ep i)
  choose k C cm cv c c' ctest using fun i => unit_law_approx_exact_stage S (Z i) (hz i) (iz i) (pz i) (mz i) (ep i)
  have ab (i : ℕ) : stop (A i) 1≤stop (B i) 1 := by rw [av i,bv i]; exact xy i
  have bc (i : ℕ) : stop (B i) 1≤stop (C i) 1 := by rw [bv i,cv i]; exact yz i
  have er (i : ℕ) :
      |hF (stop (A i)) (stop (B i)) (stop (C i))/rF (stop (A i)) (stop (B i)) (stop (C i))-
      hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))|≤12*e i := by
    exact unit_stage_approx_ratio _ _ _ _ _ _
      (finite_unitStage (A i) (am i)) (finite_unitStage (B i) (bm i)) (finite_unitStage (C i) (cm i))
      (integral_unitStage P (X i) (ix i) (px i) (mx i))
      (integral_unitStage Q (Y i) (iy i) (py i) (my i))
      (integral_unitStage S (Z i) (iz i) (pz i) (mz i))
      (ep i).le (a' i) (b' i) (c' i) (a i) (b i) (c i)
  have el12 : Tendsto (fun i => 12*e i) atTop (𝓝 0) := by simpa only [mul_zero] using el.const_mul 12
  have lim' := real_tendsto_of_test_error lim el12 er
  intro f fx fy fz bounded
  have L := equal_verified_extremizers_joint A B C am bm cm ab bc lim' f fx fy fz bounded
  have el3 : Tendsto (fun i => 3*e i) atTop (𝓝 0) := by simpa only [mul_zero] using el.const_mul 3
  apply real_tendsto_of_test_error L el3
  intro i
  exact jointAverage_approx (integralAverage P (X i) (hx i) (ix i))
    (integralAverage Q (Y i) (hy i) (iy i)) (integralAverage S (Z i) (hz i) (iz i))
    (lawAverage (A i)) (lawAverage (B i)) (lawAverage (C i)) f
    (fun g hg => atest i g (lipschitz_test_integrable P (hx i) (ix i) g hg) hg)
    (fun g hg => btest i g (lipschitz_test_integrable Q (hy i) (iy i) g hg) hg)
    (fun g hg => ctest i g (lipschitz_test_integrable S (hz i) (iz i) g hg) hg) fx fy fz

#print axioms jointAverage_approx
#print axioms equal_integrable_extremizers_joint
end
end OrderValue
