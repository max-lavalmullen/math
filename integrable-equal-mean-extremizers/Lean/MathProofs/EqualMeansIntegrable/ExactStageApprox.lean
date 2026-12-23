import MathProofs.EqualMeansIntegrable.UnitSimpleApprox

namespace OrderValue
open MeasureTheory
noncomputable section

def mixLaw {n m : ℕ} (X : Law n) (Y : Law m) (p : ℝ)
    (p0 : 0≤p) (p1 : p≤1) : Law (n+m) where
  x := Fin.addCases X.x Y.x
  p := Fin.addCases (fun i => (1-p)*X.p i) (fun i => p*Y.p i)
  xp := fun i => Fin.addCases (fun j => by simpa only [Fin.addCases_left] using X.xp j)
      (fun j => by simpa only [Fin.addCases_right] using Y.xp j) i
  pp := fun i => Fin.addCases (fun j => by simpa only [Fin.addCases_left] using mul_nonneg (sub_nonneg.mpr p1) (X.pp j))
      (fun j => by simpa only [Fin.addCases_right] using mul_nonneg p0 (Y.pp j)) i
  mass := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, ←Finset.mul_sum,X.mass,Y.mass]
    ring

theorem mixLaw_test {n m : ℕ} (X : Law n) (Y : Law m) (p : ℝ)
    (p0 : 0≤p) (p1 : p≤1) (f : ℝ → ℝ) :
    lawTest (mixLaw X Y p p0 p1) f=(1-p)*lawTest X f+p*lawTest Y f := by
  unfold lawTest mixLaw
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,mul_assoc,←Finset.mul_sum]

theorem mixLaw_mu {n m : ℕ} (X : Law n) (Y : Law m) (p : ℝ)
    (p0 : 0≤p) (p1 : p≤1) :
    mu (mixLaw X Y p p0 p1)=(1-p)*mu X+p*mu Y :=
  mixLaw_test X Y p p0 p1 id

theorem mixLaw_stop {n m : ℕ} (X : Law n) (Y : Law m) (p : ℝ)
    (p0 : 0≤p) (p1 : p≤1) (t : ℝ) :
    stop (mixLaw X Y p p0 p1) t=(1-p)*stop X t+p*stop Y t :=
  mixLaw_test X Y p p0 p1 (fun x => max x t)

theorem lawTest_const {n : ℕ} (X : Law n) (a : ℝ) :
    lawTest X (fun _ => a)=a := by unfold lawTest; rw [←Finset.sum_mul,X.mass,one_mul]

theorem unit_law_tests_distance {n m : ℕ} (X : Law n) (Y : Law m)
    (mx : mu X=1) (my : mu Y=1) (f : ℝ → ℝ)
    (lip : ∀ x y, |f x-f y|≤|x-y|) :
    |lawTest X f-lawTest Y f|≤2 := by
  have B {k : ℕ} (L : Law k) (hm : mu L=1) : |lawTest L f-f 0|≤1 := by
    have H := law_test_difference L f (fun _ => f 0) id (fun x hx => by
      simpa only [sub_zero,abs_of_nonneg hx,id_eq] using lip x 0)
    rw [lawTest_const] at H
    change |lawTest L f-f 0|≤mu L at H
    exact hm ▸ H
  calc
    _ = |(lawTest X f-f 0)+(f 0-lawTest Y f)| := by congr 1; ring
    _ ≤ |lawTest X f-f 0|+|f 0-lawTest Y f| := abs_add_le _ _
    _ ≤ 2 := by rw [abs_sub_comm (f 0) (lawTest Y f)]; linarith only [B X mx,B Y my]

theorem mixLaw_test_distance {n m : ℕ} (X : Law n) (Y : Law m)
    (mx : mu X=1) (my : mu Y=1) (p : ℝ) (p0 : 0≤p) (p1 : p≤1)
    (f : ℝ → ℝ) (lip : ∀ x y, |f x-f y|≤|x-y|) :
    |lawTest (mixLaw X Y p p0 p1) f-lawTest X f|≤2*p := by
  rw [mixLaw_test,show (1-p)*lawTest X f+p*lawTest Y f-lawTest X f =
    p*(lawTest Y f-lawTest X f) by ring,abs_mul,abs_of_nonneg p0]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (unit_law_tests_distance Y X my mx f lip) p0

theorem integral_unit_stage_one_range {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hi : Integrable X P) (hn : ∀ ω, 0≤X ω) (hm : ∫ ω,X ω ∂P=1) :
    1 ≤ integralStage P X 1 ∧ integralStage P X 1<2 := by
  have int1 : (∫ _ : Ω, (1:ℝ) ∂P)=1 := by simp [measureReal_def]
  have hmax := integrable_stage_max P hi 1
  have h1 : 1 ≤ integralStage P X 1 := by
    have H := integral_mono (integrable_const (1:ℝ)) hmax (fun _ => le_max_right _ _)
    rw [int1] at H
    exact H
  let Y : Ω → ℝ := fun ω => min (X ω) 1
  have hYeq : Y=fun ω => X ω+1-max (X ω) 1 := by
    funext ω
    dsimp [Y]
    rcases le_total (X ω) 1 with h|h
    · rw [min_eq_left h,max_eq_right h]; ring
    · rw [min_eq_right h,max_eq_left h]; ring
  have hY : Integrable Y P := by
    rw [hYeq]; exact (hi.add (integrable_const _)).sub hmax
  have hYn (ω : Ω) : 0≤Y ω := le_min (hn ω) (by norm_num)
  have hYpos : 0<∫ ω,Y ω ∂P := by
    have H := integral_nonneg (μ := P) (show (0 : Ω → ℝ) ≤ Y from hYn)
    by_contra! h
    have hz : (∫ ω,Y ω ∂P)=0 := le_antisymm h H
    have ae := (integral_eq_zero_iff_of_nonneg hYn hY).mp hz
    have xzero : X =ᵐ[P] 0 := by
      filter_upwards [ae] with ω hw
      change min (X ω) 1=0 at hw
      rcases le_total (X ω) 1 with h|h
      · rwa [min_eq_left h] at hw
      · rw [min_eq_right h] at hw; norm_num at hw
    have Q := integral_congr_ae xzero
    simp only [Pi.zero_apply, integral_zero] at Q
    rw [hm] at Q; norm_num at Q
  have heq : ∫ ω,Y ω ∂P=2-integralStage P X 1 := by
    have hadd : Integrable (fun ω => X ω+1) P := hi.add (integrable_const _)
    rw [hYeq,integral_sub hadd hmax,integral_add hi (integrable_const (1:ℝ)),hm,int1]
    unfold integralStage
    ring
  exact ⟨h1, by linarith only [hYpos,heq]⟩

theorem counterZ_test (f : ℝ → ℝ) : lawTest counterZ f=f 1 := by
  simp [counterZ,lawTest]

theorem counterZ_unit : mu counterZ=1 := by
  change lawTest counterZ id=1
  rw [counterZ_test]; rfl

theorem counterZ_stage_one : stop counterZ 1=1 := by
  change lawTest counterZ (fun x => max x 1)=1
  rw [counterZ_test]; simp

/-- A unit-mean law can be perturbed by arbitrarily little in every
1-Lipschitz test to exactly match any target continuation in [1,2). -/
theorem exact_stage_law_correction {v η : ℝ} (v1 : 1≤v) (v2 : v<2) (hη : 0<η) :
    ∃ δ > 0, ∀ {n : ℕ} (X : Law n), mu X=1 → |stop X 1-v|≤δ →
      ∃ (m : ℕ) (Y : Law m), mu Y=1 ∧ stop Y 1=v ∧
        ∀ f : ℝ → ℝ, (∀ x y, |f x-f y|≤|x-y|) →
          |lawTest Y f-lawTest X f|≤η := by
  by_cases hv : v=1
  · subst v
    refine ⟨η/2, by positivity, ?_⟩
    intro n X mx h
    refine ⟨1,counterZ,counterZ_unit,counterZ_stage_one,?_⟩
    intro f lip
    have H := law_test_difference X f (fun _ => f 1) (fun x => |x-1|)
      (fun x _ => lip x 1)
    rw [lawTest_const,unit_abs_deviation X mx] at H
    rw [counterZ_test,abs_sub_comm]
    linarith only [H,h,le_abs_self (stop X 1-1)]
  have vp : 1<v := lt_of_le_of_ne v1 (Ne.symm hv)
  let q := (2-v)/2
  have q0 : 0<q := by dsimp [q]; linarith
  have q1 : q≤1 := by dsimp [q]; linarith
  let W := two q 0 (1/q) q0.le q1 (by norm_num) (by positivity)
  have Wm : mu W=1 := by
    unfold W
    rw [(two_calc _ _ _ 1 _ _ _ _).1]
    field_simp [q0.ne']
  have Wv : stop W 1=2-q := by
    unfold W
    rw [(two_calc _ _ _ 1 _ _ _ _).2,max_eq_right (by norm_num : (0:ℝ)≤1),
      max_eq_left ((le_div_iff₀ q0).2 (by simpa using q1))]
    field_simp [q0.ne']; ring
  have high : v<2-q := by dsimp [q]; linarith
  let δ := η/2 * min (v-1) (2-q-v)
  have δ0 : 0<δ := mul_pos (by positivity) (lt_min (by linarith) (by linarith))
  refine ⟨δ,δ0,?_⟩
  intro n X mx hX
  rcases le_total (stop X 1) v with h | h
  · let α := (v-stop X 1)/(2-q-stop X 1)
    have den : 0<2-q-stop X 1 := by linarith
    have a0 : 0≤α := div_nonneg (sub_nonneg.mpr h) den.le
    have a1 : α≤1 := (div_le_iff₀ den).2 (by linarith)
    have aη : α≤η/2 := by
      apply (div_le_iff₀ den).2
      have E : v-stop X 1≤δ := by linarith only [neg_le_abs (stop X 1-v),hX]
      have M := mul_le_mul_of_nonneg_left (min_le_right (v-1) (2-q-v)) (by positivity : 0≤η/2)
      have N := mul_le_mul_of_nonneg_left (show 2-q-v≤2-q-stop X 1 by linarith) (by positivity : 0≤η/2)
      exact E.trans (M.trans N)
    refine ⟨n+2,mixLaw X W α a0 a1,?_,?_,?_⟩
    · rw [mixLaw_mu,mx,Wm]; ring
    · rw [mixLaw_stop,Wv]
      dsimp [α]; field_simp [den.ne']; ring
    · intro f lip
      exact (mixLaw_test_distance X W mx Wm α a0 a1 f lip).trans (by linarith)
  · let α := (stop X 1-v)/(stop X 1-1)
    have den : 0<stop X 1-1 := by linarith
    have a0 : 0≤α := div_nonneg (sub_nonneg.mpr h) den.le
    have a1 : α≤1 := (div_le_iff₀ den).2 (by linarith)
    have aη : α≤η/2 := by
      apply (div_le_iff₀ den).2
      have E : stop X 1-v≤δ := (le_abs_self _).trans hX
      have M := mul_le_mul_of_nonneg_left (min_le_left (v-1) (2-q-v)) (by positivity : 0≤η/2)
      have N := mul_le_mul_of_nonneg_left (show v-1≤stop X 1-1 by linarith) (by positivity : 0≤η/2)
      exact E.trans (M.trans N)
    refine ⟨n+1,mixLaw X counterZ α a0 a1,?_,?_,?_⟩
    · rw [mixLaw_mu,mx,counterZ_unit]; ring
    · rw [mixLaw_stop,counterZ_stage_one]
      dsimp [α]; field_simp [den.ne']; ring
    · intro f lip
      exact (mixLaw_test_distance X counterZ mx counterZ_unit α a0 a1 f lip).trans (by linarith)

/-- Exact first moment and exact continuation at one can be enforced
simultaneously with arbitrary accuracy in all Lipschitz tests. -/
theorem unit_law_approx_exact_stage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hm : Measurable X) (hi : Integrable X P) (hn : ∀ ω, 0≤X ω)
    (hm1 : ∫ ω,X ω ∂P=1) {e : ℝ} (he : 0<e) :
    ∃ (n : ℕ) (L : Law n), mu L=1 ∧ stop L 1=integralStage P X 1 ∧
      stageLE (integralStage P X) (stop L) e ∧
      stageLE (stop L) (integralStage P X) e ∧
      ∀ f : ℝ → ℝ, Integrable (fun ω => f (X ω)) P →
        (∀ x y, |f x-f y|≤|x-y|) →
        |(∫ ω,f (X ω) ∂P)-lawTest L f|≤e := by
  let v := integralStage P X 1
  obtain ⟨v1,v2⟩ := integral_unit_stage_one_range P X hi hn hm1
  obtain ⟨δ,δ0,C⟩ := exact_stage_law_correction v1 v2 (show 0<e/2 by positivity)
  let ε := min δ (e/2)
  have ε0 : 0<ε := lt_min δ0 (by positivity)
  obtain ⟨n,L,mL,a,b,test⟩ := unit_law_approx_all_tests P X hm hi hn hm1 ε0
  have E : |stop L 1-v|≤δ := by
    have H := a 1 1 0 le_rfl (by simp)
    have J := b 1 1 0 le_rfl (by simp)
    change v≤stop L 1+(ε+0) at H
    change stop L 1≤v+(ε+0) at J
    have d : ε≤δ := min_le_left _ _
    rw [abs_le]
    constructor <;> linarith only [H,J,d]
  obtain ⟨m,K,mK,vK,D⟩ := C L mL E
  have stopErr (t : ℝ) : |stop K t-stop L t|≤e/2 :=
    D (fun x => max x t) (fun x y => abs_max_sub_max_le_abs x y t)
  have ee : ε≤e/2 := min_le_right _ _
  refine ⟨m,K,mK,vK,?_,?_,?_⟩
  · intro s t d hd hst
    have H := a s t d hd hst
    have J := neg_le_abs (stop K t-stop L t)
    linarith only [H,J,stopErr t,ee]
  · intro s t d hd hst
    have H := b s t d hd hst
    have J := le_abs_self (stop K s-stop L s)
    linarith only [H,J,stopErr s,ee]
  · intro f hf lip
    have A := test f hf lip
    have B := D f lip
    calc
      _ = |((∫ ω,f (X ω) ∂P)-lawTest L f)+(lawTest L f-lawTest K f)| := by congr 1; ring
      _ ≤ |(∫ ω,f (X ω) ∂P)-lawTest L f|+|lawTest L f-lawTest K f| := abs_add_le _ _
      _ ≤ e := by rw [abs_sub_comm (lawTest L f) (lawTest K f)]; linarith only [A,B,ee]

#print axioms unit_law_approx_exact_stage
#print axioms exact_stage_law_correction
#print axioms integral_unit_stage_one_range
#print axioms mixLaw_test
#print axioms mixLaw_mu
#print axioms mixLaw_stop
#print axioms mixLaw_test_distance
end
end OrderValue
