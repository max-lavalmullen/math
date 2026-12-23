import MathProofs.OrderValueCounterexample
import MathProofs.OrderValueSpread
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

namespace OrderValue
noncomputable section
def stageLE (F G : ℝ → ℝ) (e : ℝ) :=
  ∀ s t d : ℝ, 0 ≤ d → s ≤ t+d → F s ≤ G t+(e+d)

def pairF (F G : ℝ → ℝ) := F (G 0)
def avgF (F G : ℝ → ℝ) := (pairF F G+pairF G F)/2
def hF (F G J : ℝ → ℝ) :=
  (F (avgF G J)+G (avgF J F)+J (avgF F G))/3
def rF (F G J : ℝ → ℝ) :=
  (F (pairF G J)+F (pairF J G)+G (pairF J F)+G (pairF F J)+
    J (pairF F G)+J (pairF G F))/6

theorem pairF_le {F F' G G' : ℝ → ℝ} {e f : ℝ}
    (hf : 0 ≤ f) (a : stageLE F F' e) (b : stageLE G G' f) :
    pairF F G ≤ pairF F' G'+(e+f) :=
  a _ _ _ hf (by simpa using b 0 0 0 le_rfl (by simp))

theorem avgF_le {F F' G G' : ℝ → ℝ} {e f : ℝ}
    (he : 0 ≤ e) (hf : 0 ≤ f) (a : stageLE F F' e) (b : stageLE G G' f) :
    avgF F G ≤ avgF F' G'+(e+f) := by
  unfold avgF
  linarith only [pairF_le hf a b, pairF_le he b a]

theorem hF_le {F F' G G' J J' : ℝ → ℝ} {e f g : ℝ}
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (a : stageLE F F' e) (b : stageLE G G' f) (c : stageLE J J' g) :
    hF F G J ≤ hF F' G' J'+(e+f+g) := by
  unfold hF
  linarith only [a _ _ _ (add_nonneg hf hg) (avgF_le hf hg b c),
    b _ _ _ (add_nonneg hg he) (avgF_le hg he c a),
    c _ _ _ (add_nonneg he hf) (avgF_le he hf a b)]

theorem rF_le {F F' G G' J J' : ℝ → ℝ} {e f g : ℝ}
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (a : stageLE F F' e) (b : stageLE G G' f) (c : stageLE J J' g) :
    rF F G J ≤ rF F' G' J'+(e+f+g) := by
  unfold rF
  linarith only [a _ _ _ (add_nonneg hf hg) (pairF_le hg b c),
    a _ _ _ (add_nonneg hg hf) (pairF_le hf c b),
    b _ _ _ (add_nonneg hg he) (pairF_le he c a),
    b _ _ _ (add_nonneg he hg) (pairF_le hg a c),
    c _ _ _ (add_nonneg he hf) (pairF_le hf a b),
    c _ _ _ (add_nonneg hf he) (pairF_le he b a)]

theorem stop_zero_eq {n : ℕ} (X : Law n) : stop X 0 = mu X := by
  unfold stop mu
  exact Finset.sum_congr rfl fun i _ => by rw [max_eq_left (X.xp i)]

theorem hF_stop {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    hF (stop X) (stop Y) (stop Z) = value (hiddenThreeTree X Y Z) := by
  simp only [hiddenThree_value, hF, avgF, pairF, H3, averageAfter, after, stop_zero_eq]

theorem rF_stop {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    rF (stop X) (stop Y) (stop Z) = value (revealedThreeTree X Y Z) := by
  simp only [revealedThree_value, rF, pairF, R3, after, stop_zero_eq]

theorem inequality_of_stage_approx {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k),
      q * value (revealedThreeTree X Y Z) ≤ value (hiddenThreeTree X Y Z))
    (F G J : ℝ → ℝ)
    (approx : ∀ e > 0, ∃ (n m k : ℕ) (X : Law n) (Y : Law m) (Z : Law k),
      stageLE F (stop X) e ∧ stageLE G (stop Y) e ∧ stageLE J (stop Z) e ∧
      stageLE (stop X) F e ∧ stageLE (stop Y) G e ∧ stageLE (stop Z) J e) :
    q * rF F G J ≤ hF F G J := by
  by_contra! h
  let d := q*rF F G J-hF F G J
  have hd : 0 < d := sub_pos.mpr h
  have hden : 0 < 6*(q+1) := by positivity
  let e := d/(6*(q+1))
  have he : 0 < e := div_pos hd hden
  obtain ⟨n,m,k,X,Y,Z,a,b,c,a',b',c'⟩ := approx e he
  have rr := rF_le he.le he.le he.le a b c
  have hh := hF_le he.le he.le he.le a' b' c'
  have mm := mul_le_mul_of_nonneg_left rr hq
  have ff := hf X Y Z
  rw [rF_stop] at mm
  rw [hF_stop] at hh
  have H : 6*(q+1)*e = d := by dsimp [e]; field_simp
  dsimp [d] at H hd
  nlinarith only [hh,mm,ff,H,hd]

open MeasureTheory

private theorem probReal_univ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : P.real Set.univ = 1 := by simp [measureReal_def]

def integralStage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (t : ℝ) : ℝ := ∫ ω, max (X ω) t ∂P

theorem integrable_stage_max {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {X : Ω → ℝ} (hx : Integrable X P) (t : ℝ) :
    Integrable (fun ω => max (X ω) t) P := by
  have ht : Integrable (fun _ : Ω => t) P := integrable_const _
  convert ((hx.add ht).add (hx.sub ht).abs).div_const 2 using 1
  funext ω
  change max (X ω) t = (X ω+t+|X ω-t|)/2
  rcases le_total (X ω) t with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem integral_stageLE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hx : Integrable X P) (hy : Integrable Y P) {e : ℝ}
    (err : (∫ ω, |X ω-Y ω| ∂P) ≤ e) :
    stageLE (integralStage P X) (integralStage P Y) e := by
  intro s t d hd hst
  let A : Ω → ℝ := fun ω => max (Y ω) t
  let B : Ω → ℝ := fun ω => |X ω-Y ω|
  have ha : Integrable A P := integrable_stage_max P hy t
  have hb : Integrable B P := (hx.sub hy).abs
  have hc : Integrable (fun _ : Ω => d) P := integrable_const _
  have hpoint (ω : Ω) : max (X ω) s ≤ (A ω+B ω)+d := by
    have h1 := le_max_left (Y ω) t
    have h2 := le_max_right (Y ω) t
    have h3 := le_abs_self (X ω-Y ω)
    have h4 := abs_nonneg (X ω-Y ω)
    dsimp [A,B]
    exact max_le (by linarith only [h1,h3,hd]) (by linarith only [h2,h4,hst])
  have hmono := integral_mono (integrable_stage_max P hx s)
    ((ha.add hb).add hc) hpoint
  change integralStage P X s ≤ ∫ ω, (A+B) ω+d ∂P at hmono
  rw [integral_add (ha.add hb) hc, integral_add' ha hb, integral_const] at hmono
  change integralStage P X s ≤ integralStage P Y t + (∫ ω, |X ω-Y ω| ∂P) + _ at hmono
  simp only [probReal_univ,one_smul] at hmono
  linarith only [hmono,err]

theorem simple_integral_stage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : SimpleFunc Ω ℝ)
    (hn : ∀ ω, 0 ≤ S ω) :
    ∃ (n : ℕ) (L : Law n), integralStage P S = stop L := by
  classical
  let ii := (Fintype.equivFin ↥S.range).symm
  let wt := fun x : ℝ => P.real (S ⁻¹' {x})
  have massSum : ∑ x ∈ S.range, wt x = 1 := by
    rw [show (∑ x ∈ S.range, wt x) = P.real (S ⁻¹' ↑S.range) from
      sum_measureReal_preimage_singleton _ (fun y _ => S.measurableSet_fiber y)]
    rw [SimpleFunc.coe_range, Set.preimage_range, probReal_univ]
  have sumRule (g : ℝ → ℝ) :
      (∑ i, g (ii i).val) = ∑ x ∈ S.range, g x := by
    calc
      (∑ i, g (ii i).val) = ∑ x : ↥S.range, g x.val :=
        Fintype.sum_equiv ii _ _ (fun _ => rfl)
      _ = _ := Finset.sum_coe_sort S.range g
  let L : Law (Fintype.card ↥S.range) := {
    x := fun i => (ii i).val
    p := fun i => wt (ii i).val
    xp := fun i => by
      obtain ⟨ω, hω⟩ := SimpleFunc.mem_range.mp (ii i).property
      rw [← hω]
      exact hn ω
    pp := fun i => ENNReal.toReal_nonneg
    mass := (sumRule wt).trans massSum }
  refine ⟨_, L, funext fun t => ?_⟩
  let c := max 0 t
  let g := fun x : ℝ => max x t-c
  have hS := S.integrable_of_isFiniteMeasure (μ := P)
  let T := S.map g
  have hT := T.integrable_of_isFiniteMeasure (μ := P)
  have heq : (fun ω => max (S ω) t) = fun ω => T ω+c := by
    funext ω; change max (S ω) t = max (S ω) t-c+c; ring
  unfold integralStage stop
  rw [heq, integral_add hT (integrable_const c), integral_const, probReal_univ, one_smul,
    ← T.integral_eq_integral hT]
  change (S.map g).integral P+c = ∑ i, wt (ii i).val*max (ii i).val t
  rw [S.map_integral g hS (sub_self c), sumRule (fun x => wt x * max x t)]
  simp only [smul_eq_mul, g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (∑ x ∈ S.range, wt x * max x t) - (∑ x ∈ S.range, wt x) * c + c = _
  rw [massSum]
  ring

theorem integral_stage_approx {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hm : Measurable X) (hi : Integrable X P) (hn : ∀ ω, 0 ≤ X ω)
    {e : ℝ} (he : 0 < e) :
    ∃ (n : ℕ) (L : Law n),
      stageLE (integralStage P X) (stop L) e ∧ stageLE (stop L) (integralStage P X) e := by
  let a := fun n => SimpleFunc.approxOn X hm (Set.range X ∪ {0}) 0 (by simp) n
  have C : Filter.Tendsto (fun n => ∫ ω, |a n ω-X ω| ∂P) Filter.atTop (nhds 0) := by
    simpa only [Real.norm_eq_abs] using tendsto_integral_norm_approxOn_sub hm hi
  obtain ⟨n, N⟩ := (C.eventually (gt_mem_nhds he)).exists
  have hErr : (∫ ω, |a n ω-X ω| ∂P) ≤ e := le_of_lt N
  have hs (ω : Ω) : 0 ≤ a n ω := by
    rcases SimpleFunc.approxOn_mem hm (show (0:ℝ) ∈ Set.range X ∪ {0} by simp) n ω with h | h
    · obtain ⟨i, hi⟩ := h
      change X i = a n ω at hi
      rw [←hi]; exact hn i
    · have E : a n ω = 0 := h
      rw [E]
  have hI := (a n).integrable_of_isFiniteMeasure (μ := P)
  obtain ⟨k,L,hl⟩ := simple_integral_stage P (a n) hs
  refine ⟨k,L,?_⟩
  rw [←hl]
  exact ⟨integral_stageLE P hi hI (by simpa only [abs_sub_comm] using hErr),
    integral_stageLE P hI hi hErr⟩

theorem integral_inequality_of_finite {Ω Ξ Γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ ω, 0 ≤ X ω) (py : ∀ ω, 0 ≤ Y ω) (pz : ∀ ω, 0 ≤ Z ω)
    {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ {n m k : ℕ} (A : Law n) (B : Law m) (C : Law k),
      q * value (revealedThreeTree A B C) ≤ value (hiddenThreeTree A B C)) :
    q * rF (integralStage P X) (integralStage Q Y) (integralStage S Z) ≤
      hF (integralStage P X) (integralStage Q Y) (integralStage S Z) := by
  apply inequality_of_stage_approx hq hf
  intro e he
  obtain ⟨n,A,a,a'⟩ := integral_stage_approx P X hx ix px he
  obtain ⟨m,B,b,b'⟩ := integral_stage_approx Q Y hy iy py he
  obtain ⟨k,C,c,c'⟩ := integral_stage_approx S Z hz iz pz he
  exact ⟨n,m,k,A,B,C,a,b,c,a',b',c'⟩

theorem integral_eight_ninths {Ω Ξ Γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ ω, 0 ≤ X ω) (py : ∀ ω, 0 ≤ Y ω) (pz : ∀ ω, 0 ≤ Z ω) :
    (8/9 : ℝ) * rF (integralStage P X) (integralStage Q Y) (integralStage S Z) ≤
      hF (integralStage P X) (integralStage Q Y) (integralStage S Z) := by
  apply integral_inequality_of_finite P Q S X Y Z hx hy hz ix iy iz px py pz (by norm_num)
  intro n m k A B C
  simpa only [revealedThree_value,hiddenThree_value] using global_three_eight_ninths A B C

#print axioms integral_inequality_of_finite
#print axioms integral_eight_ninths
#print axioms integral_stage_approx
#print axioms simple_integral_stage
#print axioms integral_stageLE
#print axioms hF_le
#print axioms rF_le
#print axioms inequality_of_stage_approx
end
end OrderValue
