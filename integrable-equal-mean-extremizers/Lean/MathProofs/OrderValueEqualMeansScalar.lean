import MathProofs.OrderValueEqualMeansEnvelope
import MathProofs.OrderValueEqualMeansThreePoint

namespace OrderValue
noncomputable section

def equalStageEnvelope (K e l u : ℝ) : ℝ :=
  let m := (l+u)/2
  let second := m+e-(m-1+K*((u-l)/4))*(1-e)
  if 1<m then max (m-K*((u-l)/(4*(m-1)))*e) second else second

theorem equalStageEnvelope_le {n : ℕ} (X : Law n) (hx : mu X=1) {l u K : ℝ}
    (hl : 1≤l) (hlu : l≤u) (hK : 0≤K) :
    equalStageEnvelope K (stop X 1-1) l u ≤
      stop X ((l+u)/2)-K*((stop X l+stop X u)/2-stop X ((l+u)/2)) := by
  have H := stage_unit_equal_mean_second X hx hl hlu hK
  have tr : 1-(stop X 1-1)=2-stop X 1 := by ring
  unfold equalStageEnvelope
  dsimp
  rw [tr]
  split
  · exact max_le (stage_unit_equal_mean_first X hl hlu (by assumption) hK) H
  · exact H

theorem equalStageEnvelope_swap (K e l u : ℝ) (hle : l≤u) :
    equalStageEnvelope K e (min l u) (max l u)=equalStageEnvelope K e l u := by
  rw [min_eq_left hle,max_eq_right hle]

theorem equalStageEnvelope_pair {n : ℕ} (X : Law n) (hx : mu X=1) {l u K : ℝ}
    (hl : 1≤l) (hu : 1≤u) (hK : 0≤K) :
    equalStageEnvelope K (stop X 1-1) (min l u) (max l u) ≤
      stop X ((l+u)/2)-K*((stop X l+stop X u)/2-stop X ((l+u)/2)) := by
  rcases le_total l u with h | h
  · rw [min_eq_left h,max_eq_right h]
    exact equalStageEnvelope_le X hx hl h hK
  · rw [min_eq_right h,max_eq_left h,add_comm l u,add_comm (stop X l) (stop X u)]
    exact equalStageEnvelope_le X hx hu h hK

theorem stop_one_le_two_of_unit {n : ℕ} (X : Law n) (hx : mu X=1) : stop X 1≤2 := by
  unfold stop
  calc
    _ ≤ ∑ i,X.p i*(X.x i+1) := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith [X.xp i])) (X.pp i))
    _ = _ := by
      simp only [mul_add,mul_one,Finset.sum_add_distrib,X.mass]
      change mu X+1=2
      linarith

/-- A bound on the three scalar envelopes certifies the finite equal-unit-mean
model, independently of support sizes. -/
theorem equal_unit_ratio_of_envelope {K : ℝ} (hK : 0≤K)
    (H : ∀ a b c : ℝ, 1≤a → a≤2 → 1≤b → b≤2 → 1≤c → c≤2 →
      0 ≤ equalStageEnvelope K (a-1) (min b c) (max b c)+
        equalStageEnvelope K (b-1) (min c a) (max c a)+
        equalStageEnvelope K (c-1) (min a b) (max a b))
    {n m k : ℕ} (A : Law n) (B : Law m) (C : Law k)
    (a : mu A=1) (b : mu B=1) (c : mu C=1) :
    K*rF (stop A) (stop B) (stop C) ≤ (K+1)*hF (stop A) (stop B) (stop C) := by
  have a1 : 1≤stop A 1 := a ▸ stop_ge_mu A 1
  have b1 : 1≤stop B 1 := b ▸ stop_ge_mu B 1
  have c1 : 1≤stop C 1 := c ▸ stop_ge_mu C 1
  have P := H (stop A 1) (stop B 1) (stop C 1)
    a1 (stop_one_le_two_of_unit A a) b1 (stop_one_le_two_of_unit B b) c1 (stop_one_le_two_of_unit C c)
  have A' := equalStageEnvelope_pair A a b1 c1 hK
  have B' := equalStageEnvelope_pair B b c1 a1 hK
  have C' := equalStageEnvelope_pair C c a1 b1 hK
  unfold hF rF avgF pairF
  simp only [stop_zero_eq,a,b,c]
  linarith only [P,A',B',C']

/-- The same scalar certificate also covers arbitrary independent
integrable offers of unit mean. -/
theorem integral_equal_unit_ratio_of_envelope {K : ℝ} (hK : 0≤K)
    (H : ∀ a b c : ℝ, 1≤a → a≤2 → 1≤b → b≤2 → 1≤c → c≤2 →
      0 ≤ equalStageEnvelope K (a-1) (min b c) (max b c)+
        equalStageEnvelope K (b-1) (min c a) (max c a)+
        equalStageEnvelope K (c-1) (min a b) (max a b))
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : MeasureTheory.Measure Ω) (Q : MeasureTheory.Measure Ξ) (S : MeasureTheory.Measure Γ)
    [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q]
    [MeasureTheory.IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : MeasureTheory.Integrable X P) (iy : MeasureTheory.Integrable Y Q)
    (iz : MeasureTheory.Integrable Z S)
    (px : ∀ x,0≤X x) (py : ∀ x,0≤Y x) (pz : ∀ x,0≤Z x)
    (a : integralStage P X 0=1) (b : integralStage Q Y 0=1) (c : integralStage S Z 0=1) :
    K*rF (integralStage P X) (integralStage Q Y) (integralStage S Z) ≤
      (K+1)*hF (integralStage P X) (integralStage Q Y) (integralStage S Z) := by
  obtain ⟨A,B,C,A0,B0,C0,h,r⟩ := integral_three_exact_three_point_equal_means_values
    P Q S X Y Z hx hy hz ix iy iz px py pz (b.trans a.symm) (c.trans a.symm)
  rw [←h,←r]
  exact equal_unit_ratio_of_envelope hK H A B C (A0.trans a) (B0.trans b) (C0.trans c)

#print axioms integral_equal_unit_ratio_of_envelope
#print axioms equal_unit_ratio_of_envelope
end
end OrderValue
