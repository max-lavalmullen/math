import MathProofs.OrderValueSharpGlobal.Core.StabilityBound
namespace SharpIntervals
open OrderValue
noncomputable section

def shoulderSlope (a K : ℝ) : ℝ := a*(1-K/4)/(1-a/2)
def shoulderBase (a K : ℝ) : ℝ :=
  (9*a^2*K-16*a^2-2*a*K+16*a-24*K)/(4*(2-a))

theorem shoulderSlope_bounds {a K : ℝ}
    (ha : 1/2 ≤ a) (ha' : a ≤ 3/5) (hk : 0 ≤ K) (hk' : K ≤ 1/5) :
    1/2 ≤ shoulderSlope a K ∧ shoulderSlope a K ≤ 1 := by
  have hd : 0 < 1-a/2 := by linarith
  unfold shoulderSlope
  constructor
  · apply (le_div_iff₀ hd).mpr
    have H := mul_le_mul_of_nonneg_left hk' (show 0≤a by linarith)
    nlinarith only [H,ha]
  · apply (div_le_iff₀ hd).mpr
    have H := mul_nonneg (show 0≤a by linarith) hk
    nlinarith only [H,ha']

theorem shoulder_affine_split {a K b : ℝ} (ha : a < 2) :
    let A := shoulderSlope a K
    let C := A*(b-a)-K*(2+3*a/2)
    C+a-K = shoulderBase a K + A*(b-(1-a/2)) ∧
    C+2*(1-b)-K*(b+a/2) =
      shoulderBase a K + (A-(2+K))*(b-(1-a/2)) := by
  dsimp only
  constructor <;> unfold shoulderSlope shoulderBase <;>
    field_simp [show 1-a/2 ≠ 0 by linarith,show 2-a ≠ 0 by linarith] <;> ring

/-- A non-singular bound for the middle mean.  All assumptions are row
inequalities; no division by b-a, 1-b, or a vanishing cap deficit is used. -/
theorem shoulder_row_bound
    {a b K p y u v r₂ r₃ J₁ J₂ J₃ H₁ H₂ H₃ : ℝ}
    (ha : 1/2 ≤ a) (ha' : a ≤ 3/5) (hk : 0 ≤ K) (hk' : K ≤ 1/5)
    (hp : 0≤p) (hy : y≤a) (hv : v≤b)
    (j₁ : J₁≤p) (h₁ : a+1+(b-u)/2-2*p≤H₁)
    (j₂ : J₂≤a*r₂) (h₂ : 1+a/2-p/2≤H₂)
    (c₂ : (1-a)*r₂≤u-y) (d₂ : (a/2)*r₂≤b-u+p/2)
    (j₃ : J₃≤a*r₃) (r₃u : r₃≤1)
    (h₃ : 1≤H₃) (h₃' : b+a/2-p/2≤H₃)
    (d₃ : (a/2)*r₃≤1-v+p/2) :
    J₁+J₂+J₃-K*(H₁+H₂+H₃) ≤
      shoulderBase a K - (1/2)*|b-(1-a/2)| + 5*p+(a-y)+2*(b-v) := by
  let A := shoulderSlope a K
  let C := A*(b-a)-K*(2+3*a/2)
  have AA : 1/2≤A ∧ A≤1 := shoulderSlope_bounds ha ha' hk hk'
  have A0 : 0≤A := by linarith only [AA.1]
  have Aeq : A*(1-a/2)=a*(1-K/4) := by
    dsimp [A,shoulderSlope]
    exact div_mul_cancel₀ _ (show 1-a/2 ≠ 0 by linarith)
  have R : (1-a/2)*r₂≤b-a+(a-y)+p/2 := by nlinarith only [c₂,d₂]
  have R' := mul_le_mul_of_nonneg_left R A0
  have R'' : a*(1-K/4)*r₂≤A*(b-a)+A*(a-y)+A*(p/2) := by
    rw [←Aeq]
    nlinarith only [R']
  have Y := mul_le_mul_of_nonneg_right AA.2 (sub_nonneg.mpr hy)
  have P := mul_le_mul_of_nonneg_right AA.2 (show 0≤p/2 by linarith)
  have Kp := mul_le_mul_of_nonneg_right hk' hp
  have B := mul_le_mul_of_nonneg_left d₂ (show 0≤K/2 by linarith)
  have H1 := mul_le_mul_of_nonneg_left h₁ hk
  have H2 := mul_le_mul_of_nonneg_left h₂ hk
  have M : J₁+J₂-K*(H₁+H₂)≤C+3*p+(a-y) := by
    dsimp [C]
    nlinarith only [j₁,j₂,H1,H2,B,R'',Y,P,Kp,hp]
  have a0 : 0≤a := by linarith
  have R3 := mul_le_mul_of_nonneg_left r₃u a0
  have H3 := mul_le_mul_of_nonneg_left h₃ hk
  have H3' := mul_le_mul_of_nonneg_left h₃' hk
  have Z₁ : J₃-K*H₃≤a-K := by nlinarith only [j₃,R3,H3]
  have Z₂ : J₃-K*H₃≤2*(1-b)-K*(b+a/2)+2*(b-v)+2*p := by
    nlinarith only [j₃,d₃,H3',Kp,hp]
  have B₁ : J₁+J₂+J₃-K*(H₁+H₂+H₃)≤C+a-K+5*p+(a-y)+2*(b-v) := by
    linarith only [M,Z₁,hp,hv]
  have B₂ : J₁+J₂+J₃-K*(H₁+H₂+H₃)≤C+2*(1-b)-K*(b+a/2)+5*p+(a-y)+2*(b-v) := by
    linarith only [M,Z₂]
  have I : C+a-K = shoulderBase a K+A*(b-(1-a/2)) ∧
    C+2*(1-b)-K*(b+a/2) = shoulderBase a K+(A-(2+K))*(b-(1-a/2)) :=
      shoulder_affine_split (by linarith : a<2)
  rcases le_total b (1-a/2) with H|H
  · rw [abs_of_nonpos (sub_nonpos.mpr H)]
    rw [I.1] at B₁
    have E := mul_le_mul_of_nonpos_right AA.1 (sub_nonpos.mpr H)
    linarith only [B₁,E]
  · rw [abs_of_nonneg (sub_nonneg.mpr H)]
    rw [I.2] at B₂
    have E : A-(2+K)≤-(1/2:ℝ) := by linarith only [AA.2,hk]
    have T := mul_le_mul_of_nonneg_right E (sub_nonneg.mpr H)
    linarith only [B₂,T]

/-- At the optimal algebraic constant, the bound includes both mean penalties. -/
theorem shoulder_exact_baseline {a : ℝ} (ha : 1/2≤a) (ha' : a≤3/5) :
    shoulderBase a exactK ≤ -(14/8)*(a-optimalA)^2 := by
  exact candidate_baseline_margin (by linarith : 0≤a) (by linarith : a<2)

#print axioms shoulderSlope_bounds
#print axioms shoulder_affine_split
#print axioms shoulder_row_bound
#print axioms shoulder_exact_baseline
end
end SharpIntervals
