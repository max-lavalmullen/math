import MathProofs.OrderValueSharpGlobal.Core.ShoulderActual
namespace SharpIntervals
open OrderValue
noncomputable section

/-- The nonnegative slack terms quantify how row constraints must bind near
the putative optimum.  The first and second rows share a tradeoff between
tail excess and the cutoff slope. -/
theorem shoulder_slack_bound
    {a b K p y u r₂ r₃ J₁ J₂ J₃ H₁ H₂ H₃ : ℝ}
    (ha : 1/2 ≤ a) (ha' : a ≤ 3/5) (hk : 0 ≤ K) (hk' : K ≤ 1/5)
    (hp : 0≤p) (hy : y≤a)
    (j₁ : J₁≤p) (h₁ : a+1+(b-u)/2-2*p≤H₁)
    (j₂ : J₂≤a*r₂) (h₂ : 1+a/2-p/2≤H₂)
    (c₂ : (1-a)*r₂≤u-y) (d₂ : (a/2)*r₂≤b-u+p/2)
    (j₃ : J₃≤a*r₃) (r₃u : r₃≤1) (h₃ : 1≤H₃) :
    let A := shoulderSlope a K
    let L := b-a+(a-y)+p/2-(1-a/2)*r₂
    let E := b-u-(a/2)*r₂+p/2
    let P₁ := H₁-(a+1+(b-u)/2-2*p)
    let P₂ := H₂-(1+a/2-p/2)
    let P₃ := H₃-1
    0≤L ∧ 0≤E ∧ 0≤P₁ ∧ 0≤P₂ ∧ 0≤P₃ ∧
      J₁+J₂+J₃-K*(H₁+H₂+H₃) +
        A*L+(K/2)*E+K*(P₁+P₂+P₃)+a*(1-r₃) ≤
          shoulderBase a K + A*(b-(1-a/2))+3*p+(a-y) := by
  dsimp only
  let A:=shoulderSlope a K
  let L:=b-a+(a-y)+p/2-(1-a/2)*r₂
  let E:=b-u-(a/2)*r₂+p/2
  have AA : 1/2≤A ∧ A≤1 := shoulderSlope_bounds ha ha' hk hk'
  have Aeq : A*(1-a/2)=a*(1-K/4) := by
    dsimp [A,shoulderSlope]
    exact div_mul_cancel₀ _ (show 1-a/2≠0 by linarith)
  have AL : A*L = A*(b-a)+A*(a-y)+A*(p/2)-a*(1-K/4)*r₂ := by
    dsimp [L]
    rw [←Aeq]
    ring
  have L0 : 0≤L := by dsimp [L]; nlinarith only [c₂,d₂]
  have E0 : 0≤E := by dsimp [E]; linarith only [d₂]
  refine ⟨L0,E0,sub_nonneg.mpr h₁,sub_nonneg.mpr h₂,sub_nonneg.mpr h₃,?_⟩
  have Y := mul_le_mul_of_nonneg_right AA.2 (sub_nonneg.mpr hy)
  have P := mul_le_mul_of_nonneg_right AA.2 (show 0≤p/2 by linarith)
  have Kp := mul_le_mul_of_nonneg_right hk' hp
  have I := (shoulder_affine_split (a:=a) (K:=K) (b:=b) (by linarith : a<2)).1
  change A*(b-a)-K*(2+3*a/2)+a-K = shoulderBase a K+A*(b-(1-a/2)) at I
  change J₁+J₂+J₃-K*(H₁+H₂+H₃)+A*L+(K/2)*E+
    K*((H₁-(a+1+(b-u)/2-2*p))+(H₂-(1+a/2-p/2))+(H₃-1))+a*(1-r₃) ≤ _
  dsimp [E]
  nlinarith only [j₁,j₂,j₃,AL,Y,P,Kp,hp,I]

#print axioms shoulder_slack_bound
end
end SharpIntervals
