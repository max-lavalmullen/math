import MathProofs.OrderValueEqualMeansPairCertified
import MathProofs.OrderValueEqualMeansSharpRatio
import MathProofs.EqualMeansFrontier.EqualMeansJointLimit
import MathProofs.EqualMeansFrontier.EqualMeansUniformLow

namespace OrderValue
open MeasureTheory Filter Topology
noncomputable section

theorem equal_frontier_integrable_strict
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P,0≤X x) (py : ∀ᵐ x ∂Q,0≤Y x) (pz : ∀ᵐ x ∂S,0≤Z x)
    (mp : 0 < integralStage P X 0) (ab : integralStage Q Y 0=integralStage P X 0)
    (ac : integralStage S Z 0=integralStage P X 0) :
    ((26+8*Real.sqrt 34)/75)*rF (integralStage P X) (integralStage Q Y) (integralStage S Z) <
      hF (integralStage P X) (integralStage Q Y) (integralStage S Z) :=
  equal_frontier_integrable_strict_from_tensor equal_frontier_verified_cover P Q S X Y Z hx hy hz ix iy iz px py pz mp ab ac

theorem equal_verified_extremizers_joint
    {n m t : ℕ → ℕ} (X : (i : ℕ) → Law (n i)) (Y : (i : ℕ) → Law (m i)) (Z : (i : ℕ) → Law (t i))
    (mx : ∀ i, mu (X i)=1) (my : ∀ i, mu (Y i)=1) (mz : ∀ i, mu (Z i)=1)
    (xy : ∀ i, stop (X i) 1≤stop (Y i) 1) (yz : ∀ i, stop (Y i) 1≤stop (Z i) 1)
    (lim : Tendsto (fun i => hF (stop (X i)) (stop (Y i)) (stop (Z i))/
      rF (stop (X i)) (stop (Y i)) (stop (Z i))) atTop (𝓝 ((26+8*Real.sqrt 34)/75))) :
    ∀ f : ℝ → ℝ → ℝ → ℝ,
      (∀ s t y z, |f s y z-f t y z|≤|s-t|) →
      (∀ x s t z, |f x s z-f x t z|≤|s-t|) →
      (∀ x y s t, |f x y s-f x y t|≤|s-t|) →
      (∀ x y z, |f x y z|≤1) →
      Tendsto (fun i => jointLawTest (X i) (Y i) (Z i) f) atTop (𝓝 (equalLimitJoint f)) :=
  equal_ratio_extremizers_joint equal_frontier_verified_cover X Y Z mx my mz xy yz lim

theorem equal_verified_extremizers_uniform_low

    {n m t : ℕ → ℕ} (X : (i : ℕ) → Law (n i)) (Y : (i : ℕ) → Law (m i)) (Z : (i : ℕ) → Law (t i))
    (mx : ∀ i, mu (X i)=1) (my : ∀ i, mu (Y i)=1) (mz : ∀ i, mu (Z i)=1)
    (xy : ∀ i, stop (X i) 1≤stop (Y i) 1) (yz : ∀ i, stop (Y i) 1≤stop (Z i) 1)
    (lim : Tendsto (fun i => hF (stop (X i)) (stop (Y i)) (stop (Z i))/
      rF (stop (X i)) (stop (Y i)) (stop (Z i))) atTop (𝓝 ((26+8*Real.sqrt 34)/75))) :
    (∀ δ : ℝ, 0<δ → ∃ R : ℝ, ∀ i, tailMeanAbove (X i) R≤δ) ∧
    (∀ δ : ℝ, 0<δ → ∃ R : ℝ, ∀ i, tailMeanAbove (Y i) R≤δ) ∧
    ¬ (∀ δ : ℝ, 0<δ → ∃ R : ℝ, ∀ i, tailMeanAbove (Z i) R≤δ) :=
  equal_ratio_extremizers_uniform_low equal_frontier_verified_cover X Y Z mx my mz xy yz lim

theorem equal_verified_extremizers_escape
    {n m t : ℕ → ℕ} (X : (i : ℕ) → Law (n i)) (Y : (i : ℕ) → Law (m i)) (Z : (i : ℕ) → Law (t i))
    (mx : ∀ i, mu (X i)=1) (my : ∀ i, mu (Y i)=1) (mz : ∀ i, mu (Z i)=1)
    (xy : ∀ i, stop (X i) 1≤stop (Y i) 1) (yz : ∀ i, stop (Y i) 1≤stop (Z i) 1)
    (lim : Tendsto (fun i => hF (stop (X i)) (stop (Y i)) (stop (Z i))/
      rF (stop (X i)) (stop (Y i)) (stop (Z i))) atTop (𝓝 ((26+8*Real.sqrt 34)/75))) :
    (∀ R : ℝ, 2≤R → Tendsto (fun i => tailMeanAbove (Z i) R) atTop (𝓝 ((19-2*Real.sqrt 34)/10))) ∧
      Tendsto (fun i => tailProbability (Z i) (stop (Y i) 1)) atTop (𝓝 0) :=
  equal_ratio_extremizers_escape equal_frontier_verified_cover X Y Z mx my mz xy yz lim

theorem equal_verified_extremizers_bulk
    {n m t : ℕ → ℕ} (X : (i : ℕ) → Law (n i)) (Y : (i : ℕ) → Law (m i)) (Z : (i : ℕ) → Law (t i))
    (mx : ∀ i, mu (X i)=1) (my : ∀ i, mu (Y i)=1) (mz : ∀ i, mu (Z i)=1)
    (xy : ∀ i, stop (X i) 1≤stop (Y i) 1) (yz : ∀ i, stop (Y i) 1≤stop (Z i) 1)
    (lim : Tendsto (fun i => hF (stop (X i)) (stop (Y i)) (stop (Z i))/
      rF (stop (X i)) (stop (Y i)) (stop (Z i))) atTop (𝓝 ((26+8*Real.sqrt 34)/75))) :
    Tendsto (fun i => lawTest (X i) (fun x => |x-1|)) atTop (𝓝 0) ∧
    ∀ x : ℝ → ℝ, (∀ s t, |x s-x t|≤|s-t|) → (∀ s, |x s|≤1) →
      Tendsto (fun i => lawTest (Z i) x) atTop
        (𝓝 (equalFrontierC*x 0+(1-equalFrontierC)*x (1+equalFrontierC/(2+equalFrontierC)/2))) :=
  equal_ratio_extremizers_bulk equal_frontier_verified_cover X Y Z mx my mz xy yz lim

theorem equal_verified_extremizers_middle
    {n m t : ℕ → ℕ} (X : (i : ℕ) → Law (n i)) (Y : (i : ℕ) → Law (m i)) (Z : (i : ℕ) → Law (t i))
    (mx : ∀ i, mu (X i)=1) (my : ∀ i, mu (Y i)=1) (mz : ∀ i, mu (Z i)=1)
    (xy : ∀ i, stop (X i) 1≤stop (Y i) 1) (yz : ∀ i, stop (Y i) 1≤stop (Z i) 1)
    (lim : Tendsto (fun i => hF (stop (X i)) (stop (Y i)) (stop (Z i))/
      rF (stop (X i)) (stop (Y i)) (stop (Z i))) atTop (𝓝 ((26+8*Real.sqrt 34)/75))) :
    ∀ f : ℝ → ℝ, (∀ s t, |f s-f t|≤|s-t|) →
      Tendsto (fun i => lawTest (Y i) f) atTop
        (𝓝 (equalFrontierC/(2+equalFrontierC)*f 0+(1-equalFrontierC/(2+equalFrontierC))*f (1+equalFrontierC/2))) :=
  equal_ratio_extremizers_middle equal_frontier_verified_cover X Y Z mx my mz xy yz lim

#print axioms equal_frontier_integrable_lower
#print axioms equal_frontier_unit_lower
#print axioms equal_frontier_ratio_upper
#print axioms equal_frontier_verified_cover
#print axioms equal_frontier_integrable_strict
#print axioms equal_verified_extremizers_joint
#print axioms equal_verified_extremizers_uniform_low
#print axioms equal_verified_extremizers_escape
#print axioms equal_verified_extremizers_bulk
#print axioms equal_verified_extremizers_middle
end
end OrderValue
