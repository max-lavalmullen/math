import MathProofs.OrderValueObservableTransfer
import MathProofs.OrderValueSpread

namespace OrderValue
open MeasureTheory
noncomputable section

def stableObservable (aStar a b c : ℝ) (v : Fin 6 → ℝ) : ℝ :=
  v 3 + (v 0-(b/c)*v 3) + (a-v 1) + (a-v 2) +
    (b-v 5-(b/a)*(a-v 2)) + c*(a/c-aStar)^2

theorem stableObservable_law {n m l : ℕ} (X : Law n) (Y : Law m) (Z : Law l)
    (aStar : ℝ) :
    stableObservable aStar (mu X) (mu Y) (mu Z) (crossCaps (stop X) (stop Y) (stop Z)) =
      cap X (mu Z)+(cap X (mu Y)-(mu Y/mu Z)*cap X (mu Z))+
      (mu X-cap Y (mu X))+(mu X-cap Z (mu X))+
      (mu Y-cap Z (mu Y)-(mu Y/mu X)*(mu X-cap Z (mu X)))+
      mu Z*(mu X/mu Z-aStar)^2 := by
  simp [stableObservable,crossCaps,cap,stop_zero_eq]

theorem integral_stable_observable_bound
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z)
    (q d aStar : ℝ)
    (finite : ∀ (A B C : Law 4), mu A≤mu B → mu B≤mu C → 0<mu C →
      q*R3 A B C+d*stableObservable aStar (mu A) (mu B) (mu C)
        (crossCaps (stop A) (stop B) (stop C)) ≤ H3 A B C) :
    let F := integralStage P X
    let G := integralStage Q Y
    let J := integralStage S Z
    F 0 ≤ G 0 → G 0 ≤ J 0 → 0 < J 0 →
    q*rF F G J+d*stableObservable aStar (F 0) (G 0) (J 0) (crossCaps F G J) ≤ hF F G J := by
  exact integral_observable_transfer P Q S X Y Z hx hy hz ix iy iz px py pz
    (fun a b c v H R => a≤b → b≤c → 0<c → q*R+d*stableObservable aStar a b c v≤H) finite

#print axioms stableObservable_law
#print axioms integral_stable_observable_bound
end
end OrderValue
