import MathProofs.OrderValueActiveSecondOrder.FourthOrderActualPopulationRigidity
import MathProofs.OrderValueActiveSecondOrder.FourthOrderPopulationBinary
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Main actual theorem: sharp active stage-surplus populations are
asymptotically binary in normalized mean absolute mass, at every fixed
interior threshold. -/
theorem actual_fourth_sharp_binary_population {Ω:ℕ→Type*}[∀ n,MeasurableSpace (Ω n)]
    (P:∀ n,Measure (Ω n))[∀ n,IsProbabilityMeasure (P n)] (X:∀ n,Ω n→ℝ)
    (hx:∀ n,Measurable (X n))(ix:∀ n,Integrable (X n) (P n))(px:∀ n,∀ᵐ w ∂P n,0≤X n w)
    (N:ℕ→ℕ)(v:∀ n,Fin (N n)→NNReal)(x b:∀ n,Fin (N n))(bx:∀ n,b n≠x n)
    (bounds:∀ n i,i≠x n → (v n i:ℝ)≤(v n (b n):ℝ))
    (β:ℝ)(bp:0<β)(β2:β^2=2/5):
    let F n:=integralStage (P n) (X n)
    let B n:ℝ:=v n (b n)
    let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
    let A n:=activeSet (F n) (B n) (v n) (U n)
    let G n:=oneRandomStages (F n) (v n) (x n)
    let m n:ℕ:=(A n).card
    let u n:=fourthU (m n)
    let price n:ℝ:=(m n:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n))
    Tendsto m atTop atTop →
    (∀ᶠ n in atTop,0<revealedOrder (G n)) →
    Tendsto (fun n=>(2/5-price n-(2*β/5)*(u n)^2-(4/(5*Real.sqrt β))*(u n)^3)/(u n)^4) atTop (𝓝 (-12/25)) →
    let s (n:ℕ)(i:Fin (N n)):=F n (v n i)-B n
    let M n:=F n (top (v n) (A n))-B n
    (∀ᶠ n in atTop,0<M n) ∧
    Tendsto (fun n=>average (s n) (A n)/(M n*u n)) atTop (𝓝 (Real.sqrt β)) ∧
    (∀ θ:ℝ,0<θ → θ<1 →
      Tendsto (fun n=>((A n).filter (fun i=>θ*M n<s n i)).card/((m n:ℝ)*u n)) atTop (𝓝 (Real.sqrt β))) ∧
    (∀ θ:ℝ,0<θ → θ<1 →
      Tendsto (fun n=>average (fun i=>|s n i/M n-(if θ*M n<s n i then 1 else 0)|) (A n)/u n) atTop (𝓝 0)) :=by
  dsimp only
  intro Mlim R sharp
  let F n:=integralStage (P n) (X n)
  let B n:ℝ:=v n (b n)
  let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
  let A n:=activeSet (F n) (B n) (v n) (U n)
  let m n:ℕ:=(A n).card
  let u n:=fourthU (m n)
  let s (n:ℕ)(i:Fin (N n)):=F n (v n i)-B n
  let M n:=F n (top (v n) (A n))-B n
  let α:=Real.sqrt β
  have ap:0<α:=Real.sqrt_pos.2 bp
  obtain ⟨Mp,Mean,Levels⟩:=actual_fourth_sharp_population_rigidity P X hx ix px N v x b bx bounds β bp β2 Mlim R sharp
  refine ⟨Mp,Mean,Levels,?_⟩
  intro θ θp θ1
  apply population_binary_family N A s M u α θ ap θp θ1 ?_ Mean Levels
  filter_upwards [Mp,Mlim.eventually_gt_atTop 0] with n H mn
  refine ⟨card_pos.mp mn,H,?_,?_⟩
  · unfold u fourthU
    have :=fourthW_pos (m n) mn
    positivity
  · intro i hi
    have act:B n≤F n (v n i):=((active_mem (U n) i).mp hi).2
    have shape:=integrable_stage_shape (P n) (X n) (hx n) (ix n) (px n)
    exact ⟨sub_nonneg.mpr act,sub_le_sub_right (shape.mono (le_top (v n) hi)) _⟩

#print axioms actual_fourth_sharp_binary_population
end
end HeterogeneousSure
end OrderValue
