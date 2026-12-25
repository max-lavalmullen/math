import MathProofs.OrderValueActiveSecondOrder.FourthOrderActualFamily
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderActualExact
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

/-- Select an everywhere-bad strictly increasing subsequence from a
frequently-bad set. -/
theorem frequently_nat_bad_subsequence (p:ℕ→Prop)(H:∃ᶠ n in atTop,p n):
    ∃ φ:ℕ→ℕ,StrictMono φ ∧ ∀ n,p (φ n):=by
  classical
  have E:∀ n:ℕ,∃ k≥n,p k:=frequently_atTop.mp H
  let next(n:ℕ):ℕ:=Classical.choose (E n)
  have spec (n:ℕ):n≤next n ∧ p (next n):=Classical.choose_spec (E n)
  let φ:ℕ→ℕ:=Nat.rec (next 0) (fun _ x=>next (x+1))
  have mono:StrictMono φ:=strictMono_nat_of_lt_succ (fun n=>by
    change φ n<next (φ n+1)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (spec _).1)
  refine ⟨φ,mono,?_⟩
  intro n
  cases n with
  | zero => exact (spec 0).2
  | succ n => exact (spec (φ n+1)).2

theorem actual_integrable_fourth_unconditional_lower {Ω:ℕ → Type*}[∀ n,MeasurableSpace (Ω n)]
    (P:∀ n,Measure (Ω n))[∀ n,IsProbabilityMeasure (P n)] (X:∀ n,Ω n → ℝ)
    (hx:∀ n,Measurable (X n))(ix:∀ n,Integrable (X n) (P n))(px:∀ n,∀ᵐ w ∂P n,0 ≤ X n w)
    (N:ℕ → ℕ)(v:∀ n,Fin (N n) → NNReal)(x b:∀ n,Fin (N n))(bx:∀ n,b n≠x n)
    (bounds:∀ n i,i≠x n → (v n i:ℝ) ≤ (v n (b n):ℝ))
    (z w:ℕ → ℝ)(β K ε:ℝ)(bp:0<β)(β2:β^2=2/5)(Kp:0<K)(Kb:2*β/5<K)
    (hw:Tendsto w atTop atTop)(hwz:∀ᶠ n in atTop,w n^2=z n)(ep:0<ε):
    let F n:=integralStage (P n) (X n)
    let B n:ℝ:=v n (b n)
    let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
    let A n:=activeSet (F n) (B n) (v n) (U n)
    let G n:=oneRandomStages (F n) (v n) (x n)
    let δ n:=z n*(2/5-((A n).card:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n)))
    (∀ᶠ n in atTop,z n^2=((A n).card:ℝ) ∧ (A n).Nonempty ∧ 0<revealedOrder (G n)) → 
    ∀ᶠ n in atTop,-12/25-ε<w n*(w n*(δ n-2*β/5)-4/(5*Real.sqrt β)):=by
  dsimp only
  intro H
  let F n:=integralStage (P n) (X n)
  let B n:ℝ:=v n (b n)
  let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
  let A n:=activeSet (F n) (B n) (v n) (U n)
  let G n:=oneRandomStages (F n) (v n) (x n)
  let δ n:=z n*(2/5-((A n).card:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n)))
  let J n:=w n*(δ n-2*β/5)
  let l:ℝ:=4/(5*Real.sqrt β)
  by_contra! h
  have freq:∃ᶠ n in atTop,w n*(J n-l)≤-12/25-ε:=by simpa only [not_eventually,not_lt] using h
  obtain ⟨φ,φm,bad⟩:=frequently_nat_bad_subsequence _ freq
  have φT:=φm.tendsto_atTop
  have hwφ:=hw.comp φT
  have wp:∀ᶠ n in atTop,0<w (φ n):=hwφ.eventually (eventually_gt_atTop 0)
  have W:Tendsto (fun n=>(w (φ n))⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hwφ
  have Jup:∀ᶠ n in atTop,J (φ n)≤l:=by
    filter_upwards [wp] with n Hn
    have Q:=bad n
    by_contra! C
    have K:=mul_pos Hn (sub_pos.mpr C)
    linarith only [Q,K,ep]
  have Jlo(c:ℝ)(hc:c<l):∀ᶠ n in atTop,c≤J (φ n):=by
    have E:=actual_integrable_exact_unconditional_lower P X hx ix px N v x b bx bounds z w β K c bp β2 Kp Kb hw hwz H hc
    exact φT.eventually E
  have Jlim:Tendsto (fun n=>J (φ n)) atTop (𝓝 l):=by
    apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards [Jlo ((a+l)/2) (by linarith)] with n Hn
      linarith only [Hn,ha]
    · intro a ha
      filter_upwards [Jup] with n Hn
      exact Hn.trans_lt ha
  have D:Tendsto (fun n=>δ (φ n)-2*β/5) atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>J (φ n)*(w (φ n))⁻¹) atTop (𝓝 0) by simpa using Jlim.mul W).congr'
    filter_upwards [wp] with n Hn
    dsimp [J];field_simp [Hn.ne'] <;> ring
  have D0:Tendsto (δ∘φ) atTop (𝓝 (2*β/5)):=by
    convert D.add (tendsto_const_nhds (x:=2*β/5)) using 1
    · ext n;dsimp [Function.comp_def];ring
    · ring
  have R:=actual_exact_fourth_family_lower (fun n=>P (φ n)) (fun n=>X (φ n))
    (fun n=>hx (φ n)) (fun n=>ix (φ n)) (fun n=>px (φ n))
    (N∘φ) (fun n=>v (φ n)) (fun n=>x (φ n)) (fun n=>b (φ n)) (fun n=>bx (φ n))
    (fun n=>bounds (φ n)) (z∘φ) (w∘φ) β K l bp β2 Kp Kb hwφ (φT.eventually hwz) ε ep
    (φT.eventually H) D0 Jlim rfl
  have E:(∀ᶠ n in atTop,-12/25-ε<w (φ n)*(J (φ n)-l)):=R
  obtain ⟨n,hn⟩:=eventually_atTop.mp E
  exact not_lt_of_ge (bad n) (hn n le_rfl)

#print axioms actual_integrable_fourth_unconditional_lower
end
end HeterogeneousSure
end OrderValue
