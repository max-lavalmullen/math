import MathProofs.DecisionNoisyFeedbackOperational
namespace DecisionNoisyFeedback
open Finset
noncomputable section
variable {X B Y Z M:Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M] [Nonempty M]

def garbleFeedback (Q:B→Y→ℝ) (G:Y→Z→ℝ) : B→Z→ℝ := fun b z=>∑ y,Q b y*G y z

def garbleSimulation (G:Y→Z→ℝ) (GN:∀ y z,0≤G y z) (GS:∀ y,∑ z,G y z=1)
    (p:StochasticProtocol X B Z M) : StochasticProtocol X B Y M where
  F:=p.F
  E q m:=∑ z,G q.1 z*p.E (z,q.2) m
  D:=p.D
  FN:=p.FN
  FS:=p.FS
  EN:=by intro q m;exact sum_nonneg (fun z _=>mul_nonneg (GN q.1 z) (p.EN (z,q.2) m))
  ES:=by
    intro q
    rw [sum_comm]
    simp_rw [←mul_sum,p.ES,mul_one,GS]
  DN:=p.DN
  DS:=p.DS

theorem garble_payoff_exact (Q:B→Y→ℝ) (G:Y→Z→ℝ) (GN:∀ y z,0≤G y z) (GS:∀ y,∑ z,G y z=1)
    (p:StochasticProtocol X B Z M) (H:Finset X) (x:X) :
    stochPay Q (garbleSimulation G GN GS p) H x=stochPay (garbleFeedback Q G) p H x := by
  unfold stochPay garbleFeedback garbleSimulation
  simp only
  apply sum_congr rfl;intro b _
  simp_rw [mul_sum,sum_mul]
  -- exchange the middle channel and forward-message summation.
  calc
    _ = ∑ y:Y,∑ z:Z,∑ m:M,p.F H b*Q b y*G y z*p.E (z,x) m*p.D (H,b,m) x := by
      apply sum_congr rfl;intro y _
      rw [sum_comm]
      apply sum_congr rfl;intro z _
      apply sum_congr rfl;intro m _
      ring
    _ = ∑ z:Z,∑ y:Y,∑ m:M,p.F H b*Q b y*G y z*p.E (z,x) m*p.D (H,b,m) x := sum_comm
    _ = _ := by
      apply sum_congr rfl;intro z _
      rw [sum_comm]
      apply sum_congr rfl;intro m _
      apply sum_congr rfl;intro y _
      ring

theorem garble_uniform_exact {k:ℕ} (Q:B→Y→ℝ) (G:Y→Z→ℝ)
    (GN:∀ y z,0≤G y z) (GS:∀ y,∑ z,G y z=1) (p:StochasticProtocol X B Z M) :
    stochasticUniformScore (k:=k) Q (garbleSimulation G GN GS p)=
      stochasticUniformScore (k:=k) (garbleFeedback Q G) p := by
  unfold stochasticUniformScore
  simp_rw [garble_payoff_exact Q G GN GS]

theorem garble_value_monotone (Q:B→Y→ℝ) (N:∀ b y,0≤Q b y)
    (G:Y→Z→ℝ) (GN:∀ y z,0≤G y z) (GS:∀ y,∑ z,G y z=1)
    (k:ℕ) (K:0<k) :
    bestValue (X:=X) (M:=M) (garbleFeedback Q G) k≤bestValue (X:=X) (M:=M) Q k := by
  let p:Protocol X B Z M:=greedy (garbleFeedback Q G) (bestEncoder (garbleFeedback Q G) k)
  have E : stochasticUniformScore (k:=k) (garbleFeedback Q G) (pureStochastic p)=
      bestValue (X:=X) (M:=M) (garbleFeedback Q G) k := by
    unfold stochasticUniformScore bestValue uniformScore incPay
    simp_rw [pureStochastic_pay]
    rfl
  rw [←E,←garble_uniform_exact Q G GN GS]
  exact stochastic_upper Q N _ k K

#print axioms garble_payoff_exact
#print axioms garble_value_monotone
end
end DecisionNoisyFeedback
