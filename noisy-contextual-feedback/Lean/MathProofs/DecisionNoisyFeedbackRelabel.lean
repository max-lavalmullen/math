import MathProofs.DecisionNoisyFeedbackSymmetry
namespace DecisionNoisyFeedback
noncomputable section
variable {X B Y M:Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Y] [DecidableEq Y]
  [Fintype M] [DecidableEq M] [Nonempty M]

def relabelRows (Q:B→Y→ℝ) (σ:Equiv.Perm B) : B→Y→ℝ:= fun b=>Q (σ b)
def relabelProtocol (p:Protocol X B Y M) (σ:Equiv.Perm B) : Protocol X B Y M where
  feedback H:=σ.symm (p.feedback H)
  encoder:=p.encoder
  decoder H b a:=p.decoder H (σ b) a

theorem relabel_payoff (Q:B→Y→ℝ) (p:Protocol X B Y M) (σ:Equiv.Perm B) (H:Finset X) (x:X) :
    payoff (relabelRows Q σ) (relabelProtocol p σ) H x=payoff Q p H x := by
  simp [payoff,relabelRows,relabelProtocol]

theorem relabel_uniform {k:ℕ} (Q:B→Y→ℝ) (p:Protocol X B Y M) (σ:Equiv.Perm B) :
    uniformScore (k:=k) (relabelRows Q σ) (relabelProtocol p σ)=uniformScore (k:=k) Q p := by
  unfold uniformScore incPay
  simp_rw [relabel_payoff]

theorem relabel_value (Q:B→Y→ℝ) (N:∀ b y,0≤Q b y) (σ:Equiv.Perm B) (k:ℕ) (K:0<k) :
    bestValue (X:=X) (M:=M) (relabelRows Q σ) k = bestValue (X:=X) (M:=M) Q k := by
  apply le_antisymm
  · let p:Protocol X B Y M:=greedy (relabelRows Q σ) (bestEncoder (relabelRows Q σ) k)
    have E:=relabel_uniform (k:=k) (relabelRows Q σ) p σ.symm
    have R:relabelRows (relabelRows Q σ) σ.symm=Q:=by ext b y;simp [relabelRows]
    rw [R] at E
    change uniformScore (k:=k) Q (relabelProtocol p σ.symm)=bestValue (X:=X) (M:=M) (relabelRows Q σ) k at E
    rw [←E]
    exact pure_noisy_upper Q N _ k K
  · let p:Protocol X B Y M:=greedy Q (bestEncoder Q k)
    have E:=relabel_uniform (k:=k) Q p σ
    change uniformScore (k:=k) (relabelRows Q σ) (relabelProtocol p σ)=bestValue (X:=X) (M:=M) Q k at E
    rw [←E]
    exact pure_noisy_upper (relabelRows Q σ) (fun b y=>N (σ b) y) _ k K

#print axioms relabel_payoff
#print axioms relabel_value
end
end DecisionNoisyFeedback
