import MathProofs.DecisionStoppingBlackwellValue
namespace DecisionStoppingBlackwell
noncomputable section
open Finset
universe u
variable {S:Type u} [Fintype S]
variable {A L:ℕ→Type u} [∀ n,Fintype (A n)] [∀ n,Fintype (L n)]

def Coherent (P:∀ n,S→A n→ℝ) (H:∀ n,S→History A n→ℝ):Prop :=
  H 0=P 0 ∧ ∀ n, fstMarginal (H (n+1))=H n ∧ sndMarginal (H (n+1))=P (n+1)

theorem join_prefix_least (P:∀ n,S→A n→ℝ) (J:∀ n,S→L n→ℝ)
    (Z:Dominates (J 0) (P 0) ∧ Dominates (P 0) (J 0))
    (STEP:∀ n,PairJoin (J n) (P (n+1)) (J (n+1)))
    (H:∀ n,S→History A n→ℝ) (HC:Coherent P H) (n:ℕ):
    Dominates (H n) (J n):=by
  induction n with
  |zero=>rw [HC.1];exact Z.2
  |succ n ih=>
    have F:=dominates_fst (H (n+1))
    have G:=dominates_snd (H (n+1))
    rw [(HC.2 n).1] at F
    rw [(HC.2 n).2] at G
    exact (STEP n).2.2 _ (H (n+1)) (dominates_trans F ih) G

theorem coherent_global_least (P:∀ n,S→A n→ℝ) (J:∀ n,S→L n→ℝ)
    (PS:∀ n,Stochastic (P n)) (JS:∀ n,Stochastic (J n))
    (Z:Dominates (J 0) (P 0) ∧ Dominates (P 0) (J 0))
    (STEP:∀ n,PairJoin (J n) (P (n+1)) (J (n+1))):
    ∃ H:∀ n,S→History A n→ℝ,Coherent P H ∧ (∀ n,Stochastic (H n)) ∧
      (∀ K,Coherent P K→∀ n,Dominates (K n) (H n)):=by
  obtain ⟨H,H0,Hstep,EQ⟩:=coherent_prefix_joins A L P J Z STEP
  refine ⟨H,⟨H0,Hstep⟩,?_,?_⟩
  · intro n
    obtain ⟨K,KS,E⟩:=(EQ n).1
    rw [←E]
    exact stochastic_channel_compose _ _ (JS n) KS
  · intro K KC n
    exact dominates_trans (join_prefix_least P J Z STEP K KC n) (EQ n).1

/-- A general common-upper experiment is sufficient to realize an entire
compatible prefix jointly, not just the final pair of experiments. -/
theorem common_upper_prefix {T:Type u} [Fintype T]
    (P:∀ n,S→A n→ℝ) (Q:S→T→ℝ)
    (HQ:Stochastic Q) (DOM:∀ n,Dominates Q (P n)):
    ∃ H:∀ n,S→History A n→ℝ,Coherent P H ∧
        (∀ n,Stochastic (H n)) ∧ (∀ n,Dominates Q (H n)):=by
  let Good (n:ℕ):= {H:S→History A n→ℝ // Dominates Q H}
  let g0:Good 0:=⟨P 0,DOM 0⟩
  have step(n:ℕ)(g:Good n):∃ h:Good (n+1),
      fstMarginal h.val=g.val ∧ sndMarginal h.val=P (n+1):=by
    obtain ⟨K,F,G,D⟩:=common_joint g.property (DOM (n+1))
    exact ⟨⟨K,D⟩,F,G⟩
  let G:∀ n,Good n:=Nat.rec g0 (fun n g=>(step n g).choose)
  refine ⟨fun n=>(G n).val,⟨rfl,?_⟩,?_,fun n=>(G n).property⟩
  · intro n;exact (step n (G n)).choose_spec
  · intro n
    obtain ⟨K,KS,E⟩:=(G n).property
    change Stochastic (G n).val
    rw [←E]
    exact stochastic_channel_compose _ _ HQ KS

#print axioms coherent_global_least
#print axioms common_upper_prefix
end
end DecisionStoppingBlackwell
