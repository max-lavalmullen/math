import MathProofs.DecisionNoisyFeedbackCore
import MathProofs.DecisionFeedbackSymmetry
namespace DecisionNoisyFeedback
open Finset
noncomputable section
variable {X B Y M:Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Y] [DecidableEq Y]
  [Fintype M] [DecidableEq M] [Nonempty M]
open DecisionFeedback (Incidence Context relabel relabel_mul relabel_one incidencePerm incidence_transitive incEquivSigma)

def transported (p:Protocol X B Y M) (σ:Equiv.Perm X) : Protocol X B Y M where
  feedback H:=p.feedback (H.image σ)
  encoder y x:=p.encoder y (σ x)
  decoder H b a:=σ.symm (p.decoder (H.image σ) b a)

theorem transported_payoff (Q:B→Y→ℝ) (p:Protocol X B Y M) (σ:Equiv.Perm X) (H:Finset X) (x:X) :
    payoff Q (transported p σ) H x=payoff Q p (H.image σ) (σ x) := by
  simp [payoff,transported,Equiv.symm_apply_eq]

def incPay {k:ℕ} (Q:B→Y→ℝ) (p:Protocol X B Y M) (i:Incidence X k) : ℝ :=
  payoff Q p i.val.1 i.val.2

def uniformScore {k:ℕ} (Q:B→Y→ℝ) (p:Protocol X B Y M) : ℝ :=
  (∑ i:Incidence X k,incPay Q p i)/(Fintype.card (Incidence X k):ℝ)

def seedScore {k:ℕ} (Q:B→Y→ℝ) (p:Protocol X B Y M) (i:Incidence X k) : ℝ :=
  (∑ σ:Equiv.Perm X,incPay Q p (relabel σ i))/(Fintype.card (Equiv.Perm X):ℝ)

theorem seed_constant {k:ℕ} (Q:B→Y→ℝ) (p:Protocol X B Y M) (i j:Incidence X k) :
    seedScore Q p i=seedScore Q p j := by
  obtain ⟨σ,h⟩:=incidence_transitive i j
  rw [←h]
  unfold seedScore
  simp_rw [←relabel_mul]
  congr 1
  exact (Equiv.sum_comp (Equiv.mulRight σ) (fun q:Equiv.Perm X=>incPay Q p (relabel q i))).symm

theorem seed_sum {k:ℕ} (Q:B→Y→ℝ) (p:Protocol X B Y M) :
    (∑ i:Incidence X k,seedScore Q p i)=∑ i:Incidence X k,incPay Q p i := by
  have cp:0<(Fintype.card (Equiv.Perm X):ℝ):=by exact_mod_cast Fintype.card_pos
  unfold seedScore
  rw [←sum_div,sum_comm]
  have H (σ:Equiv.Perm X) : (∑ i:Incidence X k,incPay Q p (relabel σ i))=
    ∑ i:Incidence X k,incPay Q p i := Equiv.sum_comp (incidencePerm σ) (incPay Q p)
  simp_rw [H]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ cp.ne']

theorem seed_exact {k:ℕ} (Q:B→Y→ℝ) (p:Protocol X B Y M) (i:Incidence X k) :
    seedScore Q p i=uniformScore (k:=k) Q p := by
  letI:Nonempty (Incidence X k):=⟨i⟩
  have cp:0<(Fintype.card (Incidence X k):ℝ):=by exact_mod_cast Fintype.card_pos
  have h:=seed_sum (k:=k) Q p
  simp_rw [fun j:Incidence X k=>seed_constant Q p j i] at h
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  unfold uniformScore
  exact (eq_div_iff cp.ne').mpr (by linarith [h])

theorem actual_uniform_seed {k:ℕ} (Q:B→Y→ℝ) (p:Protocol X B Y M) (i:Incidence X k) :
    (∑ σ:Equiv.Perm X,payoff Q (transported p σ) i.val.1 i.val.2)/
      (Fintype.card (Equiv.Perm X):ℝ)=uniformScore (k:=k) Q p := by
  simp_rw [transported_payoff]
  exact seed_exact Q p i

theorem inc_sum_context {k:ℕ} (Q:B→Y→ℝ) (p:Protocol X B Y M) :
    (∑ i:Incidence X k,incPay Q p i)=∑ H:Context X k,∑ x∈H.val,payoff Q p H.val x := by
  rw [←Equiv.sum_comp (incEquivSigma (X:=X) k).symm (incPay Q p),Fintype.sum_sigma]
  apply sum_congr rfl;intro H _
  change (∑ x:{x // x∈H.val},payoff Q p H.val x.val)=_
  rw [←sum_subtype H.val (fun _=>Iff.rfl)]

def bestEncoder (Q:B→Y→ℝ) (k:ℕ) : Y→X→M :=
  Classical.choose (exists_max_image univ (fun e:Y→X→M=>uniformScore (k:=k) Q (greedy Q e)) univ_nonempty)

def bestValue (Q:B→Y→ℝ) (k:ℕ) : ℝ :=
  uniformScore (k:=k) Q (greedy Q (bestEncoder (X:=X) (M:=M) Q k))

theorem greedy_uniform_upper (Q:B→Y→ℝ) (N:∀ b y,0≤Q b y) (p:Protocol X B Y M) (k:ℕ) (K:0<k) :
    uniformScore (k:=k) Q p≤uniformScore (k:=k) Q (greedy Q p.encoder) := by
  unfold uniformScore
  rw [inc_sum_context,inc_sum_context]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum;intro H _
  rw [context_total_attained Q N p.encoder H.val (card_pos.mp (by rw [H.prop];exact K))]
  exact (context_total_upper Q p H.val).trans (bestFeedback_max Q p.encoder H.val (p.feedback H.val))

theorem pure_noisy_upper (Q:B→Y→ℝ) (N:∀ b y,0≤Q b y) (p:Protocol X B Y M) (k:ℕ) (K:0<k) :
    uniformScore (k:=k) Q p≤bestValue (X:=X) (M:=M) Q k := by
  apply (greedy_uniform_upper Q N p k K).trans
  unfold bestValue bestEncoder
  exact (Classical.choose_spec (exists_max_image univ (fun e:Y→X→M=>uniformScore (k:=k) Q (greedy Q e)) univ_nonempty)).2 p.encoder (mem_univ _)

theorem pure_noisy_attained (Q:B→Y→ℝ) (k:ℕ) :
    ∃ p:Protocol X B Y M,∀ i:Incidence X k,
      (∑ σ:Equiv.Perm X,payoff Q (transported p σ) i.val.1 i.val.2)/
      (Fintype.card (Equiv.Perm X):ℝ)=bestValue (X:=X) (M:=M) Q k := by
  refine ⟨greedy Q (bestEncoder Q k),fun i=>?_⟩
  exact actual_uniform_seed Q _ i

#print axioms actual_uniform_seed
#print axioms greedy_uniform_upper
#print axioms pure_noisy_upper
#print axioms pure_noisy_attained
end
end DecisionNoisyFeedback
