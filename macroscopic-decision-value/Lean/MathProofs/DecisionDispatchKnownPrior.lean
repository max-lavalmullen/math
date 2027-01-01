import MathProofs.DecisionDispatchFullRobust
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Y M A:Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
  [Fintype M] [DecidableEq M] [Nonempty M] [Fintype A] [DecidableEq A] [AddGroup A]
def priorValue (Q:J→Y→ℝ) (q:J→Facts J A→ℝ) (t:PureDispatchTables J Y M A):ℝ :=
    ∑ i,∑ x,q i x*dispatchPay Q t.1 t.2 i x
theorem iid_prior_value (Q:J→Y→ℝ) (p:J→ℝ) (t:PureDispatchTables J Y M A):
    priorValue Q (fun i _=>p i/(Fintype.card (Facts J A):ℝ)) t=iidValue Q p t := by
  unfold priorValue iidValue iidSiteValue
  apply sum_congr rfl;intro i _
  rw [sum_div,mul_sum]
  apply sum_congr rfl;intro x _;ring
/-- A least favorable prior is the independent uniform facts law,
even if competing priors correlate the queried site and every fact.
Knowing the prior cannot improve the minimum of the Bayes optimum beyond
the robust shared-randomness value. -/
theorem known_prior_robust_equivalence (Q:J→Y→ℝ) (p:J→ℝ) (pn:∀ i,0≤p i) (v:ℝ):
    RobustRandomPass (M:=M) (A:=A) Q p v ↔
      ∀ q,priorValid p q→∃ t:PureDispatchTables J Y M A,v≤priorValue Q q t := by
  classical
  constructor
  · intro H q hq
    rcases random_pass_to_pure Q p v H with ⟨U,I,t,w,WN,WS,P⟩
    letI:=I
    obtain ⟨t',_,ht⟩:=exists_max_image (univ:Finset (PureDispatchTables J Y M A)) (priorValue Q q) univ_nonempty
    refine ⟨t',?_⟩
    have G:=P q hq
    have E:(∑ i:J,∑ x:Facts J A,q i x*(∑ u:U,w u*dispatchPay Q (t u).1 (t u).2 i x))=
        ∑ u:U,w u*priorValue Q q (t u) := by
      simp_rw [mul_sum]
      calc
        _ = ∑ i:J,∑ u:U,∑ x:Facts J A,q i x*(w u*dispatchPay Q (t u).1 (t u).2 i x):=by
          apply sum_congr rfl;intro i _;rw [sum_comm]
        _ = ∑ u:U,∑ i:J,∑ x:Facts J A,q i x*(w u*dispatchPay Q (t u).1 (t u).2 i x):=sum_comm
        _ = _ := by
          unfold priorValue
          apply sum_congr rfl;intro u _
          rw [mul_sum]
          apply sum_congr rfl;intro i _
          rw [mul_sum]
          apply sum_congr rfl;intro x _;ring
    rw [E] at G
    calc
      v≤_:=G
      _≤∑ u,w u*priorValue Q q t':=sum_le_sum fun u _=>mul_le_mul_of_nonneg_left (ht (t u) (mem_univ _)) (WN u)
      _=priorValue Q q t':=by rw [←sum_mul,WS,one_mul]
  · intro H
    obtain ⟨t,ht⟩:=H (fun i _=>p i/(Fintype.card (Facts J A):ℝ)) (iid_prior_valid (A:=A) p pn)
    rw [iid_prior_value] at ht
    exact (full_robust_iid_threshold Q p pn v).mpr ⟨t,ht⟩
#print axioms iid_prior_value
#print axioms known_prior_robust_equivalence
end
end DecisionDispatch
