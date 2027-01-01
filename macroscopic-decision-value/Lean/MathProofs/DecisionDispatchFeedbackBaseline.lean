import MathProofs.DecisionDispatchFeedbackApprox
import MathProofs.DecisionDispatchMomentLattice
import MathProofs.DecisionDispatchFourthAsymptotic
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
/-- Quadratic baseline plus the nonlinear excess for any law with exact
second magnitude moment. -/
theorem magnitude_score_baseline (μ:Ω→ℝ) (F:Ω→J→Bool) (r d:ℝ)
    (hn:0<Fintype.card J) (hr:0≤r) (hd:0≤d) (mass:d+(Fintype.card J:ℝ)*r=1)
    (ms:∑ i,μ i=1) (M:∑ i,μ i*(factMagnitude (F i))^2=(Fintype.card J:ℝ)):
    (∑ i,μ i*factScore r d (F i))=d+r+
      ∑ i,μ i*sliceExcess (Fintype.card J:ℝ) r d (factMagnitude (F i)):=by
  let n:ℝ:=Fintype.card J
  have N:0<n:=by dsimp [n];exact_mod_cast hn
  have E(i:Ω):factScore r d (F i)=d+r*(factMagnitude (F i))^2/n+sliceExcess n r d (factMagnitude (F i)):=
    slice_excess n r d _ N hr hd (fact_magnitude_bounds (F i)).1 (fact_magnitude_bounds (F i)).2 mass
  have S:(∑ i,μ i*(d+r*(factMagnitude (F i))^2/n))=d+r:=by
    simp_rw [show ∀ i:Ω,μ i*(d+r*(factMagnitude (F i))^2/n)=μ i*d+(r/n)*(μ i*(factMagnitude (F i))^2) by intro;ring,sum_add_distrib,←sum_mul,←mul_sum]
    rw [ms,M];change 1*d+r/n*n=d+r
    field_simp [N.ne']
  simp_rw [E]
  rw [show (∑ i,μ i*(d+r*(factMagnitude (F i))^2/n+sliceExcess n r d (factMagnitude (F i))))=
       (∑ i,μ i*(d+r*(factMagnitude (F i))^2/n))+(∑ i,μ i*sliceExcess n r d (factMagnitude (F i))) by simp_rw [mul_add,sum_add_distrib]]
  rw [S]
theorem finite_feedback_baseline (q:ℝ) (n:ℕ) (hn:0<n)
    (hr:0≤feedbackR q n) (hd:0≤feedbackD q n)
    (mass:feedbackD q n+(n:ℝ)*feedbackR q n=1)
    (μ:Ω→ℝ) (F:Ω→Fin n→Bool) (ms:∑ i,μ i=1)
    (M:∑ i,μ i*(factMagnitude (F i))^2=n):
    (∑ i,μ i*factScore (feedbackR q n) (feedbackD q n) (F i))=q+
      ∑ i,μ i*finiteFeedbackPayoff q n (factMagnitude (F i)/(n:ℝ)):=by
  have H:=magnitude_score_baseline μ F _ _ (by simpa using hn) hr hd (by simpa using mass) ms (by simpa using M)
  simp only [Fintype.card_fin] at H
  simp_rw [finite_feedback_slice q n hn]
  have Q:feedbackD q n+feedbackR q n=q:=by unfold feedbackD;ring
  simpa only [Q] using H
/-- Identity-sign deterministic encoder attains the exact expected magnitude
score for any finite fact map with fair coordinate marginals. -/
theorem finite_magnitude_score_attained (μ:Ω→ℝ) (F:Ω→J→Bool) (r d:ℝ)
    (hn:0<Fintype.card J) (mass:d+(Fintype.card J:ℝ)*r=1)
    (ms:∑ i,μ i=1) (fair:∀ i,∑ w,μ w*bitSign (F w i)=0):
    ∃ (e:J→Ω→Bool) (dec:J→Bool→Bool),
      dispatchSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F e dec=
        (1+∑ i,μ i*factScore r d (F i))/2:=by
  classical
  let s:J→ℝ:=fun _=>1
  have hs:∀ i,s i=1∨s i= -1:=fun _=>Or.inl rfl
  refine ⟨bestEncoder (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F s,signDecoder s,?_⟩
  rw [dispatch_success_corr _ _ _ _ _ _ ms (uniform_query_normalized hn) (symmetric_query_normalized r d mass),
      sign_formula_attained _ _ _ _ s hs fair,symmetric_envelope_slice _ _ s hs r d hn]
  simp only [s,one_mul,factScore,factMagnitude]
theorem finite_feedback_attained (q:ℝ) (n k:ℕ) (hn:0<n) (hk:2≤k)
    (hr:0≤feedbackR q n) (hd:0≤feedbackD q n)
    (mass:feedbackD q n+(n:ℝ)*feedbackR q n=1)
    (μ:Ω→ℝ) (F:Ω→Fin n→Bool) (ms:∑ i,μ i=1)
    (M:marginalUniform μ F k):
    ∃ (e:Fin n→Ω→Bool) (dec:Fin n→Bool→Bool),dispatchSuccess μ (fun _=>1/(n:ℝ)) (symmetricQuery (feedbackR q n) (feedbackD q n)) F e dec=
      (1+q+∑ i,μ i*finiteFeedbackPayoff q n (factMagnitude (F i)/(n:ℝ)))/2:=by
  classical
  have fair:∀ i,∑ w,μ w*bitSign (F w i)=0:=by
    intro i
    have V:=marginals_imply_moments μ F k M {i} (singleton_nonempty _) (by simp;omega)
    simpa [walsh] using V
  have E:=magnitude_moment_match μ F k 2 ms (marginals_imply_moments μ F k M) hk (by decide : Even (2:ℕ))
  rw [iid_magnitude_second,Fintype.card_fin] at E
  have hp:0<Fintype.card (Fin n):=by simpa using hn
  have hm:feedbackD q n+(Fintype.card (Fin n):ℝ)*feedbackR q n=1:=by simpa using mass
  obtain ⟨e,dec,S⟩:=finite_magnitude_score_attained μ F (feedbackR q n) (feedbackD q n) hp hm ms fair
  rw [finite_feedback_baseline q n hn hr hd mass μ F ms E] at S
  refine ⟨e,dec,?_⟩
  simpa only [Fintype.card_fin,add_assoc] using S
#print axioms finite_magnitude_score_attained
#print axioms magnitude_score_baseline
#print axioms finite_feedback_baseline
#print axioms finite_feedback_attained
end
end DecisionDispatch
