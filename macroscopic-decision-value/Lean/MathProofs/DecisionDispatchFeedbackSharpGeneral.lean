import MathProofs.DecisionDispatchFeedbackIIDGeneral
import MathProofs.DecisionDispatchSupportBound
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
/-- Sharp asymptotic favorable-law gain over the robust IID value, for
every fixed pair of adjacent marginal orders. The upper bound applies
to arbitrary finite hidden labels and private/shared randomization;
the lower is attained to arbitrary slack by a deterministic protocol
in every sufficiently large dimension. -/
theorem general_feedback_sharp_gain (s k:ℕ) (hs:0<s) (hk:2*s≤k) (hku:k≤2*s+1)
    (q:ℝ) (hq:0<q) (h1:q<1/2):
    ∃ θ∈Set.Icc (q/4) 1,∃ C:ℝ,C=max 0 (limitingFeedbackPayoff q θ/θ^(2*s)) ∧
      (∀ t:ℝ,0≤t→t≤1→limitingFeedbackPayoff q t≤C*t^(2*s)) ∧
      ∀ ε>0,
      (∀ᶠ n:ℕ in atTop,∀ (Ω U:Type) [Fintype Ω] [DecidableEq Ω] [Fintype U]
        (μ:Ω→ℝ) (F:Ω→Fin n→Bool) (mn:∀ i,0≤μ i) (ms:∑ i,μ i=1)
        (M:marginalUniform μ F k) (t:U→KnownRows (Fin n) Ω) (w:U→ℝ)
        (wn:∀ u,0≤w u) (ws:∑ u,w u=1),
        (n:ℝ)^s*((∑ u,w u*knownRandomSuccess μ (fun _=>1/(n:ℝ))
          (symmetricQuery (feedbackR q n) (feedbackD q n)) F (t u))-fourthRobustValue q n)
          ≤(s.factorial:ℝ)*C/2+ε) ∧
      (∀ᶠ n:ℕ in atTop,
        ∃ (ν:(((Fin s⊕Fin (s+1))⊕Unit)×(Equiv.Perm (Fin n))×Bool)→ℝ)
          (G:(((Fin s⊕Fin (s+1))⊕Unit)×(Equiv.Perm (Fin n))×Bool)→Fin n→Bool),
          (∀ i,0≤ν i)∧(∑ i,ν i=1)∧marginalUniform ν G k∧
          ∃ e dec,(s.factorial:ℝ)*C/2-ε≤
            (n:ℝ)^s*(dispatchSuccess ν (fun _=>1/(n:ℝ))
              (symmetricQuery (feedbackR q n) (feedbackD q n)) G e dec-fourthRobustValue q n)):=by
  have q1:q<1:=by linarith
  obtain ⟨θ,T,C,eq,bound,S⟩:=localized_general_sharp_support_with_bound s k hs hk hku (limitingFeedbackPayoff q)
    (limiting_feedback_continuous q) (q/4) (by positivity) (by linarith) (fun t h=>limiting_feedback_zero q hq q1 t h)
  refine ⟨θ,T,C,eq,bound,?_⟩
  intro ε he
  obtain ⟨U,L⟩:=S (ε/2) (by positivity)
  have A:=feedback_expectation_transfer q hq q1 s k hk (ε/2) (by positivity)
  have D:=general_robust_deficit_zero s q hq q1
  have D1:=(tendsto_const_nhds (x:= -ε/2)).eventually_lt D (by linarith)
  have D2:=D.eventually_lt (tendsto_const_nhds (x:=ε/2)) (by linarith)
  constructor
  · filter_upwards [U,A,D1,feedback_mass_eventual q hq q1,eventually_gt_atTop (0:ℕ)] with n u a iid ch hn
    intro Ω R _ _ _ μ F mn ms M t w wn ws
    have N:0<(n:ℝ):=by positivity
    let B:ℝ:=q+((s.factorial:ℝ)*C+ε)/(n:ℝ)^s
    have LP(p:(Fin n→Bool)→ℝ)(hp:WalshClass (lowFamily k) p (fun x i=>x i)):
        ∑ x,p x*factScore (feedbackR q n) (feedbackD q n) x≤B:=by
      have V:=((low_class_iff k p hp.1 hp.2.1).mp hp)
      have M1:=moments_imply_marginals _ _ _ hp.2.1 V
      have E:=magnitude_moment_match p (fun x i=>x i) k 2 hp.2.1 V (by omega) (by decide : Even (2:ℕ))
      rw [iid_magnitude_second,Fintype.card_fin] at E
      rw [finite_feedback_baseline q n hn ch.1.le ch.2.1.le ch.2.2 p (fun x i=>x i) hp.2.1 E]
      have U1:=u (Fin n→Bool) p (fun x i=>x i) hp.1 hp.2.1 M1
      have A1:=a (Fin n→Bool) p (fun x i=>x i) hp.1 hp.2.1 M1
      have V1:=le_abs_self ((n:ℝ)^s*((∑ x:Fin n→Bool,p x*finiteFeedbackPayoff q n (factMagnitude x/(n:ℝ)))-
        ∑ x:Fin n→Bool,p x*limitingFeedbackPayoff q (factMagnitude x/(n:ℝ))))
      have E1:(n:ℝ)^s*(∑ x:Fin n→Bool,p x*finiteFeedbackPayoff q n (factMagnitude x/(n:ℝ)))≤(s.factorial:ℝ)*C+ε:=by
        linarith
      unfold B
      apply add_le_add_left
      exact (le_div_iff₀ (pow_pos N _)).mpr (by nlinarith)
    have W:WalshClass (lowFamily k) μ F:=⟨mn,ms,fun X h=>
      (marginals_imply_moments μ F k M) X ((low_family_membership k X).mp h).1 ((low_family_membership k X).mp h).2⟩
    have H:=dispatch_moment_random_upper (lowFamily k) (low_family_singletons k (by omega))
      (feedbackR q n) (feedbackD q n) B (by simp;omega) (by simpa using ch.2.2) μ F W LP t w wn ws
    simp only [Fintype.card_fin] at H
    have E: (n:ℝ)^s*((1+B)/2-(1+q)/2)=((s.factorial:ℝ)*C+ε)/2:=by unfold B;field_simp [N.ne'];ring
    have P:=mul_le_mul_of_nonneg_left (sub_le_sub_right H ((1+q)/2)) (pow_nonneg N.le s)
    rw [E] at P
    linarith
  · filter_upwards [L,A,D2,feedback_mass_eventual q hq q1,eventually_gt_atTop (0:ℕ)] with n l a iid ch hn
    obtain ⟨ν,G,pn,ps,M,P⟩:=l
    obtain ⟨e,d,Q⟩:=finite_feedback_attained q n k hn (by omega) ch.1.le ch.2.1.le ch.2.2 ν G ps M
    refine ⟨ν,G,pn,ps,M,e,d,?_⟩
    have H:=a _ ν G pn ps M
    have V:=neg_abs_le ((n:ℝ)^s*((∑ i,ν i*finiteFeedbackPayoff q n (factMagnitude (G i)/(n:ℝ)))-
        ∑ i,ν i*limitingFeedbackPayoff q (factMagnitude (G i)/(n:ℝ))))
    rw [Q]
    linarith
#print axioms general_feedback_sharp_gain
end
end DecisionDispatch
