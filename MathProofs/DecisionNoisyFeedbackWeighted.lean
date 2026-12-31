import MathProofs.DecisionNoisyFeedbackOperational
import MathProofs.DecisionStoppingFiniteMinimax
namespace DecisionNoisyFeedback
open Finset Set
noncomputable section
variable {X B Y M : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Y] [DecidableEq Y]
  [Fintype M] [DecidableEq M] [Nonempty M]

abbrev ContextPoint (X : Type) := Finset X × X

def weightedPeak (Q:B→Y→ℝ) (e:Y→X→M) (q:ContextPoint X→ℝ)
    (H:Finset X) (b:B) (a:M) : ℝ :=
  (Finset.univ.image (fun x:X=>q (H,x)*mass Q e b x a)).max' (by simp)

def weightedBranch (Q:B→Y→ℝ) (e:Y→X→M) (q:ContextPoint X→ℝ)
    (H:Finset X) (b:B) : ℝ := ∑ a,weightedPeak Q e q H b a

def weightedDecoder (Q:B→Y→ℝ) (e:Y→X→M) (q:ContextPoint X→ℝ)
    (H:Finset X) (b:B) (a:M) : X :=
  Classical.choose (exists_max_image univ (fun x:X=>q (H,x)*mass Q e b x a) univ_nonempty)

theorem weighted_peak_bound (Q:B→Y→ℝ) (e:Y→X→M) (q:ContextPoint X→ℝ)
    (H:Finset X) (b:B) (a:M) (x:X) :
    q (H,x)*mass Q e b x a ≤ weightedPeak Q e q H b a := by
  unfold weightedPeak
  exact le_max' (Finset.univ.image (fun v:X=>q (H,v)*mass Q e b v a)) _ (mem_image_of_mem _ (mem_univ x))

theorem weighted_decoder_attains (Q:B→Y→ℝ) (e:Y→X→M) (q:ContextPoint X→ℝ)
    (H:Finset X) (b:B) (a:M) :
    q (H,weightedDecoder Q e q H b a)*mass Q e b (weightedDecoder Q e q H b a) a =
      weightedPeak Q e q H b a := by
  apply le_antisymm (weighted_peak_bound Q e q H b a _) 
  unfold weightedPeak
  apply max'_le
  intro u hu
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hu
  exact (Classical.choose_spec (exists_max_image univ (fun x:X=>q (H,x)*mass Q e b x a) univ_nonempty)).2 _ hx

def weightedFeedback (Q:B→Y→ℝ) (e:Y→X→M) (q:ContextPoint X→ℝ) (H:Finset X) : B :=
  Classical.choose (exists_max_image univ (weightedBranch Q e q H) univ_nonempty)

theorem weighted_feedback_bound (Q:B→Y→ℝ) (e:Y→X→M) (q:ContextPoint X→ℝ)
    (H:Finset X) (b:B) :
    weightedBranch Q e q H b ≤ weightedBranch Q e q H (weightedFeedback Q e q H) :=
  (Classical.choose_spec (exists_max_image univ (weightedBranch Q e q H) univ_nonempty)).2 _ (mem_univ _)

def weightedEnvelope (Q:B→Y→ℝ) (e:Y→X→M) (q:ContextPoint X→ℝ) : ℝ :=
  ∑ H:Finset X,weightedBranch Q e q H (weightedFeedback Q e q H)

def weightedScore (Q:B→Y→ℝ) (p:Protocol X B Y M) (q:ContextPoint X→ℝ) : ℝ :=
  ∑ i,q i*payoff Q p i.1 i.2

def weightedGreedy (Q:B→Y→ℝ) (e:Y→X→M) (q:ContextPoint X→ℝ) : Protocol X B Y M where
  feedback:=weightedFeedback Q e q
  encoder:=e
  decoder:=weightedDecoder Q e q

theorem weighted_context_identity (Q:B→Y→ℝ) (p:Protocol X B Y M) (q:ContextPoint X→ℝ) (H:Finset X) :
    (∑ x:X,q (H,x)*payoff Q p H x)=
    ∑ a:M,q (H,p.decoder H (p.feedback H) a)*mass Q p.encoder (p.feedback H) (p.decoder H (p.feedback H) a) a := by
  simp_rw [payoff_rearrange,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (p.decoder H (p.feedback H) a)]
  · simp
  · intro x _ hx;simp [Ne.symm hx]
  · simp

theorem weighted_score_upper (Q:B→Y→ℝ) (p:Protocol X B Y M) (q:ContextPoint X→ℝ) :
    weightedScore Q p q ≤ weightedEnvelope Q p.encoder q := by
  unfold weightedScore weightedEnvelope
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro H _
  rw [weighted_context_identity]
  apply le_trans _ (weighted_feedback_bound Q p.encoder q H (p.feedback H))
  exact sum_le_sum fun a _=>weighted_peak_bound Q p.encoder q H (p.feedback H) a _

theorem weighted_score_attained (Q:B→Y→ℝ) (e:Y→X→M) (q:ContextPoint X→ℝ) :
    weightedScore Q (weightedGreedy Q e q) q=weightedEnvelope Q e q := by
  unfold weightedScore weightedEnvelope
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl;intro H _
  rw [weighted_context_identity]
  exact sum_congr rfl fun a _=>weighted_decoder_attains Q e q H _ a

/-- Nature may assign different masses to the two endpoints of each context. -/
def FamilyPrior (C:Set (ContextPoint X)) (q:ContextPoint X→ℝ) : Prop :=
    (∀ i,0≤q i) ∧ (∑ i,q i=1) ∧ (∀ i,i∉C→q i=0)

def familyPriorSet (C:Set (ContextPoint X)) : Set (ContextPoint X→ℝ) :=
  {q | FamilyPrior C q}

theorem family_prior_convex (C:Set (ContextPoint X)) :
    Convex ℝ (familyPriorSet C) := by
  intro q hq r hr a b ha hb hs
  obtain ⟨QN,QS,QZ⟩:=hq
  obtain ⟨RN,RS,RZ⟩:=hr
  constructor
  · intro i;change 0≤a*q i+b*r i
    exact add_nonneg (mul_nonneg ha (QN i)) (mul_nonneg hb (RN i))
  constructor
  · change (∑ i,(a*q i+b*r i))=1
    rw [sum_add_distrib,←mul_sum,←mul_sum,QS,RS,mul_one,mul_one,hs]
  · intro i hi;change a*q i+b*r i=0
    rw [QZ i hi,RZ i hi];ring

theorem family_prior_dirac (C:Set (ContextPoint X)) (i:ContextPoint X) (hi:i∈C) :
    FamilyPrior C (fun j=>if j=i then 1 else 0) := by
  refine ⟨fun j=>by change 0≤(if j=i then (1:ℝ) else 0);split <;> norm_num,by simp,?_⟩
  intro j hj
  change (if j=i then (1:ℝ) else 0)=0
  rw [if_neg];exact fun e=>hj (e.symm ▸ hi)

def purePlanScore (Q:B→Y→ℝ) (q:ContextPoint X→ℝ) (t:Tables X B Y M) : ℝ :=
  weightedScore Q (tableProtocol t) q

theorem pure_plan_image_convex (Q:B→Y→ℝ) (C:Set (ContextPoint X)) :
    Convex ℝ ((fun q=>purePlanScore (M:=M) Q q) '' familyPriorSet C) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨q,hq,rfl⟩:=hx
  obtain ⟨r,hr,rfl⟩:=hy
  refine ⟨a • q+b • r,family_prior_convex C hq hr ha hb hab,?_⟩
  ext t
  unfold purePlanScore weightedScore
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib]
  simp_rw [mul_assoc,←mul_sum]

theorem prior_threshold_to_mixture (Q:B→Y→ℝ) (C:Set (ContextPoint X)) (CN:C.Nonempty) (v:ℝ)
    (H:∀ q,FamilyPrior C q→∃ e:Y→X→M,v≤weightedEnvelope Q e q) :
    ∃ w:Tables X B Y M→ℝ,(∀ t,0≤w t)∧(∑ t,w t=1)∧
      ∀ i∈C,v≤∑ t,w t*payoff Q (tableProtocol t) i.1 i.2 := by
  classical
  let K : Set (Tables X B Y M→ℝ) := (fun q=>purePlanScore Q q) '' familyPriorSet C
  have kv : Convex ℝ K := pure_plan_image_convex Q C
  obtain ⟨i,hi⟩:=CN
  have kn : K.Nonempty := ⟨_,⟨_,family_prior_dirac C i hi,rfl⟩⟩
  have Kpass : ∀ x∈K,∃ t,v≤x t := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨e,he⟩:=H q hq
    let p:=weightedGreedy Q e q
    let t:Tables X B Y M:=(p.feedback,(fun a=>p.encoder a.1 a.2,fun a=>p.decoder a.1 a.2.1 a.2.2))
    refine ⟨t,?_⟩
    change v≤weightedScore Q p q
    rw [weighted_score_attained];exact he
  obtain ⟨w,wn,ws,wv⟩:=DecisionStoppingMinimax.robust_mixture_threshold K kv kn v Kpass
  refine ⟨w,wn,ws,fun j hj=>?_⟩
  have E:=wv (purePlanScore Q (fun k=>if k=j then 1 else 0)) ⟨_,family_prior_dirac C j hj,rfl⟩
  simpa [purePlanScore,weightedScore] using E

def SharedFamilyPass (Q:B→Y→ℝ) (C:Set (ContextPoint X)) (v:ℝ) : Prop :=
  ∃ (U:Type) (I:Fintype U) (p:U→StochasticProtocol X B Y M) (w:U→ℝ),
    (∀ u,0≤w u) ∧ (@Finset.univ U I).sum w=1 ∧
      ∀ i∈C,v≤(@Finset.univ U I).sum (fun u=>w u*stochPay Q (p u) i.1 i.2)

theorem shared_family_threshold (Q:B→Y→ℝ) (C:Set (ContextPoint X)) (CN:C.Nonempty) (v:ℝ) :
    SharedFamilyPass (M:=M) Q C v ↔
      ∀ q,FamilyPrior C q→∃ e:Y→X→M,v≤weightedEnvelope Q e q := by
  classical
  constructor
  · rintro ⟨U,I,p,w,WN,WS,H⟩ q ⟨QN,QS,QZ⟩
    letI:=I
    obtain ⟨e,_,he⟩:=exists_max_image univ (fun e:Y→X→M=>weightedEnvelope Q e q) univ_nonempty
    refine ⟨e,?_⟩
    have J (u:U) : (∑ i,q i*stochPay Q (p u) i.1 i.2)≤weightedEnvelope Q e q := by
      simp_rw [pure_mixture_exact Q (p u),mul_sum]
      rw [sum_comm]
      have E : (∑ t:Tables X B Y M,∑ i,q i*(protocolWeight (p u) t*payoff Q (tableProtocol t) i.1 i.2))=
          ∑ t,protocolWeight (p u) t*weightedScore Q (tableProtocol t) q := by
        apply sum_congr rfl;intro t _;rw [weightedScore,mul_sum]
        exact sum_congr rfl fun i _=>by ring
      rw [E]
      calc
        _ ≤ ∑ t,protocolWeight (p u) t*weightedEnvelope Q e q :=
          sum_le_sum fun t _=>mul_le_mul_of_nonneg_left ((weighted_score_upper Q (tableProtocol t) q).trans (he _ (mem_univ _))) (protocol_weight_nonneg (p u) t)
        _ = _ := by rw [←sum_mul,protocol_weight_sum,one_mul]
    calc
      v = ∑ i,q i*v := by rw [←sum_mul,QS,one_mul]
      _ ≤ ∑ i,q i*(∑ u,w u*stochPay Q (p u) i.1 i.2) := by
        apply sum_le_sum;intro i _
        by_cases hi:i∈C
        · exact mul_le_mul_of_nonneg_left (H i hi) (QN i)
        · simp [QZ i hi]
      _ = ∑ u,w u*(∑ i,q i*stochPay Q (p u) i.1 i.2) := by
        simp_rw [mul_sum];rw [sum_comm]
        exact sum_congr rfl fun u _=>sum_congr rfl fun i _=>by ring
      _ ≤ ∑ u,w u*weightedEnvelope Q e q := sum_le_sum fun u _=>mul_le_mul_of_nonneg_left (J u) (WN u)
      _ = _ := by rw [←sum_mul,WS,one_mul]
  · intro H
    obtain ⟨w,WN,WS,V⟩:=prior_threshold_to_mixture Q C CN v H
    refine ⟨_,inferInstance,fun t=>pureStochastic (tableProtocol t),w,WN,WS,fun i hi=>?_⟩
    simp_rw [pureStochastic_pay];exact V i hi

#print axioms weighted_score_upper
#print axioms weighted_score_attained
#print axioms prior_threshold_to_mixture
#print axioms shared_family_threshold
end
end DecisionNoisyFeedback
