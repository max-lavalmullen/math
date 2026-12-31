import MathProofs.DecisionFeedbackOperational
namespace DecisionFeedback
open Finset
noncomputable section
variable {X B M : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype M] [DecidableEq M] [Nonempty M]

def cell (e:B→X→M) (H:Finset X) (b:B) (z:M) : Finset X :=
  H.filter fun x=>e b x=z

def uniformDecode (e:B→X→M) (H:Finset X) (b:B) (z:M) (x:X) : ℝ :=
  if (cell e H b z).Nonempty then
    if x∈cell e H b z then 1/((cell e H b z).card:ℝ) else 0
  else if x=Classical.choice ‹Nonempty X› then 1 else 0

theorem uniformDecode_nonneg (e:B→X→M) (H:Finset X) (b:B) (z:M) (x:X) :
    0≤uniformDecode e H b z x := by
  unfold uniformDecode
  split_ifs <;> positivity

theorem uniformDecode_sum (e:B→X→M) (H:Finset X) (b:B) (z:M) :
    (∑ x:X,uniformDecode e H b z x)=1 := by
  classical
  by_cases h:(cell e H b z).Nonempty
  · simp_rw [uniformDecode,if_pos h,←sum_filter]
    rw [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    have C : 0<((cell e H b z).card:ℝ):=by exact_mod_cast card_pos.mpr h
    field_simp [C.ne']
  · simp [uniformDecode,h]

def fairProtocol (e:B→X→M) : StochasticProtocol X B M where
  F H b := if b=bestFeedback e H then 1 else 0
  E a z := if z=e a.1 a.2 then 1 else 0
  D a x := uniformDecode e a.1 a.2.1 a.2.2 x
  FN := by intro _ _;split_ifs <;> positivity
  FS := by intro;simp
  EN := by intro _ _;split_ifs <;> positivity
  ES := by intro;simp
  DN := fun a x=>uniformDecode_nonneg e a.1 a.2.1 a.2.2 x
  DS := fun a=>uniformDecode_sum e a.1 a.2.1 a.2.2

theorem fair_pay (e:B→X→M) (H:Finset X) (x:X) (HX:x∈H) :
    stochPay (fairProtocol e) H x=1/((cell e H (bestFeedback e H) (e (bestFeedback e H) x)).card:ℝ) := by
  unfold stochPay fairProtocol
  simp only
  rw [sum_eq_single (bestFeedback e H)]
  · simp only [if_pos rfl,one_mul]
    rw [sum_eq_single (e (bestFeedback e H) x)]
    · have h:x∈cell e H (bestFeedback e H) (e (bestFeedback e H) x):=mem_filter.mpr ⟨HX,rfl⟩
      simp [uniformDecode,h,show (cell e H (bestFeedback e H) (e (bestFeedback e H) x)).Nonempty from ⟨x,h⟩]
    · intro z _ hz;simp [hz]
    · simp
  · intro b _ hb;simp [hb]
  · simp

theorem pair_fair_exact (e:B→X→M) (H:Finset X) (HC:H.card=2) (x:X) (HX:x∈H) :
    stochPay (fairProtocol e) H x=(goodCount e H:ℝ)/2 := by
  classical
  rw [fair_pay e H x HX]
  let b:=bestFeedback e H
  have HN:H.Nonempty:=⟨x,HX⟩
  have C:=capped_count e H HN (Or.inl (by omega))
  rw [greedy_count] at C
  change branchScore e H b=goodCount e H at C
  by_cases h:1<(H.image (label e)).card
  · have eq : branchScore e H b=2:=by simpa [goodCount,h] using C
    have inj:Set.InjOn (e b) ↑H := card_image_iff.mp (eq.trans HC.symm)
    have E : cell e H b (e b x)={x} := by
      ext y
      constructor
      · intro hy
        exact mem_singleton.mpr (inj (mem_filter.mp hy).1 HX (mem_filter.mp hy).2)
      · rintro hy
        rw [mem_singleton] at hy
        subst y
        exact mem_filter.mpr ⟨HX,rfl⟩
    change 1/((cell e H b (e b x)).card:ℝ)=_
    rw [E,card_singleton,goodCount,if_pos h]
    norm_num
  · have eq : branchScore e H b=1:=by simpa [goodCount,h] using C
    have E : cell e H b (e b x)=H := by
      apply Subset.antisymm (filter_subset _ _)
      intro y hy
      apply mem_filter.mpr
      refine ⟨hy,?_⟩
      by_contra hn
      have c:1<(H.image (e b)).card:=one_lt_card.mpr ⟨e b y,mem_image_of_mem _ hy,e b x,mem_image_of_mem _ HX,hn⟩
      unfold branchScore at eq
      omega
    change 1/((cell e H b (e b x)).card:ℝ)=_
    rw [E,HC,goodCount,if_neg h]
    norm_num

theorem weighted_pair_fair {S:Type} [Fintype S] (e:S→B→X→M) (w:S→ℝ) (H:Finset X)
    (HC:H.card=2) (x:X) (HX:x∈H) :
    (∑ s,w s*stochPay (fairProtocol (e s)) H x)=(∑ s,w s*(goodCount (e s) H:ℝ))/2 := by
  rw [sum_div]
  apply sum_congr rfl;intro s _
  rw [pair_fair_exact _ H HC x HX]
  ring

theorem single_pair_upper (p:StochasticProtocol X B M) (H:Finset X) (HC:H.card=2) :
    (∑ x ∈ H,stochPay p H x)≤∑ t:Tables X B M,protocolWeight p t*(goodCount (tableProtocol t).encoder H:ℝ) := by
  simp_rw [pure_mixture_exact p]
  rw [sum_comm]
  simp_rw [←mul_sum,payoff_sum]
  apply sum_le_sum
  intro t _
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast capped_upper (tableProtocol t) H (card_pos.mp (by omega)) (Or.inl (by omega))) (protocol_weight_nonneg p t)

theorem arbitrary_pair_family_reduction {S:Type} [Fintype S] (p:S→StochasticProtocol X B M) (w:S→ℝ)
    (WN:∀ s,0≤w s) (H:Finset X) (HC:H.card=2) (R:ℝ)
    (G:∀ x∈H,R≤∑ s,w s*stochPay (p s) H x) :
    2*R≤∑ v:S×Tables X B M,(w v.1*protocolWeight (p v.1) v.2)*
      (goodCount (tableProtocol v.2).encoder H:ℝ) := by
  have A : 2*R≤∑ x∈H,∑ s,w s*stochPay (p s) H x := by
    calc
      _ = ∑ x∈H,R := by simp [HC]
      _ ≤ _ := sum_le_sum G
  rw [sum_comm] at A
  apply A.trans
  rw [Fintype.sum_prod_type]
  simp_rw [mul_assoc,←mul_sum]
  apply sum_le_sum;intro s _
  apply mul_le_mul_of_nonneg_left _ (WN s)
  exact single_pair_upper (p s) H HC

theorem composed_seed_sum {S:Type} [Fintype S] (p:S→StochasticProtocol X B M) (w:S→ℝ)
    (WS:∑ s,w s=1) :
    (∑ v:S×Tables X B M,w v.1*protocolWeight (p v.1) v.2)=1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [←mul_sum,protocol_weight_sum,mul_one]
  exact WS

#print axioms uniformDecode_sum
#print axioms pair_fair_exact
#print axioms arbitrary_pair_family_reduction
#print axioms composed_seed_sum
end
end DecisionFeedback
