import MathProofs.CorrelationGapTwoSureAffineSpikePositive
namespace MathProofs.TwoSureAffineSpike
open Finset
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

/-- First-label recursion for the uniform revealed-order expectation of a test function. -/
def KnownRec (F:Stages ι)(K:Finset ι → (ℝ → ℝ) → ℝ):Prop:=
  (∀f,K ∅ f=f 0) ∧
  ∀S f,(S.card:ℝ)*K S f=∑i∈S,K (S.erase i) (fun x=>f (F i x))

theorem known_rec_compare (F G:Stages ι)(a e:ι → ℝ)(v:ℝ)
    (P:StagePair F G a e v)(K L:Finset ι → (ℝ → ℝ) → ℝ)
    (KF:KnownRec F K)(LG:KnownRec G L):
    ∀S f g,(∀s t,0 ≤ s → s ≤ t → g s ≤ f t) → L S g ≤ K S f:=by
  intro S
  induction S using Finset.strongInductionOn
  · rename_i S ih
    intro f g C
    by_cases E:S=∅
    · subst S;rw [KF.1,LG.1];exact C 0 0 le_rfl le_rfl
    · have N:(0:ℝ) < S.card:=by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr E)
      have V:∑i∈S,L (S.erase i) (fun x=>g (G i x)) ≤ 
          ∑i∈S,K (S.erase i) (fun x=>f (F i x)):=by
        apply sum_le_sum
        intro i hi
        apply ih (S.erase i) (erase_ssubset hi)
        intro s t s0 st
        have A:=P.bounds i s s0
        have B:=P.lip i s t s0 st
        exact C _ _ A.1 (A.2.1.trans (sub_nonneg.mp B.1))
      rw [←LG.2,←KF.2] at V
      exact le_of_mul_le_mul_left V N

theorem known_rec_lower (G:Stages ι)(L:Finset ι → (ℝ → ℝ) → ℝ)(LG:KnownRec G L)
    (G0:∀i t,0 ≤ t → 0 ≤ G i t):
    ∀S f c,(∀t,0 ≤ t → c ≤ f t) → c ≤ L S f:=by
  intro S
  induction S using Finset.strongInductionOn
  · rename_i S ih
    intro f c C
    by_cases E:S=∅
    · subst S;rw [LG.1];exact C 0 le_rfl
    · have N:(0:ℝ) < S.card:=by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr E)
      have V:(∑i∈S,c) ≤ ∑i∈S,L (S.erase i) (fun x=>f (G i x)):=by
        apply sum_le_sum
        intro i hi
        apply ih (S.erase i) (erase_ssubset hi)
        intro t t0
        exact C _ (G0 i t t0)
      rw [sum_const,nsmul_eq_mul,←LG.2] at V
      exact le_of_mul_le_mul_left V N

theorem known_rec_label_lower (G:Stages ι)(m:ι → ℝ)
    (L:Finset ι → (ℝ → ℝ) → ℝ)(LG:KnownRec G L)
    (B:∀i t,0 ≤ t → t ≤ G i t ∧ m i ≤ G i t)(i:ι)(mi:0 ≤ m i):
    ∀S,i∈S → ∀f c,(∀t,m i ≤ t → c ≤ f t) → c ≤ L S f:=by
  intro S
  induction S using Finset.strongInductionOn
  · rename_i S ih
    intro hi f c C
    have N:(0:ℝ) < S.card:=by exact_mod_cast card_pos.mpr ⟨i,hi⟩
    have V:(∑j∈S,c) ≤ ∑j∈S,L (S.erase j) (fun x=>f (G j x)):=by
      apply sum_le_sum
      intro j hj
      by_cases E:j=i
      · subst j
        apply known_rec_lower G L LG (fun k t t0=>t0.trans (B k t t0).1)
        intro t t0
        exact C _ (B i t t0).2
      · apply ih (S.erase j) (erase_ssubset hj) (mem_erase.mpr ⟨Ne.symm E,hi⟩)
        intro t T
        exact C _ (T.trans (B j t (mi.trans T)).1)
    rw [sum_const,nsmul_eq_mul,←LG.2] at V
    exact le_of_mul_le_mul_left V N

theorem finite_rec_pair_retention (isAffine:ι → Bool)(a p q:ι → ℝ)(v:ℝ)(v0:0 ≤ v)
    (A:∀i,0 ≤ a i)(P0:∀i,0 < p i)(P1:∀i,p i ≤ 1)(Q:∀i,q i ≤ v)
    (H J:Finset ι → ℝ)(H0:H ∅=0)(J0:J ∅=0)
    (HF:∀S,(S.card:ℝ)*H S=∑i∈S,refStage isAffine a q i (H (S.erase i)))
    (JF:∀S,(S.card:ℝ)*J S=∑i∈S,approxStage isAffine a p q i (J (S.erase i)))
    (K L:Finset ι → (ℝ → ℝ) → ℝ)(KF:KnownRec (refStage isAffine a q) K)
    (LG:KnownRec (approxStage isAffine a p q) L)
    (S:Finset ι)(i:ι)(hi:i∈S)(M:0 < stageMean isAffine a q i)
    (R0:sumA a S/2+v ≤ K S id)(C:(4000/4173:ℝ) < H S/K S id):
    (4000/4173:ℝ)-budget (errorSize isAffine p) S+
       diagonal a (errorSize isAffine p) S/(2*K S id) < J S/L S id:=by
  have P:=spike_stage_pair isAffine a p q v A P0 P1 Q
  have rP:0 < L S id:=M.trans_le (known_rec_label_lower _ _ L LG
    (finite_stage_ge isAffine a p q A P0 P1) i M.le S hi id _ (fun t ht=>ht))
  have rR:=known_rec_compare _ _ a _ v P K L KF LG S id id (fun s t _ h=>h)
  apply ratio_pair_transfer (H S) (K S id) (J S) (L S id) (sumA a S) v
    (budget (errorSize isAffine p) S) (diagonal a (errorSize isAffine p) S)
  · exact sum_nonneg (fun i _=>P.a0 i)
  · exact v0
  · exact sum_nonneg (fun i _=>P.e0 i)
  · exact sum_nonneg (fun i _=>mul_nonneg (P.a0 i) (P.e0 i))
  · exact R0
  · exact rP.trans_le rR
  · exact rP
  · exact (hidden_perturbation _ _ a _ v v0 P H J H0 J0 HF JF S).1
  · exact rR
  · exact C
  · exact hidden_pair_perturbation _ _ a _ v v0 P H J H0 J0 HF JF S

#print axioms known_rec_compare
#print axioms known_rec_lower
#print axioms known_rec_label_lower
#print axioms finite_rec_pair_retention
end
end MathProofs.TwoSureAffineSpike
