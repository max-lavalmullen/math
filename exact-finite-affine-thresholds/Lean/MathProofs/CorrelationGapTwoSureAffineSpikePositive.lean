import MathProofs.CorrelationGapTwoSureAffineSpikeAverage
namespace MathProofs.TwoSureAffineSpike
open Finset
noncomputable section
set_option maxHeartbeats 0
variable {ι κ:Type*} [DecidableEq ι]

theorem spike_ge_input_mean (a p t:ℝ)(a0:0≤a)(p0:0<p)(p1:p≤1)(t0:0≤t):
    t≤spike a p t ∧ a≤spike a p t:=by
  have E:p*(a/p)=a:=by field_simp [ne_of_gt p0]
  have A:=mul_le_mul_of_nonneg_left (le_max_right (a/p) t) p0.le
  have B:=mul_le_mul_of_nonneg_left (le_max_left (a/p) t) p0.le
  have C:=mul_nonneg (sub_nonneg.mpr p1) t0
  unfold spike
  constructor <;> linarith only [A,B,C,E]

def stageMean (isAffine:ι→Bool)(a q:ι→ℝ)(i:ι):ℝ:=
  if isAffine i then a i else q i

theorem finite_stage_ge (isAffine:ι→Bool)(a p q:ι→ℝ)
    (A:∀i,0≤a i)(P0:∀i,0<p i)(P1:∀i,p i≤1)(i:ι)(t:ℝ)(t0:0≤t):
    t≤approxStage isAffine a p q i t ∧ stageMean isAffine a q i≤approxStage isAffine a p q i t:=by
  unfold approxStage stageMean
  by_cases E:isAffine i=true
  · simpa only [E,if_true] using spike_ge_input_mean (a i) (p i) t (A i) (P0 i) (P1 i) t0
  · have F:isAffine i=false:=Bool.eq_false_of_not_eq_true E
    simp only [F,Bool.false_eq_true,if_false]
    exact ⟨le_max_right _ _,le_max_left _ _⟩

theorem composition_ge_mean (G:Stages ι)(m:ι→ℝ)
    (L:∀i t,0≤t→t≤G i t ∧ m i≤G i t):
    ∀order:List ι,0≤compose G order ∧ ∀i∈order,m i≤compose G order:=by
  intro order
  induction order with
  | nil=>simp [compose]
  | cons j order ih=>
    have H:=L j (compose G order) ih.1
    change 0≤G j (compose G order) ∧ ∀i∈j::order,m i≤G j (compose G order)
    refine ⟨ih.1.trans H.1,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact H.2
    · exact (ih.2 i hi).trans H.1

theorem ordinary_known_positive (isAffine:ι→Bool)(a p q:ι→ℝ)
    (A:∀i,0≤a i)(P0:∀i,0<p i)(P1:∀i,p i≤1)
    (T:Finset κ)(w:κ→ℝ)(order:κ→List ι)(W:∀k∈T,0≤w k)
    (i:ι)(k:κ)(kT:k∈T)(w0:0<w k)(iO:i∈order k)(M:0<stageMean isAffine a q i):
    0<∑j∈T,w j*compose (approxStage isAffine a p q) (order j):=by
  have L:=composition_ge_mean (approxStage isAffine a p q) (stageMean isAffine a q)
    (finite_stage_ge isAffine a p q A P0 P1)
  have K:0<w k*compose (approxStage isAffine a p q) (order k):=
    mul_pos w0 (M.trans_le ((L (order k)).2 i iO))
  exact K.trans_le (Finset.single_le_sum (fun j hj=>mul_nonneg (W j hj) (L (order j)).1) kT)

/-- The finite-law comparison with nonzero mean guarantees positive
revealed payoff. All labels in the ordinary panel retain their means. -/
theorem ordinary_pair_transfer (isAffine:ι→Bool)(a p q:ι→ℝ)(v:ℝ)(v0:0≤v)
    (A:∀i,0≤a i)(P0:∀i,0<p i)(P1:∀i,p i≤1)(Q:∀i,q i≤v)
    (H J:Finset ι→ℝ)(H0:H ∅=0)(J0:J ∅=0)
    (HF:∀S,(S.card:ℝ)*H S=∑i∈S,refStage isAffine a q i (H (S.erase i)))
    (JF:∀S,(S.card:ℝ)*J S=∑i∈S,approxStage isAffine a p q i (J (S.erase i)))
    (S:Finset ι)(T:Finset κ)(w:κ→ℝ)(order:κ→List ι)
    (W:∀k∈T,0≤w k)(i:ι)(k:κ)(kT:k∈T)(w0:0<w k)(iO:i∈order k)
    (M:0<stageMean isAffine a q i)(R r:ℝ)
    (RE:R=∑k∈T,w k*compose (refStage isAffine a q) (order k))
    (rE:r=∑k∈T,w k*compose (approxStage isAffine a p q) (order k))
    (R0:sumA a S/2+v≤R)
    (B:(4000/4173:ℝ)<H S/R):
    (4000/4173:ℝ)-budget (errorSize isAffine p) S+
        diagonal a (errorSize isAffine p) S/(2*R)<J S/r:=by
  have P:=spike_stage_pair isAffine a p q v A P0 P1 Q
  have rP:0<r:=by rw [rE];exact ordinary_known_positive isAffine a p q A P0 P1 T w order W i k kT w0 iO M
  have Rle:r≤R:=by rw [RE,rE];exact known_average_mono _ _ a _ v v0 P T w order W
  exact finite_pair_retention _ _ a _ v v0 P H J H0 J0 HF JF S T w order W R r RE rE R0 (rP.trans_le Rle) rP B

#print axioms spike_ge_input_mean
#print axioms finite_stage_ge
#print axioms composition_ge_mean
#print axioms ordinary_known_positive
#print axioms ordinary_pair_transfer
end
end MathProofs.TwoSureAffineSpike
