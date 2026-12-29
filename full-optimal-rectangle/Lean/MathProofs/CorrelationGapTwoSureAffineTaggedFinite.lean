import MathProofs.CorrelationGapTwoSureAffineTaggedKnown
import MathProofs.CorrelationGapTwoSureAffineKnownRecursion
namespace MathProofs.TwoSureAffineEnvelope
open Finset MathProofs.TwoSureAffineSpike
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

def tagAffine : Tag ι → Bool
  | Sum.inl _=>true
  | Sum.inr _=>false
def tagA (a:ι → ℝ):Tag ι → ℝ
  | Sum.inl i=>a i
  | Sum.inr _=>0
def tagP (p:ι → ℝ):Tag ι → ℝ
  | Sum.inl i=>p i
  | Sum.inr _=>1
def tagQ (q:Bool → ℝ):Tag ι → ℝ
  | Sum.inl _=>0
  | Sum.inr b=>q b

theorem tagged_ref_eq (a:ι → ℝ)(q:Bool → ℝ):
    refStage tagAffine (tagA a) (tagQ q)=taggedRef a q:=by
  funext i t
  cases i  <;> simp [refStage,tagAffine,tagA,tagQ,taggedRef,affine]

theorem tagged_sums (a p:ι → ℝ)(S:Finset ι):
    sumA (tagA a) (twoSet S)=total a S ∧
    budget (errorSize tagAffine (tagP p)) (twoSet S)=total p S ∧
    diagonal (tagA a) (errorSize tagAffine (tagP p)) (twoSet S)=total (fun i=>a i*p i) S:=by
  constructor
  · unfold sumA total
    rw [sum_two_tags]
    simp [tagA]
  · constructor
    · unfold budget total
      rw [sum_two_tags]
      simp [errorSize,tagAffine,tagP]
    · unfold diagonal total
      rw [sum_two_tags]
      simp [errorSize,tagAffine,tagA,tagP]

theorem tagged_finite_bound (B:BoxBound ⟨0,1,0,3/2⟩)
    (a p:ι → ℝ)(q:Bool → ℝ)(A:∀i,0 ≤ a i)(P0:∀i,0 < p i)(P1:∀i,p i ≤ 1)
    (u0:0 ≤ q false)(uv:q false ≤ q true)
    (H J:Finset (Tag ι) → ℝ)(H0:H ∅=0)(J0:J ∅=0)
    (HF:∀S,(S.card:ℝ)*H S=∑i∈S,taggedRef a q i (H (S.erase i)))
    (JF:∀S,(S.card:ℝ)*J S=∑i∈S,approxStage tagAffine (tagA a) (tagP p) (tagQ q) i (J (S.erase i)))
    (K L:Finset (Tag ι) → (ℝ → ℝ) → ℝ)(KF:KnownRec (taggedRef a q) K)
    (LG:KnownRec (approxStage tagAffine (tagA a) (tagP p) (tagQ q)) L)
    (S:Finset ι)(N:0 < total a S):
    (4000/4173:ℝ)-total p S+total (fun i=>a i*p i) S/(2*K (twoSet S) id) < 
      J (twoSet S)/L (twoSet S) id:=by
  have v0:0 ≤ q true:=u0.trans uv
  have AA:∀i,0 ≤ tagA a i:=by intro i;cases i  <;> simp [tagA,A]
  have PP:∀i,0 < tagP p i:=by intro i;cases i  <;> simp [tagP,P0]
  have PP':∀i,tagP p i ≤ 1:=by intro i;cases i  <;> simp [tagP,P1]
  have QQ:∀i:Tag ι,tagQ q i ≤ q true:=by
    intro i
    cases i with
    | inl i=>exact v0
    | inr b=>cases b  <;> simp [tagQ,uv]
  have HE:=two_hidden_value a q H H0 HF S
  have KE:=two_known_tag_value a q K KF.1 KF.2 S
  have C:(4000/4173:ℝ) < H (twoSet S)/K (twoSet S) id:=by
    rw [HE,KE]
    exact subset_retention_positive B S a (fun i _=>A i) N _ _ u0 uv
  have R0:sumA (tagA a) (twoSet S)/2+q true ≤ K (twoSet S) id:=by
    rw [(tagged_sums a p S).1,KE]
    exact (by linarith only [subsetHidden_lower S a (q false) (q true)] :
      total a S/2+q true ≤ subsetHidden S a (q false) (q true)).trans
      (subsetRevealed_ge_hidden S a _ _)
  have ex:∃i∈S,0 < a i:=by
    by_contra E
    push_neg at E
    exact (not_lt_of_ge (sum_nonpos E)) N
  obtain ⟨i,hi,ai⟩:=ex
  have hi':Sum.inl i∈twoSet S:=by simp [twoSet,oneSet,affSet,leftEmb,hi]
  have M:0 < stageMean tagAffine (tagA a) (tagQ q) (Sum.inl i):=ai
  rw [←tagged_ref_eq a q] at HF KF
  have Z:=finite_rec_pair_retention tagAffine (tagA a) (tagP p) (tagQ q) (q true) v0
    AA PP PP' QQ H J H0 J0 HF JF K L KF LG (twoSet S) (Sum.inl i) hi' M R0 C
  rwa [(tagged_sums a p S).2.1,(tagged_sums a p S).2.2] at Z

theorem tagged_rare_retention (B:BoxBound ⟨0,1,0,3/2⟩)
    (a p:ι → ℝ)(q:Bool → ℝ)(A:∀i,0 ≤ a i)(P0:∀i,0 < p i)(P1:∀i,p i ≤ 1)
    (u0:0 ≤ q false)(uv:q false ≤ q true)
    (H J:Finset (Tag ι) → ℝ)(H0:H ∅=0)(J0:J ∅=0)
    (HF:∀S,(S.card:ℝ)*H S=∑i∈S,taggedRef a q i (H (S.erase i)))
    (JF:∀S,(S.card:ℝ)*J S=∑i∈S,approxStage tagAffine (tagA a) (tagP p) (tagQ q) i (J (S.erase i)))
    (K L:Finset (Tag ι) → (ℝ → ℝ) → ℝ)(KF:KnownRec (taggedRef a q) K)
    (LG:KnownRec (approxStage tagAffine (tagA a) (tagP p) (tagQ q)) L)
    (S:Finset ι)(N:0 < total a S)(E:total p S ≤ 1/1200):
    (267+4*Real.sqrt 102)/321 < J (twoSet S)/L (twoSet S) id:=by
  have Z:=tagged_finite_bound B a p q A P0 P1 u0 uv H J H0 J0 HF JF K L KF LG S N
  have R:0 < K (twoSet S) id:=by
    rw [two_known_tag_value a q K KF.1 KF.2]
    have T:=subsetHidden_lower S a (q false) (q true)
    have V:=subsetRevealed_ge_hidden S a (q false) (q true)
    linarith only [T,V,N,u0,uv]
  exact rare_probability_retention _ _ _ _ _ E (sum_nonneg (fun i _=>mul_nonneg (A i) (P0 i).le)) R Z

#print axioms tagged_ref_eq
#print axioms tagged_sums
#print axioms tagged_finite_bound
#print axioms tagged_rare_retention
end
end MathProofs.TwoSureAffineEnvelope
