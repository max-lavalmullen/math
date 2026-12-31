import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace DecisionStoppingBlackwell
noncomputable section
open Finset
universe u
variable {S A B C D:Type u} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

def Stochastic (K:A→B→ℝ):Prop := (∀ a b,0≤K a b) ∧ (∀ a,∑ b,K a b=1)
def compose (P:S→A→ℝ) (K:A→B→ℝ):S→B→ℝ:=fun s b=>∑ a,P s a*K a b
def Dominates (P:S→A→ℝ) (Q:S→B→ℝ):Prop := ∃ K:A→B→ℝ,Stochastic K ∧ compose P K=Q

theorem compose_assoc (P:S→A→ℝ) (K:A→B→ℝ) (L:B→C→ℝ):
    compose (compose P K) L=compose P (compose K L):=by
  funext s c
  unfold compose
  simp_rw [sum_mul,mul_sum, mul_assoc]
  rw [sum_comm]

theorem stochastic_compose (K:A→B→ℝ) (L:B→C→ℝ) (HK:Stochastic K) (HL:Stochastic L):
    Stochastic (compose K L):=by
  constructor
  · intro a c
    exact sum_nonneg fun b _=>mul_nonneg (HK.1 a b) (HL.1 b c)
  · intro a
    unfold compose
    rw [sum_comm]
    simp_rw [←mul_sum,HL.2,mul_one]
    exact HK.2 a

theorem dominates_trans {P:S→A→ℝ} {Q:S→B→ℝ} {R:S→C→ℝ}
    (PQ:Dominates P Q) (QR:Dominates Q R):Dominates P R:=by
  obtain ⟨K,HK,EK⟩:=PQ
  obtain ⟨L,HL,EL⟩:=QR
  exact ⟨compose K L,stochastic_compose K L HK HL,by rw [←compose_assoc,EK,EL]⟩

def identityKernel [DecidableEq A] (a b:A):ℝ:=if a=b then 1 else 0

theorem dominates_refl (P:S→A→ℝ):Dominates P P:=by
  classical
  refine ⟨identityKernel,⟨?_,?_⟩,?_⟩
  · intro a b;unfold identityKernel;split_ifs <;> norm_num
  · intro a;simp [identityKernel]
  · funext s a;unfold compose identityKernel
    simp [mul_ite]

def productKernel (K:A→B→ℝ) (L:A→C→ℝ):A→B×C→ℝ:=fun a z=>K a z.1*L a z.2

theorem stochastic_product (K:A→B→ℝ) (L:A→C→ℝ) (HK:Stochastic K) (HL:Stochastic L):
    Stochastic (productKernel K L):=by
  constructor
  · intro a z;exact mul_nonneg (HK.1 a z.1) (HL.1 a z.2)
  · intro a;unfold productKernel
    rw [Fintype.sum_prod_type]
    simp_rw [←mul_sum,HL.2,mul_one]
    exact HK.2 a

def fstMarginal (P:S→B×C→ℝ):S→B→ℝ:=fun s b=>∑ c,P s (b,c)
def sndMarginal (P:S→B×C→ℝ):S→C→ℝ:=fun s c=>∑ b,P s (b,c)

theorem product_fst (P:S→A→ℝ) (K:A→B→ℝ) (L:A→C→ℝ) (HL:Stochastic L):
    fstMarginal (compose P (productKernel K L))=compose P K:=by
  funext s b
  unfold fstMarginal compose productKernel
  rw [sum_comm]
  simp_rw [←mul_assoc,←mul_sum,HL.2,mul_one]

theorem product_snd (P:S→A→ℝ) (K:A→B→ℝ) (L:A→C→ℝ) (HK:Stochastic K):
    sndMarginal (compose P (productKernel K L))=compose P L:=by
  funext s c
  unfold sndMarginal compose productKernel
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  calc
    (∑ b,P s a*(K a b*L a c)) = ∑ b,(P s a*L a c)*K a b := by
      apply sum_congr rfl;intro b _;ring
    _ = P s a*L a c:=by rw [←mul_sum,HK.2,mul_one]

theorem dominates_fst (P:S→B×C→ℝ):Dominates P (fstMarginal P):=by
  classical
  refine ⟨fun z b=>if z.1=b then 1 else 0,⟨?_,?_⟩,?_⟩
  · intro z b;change 0≤(if z.1=b then (1:ℝ) else 0);split_ifs <;> norm_num
  · intro z;simp
  · funext s b;unfold compose fstMarginal
    rw [Fintype.sum_prod_type]
    rw [sum_comm]
    simp

theorem dominates_snd (P:S→B×C→ℝ):Dominates P (sndMarginal P):=by
  classical
  refine ⟨fun z c=>if z.2=c then 1 else 0,⟨?_,?_⟩,?_⟩
  · intro z c;change 0≤(if z.2=c then (1:ℝ) else 0);split_ifs <;> norm_num
  · intro z;simp
  · funext s c;unfold compose sndMarginal
    rw [Fintype.sum_prod_type]
    simp

/-- A common dominating experiment can produce an exact joint of the two channels,
by independent garblings conditional on its output. -/
theorem common_joint {P:S→A→ℝ} {Q:S→B→ℝ} {R:S→C→ℝ}
    (PQ:Dominates P Q) (PR:Dominates P R):
    ∃ J:S→B×C→ℝ, fstMarginal J=Q ∧ sndMarginal J=R ∧ Dominates P J:=by
  obtain ⟨K,HK,EK⟩:=PQ
  obtain ⟨L,HL,EL⟩:=PR
  refine ⟨compose P (productKernel K L),?_,?_,⟨productKernel K L,stochastic_product K L HK HL,rfl⟩⟩
  · rw [product_fst _ _ _ HL,EK]
  · rw [product_snd _ _ _ HK,EL]

theorem stochastic_channel_compose [Fintype S] (P:S→A→ℝ) (K:A→B→ℝ)
    (HP:Stochastic P) (HK:Stochastic K):Stochastic (compose P K):=stochastic_compose P K HP HK

#print axioms common_joint
end
end DecisionStoppingBlackwell
