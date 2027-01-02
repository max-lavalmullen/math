import MathProofs.DecisionDispatchFullRobust
import MathProofs.DecisionDispatchIntegrated
import Mathlib.Data.ZMod.Basic
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
def uniformFacts (x:J→Bool):ℝ:=1/(Fintype.card (J→Bool):ℝ)
def negBitEquiv : Bool≃Bool where
  toFun:=Bool.not
  invFun:=Bool.not
  left_inv:=by intro b;cases b <;> rfl
  right_inv:=by intro b;cases b <;> rfl
def flipCoordinate (j:J):(J→Bool)≃(J→Bool) :=
  Equiv.piCongrRight (fun i=>if i=j then negBitEquiv else Equiv.refl Bool)
theorem flip_coordinate_apply (j i:J) (x:J→Bool) :
    flipCoordinate j x i=if i=j then !(x i) else x i := by
  unfold flipCoordinate
  by_cases h:i=j <;> simp [h,negBitEquiv]
theorem bit_sign_not (b:Bool):bitSign (!b)= -bitSign b:=by cases b <;> norm_num [bitSign]
theorem uniform_facts_sum : (∑ x:J→Bool,uniformFacts x)=1 := by
  unfold uniformFacts
  have P:0<(Fintype.card (J→Bool):ℝ):=by exact_mod_cast Fintype.card_pos (α:=J→Bool)
  rw [sum_const,card_univ,nsmul_eq_mul]
  field_simp
theorem uniform_facts_fair (i:J):
    (∑ x:J→Bool,uniformFacts x*bitSign (x i))=0 := by
  let F: (J→Bool)→ℝ:=fun x=>uniformFacts x*bitSign (x i)
  have H:=Equiv.sum_comp (flipCoordinate i) F
  have E (x:J→Bool):F (flipCoordinate i x)= -F x:=by
    unfold F uniformFacts
    rw [flip_coordinate_apply,if_pos rfl,bit_sign_not];ring
  simp_rw [E,sum_neg_distrib] at H
  unfold F at H;linarith
theorem uniform_facts_pair (i j:J):
    (∑ x:J→Bool,uniformFacts x*bitSign (x i)*bitSign (x j))=if i=j then 1 else 0 := by
  by_cases h:i=j
  · subst j
    simp only [if_pos rfl]
    have E (x:J→Bool):uniformFacts x*bitSign (x i)*bitSign (x i)=uniformFacts x:=by
      cases hx:x i <;> norm_num [bitSign,hx] <;> ring
    simp_rw [E];exact uniform_facts_sum
  · rw [if_neg h]
    let F:(J→Bool)→ℝ:=fun x=>uniformFacts x*bitSign (x i)*bitSign (x j)
    have H:=Equiv.sum_comp (flipCoordinate i) F
    have E (x:J→Bool):F (flipCoordinate i x)= -F x:=by
      unfold F uniformFacts
      rw [flip_coordinate_apply,flip_coordinate_apply,if_pos rfl,if_neg (Ne.symm h),bit_sign_not];ring
    simp_rw [E,sum_neg_distrib] at H
    unfold F at H;linarith
def signFlip (s:J→ℝ):(J→Bool)≃(J→Bool):=
  Equiv.piCongrRight (fun i=>if s i=1 then Equiv.refl Bool else negBitEquiv)
theorem sign_flip_value (s:J→ℝ) (hs:∀ i,s i=1∨s i= -1) (x:J→Bool) (i:J):
    bitSign (signFlip s x i)=s i*bitSign (x i) := by
  unfold signFlip
  rcases hs i with h|h <;> cases b:x i <;> norm_num [h,b,negBitEquiv,bitSign]
def iidSlice (r d:ℝ):ℝ :=
  ∑ x:J→Bool,uniformFacts x*sliceScore (Fintype.card J:ℝ) r d |∑ i,bitSign (x i)|
theorem iid_envelope_constant (r d:ℝ) (hn:0<Fintype.card J) (s:J→ℝ) (hs:∀i,s i=1∨s i= -1):
    dispatchEnvelope uniformFacts (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun x i=>x i) s=iidSlice (J:=J) r d := by
  rw [symmetric_envelope_slice _ _ _ hs r d hn]
  unfold iidSlice
  rw [←Equiv.sum_comp (signFlip s) (fun x:J→Bool=>uniformFacts x*sliceScore (Fintype.card J:ℝ) r d |∑ i,bitSign (x i)|)]
  apply sum_congr rfl;intro x _
  simp_rw [sign_flip_value s hs x]
  rfl
theorem iid_binary_optimum (r d:ℝ) (hn:0<Fintype.card J)
    (mass:d+(Fintype.card J:ℝ)*r=1):
    (∀ (e:J→(J→Bool)→Bool) (dec:J→Bool→Bool),dispatchSuccess uniformFacts (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun x i=>x i) e dec≤(1+iidSlice (J:=J) r d)/2)∧
    ∃ (e:J→(J→Bool)→Bool) (dec:J→Bool→Bool),dispatchSuccess uniformFacts (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun x i=>x i) e dec=(1+iidSlice (J:=J) r d)/2 := by
  have μn (x:J→Bool):0≤uniformFacts x:=by unfold uniformFacts;positivity
  constructor
  · intro e dec
    obtain ⟨s,hs,H⟩:=pure_formula_dominance uniformFacts (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun x i=>x i) e dec μn uniform_facts_fair
    rw [iid_envelope_constant r d hn s hs] at H
    rw [dispatch_success_corr _ _ _ _ _ _ uniform_facts_sum (uniform_query_normalized hn) (symmetric_query_normalized r d mass)]
    linarith
  · let s:J→ℝ:=fun _=>1
    have hs:∀i,s i=1∨s i= -1:=fun _=>Or.inl rfl
    refine ⟨bestEncoder (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun (x:J→Bool) i=>x i) s,signDecoder s,?_⟩
    rw [dispatch_success_corr _ _ _ _ _ _ uniform_facts_sum (uniform_query_normalized hn) (symmetric_query_normalized r d mass),
        sign_formula_attained _ _ _ _ s hs uniform_facts_fair,iid_envelope_constant r d hn s hs]
/-- Coordinate relabelling transports binary noiseless facts and the uniform prior
between the additive group model and the Boolean decision formula. -/
def bitRelabel : ZMod 2≃Bool:=Fintype.equivOfCardEq (by simp)
def factRelabel : (J→ZMod 2)≃(J→Bool):=Equiv.piCongrRight (fun _=>bitRelabel)
theorem iid_value_relabel (Q:J→J→ℝ) (p:J→ℝ) (t:PureDispatchTables J J Bool (ZMod 2)):
    iidValue Q p t =
      dispatchSuccess uniformFacts p Q (fun x i=>x i)
        (fun y x=>t.1 y (factRelabel.symm x)) (fun i m=>bitRelabel (t.2 i m)) := by
  classical
  let N:ℝ:=Fintype.card (J→Bool)
  have C:Fintype.card (J→ZMod 2)=Fintype.card (J→Bool):=Fintype.card_congr factRelabel
  unfold iidValue iidSiteValue dispatchPay dispatchSuccess uniformFacts
  rw [C]
  calc
    _ = ∑ i:J,∑ x:J→ZMod 2,∑ y:J,(1/N)*p i*Q i y*(if t.2 i (t.1 y x)=x i then 1 else 0) := by
      apply sum_congr rfl;intro i _
      rw [sum_div,mul_sum]
      apply sum_congr rfl;intro x _
      rw [sum_div,mul_sum]
      apply sum_congr rfl;intro y _;ring
    _ = ∑ i:J,∑ x:J→Bool,∑ y:J,(1/N)*p i*Q i y*
        (if bitRelabel (t.2 i (t.1 y (factRelabel.symm x)))=x i then 1 else 0) := by
      apply sum_congr rfl;intro i _
      rw [←Equiv.sum_comp (factRelabel (J:=J)) (fun x:J→Bool=>∑ y:J,(1/N)*p i*Q i y*
        (if bitRelabel (t.2 i (t.1 y (factRelabel.symm x)))=x i then 1 else 0))]
      apply sum_congr rfl;intro x _
      apply sum_congr rfl;intro y _
      rw [Equiv.symm_apply_apply]
      change (_*(if t.2 i (t.1 y x)=x i then (1:ℝ) else 0))=
        _*(if bitRelabel (t.2 i (t.1 y x))=bitRelabel (x i) then 1 else 0)
      by_cases h:t.2 i (t.1 y x)=x i <;> simp [h,Equiv.apply_eq_iff_eq]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl;intro x _;rw [sum_comm]
/-- Robust success against an arbitrary joint prior on site and fact vector
equals the IID Bayes value, specialized to the additive group with two elements. -/
theorem robust_binary_iid_value (r d v:ℝ) (hn:0<Fintype.card J)
    (mass:d+(Fintype.card J:ℝ)*r=1):
    RobustRandomPass (M:=Bool) (A:=ZMod 2) (symmetricQuery (J:=J) r d) (fun _=>1/(Fintype.card J:ℝ)) v
      ↔ v≤(1+iidSlice (J:=J) r d)/2 := by
  have pn:∀ _i:J,0≤1/(Fintype.card J:ℝ):=fun _=>by positivity
  rw [full_robust_iid_threshold _ _ pn v]
  constructor
  · rintro ⟨t,ht⟩
    rw [iid_value_relabel] at ht
    exact ht.trans ((iid_binary_optimum r d hn mass).1 _ _)
  · intro h
    obtain ⟨e,dec,H⟩:=(iid_binary_optimum r d hn mass).2
    let t:PureDispatchTables J J Bool (ZMod 2):=
      (fun y x=>e y (factRelabel x),fun i m=>bitRelabel.symm (dec i m))
    refine ⟨t,?_⟩
    rw [iid_value_relabel]
    have E:(fun y x=>t.1 y (factRelabel.symm x))=e:=by funext y x;unfold t;simp
    have D:(fun i m=>bitRelabel (t.2 i m))=dec:=by funext i m;unfold t;simp
    rw [E,D,H];exact h
#print axioms uniform_facts_sum
#print axioms uniform_facts_fair
#print axioms uniform_facts_pair
#print axioms iid_envelope_constant
#print axioms iid_binary_optimum
#print axioms iid_value_relabel
#print axioms robust_binary_iid_value
end
end DecisionDispatch
