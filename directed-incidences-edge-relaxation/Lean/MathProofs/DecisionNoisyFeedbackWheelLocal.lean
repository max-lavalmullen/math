import MathProofs.DecisionNoisyFeedbackWheelCertificate
import MathProofs.DecisionNoisyFeedbackWeighted
namespace NoisyWheel
open Finset DecisionNoisyFeedback
noncomputable section
set_option maxHeartbeats 800000

def H (i:Fin 10):Finset (Fin 6) := {left i,right i}
theorem edge_distinct : ∀ i:Fin 10,left i≠right i := by decide
theorem edge_injective : Function.Injective H := by decide

def Q (b y:Fin 2):ℝ :=
  (if b=0 then if y=0 then 9 else 1 else if y=0 then 4 else 6)/10

theorem Q_nonneg (b y:Fin 2):0≤Q b y := by fin_cases b <;> fin_cases y <;> norm_num [Q]
theorem Q_sum (b:Fin 2):(∑ y,Q b y)=1 := by fin_cases b <;> norm_num [Q,Fin.sum_univ_two]

def label (e:Fin 2→Fin 6→Fin 2) (x:Fin 6):Fin 4 :=
  if e 0 x=0 then if e 1 x=0 then 0 else 2 else if e 1 x=0 then 1 else 3
def bit (c:Fin 4) (y:Fin 2):Fin 2 :=
  if c=0 then 0 else if c=3 then 1 else if c=1 then (if y=0 then 1 else 0)
  else (if y=0 then 0 else 1)

theorem bit_label (e:Fin 2→Fin 6→Fin 2) (x:Fin 6) (y:Fin 2):
    bit (label e x) y=e y x := by
  have h0:e 0 x=0∨e 0 x=1:=by omega
  have h1:e 1 x=0∨e 1 x=1:=by omega
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;> fin_cases y <;> simp [label,bit,h0,h1]

theorem bit_mass (b:Fin 2) (c:Fin 4) :
    (∑ y:Fin 2,if bit c y=1 then Q b y else 0)=(prob b c:ℝ)/10 := by
  let n:Fin 2→ℕ:=fun y=>if b=0 then if y=0 then 9 else 1 else if y=0 then 4 else 6
  have A : (∑ y:Fin 2,if bit c y=1 then n y else 0)=prob b c := by
    fin_cases b <;> fin_cases c <;> decide
  have A' : ((∑ y:Fin 2,if bit c y=1 then n y else 0:ℕ):ℝ)=(prob b c:ℝ):=by exact_mod_cast A
  rw [←A',Nat.cast_sum, sum_div]
  apply sum_congr rfl;intro y _
  by_cases h:bit c y=1
  · simp only [h,if_pos rfl]
    unfold Q n
    split_ifs <;> norm_num
  · simp [h]

theorem mass_one (e:Fin 2→Fin 6→Fin 2) (b:Fin 2) (x:Fin 6) :
    mass Q e b x 1=(prob b (label e x):ℝ)/10 := by
  rw [←bit_mass b (label e x)]
  unfold mass
  simp_rw [bit_label]

theorem prob_bound (b:Fin 2) (c:Fin 4):prob b c≤10 := by fin_cases b <;> fin_cases c <;> decide

theorem mass_zero (e:Fin 2→Fin 6→Fin 2) (b:Fin 2) (x:Fin 6) :
    mass Q e b x 0=(10-(prob b (label e x):ℝ))/10 := by
  have T:=mass_sum Q Q_sum e b x
  rw [Fin.sum_univ_two,mass_one] at T
  linarith

def decision (d:Fin 4) (z:Fin 2):Bool :=
  if d=0 then true else if d=1 then false else if d=2 then z=0 else z=1
def decAction (p:Protocol (Fin 6) (Fin 2) (Fin 2) (Fin 2)) (i:Fin 10):Fin 4 :=
  let b:=p.feedback (H i)
  if p.decoder (H i) b 0=left i then
    if p.decoder (H i) b 1=left i then 0 else 2
  else if p.decoder (H i) b 1=left i then 3 else 1

theorem action_correct (p:Protocol (Fin 6) (Fin 2) (Fin 2) (Fin 2)) (i:Fin 10) (z:Fin 2) :
    decision (decAction p i) z = true ↔ p.decoder (H i) (p.feedback (H i)) z=left i := by
  unfold decAction
  dsimp only
  split_ifs <;> fin_cases z <;> simp_all [decision]

def normalizedDecoder (p:Protocol (Fin 6) (Fin 2) (Fin 2) (Fin 2)) (i:Fin 10) (z:Fin 2):Fin 6 :=
  if decision (decAction p i) z then left i else right i

theorem normalized_left (p:Protocol (Fin 6) (Fin 2) (Fin 2) (Fin 2)) (i:Fin 10) (z:Fin 2) :
    normalizedDecoder p i z=left i ↔ p.decoder (H i) (p.feedback (H i)) z=left i := by
  unfold normalizedDecoder
  by_cases he:decision (decAction p i) z=true
  · simp [he,(action_correct p i z).1 he]
  · have ht:=mt (action_correct p i z).2 he
    simp [he,ht,(edge_distinct i).symm]

theorem normalized_right (p:Protocol (Fin 6) (Fin 2) (Fin 2) (Fin 2)) (i:Fin 10) (z:Fin 2)
    (h:p.decoder (H i) (p.feedback (H i)) z=right i):normalizedDecoder p i z=right i := by
  unfold normalizedDecoder
  have he:¬decision (decAction p i) z=true:=by
    intro he;exact edge_distinct i ((action_correct p i z).1 he |>.symm.trans h)
  simp [he]

def localPay (e:Fin 2→Fin 6→Fin 2) (b:Fin 2) (d:Fin 4) (i:Fin 10) (j:Fin 2):ℝ :=
  ∑ z:Fin 2, if decision d z = decide (j=0) then mass Q e b (if j=0 then left i else right i) z else 0

theorem local_pay_integer (e:Fin 2→Fin 6→Fin 2) (b:Fin 2) (d:Fin 4) (i:Fin 10) (j:Fin 2):
    10*localPay e b d i j =
    ((if j=0 then (pairOutcome (label e (left i)) (label e (right i)) b d).1
       else (pairOutcome (label e (left i)) (label e (right i)) b d).2):ℝ) := by
  have hl:=prob_bound b (label e (left i))
  have hr:=prob_bound b (label e (right i))
  fin_cases d <;> fin_cases j <;>
    simp [localPay,Fin.sum_univ_two,decision,pairOutcome,mass_one,mass_zero,Nat.cast_sub,hl,hr] <;> linarith

theorem pure_local_upper (p:Protocol (Fin 6) (Fin 2) (Fin 2) (Fin 2)) (i:Fin 10) (j:Fin 2):
    payoff Q p (H i) (if j=0 then left i else right i)≤
      localPay p.encoder (p.feedback (H i)) (decAction p i) i j := by
  rw [payoff_rearrange]
  unfold localPay
  apply sum_le_sum;intro z _
  have jcase:j=0∨j=1:=by omega
  rcases jcase with rfl|rfl
  · simp only [if_pos rfl,decide_true]
    by_cases h:p.decoder (H i) (p.feedback (H i)) z=left i
    · simp [h,(action_correct p i z).2 h]
    · have he:decision (decAction p i) z≠true:=mt (action_correct p i z).1 h
      simp [h,he]
  · simp only [show (1:Fin 2)≠0 by decide,if_false,decide_false]
    by_cases h:p.decoder (H i) (p.feedback (H i)) z=right i
    · have he:decision (decAction p i) z=false:=by
        cases hd:decision (decAction p i) z
        · rfl
        · exact False.elim (edge_distinct i ((action_correct p i z).1 hd |>.symm.trans h))
      simp [h,he]
    · simp [h]
      split_ifs
      · exact mass_nonneg Q Q_nonneg _ _ _ _
      · exact le_rfl


#print axioms mass_one
#print axioms local_pay_integer
#print axioms pure_local_upper
end
end NoisyWheel
