import MathProofs.DecisionNoisyFeedbackWheelLocal
namespace NoisyWheel
open Finset DecisionNoisyFeedback
noncomputable section
set_option maxHeartbeats 800000
def contextIndex (h:Finset (Fin 6)):Fin 10 := if ex:∃ i,H i=h then Classical.choose ex else 0
theorem context_index_eq (i:Fin 10):contextIndex (H i)=i := by
  unfold contextIndex
  rw [dif_pos (show ∃ j,H j=H i from ⟨i,rfl⟩)]
  exact edge_injective (Classical.choose_spec (show ∃ j,H j=H i from ⟨i,rfl⟩))

def wheelProtocol (e:Fin 6→Fin 4) (a:Fin 10→Fin 2×Fin 4):Protocol (Fin 6) (Fin 2) (Fin 2) (Fin 2) where
  feedback h := (a (contextIndex h)).1
  encoder y x := bit (e x) y
  decoder h _ z := if decision (a (contextIndex h)).2 z then left (contextIndex h) else right (contextIndex h)

theorem bit_encoder_label (e:Fin 6→Fin 4) (x:Fin 6):label (fun y x=>bit (e x) y) x=e x := by
  unfold label
  dsimp only
  generalize e x=c
  fin_cases c <;> rfl

theorem wheel_protocol_exact (e:Fin 6→Fin 4) (a:Fin 10→Fin 2×Fin 4) (i:Fin 10) (j:Fin 2):
    10*payoff Q (wheelProtocol e a) (H i) (if j=0 then left i else right i)=
     ((if j=0 then (pairOutcome (e (left i)) (e (right i)) (a i).1 (a i).2).1
        else (pairOutcome (e (left i)) (e (right i)) (a i).1 (a i).2).2):ℝ) := by
  have E:=local_pay_integer (fun y x=>bit (e x) y) (a i).1 (a i).2 i j
  simp_rw [bit_encoder_label] at E
  rw [←E]
  congr 1
  unfold localPay
  rw [payoff_rearrange]
  simp only [wheelProtocol,context_index_eq]
  apply sum_congr rfl;intro z _
  fin_cases j <;> cases h:decision (a i).2 z <;> simp [h,edge_distinct i,(edge_distinct i).symm]

def seedProtocol (t:Fin 3) (r:Fin 5) (s:Fin 2):Protocol (Fin 6) (Fin 2) (Fin 2) (Fin 2) :=
  wheelProtocol (shiftedEncoder t r s) (shiftedAction t r s)

theorem seed_pay (t:Fin 3) (r:Fin 5) (s:Fin 2) (i:Fin 10) (j:Fin 2):
    10*payoff Q (seedProtocol t r s) (H i) (if j=0 then left i else right i)=
    ((if j=0 then (shiftedOutcome t r s i).1 else (shiftedOutcome t r s i).2):ℝ) :=
  wheel_protocol_exact _ _ _ _

theorem seed_incidence_value (i:Fin 10) (j:Fin 2):
    (∑ t:Fin 3,∑ r:Fin 5,∑ s:Fin 2,(seedWeight t:ℝ)/640*
      payoff Q (seedProtocol t r s) (H i) (if j=0 then left i else right i))=2903/3200 := by
  have A:=all_incidence_exact i j
  have A' : (aggregate i j:ℝ)=5806 := by exact_mod_cast A
  unfold aggregate at A'
  push_cast at A'
  simp_rw [←seed_pay] at A'
  have E : (∑ t:Fin 3,∑ r:Fin 5,∑ s:Fin 2,(seedWeight t:ℝ)/640*
    payoff Q (seedProtocol t r s) (H i) (if j=0 then left i else right i))*6400=5806 := by
    simp_rw [sum_mul]
    rw [←A']
    apply sum_congr rfl;intro t _
    apply sum_congr rfl;intro r _
    apply sum_congr rfl;intro s _;ring
  linarith

theorem seed_balanced_value (i:Fin 10):
    (∑ r:Fin 5,∑ s:Fin 2, (payoff Q (seedProtocol 0 r s) (H i) (left i)+
      payoff Q (seedProtocol 0 r s) (H i) (right i))/20)=91/100 := by
  have A : (balancedAggregate i:ℝ)=182 := by exact_mod_cast all_edge_exact i
  unfold balancedAggregate at A
  push_cast at A
  have L:=fun r s=>seed_pay 0 r s i 0
  have R:=fun r s=>seed_pay 0 r s i 1
  simp at L R
  simp_rw [←L,←R] at A
  have E : (∑ r:Fin 5,∑ s:Fin 2,(payoff Q (seedProtocol 0 r s) (H i) (left i)+
    payoff Q (seedProtocol 0 r s) (H i) (right i))/20)*200=182 := by
    simp_rw [sum_mul]
    rw [←A]
    apply sum_congr rfl;intro r _
    apply sum_congr rfl;intro s _;ring
  linarith


#print axioms seed_incidence_value
#print axioms seed_balanced_value
end
end NoisyWheel
