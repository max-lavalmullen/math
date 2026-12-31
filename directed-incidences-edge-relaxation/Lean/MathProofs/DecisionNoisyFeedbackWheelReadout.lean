import MathProofs.DecisionNoisyFeedbackWheelCertificate
namespace NoisyWheel
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8000
def pathTable : Fin 4→Fin 4→ℕ :=
  ![![2813,2903,2903,2903],![2903,2761,2903,2903],![2903,2903,2761,2903],![2903,2903,2903,2813]]
def balanceTable : Fin 4→Fin 4→ℕ :=
  ![![619,637,637,637],![637,607,637,637],![637,637,607,637],![637,637,637,619]]
theorem displayed_path_table : ∀ h a:Fin 4,pathBound (trans h) a 4 a=pathTable h a := by decide
theorem displayed_balance_table : ∀ h a:Fin 4,pathBound (balancedTrans h) a 4 a=balanceTable h a := by decide
def templateOutcome (t:Fin 3) (i:Fin 10):ℕ×ℕ :=
  pairOutcome (template t (left i)) (template t (right i)) (action t i).1 (action t i).2
def profile (t:Fin 3):ℕ×ℕ×ℕ :=
  (∑ i:Fin 10,if i.val<5 then (templateOutcome t i).1+(templateOutcome t i).2 else 0,
   ∑ i:Fin 10,if i.val<5 then 0 else (templateOutcome t i).1,
   ∑ i:Fin 10,if i.val<5 then 0 else (templateOutcome t i).2)
theorem displayed_template_profiles : ∀ t:Fin 3,profile t= ![(91,41,50),(85,44,50),(95,49,39)] t := by decide
theorem path_step_attains (T:Fin 4→Fin 4→ℕ) (a x:Fin 4) (n:ℕ):
    ∃ y:Fin 4,T x y+pathBound T a n y=pathBound T a (n+1) x := by
  change ∃ y:Fin 4,T x y+pathBound T a n y=
    max (max (T x 0+pathBound T a n 0) (T x 1+pathBound T a n 1))
        (max (T x 2+pathBound T a n 2) (T x 3+pathBound T a n 3))
  rcases max_choice (max (T x 0+pathBound T a n 0) (T x 1+pathBound T a n 1))
      (max (T x 2+pathBound T a n 2) (T x 3+pathBound T a n 3)) with h|h
  · rw [h]
    rcases max_choice (T x 0+pathBound T a n 0) (T x 1+pathBound T a n 1) with h'|h'
    · exact ⟨0,h'.symm⟩
    · exact ⟨1,h'.symm⟩
  · rw [h]
    rcases max_choice (T x 2+pathBound T a n 2) (T x 3+pathBound T a n 3) with h'|h'
    · exact ⟨2,h'.symm⟩
    · exact ⟨3,h'.symm⟩

theorem path_five_attains (T:Fin 4→Fin 4→ℕ) (a:Fin 4):
    ∃ b c d e:Fin 4,T a b+T b c+T c d+T d e+T e a=pathBound T a 4 a := by
  obtain ⟨b,hb⟩:=path_step_attains T a a 3
  obtain ⟨c,hc⟩:=path_step_attains T a b 2
  obtain ⟨d,hd⟩:=path_step_attains T a c 1
  obtain ⟨e,he⟩:=path_step_attains T a d 0
  change T a b+pathBound T a 3 b=pathBound T a 4 a at hb
  change T b c+pathBound T a 2 c=pathBound T a 3 b at hc
  change T c d+pathBound T a 1 d=pathBound T a 2 c at hd
  change T d e+T e a=pathBound T a 1 d at he
  exact ⟨b,c,d,e,by omega⟩

#print axioms path_step_attains
#print axioms path_five_attains
#print axioms displayed_path_table
#print axioms displayed_balance_table
#print axioms displayed_template_profiles
end NoisyWheel
