import MathProofs.DecisionNoisyFeedbackWheelBasic
namespace NoisyWheel
open Finset
set_option maxRecDepth 8000
set_option maxHeartbeats 0
-- Max-plus dynamic program for the five-cycle with one hub label.
def pathBound (T:Fin 4→Fin 4→ℕ) (a:Fin 4):ℕ→Fin 4→ℕ
  | 0,x => T x a
  | n+1,x => max (max (T x 0+pathBound T a n 0) (T x 1+pathBound T a n 1))
                  (max (T x 2+pathBound T a n 2) (T x 3+pathBound T a n 3))

theorem path_step (T:Fin 4→Fin 4→ℕ) (a x y:Fin 4) (n:ℕ) :
    T x y+pathBound T a n y≤pathBound T a (n+1) x := by
  fin_cases y <;>
    first
    | exact le_trans (le_max_left _ _) (le_max_left _ _)
    | exact le_trans (le_max_right _ _) (le_max_left _ _)
    | exact le_trans (le_max_left _ _) (le_max_right _ _)
    | exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem path_five (T:Fin 4→Fin 4→ℕ) (a b c d e:Fin 4):
    T a b+T b c+T c d+T d e+T e a≤pathBound T a 4 a := by
  have h1:=path_step T a d e 0
  have h2:=path_step T a c d 1
  have h3:=path_step T a b c 2
  have h4:=path_step T a a b 3
  change T d e+T e a≤pathBound T a 1 d at h1
  change T c d+pathBound T a 1 d≤pathBound T a 2 c at h2
  change T b c+pathBound T a 2 c≤pathBound T a 3 b at h3
  change T a b+pathBound T a 3 b≤pathBound T a 4 a at h4
  omega

def trans (h x y:Fin 4):ℕ := peak 11 11 x y+peak 22 20 x h
def balancedTrans (h x y:Fin 4):ℕ := 3*peak 1 1 x y+4*peak 1 1 x h

theorem dp_certificate : ∀ h a:Fin 4,pathBound (trans h) a 4 a≤2903 := by decide
theorem dp_balanced_certificate : ∀ h a:Fin 4,pathBound (balancedTrans h) a 4 a≤637 := by decide
theorem certificate (a b c d e f:Fin 4):score (encoder a b c d e f)≤2903 := by
  have H:= (path_five (trans f) a b c d e).trans (dp_certificate f a)
  simp only [score,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change peak 11 11 a b+(peak 11 11 b c+(peak 11 11 c d+(peak 11 11 d e+(peak 11 11 e a+(peak 22 20 a f+(peak 22 20 b f+(peak 22 20 c f+(peak 22 20 d f+(peak 22 20 e f)))))))))≤2903
  unfold trans at H
  omega
theorem balanced_certificate (a b c d e f:Fin 4):balancedScore (encoder a b c d e f)≤637 := by
  have H:= (path_five (balancedTrans f) a b c d e).trans (dp_balanced_certificate f a)
  simp only [balancedScore,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change 3*peak 1 1 a b+(3*peak 1 1 b c+(3*peak 1 1 c d+(3*peak 1 1 d e+(3*peak 1 1 e a+(4*peak 1 1 a f+(4*peak 1 1 b f+(4*peak 1 1 c f+(4*peak 1 1 d f+(4*peak 1 1 e f)))))))))≤637
  unfold balancedTrans at H
  omega

theorem encoder_form (e:Fin 6→Fin 4):e=encoder (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) := by
  funext i;fin_cases i <;> rfl

theorem any_encoder_bound (e:Fin 6→Fin 4):score e≤2903 := by
  simpa only [←encoder_form e] using certificate (e 0) (e 1) (e 2) (e 3) (e 4) (e 5)

theorem any_encoder_balanced_bound (e:Fin 6→Fin 4):balancedScore e≤637 := by
  simpa only [←encoder_form e] using balanced_certificate (e 0) (e 1) (e 2) (e 3) (e 4) (e 5)


#print axioms dp_certificate
#print axioms dp_balanced_certificate
#print axioms any_encoder_bound
#print axioms any_encoder_balanced_bound
end NoisyWheel
