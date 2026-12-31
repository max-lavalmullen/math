import MathProofs.DecisionNoisyFeedbackCore
import MathProofs.DecisionNoisyFeedbackDistance
namespace DecisionNoisyFeedback
open Finset
noncomputable section
variable {X:Type} [Fintype X] [DecidableEq X] [Nonempty X]

def bsc (a:ℝ) (b y:Fin 2) : ℝ := if b=y then a else 1-a

theorem bsc_nonneg (a:ℝ) (A:0≤a) (B:a≤1) : ∀ b y,0≤bsc a b y := by
  intro b y;unfold bsc;split_ifs <;> linarith

theorem bsc_sum (a:ℝ) : ∀ b,∑ y,bsc a b y=1 := by
  intro b;fin_cases b <;> norm_num [Fin.sum_univ_two,bsc]

def encodeLabel (e:Fin 2→X→Fin 2) (x:X) : Fin 4 :=
  if e 0 x=0 then if e 1 x=0 then 0 else 3
  else if e 1 x=0 then 2 else 1

theorem bsc_mass_fingerprint (a:ℝ) (e:Fin 2→X→Fin 2) (x:X) :
  (mass (bsc a) e 0 x 1, mass (bsc a) e 1 x 1)=fingerprint a (encodeLabel e x) := by
  have h0 : e 0 x=0 ∨ e 0 x=1 := by omega
  have h1 : e 1 x=0 ∨ e 1 x=1 := by omega
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;>
    norm_num [mass,Fin.sum_univ_two,bsc,encodeLabel,h0,h1,fingerprint,
      show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
      show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]

theorem binary_branch (a:ℝ) (A:0≤a) (B:a≤1) (e:Fin 2→X→Fin 2) (x z:X) (b:Fin 2) :
    branchScore (bsc a) e {x,z} b=1+|mass (bsc a) e b x 1-mass (bsc a) e b z 1| := by
  rw [pair_branch_tv (bsc a) (bsc_nonneg a A B) (bsc_sum a),Fin.sum_univ_two]
  have hx:=mass_sum (bsc a) (bsc_sum a) e b x
  have hz:=mass_sum (bsc a) (bsc_sum a) e b z
  rw [Fin.sum_univ_two] at hx hz
  have he:mass (bsc a) e b x 0-mass (bsc a) e b z 0=
      -(mass (bsc a) e b x 1-mass (bsc a) e b z 1) := by linarith
  rw [he,abs_neg]
  ring

theorem binary_pair_best (a:ℝ) (A:0≤a) (B:a≤1) (e:Fin 2→X→Fin 2) (x z:X) :
  branchScore (bsc a) e {x,z} (bestFeedback (bsc a) e {x,z})=
     1+bscDist a (encodeLabel e x) (encodeLabel e z) := by
  have h0:=bestFeedback_max (bsc a) e {x,z} 0
  have h1:=bestFeedback_max (bsc a) e {x,z} 1
  have hx:=bsc_mass_fingerprint a e x
  have hz:=bsc_mass_fingerprint a e z
  have e0:=congrArg Prod.fst hx
  have e1:=congrArg Prod.snd hx
  have f0:=congrArg Prod.fst hz
  have f1:=congrArg Prod.snd hz
  change mass (bsc a) e 0 x 1=_ at e0
  change mass (bsc a) e 1 x 1=_ at e1
  change mass (bsc a) e 0 z 1=_ at f0
  change mass (bsc a) e 1 z 1=_ at f1
  rw [binary_branch a A B e x z 0,e0,f0] at h0
  rw [binary_branch a A B e x z 1,e1,f1] at h1
  unfold bscDist
  apply le_antisymm
  · have h : bestFeedback (bsc a) e {x,z}=0 ∨ bestFeedback (bsc a) e {x,z}=1 := by omega
    rcases h with h|h
    · rw [h,binary_branch a A B,e0,f0]
      exact add_le_add_left (le_max_left _ _) _
    · rw [h,binary_branch a A B,e1,f1]
      exact add_le_add_left (le_max_right _ _) _
  · rw [add_max]
    exact max_le h0 h1

#print axioms bsc_mass_fingerprint
#print axioms binary_branch
#print axioms binary_pair_best
end
end DecisionNoisyFeedback
