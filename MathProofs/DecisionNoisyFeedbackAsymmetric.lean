import MathProofs.DecisionNoisyFeedbackBinary
namespace DecisionNoisyFeedback
open Finset
noncomputable section
variable {X:Type} [Fintype X] [DecidableEq X] [Nonempty X]

/-- Rows (a,1-a), (1-b,b), ordered so a+b≥1. -/
def binaryChannel (a b:ℝ) (i y:Fin 2) : ℝ :=
  if i=0 then if y=0 then a else 1-a else if y=0 then 1-b else b

theorem channel_nonneg (a b:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1) :
    ∀ i y,0≤binaryChannel a b i y := by
  intro i y;unfold binaryChannel;split_ifs <;> linarith

theorem channel_sum (a b:ℝ) : ∀ i,∑ y,binaryChannel a b i y=1 := by
  intro i;fin_cases i <;> norm_num [Fin.sum_univ_two,binaryChannel]

def generalFingerprint (a b:ℝ) (i:Fin 4) : ℝ×ℝ :=
  if i=0 then (0,0) else if i=1 then (1,1) else if i=2 then (a,1-b) else (1-a,b)
def generalDist (a b:ℝ) (i j:Fin 4) : ℝ :=
  max |(generalFingerprint a b i).1-(generalFingerprint a b j).1|
      |(generalFingerprint a b i).2-(generalFingerprint a b j).2|

def mixedDist (a b:ℝ) : ℝ := 2*max a b-1

theorem generalDist_sym (a b:ℝ) (i j:Fin 4) : generalDist a b i j=generalDist a b j i := by
  unfold generalDist
  rw [abs_sub_comm (generalFingerprint a b i).1 (generalFingerprint a b j).1,
    abs_sub_comm (generalFingerprint a b i).2 (generalFingerprint a b j).2]
theorem generalDist_diag (a b:ℝ) (i:Fin 4) : generalDist a b i i=0 := by simp [generalDist]
theorem generalDist_01 (a b:ℝ) : generalDist a b 0 1=1 := by norm_num [generalDist,generalFingerprint]

theorem generalDist_02 (a b:ℝ) (A:0≤a) (B:b≤1) (H:1≤a+b) : generalDist a b 0 2=a := by
  have C:0≤1-b:=by linarith
  have E:1-b≤a:=by linarith
  norm_num [generalDist,generalFingerprint,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
    abs_of_nonneg A,abs_of_nonneg C,abs_of_nonpos (show b-1≤0 by linarith),max_eq_left E]
theorem generalDist_03 (a b:ℝ) (A:a≤1) (B:0≤b) (H:1≤a+b) : generalDist a b 0 3=b := by
  have C:0≤1-a:=by linarith
  have E:1-a≤b:=by linarith
  norm_num [generalDist,generalFingerprint,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide,
    abs_of_nonneg B,abs_of_nonneg C,abs_of_nonpos (show a-1≤0 by linarith),max_eq_right E]
theorem generalDist_12 (a b:ℝ) (A:a≤1) (B:0≤b) (H:1≤a+b) : generalDist a b 1 2=b := by
  have C:0≤1-a:=by linarith
  have E:1-a≤b:=by linarith
  norm_num [generalDist,generalFingerprint,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
    abs_of_nonneg B,abs_of_nonneg C,max_eq_right E]
theorem generalDist_13 (a b:ℝ) (A:0≤a) (B:b≤1) (H:1≤a+b) : generalDist a b 1 3=a := by
  have C:0≤1-b:=by linarith
  have E:1-b≤a:=by linarith
  norm_num [generalDist,generalFingerprint,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide,
    abs_of_nonneg A,abs_of_nonneg C,max_eq_left E]
theorem generalDist_23 (a b:ℝ) (H:1≤a+b) : generalDist a b 2 3=mixedDist a b := by
  have E : generalDist a b 2 3=max |2*a-1| |2*b-1| := by
    unfold generalDist generalFingerprint
    norm_num [show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
      show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]
    rw [show a-(1-a)=2*a-1 by ring,show 1-b-b= -(2*b-1) by ring,abs_neg]
  rw [E]
  unfold mixedDist
  rcases le_total a b with h|h
  · rw [max_eq_right h,abs_of_nonneg (show 0≤2*b-1 by linarith)]
    apply max_eq_right
    rw [abs_le];constructor <;> linarith
  · rw [max_eq_left h,abs_of_nonneg (show 0≤2*a-1 by linarith)]
    apply max_eq_left
    rw [abs_le];constructor <;> linarith

theorem channel_mass_fingerprint (a b:ℝ) (e:Fin 2→X→Fin 2) (x:X) :
  (mass (binaryChannel a b) e 0 x 1, mass (binaryChannel a b) e 1 x 1)=generalFingerprint a b (encodeLabel e x) := by
  have h0 : e 0 x=0 ∨ e 0 x=1 := by omega
  have h1 : e 1 x=0 ∨ e 1 x=1 := by omega
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;>
    norm_num [mass,Fin.sum_univ_two,binaryChannel,encodeLabel,h0,h1,generalFingerprint,
      show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
      show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]

theorem general_branch (Q:Fin 2→Fin 2→ℝ) (N:∀ b y,0≤Q b y) (S:∀ b,∑ y,Q b y=1)
    (e:Fin 2→X→Fin 2) (x z:X) (b:Fin 2) :
    branchScore Q e {x,z} b=1+|mass Q e b x 1-mass Q e b z 1| := by
  rw [pair_branch_tv Q N S,Fin.sum_univ_two]
  have hx:=mass_sum Q S e b x
  have hz:=mass_sum Q S e b z
  rw [Fin.sum_univ_two] at hx hz
  have he:mass Q e b x 0-mass Q e b z 0= -(mass Q e b x 1-mass Q e b z 1) := by linarith
  rw [he,abs_neg]
  ring

theorem general_pair_best (a b:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1)
    (e:Fin 2→X→Fin 2) (x z:X) :
  branchScore (binaryChannel a b) e {x,z} (bestFeedback (binaryChannel a b) e {x,z})=
     1+generalDist a b (encodeLabel e x) (encodeLabel e z) := by
  let Q:=binaryChannel a b
  have G:=general_branch Q (channel_nonneg a b A A' B B') (channel_sum a b) e x z
  have h0:=bestFeedback_max Q e {x,z} 0
  have h1:=bestFeedback_max Q e {x,z} 1
  have hx:=channel_mass_fingerprint a b e x
  have hz:=channel_mass_fingerprint a b e z
  have e0:=congrArg Prod.fst hx
  have e1:=congrArg Prod.snd hx
  have f0:=congrArg Prod.fst hz
  have f1:=congrArg Prod.snd hz
  change mass Q e 0 x 1=_ at e0
  change mass Q e 1 x 1=_ at e1
  change mass Q e 0 z 1=_ at f0
  change mass Q e 1 z 1=_ at f1
  rw [G 0,e0,f0] at h0
  rw [G 1,e1,f1] at h1
  change branchScore Q e {x,z} (bestFeedback Q e {x,z})=_
  unfold generalDist
  apply le_antisymm
  · have h : bestFeedback Q e {x,z}=0 ∨ bestFeedback Q e {x,z}=1 := by omega
    rcases h with h|h
    · rw [h,G 0,e0,f0]
      exact add_le_add_left (le_max_left _ _) _
    · rw [h,G 1,e1,f1]
      exact add_le_add_left (le_max_right _ _) _
  · rw [add_max]
    exact max_le h0 h1

#print axioms generalDist_02
#print axioms generalDist_03
#print axioms generalDist_12
#print axioms generalDist_13
#print axioms generalDist_23
#print axioms channel_mass_fingerprint
#print axioms general_pair_best
end
end DecisionNoisyFeedback
