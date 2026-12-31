import Mathlib
namespace DecisionNoisyFeedback
noncomputable section

def fingerprint (a:ℝ) (i:Fin 4) : ℝ×ℝ :=
  if i=0 then (0,0) else if i=1 then (1,1) else if i=2 then (a,1-a) else (1-a,a)

def bscDist (a:ℝ) (i j:Fin 4) : ℝ :=
  max |(fingerprint a i).1-(fingerprint a j).1| |(fingerprint a i).2-(fingerprint a j).2|

theorem bscDist_sym (a:ℝ) (i j:Fin 4) : bscDist a i j=bscDist a j i := by
  unfold bscDist
  rw [abs_sub_comm (fingerprint a i).1 (fingerprint a j).1,abs_sub_comm (fingerprint a i).2 (fingerprint a j).2]

theorem bscDist_diag (a:ℝ) (i:Fin 4) : bscDist a i i=0 := by simp [bscDist]

theorem bscDist_01 (a:ℝ) : bscDist a 0 1=1 := by norm_num [bscDist,fingerprint]
theorem bscDist_02 (a:ℝ) (A:1/2≤a) (B:a≤1) : bscDist a 0 2=a := by
  have P:0≤a:=by linarith
  have C:0≤1-a:=by linarith
  have D:1-a≤a:=by linarith
  norm_num [bscDist,fingerprint,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide,abs_of_nonneg P,abs_of_nonneg C,abs_of_nonpos (show a-1≤0 by linarith),max_eq_left D]

theorem bscDist_03 (a:ℝ) (A:1/2≤a) (B:a≤1) : bscDist a 0 3=a := by
  have P:0≤a:=by linarith
  have C:0≤1-a:=by linarith
  have D:1-a≤a:=by linarith
  norm_num [bscDist,fingerprint,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide,abs_of_nonneg P,abs_of_nonneg C,abs_of_nonpos (show a-1≤0 by linarith),max_eq_right D]

theorem bscDist_12 (a:ℝ) (A:1/2≤a) (B:a≤1) : bscDist a 1 2=a := by
  have P:0≤a:=by linarith
  have C:0≤1-a:=by linarith
  have D:1-a≤a:=by linarith
  norm_num [bscDist,fingerprint,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide,abs_of_nonneg P,abs_of_nonneg C,abs_of_nonpos (show a-1≤0 by linarith),max_eq_right D]

theorem bscDist_13 (a:ℝ) (A:1/2≤a) (B:a≤1) : bscDist a 1 3=a := by
  have P:0≤a:=by linarith
  have C:0≤1-a:=by linarith
  have D:1-a≤a:=by linarith
  norm_num [bscDist,fingerprint,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide,abs_of_nonneg P,abs_of_nonneg C,abs_of_nonpos (show a-1≤0 by linarith),max_eq_left D]

theorem bscDist_23 (a:ℝ) (A:1/2≤a) : bscDist a 2 3=2*a-1 := by
  have C:0≤a-(1-a):=by linarith
  have D:1-a-a≤0:=by linarith
  norm_num [bscDist,fingerprint,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide,abs_of_nonneg C,abs_of_nonpos D]
  ring_nf

#print axioms bscDist_sym
#print axioms bscDist_01
#print axioms bscDist_02
#print axioms bscDist_03
#print axioms bscDist_12
#print axioms bscDist_13
#print axioms bscDist_23
end
end DecisionNoisyFeedback
