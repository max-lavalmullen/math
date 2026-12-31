import Mathlib
namespace DecisionNoisyFeedback
noncomputable section

/-- Four fingerprint labels 00, 11, 10, 01. Let a be feedback reliability,
1/2≤a≤1. Sum of unordered-pair L∞ distances for four real count variables. -/
def bscScore (a u v w z:ℝ) : ℝ :=
  u*v+(2*a-1)*w*z+a*(u+v)*(w+z)

theorem bsc_square_identity (a u v w z:ℝ) (A:0<a) :
    bscScore a u v w z =
      (u+v+w+z)^2*((2*a-1)/4+1/(8*a))-
      a/2*((u+v)-(u+v+w+z)/(2*a))^2-
      ((u-v)^2+(2*a-1)*(w-z)^2)/4 := by
  unfold bscScore
  field_simp [A.ne']
  ring

theorem bsc_score_upper (a u v w z:ℝ) (A:1/2≤a) :
    bscScore a u v w z≤(u+v+w+z)^2*((2*a-1)/4+1/(8*a)) := by
  rw [bsc_square_identity a u v w z (by linarith)]
  have X:0≤a/2*((u+v)-(u+v+w+z)/(2*a))^2:=by positivity
  have Y:0≤((u-v)^2+(2*a-1)*(w-z)^2)/4:=by
    have Z:0≤2*a-1:=by linarith
    positivity
  linarith

theorem bsc_relaxed_optimizer (a:ℝ) (A:1/2≤a) (B:a≤1) :
    let u:=1/(4*a)
    let v:=(2*a-1)/(4*a)
    0≤u ∧ 0≤v ∧ u+u+v+v=1 ∧
      bscScore a u u v v=(2*a-1)/4+1/(8*a) := by
  dsimp
  have P:0<a:=by linarith
  have C:0≤2*a-1:=by linarith
  refine ⟨by positivity,by positivity,?_,?_⟩
  · field_simp [P.ne']
    <;> ring
  · unfold bscScore
    field_simp [P.ne']
    <;> ring

theorem balanced_product (u v:ℕ) :
    u*v≤((u+v)/2)*((u+v)-(u+v)/2) := by
  let n:=u+v
  let q:=n/2
  have D:2*q+n%2=n:=Nat.div_add_mod n 2
  have M:n%2<2:=Nat.mod_lt n (by omega)
  have N:u+v=n:=rfl
  change u*v≤q*(n-q)
  have Q:q≤n:=Nat.div_le_self _ _
  by_cases U:u≤q
  · have X : (u:ℤ)≤(q:ℤ):=by exact_mod_cast U
    have Y : (n:ℤ)-(q:ℤ)-u≥0:=by omega
    have Z:=mul_nonneg (sub_nonneg.mpr X) Y
    have H : (u:ℤ)+(v:ℤ)=n:=by exact_mod_cast N
    have NQ : ((n-q:ℕ):ℤ)=(n:ℤ)-q:=Nat.cast_sub Q
    have F : (u:ℤ)*v≤(q:ℤ)*(n-q:ℕ) := by rw [NQ];nlinarith
    exact_mod_cast F
  · have V:v≤q:=by omega
    have X : (v:ℤ)≤(q:ℤ):=by exact_mod_cast V
    have Y : (n:ℤ)-(q:ℤ)-v≥0:=by omega
    have Z:=mul_nonneg (sub_nonneg.mpr X) Y
    have H : (u:ℤ)+(v:ℤ)=n:=by exact_mod_cast N
    have NQ : ((n-q:ℕ):ℤ)=(n:ℤ)-q:=Nat.cast_sub Q
    have F : (u:ℤ)*v≤(q:ℤ)*(n-q:ℕ) := by rw [NQ];nlinarith
    exact_mod_cast F

def bscBalancedScore (a:ℝ) (N t:ℕ) : ℝ :=
  ((t/2:ℕ):ℝ)*((t-t/2:ℕ):ℝ)+(2*a-1)*(((N-t)/2:ℕ):ℝ)*((N-t-(N-t)/2:ℕ):ℝ)
    +a*(t:ℝ)*(N-t:ℕ)

theorem bsc_balanced_bound (a:ℝ) (A:1/2≤a) (u v w z:ℕ) :
    bscScore a u v w z≤bscBalancedScore a (u+v+w+z) (u+v) := by
  have E : u+v+w+z-(u+v)=w+z:=by omega
  unfold bscScore bscBalancedScore
  rw [E]
  push_cast
  have U : (u:ℝ)*v≤(((u+v)/2:ℕ):ℝ)*((u+v-(u+v)/2:ℕ):ℝ) := by exact_mod_cast balanced_product u v
  have V : (w:ℝ)*z≤(((w+z)/2:ℕ):ℝ)*((w+z-(w+z)/2:ℕ):ℝ) := by exact_mod_cast balanced_product w z
  have C:0≤2*a-1:=by linarith
  have VV:=mul_le_mul_of_nonneg_left V C
  linarith

theorem bsc_balanced_attained (a:ℝ) (N t:ℕ) (H:t≤N) :
    ∃ u v w z:ℕ,u+v+w+z=N ∧ u+v=t ∧ bscScore a u v w z=bscBalancedScore a N t := by
  refine ⟨t/2,t-t/2,(N-t)/2,N-t-(N-t)/2,?_,?_,?_⟩
  · have A:=Nat.div_le_self t 2
    have B:=Nat.div_le_self (N-t) 2
    omega
  · exact Nat.add_sub_of_le (Nat.div_le_self t 2)
  · have A : t/2+(t-t/2)=t:=Nat.add_sub_of_le (Nat.div_le_self t 2)
    have B : (N-t)/2+(N-t-(N-t)/2)=N-t:=Nat.add_sub_of_le (Nat.div_le_self (N-t) 2)
    unfold bscScore bscBalancedScore
    rw [←Nat.cast_add,←Nat.cast_add,A,B]
    <;> ring

#print axioms bsc_square_identity
#print axioms bsc_score_upper
#print axioms bsc_relaxed_optimizer
#print axioms balanced_product
#print axioms bsc_balanced_bound
#print axioms bsc_balanced_attained
end
end DecisionNoisyFeedback
