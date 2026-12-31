import MathProofs.DecisionNoisyFeedbackGeneralCounts
namespace DecisionNoisyFeedback
noncomputable section

theorem general_score_decomp (a b u v w z:ℝ) (H:b≤a) :
    4*generalScore a b u v w z =
      (u+v)^2+mixedDist a b*(w+z)^2+2*(a+b)*(u+v)*(w+z)-
      ((a-b)*((u-v)-(w-z))^2+(1-(a-b))*(u-v)^2+
        (mixedDist a b-(a-b))*(w-z)^2) := by
  unfold generalScore
  ring

theorem general_score_swap (a b u v w z:ℝ) :
    generalScore a b u v w z=generalScore b a u v z w := by
  unfold generalScore mixedDist
  rw [max_comm a b]
  ring

theorem parity_square_lower (u v:ℕ) :
    (((u+v)%2:ℕ):ℝ)^2≤((u:ℝ)-v)^2 := by
  have H:(u+v)%2=0 ∨ (u+v)%2=1:=by omega
  rcases H with H|H
  · rw [H];norm_num;positivity
  · rw [H];norm_num
    have D:u≥v+1 ∨ v≥u+1:=by omega
    rcases D with D|D
    · have E:(v:ℝ)+1≤u:=by exact_mod_cast D
      rw [abs_of_nonneg (show 0≤(u:ℝ)-v by linarith)];linarith
    · have E:(u:ℝ)+1≤v:=by exact_mod_cast D
      rw [abs_of_nonpos (show (u:ℝ)-v≤0 by linarith)];linarith

theorem parity_four_square_lower (u v w z:ℕ) :
    (((u+v+w+z)%2:ℕ):ℝ)^2≤(((u:ℝ)-v)-((w:ℝ)-z))^2 := by
  have E:=parity_square_lower (u+z) (v+w)
  have H:(u+z+(v+w))%2=(u+v+w+z)%2:=by omega
  rw [H] at E
  push_cast at E
  convert E using 1 <;> ring

theorem balanced_diff (t:ℕ) :
    ((t-t/2:ℕ):ℝ)-(t/2:ℕ)=((t%2:ℕ):ℝ) := by
  have H:t/2≤t:=Nat.div_le_self _ _
  rw [Nat.cast_sub H]
  have E:2*(t/2)+t%2=t:=Nat.div_add_mod t 2
  have ER : ((2*(t/2)+t%2:ℕ):ℝ)=t:=by exact_mod_cast E
  push_cast at ER
  linarith

theorem balanced_sum (t:ℕ) : t-t/2+t/2=t:=by
  have :=Nat.div_le_self t 2
  omega

def generalBalancedScore (a b:ℝ) (n t:ℕ) : ℝ :=
  if b≤a then generalScore a b (t-t/2:ℕ) (t/2:ℕ) (n-t-(n-t)/2:ℕ) ((n-t)/2:ℕ)
  else generalScore a b (t-t/2:ℕ) (t/2:ℕ) ((n-t)/2:ℕ) (n-t-(n-t)/2:ℕ)

theorem ordered_balance_bound (a b:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1)
    (H:1≤a+b) (O:b≤a) (u v w z:ℕ) :
    generalScore a b u v w z≤generalScore a b
      ((u+v)-(u+v)/2:ℕ) ((u+v)/2:ℕ) ((w+z)-(w+z)/2:ℕ) ((w+z)/2:ℕ) := by
  let t:=u+v
  let s:=w+z
  let U:=t-t/2
  let V:=t/2
  let W:=s-s/2
  let Z:=s/2
  have P:0≤a-b:=by linarith
  have P':0≤1-(a-b):=by linarith
  have Q:0 ≤ mixedDist a b-(a-b):=by unfold mixedDist;rw [max_eq_left O];linarith
  have T:U+V=t:=balanced_sum t
  have S:W+Z=s:=balanced_sum s
  have T':(U:ℝ)+(V:ℝ)=(t:ℝ):=by exact_mod_cast T
  have S':(W:ℝ)+(Z:ℝ)=(s:ℝ):=by exact_mod_cast S
  have DU:(U:ℝ)-V=(t%2:ℕ):=balanced_diff t
  have DW:(W:ℝ)-Z=(s%2:ℕ):=balanced_diff s
  have X:=parity_square_lower u v
  have Y:=parity_square_lower w z
  have C:=parity_four_square_lower u v w z
  have E:(((t%2:ℕ):ℝ)-((s%2:ℕ):ℝ))^2=(((u+v+w+z)%2:ℕ):ℝ)^2 := by
    have HT:t%2=0 ∨ t%2=1:=by omega
    have HS:s%2=0 ∨ s%2=1:=by omega
    have HN:(u+v+w+z)%2=(t%2+s%2)%2:=by omega
    rcases HT with HT|HT <;> rcases HS with HS|HS <;> rw [HN,HT,HS] <;> norm_num
  rw [←E] at C
  have LX:=mul_le_mul_of_nonneg_left X P'
  have LY:=mul_le_mul_of_nonneg_left Y Q
  have LZ:=mul_le_mul_of_nonneg_left C P
  have I:=general_score_decomp a b (u:ℝ) (v:ℝ) (w:ℝ) (z:ℝ) O
  have J:=general_score_decomp a b (U:ℝ) (V:ℝ) (W:ℝ) (Z:ℝ) O
  rw [T',S',DU,DW] at J
  dsimp [t,s] at J LZ
  push_cast at J
  change generalScore a b u v w z≤generalScore a b U V W Z
  linarith

theorem general_balanced_bound (a b:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1)
    (H:1≤a+b) (u v w z:ℕ) :
    generalScore a b u v w z≤generalBalancedScore a b (u+v+w+z) (u+v) := by
  unfold generalBalancedScore
  have E:u+v+w+z-(u+v)=w+z:=by omega
  rw [E]
  split_ifs with O
  · exact ordered_balance_bound a b A A' B B' H O u v w z
  · rw [general_score_swap a b u v w z,general_score_swap a b]
    rw [show w+z=z+w by omega]
    exact ordered_balance_bound b a B B' A A' (by linarith) (by linarith) u v z w

theorem general_balanced_attained (a b:ℝ) (n t:ℕ) (H:t≤n) :
    ∃ u v w z:ℕ,u+v+w+z=n ∧ u+v=t ∧ generalScore a b u v w z=generalBalancedScore a b n t := by
  unfold generalBalancedScore
  have T:=balanced_sum t
  have S:=balanced_sum (n-t)
  split_ifs
  · exact ⟨t-t/2,t/2,n-t-(n-t)/2,(n-t)/2,by omega,T,rfl⟩
  · exact ⟨t-t/2,t/2,(n-t)/2,n-t-(n-t)/2,by omega,T,rfl⟩

#print axioms parity_square_lower
#print axioms parity_four_square_lower
#print axioms ordered_balance_bound
#print axioms general_balanced_bound
#print axioms general_balanced_attained
end
end DecisionNoisyFeedback
