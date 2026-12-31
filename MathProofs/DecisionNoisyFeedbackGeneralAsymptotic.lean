import MathProofs.DecisionNoisyFeedbackGeneralExact
namespace DecisionNoisyFeedback
noncomputable section
set_option maxHeartbeats 2000000

def continuousScore (a b:ℝ) : ℝ :=
  1/4+(a+b-1)^2/(8*min a b)

theorem continuous_square (a b u v w z:ℝ) (O:b≤a) (B:0<b) :
    generalScore a b u v w z =
      (u+v+w+z)^2*continuousScore a b-
      b/2*((u+v)-(u+v+w+z)*(1-a+b)/(2*b))^2-
      ((a-b)*((u-v)-(w-z))^2+(1-(a-b))*(u-v)^2+
      (mixedDist a b-(a-b))*(w-z)^2)/4 := by
  unfold continuousScore generalScore mixedDist
  rw [min_eq_right O,max_eq_left O]
  field_simp [B.ne']
  ring

theorem continuousScore_sym (a b:ℝ) : continuousScore a b=continuousScore b a := by
  unfold continuousScore
  rw [min_comm,add_comm a b]

theorem ordered_continuous_upper (a b u v w z:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1)
    (H:1≤a+b) (O:b≤a) :
    generalScore a b u v w z ≤ (u+v+w+z)^2*continuousScore a b := by
  by_cases B0:b=0
  · have A1:a=1:=by linarith
    subst b;subst a
    simp [continuousScore,generalScore,mixedDist]
    nlinarith [sq_nonneg (u+z-v-w)]
  · have bp:0<b:=lt_of_le_of_ne B (Ne.symm B0)
    rw [continuous_square a b u v w z O bp]
    have D:0 ≤ mixedDist a b-(a-b):=by unfold mixedDist;rw [max_eq_left O];linarith
    have E:0≤1-(a-b):=by linarith
    have P:0 ≤ a-b:=by linarith
    have S:0≤b/2*(u+v-(u+v+w+z)*(1-a+b)/(2*b))^2:=by positivity
    have T:0≤((a-b)*((u-v)-(w-z))^2+(1-(a-b))*(u-v)^2+(mixedDist a b-(a-b))*(w-z)^2)/4:=by positivity
    linarith

theorem continuous_upper (a b u v w z:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1)
    (H:1≤a+b) :
    generalScore a b u v w z ≤ (u+v+w+z)^2*continuousScore a b := by
  rcases le_total b a with O|O
  · exact ordered_continuous_upper a b u v w z A A' B B' H O
  · rw [general_score_swap,continuousScore_sym]
    convert ordered_continuous_upper b a u v z w B B' A A' (by linarith) O using 1 <;> ring

theorem ordered_rounding_witness (a b:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1)
    (H:1≤a+b) (O:b≤a) (n:ℕ) :
    ∃ u v w z:ℕ,u+v+w+z=n ∧ (n:ℝ)^2*continuousScore a b-1 ≤ generalScore a b u v w z := by
  by_cases B0:b=0
  · have A1:a=1:=by linarith
    subst b;subst a
    refine ⟨n-n/2,n/2,0,0,by have:=balanced_sum n;omega,?_⟩
    have T:=balanced_sum n
    have T':((n-n/2:ℕ):ℝ)+(n/2:ℕ)=n:=by exact_mod_cast T
    have D:=balanced_diff n
    have E:((n%2:ℕ):ℝ)≤1:=by exact_mod_cast (show n%2≤1 by omega)
    have F:0≤((n%2:ℕ):ℝ):=by positivity
    have M:(((n-n/2:ℕ):ℝ)-(n/2:ℕ))^2≤1:=by rw [D];nlinarith
    norm_num [continuousScore,generalScore,mixedDist]
    nlinarith
  · have bp:0<b:=lt_of_le_of_ne B (Ne.symm B0)
    let tstar:ℝ:=(n:ℝ)*(1-a+b)/(2*b)
    have TS:0≤tstar:=by
      dsimp [tstar]
      have N:0≤1-a+b:=by linarith
      positivity
    have TN:tstar≤n:=by
      dsimp [tstar]
      apply (div_le_iff₀ (by positivity:0<2*b)).2
      have E:1-a+b≤2*b:=by linarith
      nlinarith [mul_le_mul_of_nonneg_left E (show 0≤(n:ℝ) by positivity)]
    let t:ℕ:=⌊tstar⌋₊
    have tN:t≤n:=by exact_mod_cast (Nat.floor_le TS).trans TN
    have tlo:(t:ℝ)≤tstar:=Nat.floor_le TS
    have thi:tstar<(t:ℝ)+1:=Nat.lt_floor_add_one tstar
    let s:=n-t
    let u:=t-t/2
    let v:=t/2
    let w:=s-s/2
    let z:=s/2
    have Sunt:u+v+w+z=n:=by
      have T:=balanced_sum t
      have S:=balanced_sum s
      dsimp [u,v,w,z,s] at *
      omega
    refine ⟨u,v,w,z,Sunt,?_⟩
    have Tot:(u:ℝ)+v+w+z=n:=by exact_mod_cast Sunt
    have T:u+v=t:=balanced_sum t
    have T':(u:ℝ)+v=t:=by exact_mod_cast T
    have DU:(u:ℝ)-v=(t%2:ℕ):=balanced_diff t
    have DW:(w:ℝ)-z=(s%2:ℕ):=balanced_diff s
    have DT:0≤((t%2:ℕ):ℝ) ∧ ((t%2:ℕ):ℝ)≤1:=⟨by positivity,by exact_mod_cast (show t%2≤1 by omega)⟩
    have DS:0≤((s%2:ℕ):ℝ) ∧ ((s%2:ℕ):ℝ)≤1:=⟨by positivity,by exact_mod_cast (show s%2≤1 by omega)⟩
    have E:((t:ℝ)-tstar)^2≤1:=by
      nlinarith only [mul_nonneg (show 0≤1+((t:ℝ)-tstar) by linarith) (show 0≤1-((t:ℝ)-tstar) by linarith)]
    have E1:(((t%2:ℕ):ℝ)-((s%2:ℕ):ℝ))^2≤1:=by
      have h1:0≤1+((t%2:ℕ):ℝ)-((s%2:ℕ):ℝ):=by linarith [DT.1,DS.2]
      have h2:0≤1-((t%2:ℕ):ℝ)+((s%2:ℕ):ℝ):=by linarith [DT.2,DS.1]
      nlinarith only [mul_nonneg h1 h2]
    have E2:(((t%2:ℕ):ℝ))^2≤1:=by nlinarith only [mul_nonneg (show 0≤1+((t%2:ℕ):ℝ) by positivity) (sub_nonneg.mpr DT.2)]
    have E3:(((s%2:ℕ):ℝ))^2≤1:=by nlinarith only [mul_nonneg (show 0≤1+((s%2:ℕ):ℝ) by positivity) (sub_nonneg.mpr DS.2)]
    have D:0 ≤ mixedDist a b-(a-b):=by unfold mixedDist;rw [max_eq_left O];linarith
    have D':mixedDist a b≤1:=by unfold mixedDist;rw [max_eq_left O];linarith
    have P:0 ≤ a-b:=by linarith
    have P':0≤1-(a-b):=by linarith
    have S0:=mul_le_mul_of_nonneg_left E (show 0≤b/2 by positivity)
    have S1:=mul_le_mul_of_nonneg_left E1 P
    have S2:=mul_le_mul_of_nonneg_left E2 P'
    have S3:=mul_le_mul_of_nonneg_left E3 D
    have Eq:=continuous_square a b (u:ℝ) (v:ℝ) (w:ℝ) (z:ℝ) O bp
    rw [Tot,T',DU,DW] at Eq
    change generalScore a b (u:ℝ) v w z = (n:ℝ)^2*continuousScore a b-b/2*((t:ℝ)-tstar)^2- _ at Eq
    linarith only [Eq,S0,S1,S2,S3,B',D',P]

theorem continuous_rounding_witness (a b:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1)
    (H:1≤a+b) (n:ℕ) :
    ∃ u v w z:ℕ,u+v+w+z=n ∧ (n:ℝ)^2*continuousScore a b-1 ≤ generalScore a b u v w z := by
  rcases le_total b a with O|O
  · exact ordered_rounding_witness a b A A' B B' H O n
  · obtain ⟨u,v,w,z,E,F⟩:=ordered_rounding_witness b a B B' A A' (by linarith) O n
    refine ⟨u,v,z,w,by omega,?_⟩
    rw [continuousScore_sym,general_score_swap]
    exact F

theorem maxGeneralScore_approx (a b:ℝ) (A:0≤a) (A':a≤1) (B:0≤b) (B':b≤1)
    (H:1≤a+b) (n:ℕ) :
    (n:ℝ)^2*continuousScore a b-1 ≤ maxGeneralScore a b n ∧
      maxGeneralScore a b n ≤ (n:ℝ)^2*continuousScore a b := by
  constructor
  · obtain ⟨u,v,w,z,E,F⟩:=continuous_rounding_witness a b A A' B B' H n
    have G:=general_balanced_bound a b A A' B B' H u v w z
    rw [E] at G
    exact F.trans (G.trans (maxGeneralScore_bound a b n (u+v) (by omega)))
  · let t:ℕ:=(generalOptimalTotal a b n).val
    have T:t≤n:=by have :=(generalOptimalTotal a b n).isLt;omega
    obtain ⟨u,v,w,z,E,_,F⟩:=general_balanced_attained a b n t T
    have G:=continuous_upper a b (u:ℝ) (v:ℝ) (w:ℝ) (z:ℝ) A A' B B' H
    have ER:(u:ℝ)+v+w+z=n:=by exact_mod_cast E
    rw [ER,F] at G
    exact G

#print axioms continuous_square
#print axioms continuous_upper
#print axioms ordered_rounding_witness
#print axioms continuous_rounding_witness
#print axioms maxGeneralScore_approx
end
end DecisionNoisyFeedback
