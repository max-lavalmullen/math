import MathProofs.DecisionCapacityMinimax
namespace DecisionCapacity
open Finset Set
noncomputable section
variable {T P : Type} [Fintype T] [Fintype P] [DecidableEq T] [DecidableEq P] [Nonempty T] [Nonempty P]

def menuScore (u : T→P→ℝ) (q : T→ℝ) (p : P) : ℝ:=∑ k,q k*u k p

theorem menuScore_convex (u : T→P→ℝ) :
    Convex ℝ ((fun q:T→ℝ=>menuScore u q) '' priorSet T) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨qx,HX,rfl⟩:=hx
  obtain ⟨qy,HY,rfl⟩:=hy
  refine ⟨a • qx+b • qy,priorSet_convex HX HY ha hb hab,?_⟩
  ext p
  unfold menuScore
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib]
  simp_rw [mul_assoc,←mul_sum]

theorem finite_menu_threshold (u : T→P→ℝ) (R : ℝ) :
    (∃ π:P→ℝ,PriorOK π ∧ ∀ k,R≤∑ p,π p*u k p) ↔
    (∀ q:T→ℝ,PriorOK q→∃ p:P,R≤ menuScore u q p) := by
  classical
  constructor
  · rintro ⟨π,⟨PN,PS⟩,V⟩ q ⟨QN,QS⟩
    obtain ⟨p,_,H⟩:=exists_max_image univ (menuScore u q) univ_nonempty
    refine ⟨p,?_⟩
    calc
      R = ∑ k,q k*R := by rw [←sum_mul,QS,one_mul]
      _ ≤ ∑ k,q k*(∑ j,π j*u k j) := sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (V k) (QN k)
      _ = ∑ j,π j*menuScore u q j := by
        unfold menuScore
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _;ring
      _ ≤ ∑ j,π j*menuScore u q p := sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (H j (mem_univ _)) (PN j)
      _ = _ := by rw [←sum_mul,PS,one_mul]
  · intro H
    let C : Set (P→ℝ):=(fun q:T→ℝ=>menuScore u q) '' priorSet T
    have V : ∀ a∈C,∃ p,R≤a p := by rintro _ ⟨q,hq,rfl⟩;exact H q hq
    obtain ⟨π,PN,PS,PV⟩:=DecisionStoppingMinimax.robust_mixture_threshold C (menuScore_convex u) (priorSet_nonempty.image _) R V
    refine ⟨π,⟨PN,PS⟩,fun k=>?_⟩
    let q:T→ℝ:=fun j=>if j=k then 1 else 0
    have Q : q∈priorSet T := by
      constructor
      · intro j;unfold q;split <;> norm_num
      · simp [q]
    simpa [menuScore,q] using PV (menuScore u q) ⟨q,Q,rfl⟩

def resourceNet (u : T→P→ℝ) (c : P→ℝ) (B R : ℝ) : Option T→P→ℝ
  | none,p => B-c p
  | some k,p => u k p-R

theorem resource_mix_iff_augmented (u : T→P→ℝ) (c : P→ℝ) (B R : ℝ) :
    (∃ π:P→ℝ,PriorOK π ∧ (∑ p,π p*c p)≤B ∧ ∀ k,R≤∑ p,π p*u k p) ↔
      ∀ q:Option T→ℝ,PriorOK q→∃ p,0≤ menuScore (resourceNet u c B R) q p := by
  rw [←finite_menu_threshold (resourceNet u c B R) 0]
  constructor
  · rintro ⟨π,hπ,cb,V⟩
    refine ⟨π,hπ,?_⟩
    intro k
    cases k with
    | none =>
      change 0≤∑ p,π p*(B-c p)
      rw [show (∑ p,π p*(B-c p))=B-(∑ p,π p*c p) by simp_rw [mul_sub,sum_sub_distrib,←sum_mul,hπ.2,one_mul]]
      exact sub_nonneg.mpr cb
    | some k =>
      change 0≤∑ p,π p*(u k p-R)
      simp_rw [mul_sub,sum_sub_distrib,←sum_mul,hπ.2,one_mul]
      exact sub_nonneg.mpr (V k)
  · rintro ⟨π,hπ,V⟩
    refine ⟨π,hπ,?_,fun k=>?_⟩
    · have H:=V none
      change 0≤∑ p,π p*(B-c p) at H
      simp_rw [mul_sub,sum_sub_distrib,←sum_mul,hπ.2,one_mul] at H
      exact sub_nonneg.mp H
    · have H:=V (some k)
      change 0≤∑ p,π p*(u k p-R) at H
      simp_rw [mul_sub,sum_sub_distrib,←sum_mul,hπ.2,one_mul] at H
      exact sub_nonneg.mp H

theorem resource_augmented_score (u : T→P→ℝ) (c : P→ℝ) (B R : ℝ) (q : Option T→ℝ) (p:P) :
    menuScore (resourceNet u c B R) q p=
      q none*(B-c p)+∑ k,q (some k)*(u k p-R) := by
  unfold menuScore
  rw [Fintype.sum_option]
  rfl

/-- An exact scalar-price test for a finite expected resource budget, including
the case where the cheapest design already costs more than the budget. -/
theorem resource_price_dual (u : T→P→ℝ) (c : P→ℝ) (B R : ℝ) :
    (∃ π:P→ℝ,PriorOK π ∧ (∑ p,π p*c p)≤B ∧ ∀ k,R≤∑ p,π p*u k p) ↔
      (∃ p,c p≤B) ∧
      (∀ q:T→ℝ,PriorOK q→∀ l:ℝ,0≤l→∃ p,R-l*B≤ menuScore u q p-l*c p) := by
  rw [resource_mix_iff_augmented]
  constructor
  · intro H
    let q0 : Option T→ℝ := fun x=>if x=none then 1 else 0
    have Q0 : PriorOK q0 := ⟨fun x=>by unfold q0;split <;> norm_num,by simp [q0]⟩
    obtain ⟨p,hp⟩:=H q0 Q0
    rw [resource_augmented_score] at hp
    have C : c p≤B := by simpa [q0] using hp
    refine ⟨⟨p,C⟩,fun q hq l L=>?_⟩
    let t:ℝ:=1+l
    have TP : 0<t:=by dsimp [t];linarith
    let w : Option T→ℝ := fun | none=>l/t | some k=>q k/t
    have WO : PriorOK w := by
      constructor
      · intro k;cases k with
        | none=>exact div_nonneg L TP.le
        | some k=>exact div_nonneg (hq.1 k) TP.le
      · rw [Fintype.sum_option]
        simp only [w,←sum_div,hq.2]
        field_simp [t];ring
    obtain ⟨j,hj⟩:=H w WO
    rw [resource_augmented_score] at hj
    change 0≤l/t*(B-c j)+∑ k,(q k/t)*(u k j-R) at hj
    have S : (∑ k,(q k/t)*(u k j-R))=(menuScore u q j-R)/t := by
      unfold menuScore
      have E : (∑ k,q k*(u k j-R))=(∑ k,q k*u k j)-R:=by simp_rw [mul_sub,sum_sub_distrib,←sum_mul,hq.2,one_mul]
      rw [←E, sum_div]
      apply sum_congr rfl;intro k _;ring
    rw [S,div_mul_eq_mul_div,←add_div] at hj
    have U:0≤l*(B-c j)+(menuScore u q j-R):=by simpa using (le_div_iff₀ TP).mp hj
    exact ⟨j,by linarith only [U]⟩
  · rintro ⟨⟨p,hp⟩,H⟩ w ⟨WN,WS⟩
    rw [Fintype.sum_option] at WS
    let s:ℝ:=∑ k,w (some k)
    have S0 : 0≤s:=sum_nonneg fun k _=>WN (some k)
    have E : w none+s=1:=WS
    by_cases h:s=0
    · have Z(k:T):w (some k)=0:=by
        have J:=single_le_sum (fun i _=>WN (some i)) (mem_univ k)
        change w (some k)≤s at J
        linarith [WN (some k)]
      have W : w none=1:=by linarith
      exact ⟨p,by rw [resource_augmented_score,W];simp [Z,sub_nonneg.mpr hp]⟩
    · have SP:0<s:=lt_of_le_of_ne S0 (Ne.symm h)
      let q:T→ℝ:=fun k=>w (some k)/s
      have Q : PriorOK q:=⟨fun k=>div_nonneg (WN _) S0,by unfold q;rw [←sum_div];exact div_self h⟩
      obtain ⟨j,hj⟩:=H q Q (w none/s) (div_nonneg (WN _) S0)
      refine ⟨j,?_⟩
      rw [resource_augmented_score]
      have J : (∑ k,w (some k)*(u k j-R))=s*(menuScore u q j-R) := by
        unfold menuScore q
        rw [mul_sub,mul_sum]
        have X : (∑ k,s*(w (some k)/s*u k j))=∑ k,w (some k)*u k j := by
          apply sum_congr rfl;intro k _;field_simp
        rw [X]
        simp_rw [mul_sub,sum_sub_distrib,←sum_mul]
        rfl
      rw [J]
      have K : (w none/s)*s=w none:=div_mul_cancel₀ _ h
      have T := mul_le_mul_of_nonneg_right hj S0
      rw [sub_mul,sub_mul] at T
      have T1: w none/s*B*s=w none*B:=by rw [mul_comm _ B,mul_assoc,K];ring
      have T2: w none/s*c j*s=w none*c j:=by rw [mul_comm _ (c j),mul_assoc,K];ring
      rw [T1,T2] at T
      nlinarith only [T]

#print axioms finite_menu_threshold
#print axioms resource_mix_iff_augmented
#print axioms resource_price_dual
end
end DecisionCapacity
