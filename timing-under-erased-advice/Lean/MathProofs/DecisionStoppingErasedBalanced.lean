import MathProofs.DecisionStoppingErasedAdvice
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice
noncomputable section
variable {n m q r : ℕ}

def balanceAssign (k : Fin (n+1)) : Fin (m+1) := ⟨k.val%(m+1),Nat.mod_lt _ (by omega)⟩
def balanceSize (q r : ℕ) (z : Fin (m+1)) : ℕ := q+if z.val < r then 1 else 0

theorem balanced_card (H : n+1=(m+1)*q+r) (R : r < m+1) (z : Fin (m+1)) :
    (cell (balanceAssign (n:=n) (m:=m)) z).card=balanceSize q r z := by
  classical
  let M := m+1
  let L := balanceSize q r z
  have M0 : 0 < M := by dsimp [M];omega
  have Hn : n+1=M*q+r := H
  have Rn : r < M := R
  have Z : z.val < M := z.isLt
  have hl (i : Fin L) : M*i.val+z.val < n+1 := by
    have hi:=i.isLt
    by_cases h : z.val < r
    · have E : L=q+1 := by simp [L,balanceSize,h]
      have hi' : i.val < q+1 := by omega
      by_cases j : i.val < q
      · have T := Nat.mul_le_mul_left M (show i.val+1 ≤ q by omega)
        rw [Nat.mul_add,Nat.mul_one] at T
        omega
      · have j' : i.val=q := by omega
        rw [j',Hn];omega
    · have E : L=q := by simp [L,balanceSize,h]
      have hi' : i.val<q := by omega
      have T := Nat.mul_le_mul_left M (show i.val+1 ≤ q by omega)
      rw [Nat.mul_add,Nat.mul_one] at T
      omega
  let f : Fin L→Fin (n+1) := fun i=>⟨M*i.val+z.val,hl i⟩
  have I : Function.Injective f := by
    intro i j E
    have X : M*i.val+z.val=M*j.val+z.val := congrArg Fin.val E
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left M0 (Nat.add_right_cancel X)
  have EF : cell (balanceAssign (n:=n) (m:=m)) z=univ.image f := by
    ext k
    simp only [cell,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro hk
      have Y : k.val%M=z.val := congrArg Fin.val hk
      have Q : M*(k.val/M)+z.val=k.val := by rw [←Y,Nat.div_add_mod]
      have U : k.val/M < L := by
        dsimp [L,balanceSize]
        by_cases Zr : z.val < r
        · rw [if_pos Zr]
          by_contra! h
          have V := Nat.mul_le_mul_left M h
          rw [Nat.mul_add,Nat.mul_one] at V
          have := k.isLt
          omega
        · rw [if_neg Zr,add_zero]
          by_contra! h
          have V:=Nat.mul_le_mul_left M h
          have := k.isLt
          omega
      exact ⟨⟨k.val/M,U⟩,Fin.ext Q⟩
    · rintro ⟨i,rfl⟩
      apply Fin.ext
      change (M*i.val+z.val)%M=z.val
      simp [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt Z]
  rw [EF,card_image_of_injective _ I];simp [L]

theorem balanced_overload_bound (p g : ℝ) (P : 0 ≤ p) (PU : p ≤ 1) (G : 0 ≤ g)
    (H : n+1=(m+1)*q+r) (R : r < m+1)
    (A : g*(n+1:ℝ) ≤ p*(m+1)+(1-p))
    (B : (r:ℝ)*(g*(q+1)-p) ≤ 1-p) :
    ∑ z : Fin (m+1),max 0 (g*((cell (balanceAssign (n:=n) (m:=m)) z).card:ℝ)-p) ≤ 1-p := by
  classical
  have H' : (n+1:ℝ)=(m+1:ℝ)*q+r := by exact_mod_cast H
  have S : ∑ z : Fin (m+1),((cell (balanceAssign (n:=n) (m:=m)) z).card:ℝ)=n+1 := by
    exact_mod_cast cell_card_sum (balanceAssign (n:=n) (m:=m))
  by_cases Q : p ≤ g*q
  · have E (z : Fin (m+1)) : 0 ≤ g*((cell (balanceAssign (n:=n) (m:=m)) z).card:ℝ)-p := by
      rw [balanced_card H R z]
      unfold balanceSize
      have J : (q:ℝ) ≤ ((q+if z.val < r then 1 else 0:ℕ):ℝ) := by exact_mod_cast (Nat.le_add_right q _)
      have U:=mul_le_mul_of_nonneg_left J G
      linarith
    simp_rw [max_eq_right (E _)]
    rw [sum_sub_distrib,←mul_sum,S]
    simp
    linarith
  · have Q' : g*q≤p := le_of_not_ge Q
    have E (z : Fin (m+1)) :
        max 0 (g*((cell (balanceAssign (n:=n) (m:=m)) z).card:ℝ)-p)=
          if z.val < r then max 0 (g*(q+1)-p) else 0 := by
      rw [balanced_card H R z]
      unfold balanceSize
      by_cases h : z.val < r
      · simp [h]
      · simp [h,max_eq_left (sub_nonpos.mpr Q')]
    simp_rw [E]
    rw [sum_ite, sum_const,sum_const_zero,add_zero]
    have T : ((univ : Finset (Fin (m+1))).filter (fun z=>z.val < r)).card=r :=
      prefixSet_card (m+1) r R.le
    rw [T,nsmul_eq_mul]
    by_cases J : g*(q+1) ≤ p
    · rw [max_eq_left (sub_nonpos.mpr J),mul_zero];linarith
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge J))];exact B

#print axioms balanced_card
#print axioms balanced_overload_bound
end
end DecisionStoppingErasedAdvice
