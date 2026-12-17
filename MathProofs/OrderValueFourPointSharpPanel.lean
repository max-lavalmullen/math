import MathProofs.OrderValueFourPointPanel

namespace OrderValue
set_option maxHeartbeats 700000
noncomputable section

private lemma exists_pos_of_pos_hinge_sum {n : ℕ} (X : Law n) (f : ℝ → ℝ)
    (h : 0 < ∑ i,X.p i*f (X.x i)) :
    ∃ i, 0 < X.p i ∧ 0 < f (X.x i) := by
  by_contra! N
  have H : ∑ i,X.p i*f (X.x i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    rcases eq_or_lt_of_le (X.pp i) with E | E
    · simp [← E]
    · exact mul_nonpos_of_nonneg_of_nonpos (X.pp i) (N i E)
  linarith

private lemma allowed_atoms_of_tents {n : ℕ} (X : Law n)
    (h1 : stop X 0+stop X 2=2*stop X 1)
    (h3 : stop X 2+stop X 4=2*stop X 3)
    (i : Fin n) (p : 0<X.p i) :
    X.x i=0 ∨ X.x i=2 ∨ 4≤X.x i := by
  have H (a : ℝ) (hh : stop X a+stop X (a+2)=2*stop X (a+1)) :
      ¬(a<X.x i ∧ X.x i<a+2) := by
    let T (x : ℝ) := max x a+max x (a+2)-2*max x (a+1)
    have non (x : ℝ) : 0≤T x := by
      simp only [T,max_def]
      split_ifs <;> linarith
    have id0 : ∑ j,X.p j*T (X.x j)=0 := by
      simp only [T,mul_sub,mul_add,mul_left_comm (X.p _),
        Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
      change stop X a+stop X (a+2)-2*stop X (a+1)=0
      linarith
    have term0 : X.p i*T (X.x i)≤0 := by
      rw [←id0]
      exact Finset.single_le_sum (fun j _ => mul_nonneg (X.pp j) (non _)) (Finset.mem_univ i)
    intro ⟨l,u⟩
    have tpos : 0<T (X.x i) := by
      simp only [T,max_def]
      split_ifs <;> linarith
    exact (not_lt_of_ge term0) (mul_pos p tpos)
  have l := H 0 (by norm_num at *; exact h1)
  have u := H 2 (by norm_num at *; exact h3)
  have hx := X.xp i
  push_neg at l u
  by_cases e0 : X.x i=0
  · exact Or.inl e0
  have h2 : 2≤X.x i := by simpa using l (lt_of_le_of_ne hx (Ne.symm e0))
  by_cases e2 : X.x i=2
  · exact Or.inr (Or.inl e2)
  have hu := u (lt_of_le_of_ne h2 (Ne.symm e2))
  exact Or.inr (Or.inr (by linarith))

/-- A mean and five strike evaluations cannot in general be matched with
three atoms. This does not assert sharpness for the stopping-value pair. -/
theorem four_point_panel_sharp :
    ∃ X : Law 4, ¬ ∃ Y : Law 3, ∀ j : Fin 6,
      stop Y (j.val : ℝ)=stop X (j.val : ℝ) := by
  classical
  let X : Law 4 := ⟨fun _ => 1/4, ![0,2,4,6],
    fun _ => by norm_num, fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_succ]⟩
  refine ⟨X,?_⟩
  rintro ⟨Y,E⟩
  have E0 : stop Y 0=3 := by
    have h := E (0:Fin 6)
    simp only [Fin.val_zero,Nat.cast_zero] at h
    change stop Y 0=stop X 0 at h
    rw [h]
    norm_num [X,stop,Fin.sum_univ_succ]
  have E1 : stop Y 1=13/4 := by
    have h := E (1:Fin 6)
    simp only [Fin.val_one,Nat.cast_one] at h
    change stop Y 1=stop X 1 at h
    rw [h]
    norm_num [X,stop,Fin.sum_univ_succ]
  have E2 : stop Y 2=7/2 := by
    have h := E (2:Fin 6)
    change stop Y 2=stop X 2 at h
    rw [h]
    norm_num [X,stop,Fin.sum_univ_succ]
  have E3 : stop Y 3=4 := by
    have h := E (3:Fin 6)
    change stop Y 3=stop X 3 at h
    rw [h]
    norm_num [X,stop,Fin.sum_univ_succ]
  have E4 : stop Y 4=9/2 := by
    have h := E (4:Fin 6)
    change stop Y 4=stop X 4 at h
    rw [h]
    norm_num [X,stop,Fin.sum_univ_succ]
  have E5 : stop Y 5=21/4 := by
    have h := E (5:Fin 6)
    change stop Y 5=stop X 5 at h
    rw [h]
    norm_num [X,stop,Fin.sum_univ_succ]
  let A (x : ℝ) := max x 1 - x
  let B (x : ℝ) := max x 3 - max x 2 - A x
  let C (x : ℝ) := max x 5 - max x 4 - (max x 3 - max x 2)
  let D (x : ℝ) := max x 5 - 5
  have sumA : ∑ i,Y.p i*A (Y.x i)=1/4 := by
    simp only [A,mul_sub,Finset.sum_sub_distrib]
    change stop Y 1-mu Y=1/4
    rw [←stop_zero_eq]
    linarith
  have sumB : ∑ i,Y.p i*B (Y.x i)=1/4 := by
    simp only [B,mul_sub,Finset.sum_sub_distrib,sumA]
    change stop Y 3-stop Y 2-1/4=1/4
    linarith
  have sumC : ∑ i,Y.p i*C (Y.x i)=1/4 := by
    simp only [C,mul_sub,Finset.sum_sub_distrib]
    change stop Y 5-stop Y 4-(stop Y 3-stop Y 2)=1/4
    linarith
  have sumD : ∑ i,Y.p i*D (Y.x i)=1/4 := by
    simp only [D,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,Y.mass]
    change stop Y 5-1*5=1/4
    linarith
  obtain ⟨i,ip,ia⟩ := exists_pos_of_pos_hinge_sum Y A (by linarith)
  obtain ⟨j,jp,jb⟩ := exists_pos_of_pos_hinge_sum Y B (by linarith)
  obtain ⟨k,kp,kc⟩ := exists_pos_of_pos_hinge_sum Y C (by linarith)
  obtain ⟨l,lp,ld⟩ := exists_pos_of_pos_hinge_sum Y D (by linarith)
  have allowed z (q : 0<Y.p z) := allowed_atoms_of_tents Y (by linarith) (by linarith) z q
  have i0 : Y.x i=0 := by
    rcases allowed i ip with h | h | h
    · exact h
    · norm_num [A,h] at ia
    · change 0<max (Y.x i) 1-Y.x i at ia
      rw [max_eq_left (show 1≤Y.x i by linarith)] at ia
      linarith
  have j2 : Y.x j=2 := by
    rcases allowed j jp with h | h | h
    · norm_num [B,A,h] at jb
    · exact h
    · simp only [B,A,max_def] at jb; split_ifs at jb <;> linarith
  have k45 : 4≤Y.x k ∧ Y.x k<5 := by
    rcases allowed k kp with h | h | h
    · norm_num [C,h] at kc
    · norm_num [C,h] at kc
    · refine ⟨h,?_⟩
      simp only [C,max_def] at kc; split_ifs at kc <;> linarith
  have l5 : 5<Y.x l := by simp only [D,max_def] at ld; split_ifs at ld <;> linarith
  have ij : i≠j := fun h => by rw [h,j2] at i0; norm_num at i0
  have ik : i≠k := fun h => by rw [←h,i0] at k45; linarith
  have il : i≠l := fun h => by rw [←h,i0] at l5; linarith
  have jk : j≠k := fun h => by rw [←h,j2] at k45; linarith
  have jl : j≠l := fun h => by rw [←h,j2] at l5; linarith
  have kl : k≠l := fun h => by rw [←h] at l5; linarith [k45.2]
  have ij' : i.val≠j.val := fun v => ij (Fin.ext v)
  have ik' : i.val≠k.val := fun v => ik (Fin.ext v)
  have il' : i.val≠l.val := fun v => il (Fin.ext v)
  have jk' : j.val≠k.val := fun v => jk (Fin.ext v)
  have jl' : j.val≠l.val := fun v => jl (Fin.ext v)
  have kl' : k.val≠l.val := fun v => kl (Fin.ext v)
  omega

#print axioms four_point_panel_sharp
end
end OrderValue
