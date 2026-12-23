import MathProofs.OrderValueGenericSharpPanel

namespace OrderValue
noncomputable section

/-- Probes for the odd panel 1,...,2m+1, with the mean at zero. -/
def oddProbe (m : ℕ) (i : Fin (m+2)) (x : ℝ) : ℝ :=
  if i.val=0 then max x 1-max x 0
  else if i.val=m+1 then max x (2*(m:ℝ)+1)-(2*(m:ℝ)+1)
  else max x (2*(i.val:ℝ)-1)+max x (2*(i.val:ℝ)+1)-2*max x (2*(i.val:ℝ))

theorem odd_probe_nonneg (m : ℕ) (i : Fin (m+2)) (x : ℝ) : 0≤oddProbe m i x := by
  unfold oddProbe
  split_ifs
  · exact sub_nonneg.2 (max_le_max le_rfl (by norm_num))
  · exact sub_nonneg.2 (le_max_right _ _)
  · simp only [max_def]
    split_ifs <;> linarith

theorem odd_probe_center (m : ℕ) (i : Fin (m+2)) :
    oddProbe m i (2*(i.val:ℝ))=1 := by
  unfold oddProbe
  split_ifs with h h'
  · simp [h]
  · rw [h']
    push_cast
    rw [max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith),max_eq_right (by linarith),max_self]
    ring

theorem odd_probe_upper (m : ℕ) (i : Fin (m+2)) (x : ℝ)
    (hi : i.val≠m+1) (hp : 0<oddProbe m i x) : x<2*(i.val:ℝ)+1 := by
  by_cases h : i.val=0
  · simp only [oddProbe,if_pos h,max_def] at hp
    rw [h]
    norm_num
    split_ifs at hp <;> linarith
  · rw [oddProbe,if_neg h,if_neg hi] at hp
    by_contra! h
    rw [max_eq_left (by linarith),max_eq_left h,max_eq_left (by linarith)] at hp
    linarith

theorem odd_probe_lower (m : ℕ) (i : Fin (m+2)) (x : ℝ)
    (hi : i.val≠0) (hp : 0<oddProbe m i x) : 2*(i.val:ℝ)-1<x := by
  rw [oddProbe,if_neg hi] at hp
  by_cases h : i.val=m+1
  · rw [if_pos h] at hp
    rw [h]
    push_cast
    simp only [max_def] at hp
    split_ifs at hp <;> linarith
  · rw [if_neg h] at hp
    by_contra! h
    rw [max_eq_right h,max_eq_right (by linarith),max_eq_right (by linarith)] at hp
    linarith

theorem odd_probe_disjoint (m : ℕ) (i j : Fin (m+2)) (x : ℝ)
    (p : 0<oddProbe m i x) (q : 0<oddProbe m j x) : i=j := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · have il : i.val≠m+1 := by have := j.isLt; omega
    have j0 : j.val≠0 := by omega
    have u := odd_probe_upper m i x il p
    have l := odd_probe_lower m j x j0 q
    have t : (i.val:ℝ)+1≤(j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
    linarith
  · have jl : j.val≠m+1 := by have := i.isLt; omega
    have i0 : i.val≠0 := by omega
    have u := odd_probe_upper m j x jl q
    have l := odd_probe_lower m i x i0 p
    have t : (j.val:ℝ)+1≤(i.val:ℝ) := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
    linarith

theorem odd_probe_panel_identity {n r : ℕ} (m : ℕ)
    (X : Law n) (Y : Law r)
    (E : ∀ j : Fin (2*m+2), stop Y (j.val:ℝ)=stop X (j.val:ℝ)) (i : Fin (m+2)) :
    (∑ j,Y.p j*oddProbe m i (Y.x j))=∑ j,X.p j*oddProbe m i (X.x j) := by
  have E' (r : ℕ) (h : r<2*m+2) : stop Y (r:ℝ)=stop X (r:ℝ) := E ⟨r,h⟩
  unfold oddProbe
  split_ifs with h h'
  · simp only [mul_sub,Finset.sum_sub_distrib]
    change stop Y 1-stop Y 0=stop X 1-stop X 0
    have e1 : stop Y 1=stop X 1 := by simpa using E' 1 (by omega)
    have e0 : stop Y 0=stop X 0 := by simpa using E' 0 (by omega)
    rw [e1,e0]
  · simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,X.mass,Y.mass]
    change stop Y (2*(m:ℝ)+1)-1*(2*(m:ℝ)+1)=stop X (2*(m:ℝ)+1)-1*(2*(m:ℝ)+1)
    have e := E' (2*m+1) (by omega)
    push_cast at e
    rw [e]
  · have lo : 1 ≤ i.val := by omega
    have hi : i.val≤m := by have := i.isLt; omega
    have e1 : stop Y (2*(i.val:ℝ)-1)=stop X (2*(i.val:ℝ)-1) := by
      have e := E' (2*i.val-1) (by omega)
      push_cast [Nat.cast_sub (by omega : 1≤2*i.val)] at e
      exact e
    have e2 : stop Y (2*(i.val:ℝ)+1)=stop X (2*(i.val:ℝ)+1) := by
      have e := E' (2*i.val+1) (by omega)
      push_cast at e
      exact e
    have e3 : stop Y (2*(i.val:ℝ))=stop X (2*(i.val:ℝ)) := by
      have e := E' (2*i.val) (by omega)
      push_cast at e
      exact e
    simp only [mul_sub,mul_add,mul_left_comm (_ : ℝ) 2,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,←Finset.mul_sum]
    change stop Y (2*(i.val:ℝ)-1)+stop Y (2*(i.val:ℝ)+1)-2*stop Y (2*(i.val:ℝ))=
      stop X (2*(i.val:ℝ)-1)+stop X (2*(i.val:ℝ)+1)-2*stop X (2*(i.val:ℝ))
    rw [e1,e2,e3]

theorem exists_pos_of_odd_probe {n : ℕ} (m : ℕ) (X : Law n) (i : Fin (m+2))
    (h : 0<∑ j,X.p j*oddProbe m i (X.x j)) : ∃ j,0<X.p j ∧ 0<oddProbe m i (X.x j) := by
  by_contra! N
  have H : ∑ j,X.p j*oddProbe m i (X.x j)≤0 := by
    apply Finset.sum_nonpos
    intro j _
    rcases eq_or_lt_of_le (X.pp j) with E|E
    · simp [←E]
    · exact mul_nonpos_of_nonneg_of_nonpos (X.pp j) (N j E)
  linarith

/-- Mean plus 2m+1 nonnegative thresholds can require m+2 atoms. -/
theorem odd_panel_sharp (m : ℕ) :
    ∃ X : Law (m+2), ¬∃ Y : Law (m+1), ∀ j : Fin (2*m+2),
      stop Y (j.val:ℝ)=stop X (j.val:ℝ) := by
  classical
  have nz : ((m:ℝ)+2)≠0 := by positivity
  let X : Law (m+2) := ⟨fun _ => 1/((m:ℝ)+2),fun i => 2*(i.val:ℝ),
    fun _ => by positivity,fun _ => by positivity,by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
      field_simp⟩
  refine ⟨X,?_⟩
  rintro ⟨Y,E⟩
  have prop (i : Fin (m+2)) : ∃ j,0<Y.p j ∧ 0<oddProbe m i (Y.x j) := by
    apply exists_pos_of_odd_probe m
    rw [odd_probe_panel_identity m X Y E i]
    have L : X.p i*oddProbe m i (X.x i)≤∑ j,X.p j*oddProbe m i (X.x j) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (X.pp j) (odd_probe_nonneg m i _)) (Finset.mem_univ i)
    change (1/((m:ℝ)+2))*oddProbe m i (2*(i.val:ℝ))≤_ at L
    rw [odd_probe_center,mul_one] at L
    exact (by positivity : 0 < 1 / ((m:ℝ)+2)).trans_le L
  choose f hf using prop
  have inj : Function.Injective f := by
    intro i j h
    have q := (hf j).2
    rw [←h] at q
    exact odd_probe_disjoint m i j _ (hf i).2 q
  have bad := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin] at bad
  omega

/-- Adding one more strike cannot remove the odd-panel obstruction. -/
theorem even_positive_panel_sharp (m : ℕ) :
    ∃ X : Law (m+2), ¬∃ Y : Law (m+1), ∀ j : Fin (2*m+3),
      stop Y (j.val:ℝ)=stop X (j.val:ℝ) := by
  obtain ⟨X,H⟩ := odd_panel_sharp m
  refine ⟨X,?_⟩
  rintro ⟨Y,E⟩
  exact H ⟨Y,fun j => E j.castSucc⟩

#print axioms odd_probe_nonneg
#print axioms odd_probe_panel_identity
#print axioms odd_panel_sharp
#print axioms even_positive_panel_sharp
end
end OrderValue
