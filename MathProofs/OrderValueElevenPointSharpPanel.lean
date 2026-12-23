import MathProofs.OrderValueFourOfferElevenPoint
namespace OrderValue
noncomputable section

/-- Eleven disjoint nonnegative probes of the nineteen-cutoff panel.
The interior probes are centered tents, with one-sided end probes. -/
def elevenProbe (i : Fin 11) (x : ℝ) : ℝ :=
  if i=0 then max x 1-max x 0
  else if i=10 then max x 19-19
  else max x (2*(i.val:ℝ)-1)+max x (2*(i.val:ℝ)+1)-2*max x (2*(i.val:ℝ))

theorem eleven_probe_nonneg (i : Fin 11) (x : ℝ) : 0≤elevenProbe i x := by
  unfold elevenProbe
  split_ifs with h h'
  · exact sub_nonneg.2 (max_le_max le_rfl (by norm_num))
  · exact sub_nonneg.2 (le_max_right _ _)
  · simp only [max_def]
    split_ifs <;> linarith

theorem eleven_probe_at_center (i : Fin 11) : elevenProbe i (2*(i.val:ℝ))=1 := by
  unfold elevenProbe
  split_ifs with h h'
  · subst i; norm_num
  · subst i; norm_num
  · rw [max_eq_left (by linarith),max_eq_right (by linarith),max_self]
    ring

theorem eleven_probe_upper (i : Fin 11) (x : ℝ) (hi : i≠10) (hp : 0<elevenProbe i x) :
    x<2*(i.val:ℝ)+1 := by
  by_cases h : i=0
  · subst i
    simp only [elevenProbe,if_true,max_def] at hp
    split_ifs at hp <;> norm_num at hp ⊢ <;> linarith
  · rw [elevenProbe,if_neg h,if_neg hi] at hp
    by_contra! h
    rw [max_eq_left (by linarith),max_eq_left h,max_eq_left (by linarith)] at hp
    linarith

theorem eleven_probe_lower (i : Fin 11) (x : ℝ) (hi : i≠0) (hp : 0<elevenProbe i x) :
    2*(i.val:ℝ)-1<x := by
  unfold elevenProbe at hp
  split_ifs at hp with h h'
  · exact False.elim (hi h)
  · subst i
    simp only [max_def] at hp
    split_ifs at hp <;> norm_num at hp ⊢ <;> linarith
  · by_contra! h
    rw [max_eq_right h,max_eq_right (by linarith),max_eq_right (by linarith)] at hp
    linarith

theorem eleven_probe_disjoint (i j : Fin 11) (x : ℝ) (p : 0<elevenProbe i x)
    (q : 0<elevenProbe j x) : i=j := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · have i10 : i≠10 := by intro e; subst i; omega
    have j0 : j≠0 := by intro e; subst j; omega
    have u := eleven_probe_upper i x i10 p
    have l := eleven_probe_lower j x j0 q
    have t : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
    linarith
  · have j10 : j≠10 := by intro e; subst j; omega
    have i0 : i≠0 := by intro e; subst i; omega
    have u := eleven_probe_upper j x j10 q
    have l := eleven_probe_lower i x i0 p
    have t : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
    linarith

theorem eleven_probe_panel_identity {n m : ℕ} (X : Law n) (Y : Law m)
    (E : ∀ j : Fin 20, stop Y (j.val:ℝ)=stop X (j.val:ℝ)) (i : Fin 11) :
    (∑ j,Y.p j*elevenProbe i (Y.x j))=∑ j,X.p j*elevenProbe i (X.x j) := by
  have E' (r : ℕ) (h : r<20) : stop Y (r:ℝ)=stop X (r:ℝ) := E ⟨r,h⟩
  unfold elevenProbe
  split_ifs with h h'
  · simp only [mul_sub,Finset.sum_sub_distrib]
    change stop Y 1-stop Y 0=stop X 1-stop X 0
    have e1 : stop Y 1=stop X 1 := by simpa using E' 1 (by decide)
    have e0 : stop Y 0=stop X 0 := by simpa using E' 0 (by decide)
    rw [e1,e0]
  · simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,X.mass,Y.mass]
    change stop Y 19-1*19=stop X 19-1*19
    have e19 : stop Y 19=stop X 19 := by simpa using E' 19 (by decide)
    rw [e19]
  · have lo : 1 ≤ i.val := by omega
    have hi : i.val≤9 := by omega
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

theorem exists_pos_of_eleven_probe {n : ℕ} (X : Law n) (i : Fin 11)
    (h : 0<∑ j,X.p j*elevenProbe i (X.x j)) : ∃ j,0<X.p j ∧ 0<elevenProbe i (X.x j) := by
  by_contra! N
  have H : ∑ j,X.p j*elevenProbe i (X.x j)≤0 := by
    apply Finset.sum_nonpos
    intro j _
    rcases eq_or_lt_of_le (X.pp j) with E|E
    · simp [←E]
    · exact mul_nonpos_of_nonneg_of_nonpos (X.pp j) (N j E)
  linarith

/-- The general mean-plus-nineteen-cutoff bound of eleven atoms is sharp.
This is a panel sharpness result, not a sharpness claim for the special
four-offer payoff pair. -/
theorem eleven_point_panel_sharp :
    ∃ X : Law 11, ¬∃ Y : Law 10, ∀ j : Fin 20,
      stop Y (j.val:ℝ)=stop X (j.val:ℝ) := by
  classical
  let X : Law 11 := ⟨fun _ => 1/11,fun i => 2*(i.val:ℝ),
    fun _ => by norm_num,fun _ => by positivity,by norm_num [Fin.sum_univ_succ]⟩
  refine ⟨X,?_⟩
  rintro ⟨Y,E⟩
  have prop (i : Fin 11) : ∃ j,0<Y.p j ∧ 0<elevenProbe i (Y.x j) := by
    apply exists_pos_of_eleven_probe
    rw [eleven_probe_panel_identity X Y E i]
    have L : X.p i*elevenProbe i (X.x i)≤∑ j,X.p j*elevenProbe i (X.x j) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (X.pp j) (eleven_probe_nonneg i _)) (Finset.mem_univ i)
    change (1/11:ℝ)*elevenProbe i (2*(i.val:ℝ))≤_ at L
    rw [eleven_probe_at_center] at L
    linarith
  choose f hf using prop
  have inj : Function.Injective f := by
    intro i j h
    have q := (hf j).2
    rw [←h] at q
    exact eleven_probe_disjoint i j _ (hf i).2 q
  have bad := Fintype.card_le_of_injective f inj
  norm_num at bad

#print axioms eleven_probe_nonneg
#print axioms eleven_probe_panel_identity
#print axioms eleven_point_panel_sharp
end
end OrderValue
