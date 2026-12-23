import MathProofs.OrderValueManySureFinite.ManySureFiniteEnvelope
namespace ManySure
open Finset
open scoped BigOperators
noncomputable section

def hingeRaw (j : ℕ) (x y : ℝ) : ℝ := x-((1-x)*y)*(((j:ℝ)+1)/weight j)
def hinge (j : ℕ) (x y : ℝ) : ℝ := max 0 (hingeRaw j x y)
def penalty (q : ℕ→ℝ) (m : ℕ) (p k : ℝ) : ℝ :=
  p*k+∑ j∈range m,weight j*max 0 (q j-k)

theorem weight_pos (j : ℕ) : 0<weight j := by unfold weight; positivity

theorem hingeRaw_antitone (x y : ℝ) (hx : x≤1) (hy : 0≤y) :
    Antitone (fun j=>hingeRaw j x y) := by
  intro i j hij
  have H : (i:ℝ)≤j := by exact_mod_cast hij
  have ha : ((i:ℝ)+1)/weight i≤((j:ℝ)+1)/weight j := by
    rw [div_le_div_iff₀ (weight_pos i) (weight_pos j)]
    unfold weight
    nlinarith
  unfold hingeRaw
  have hc : 0≤(1-x)*y := mul_nonneg (sub_nonneg.mpr hx) hy
  have E := mul_le_mul_of_nonneg_left ha hc
  dsimp only
  linarith only [E]

theorem hinge_bounds (j : ℕ) (x y : ℝ) (hx0 : 0≤x) (hx1 : x≤1) (hy : 0≤y) :
    0≤hinge j x y ∧ hinge j x y≤x ∧ raw x y≤hinge j x y := by
  have A : 0≤((j:ℝ)+1)/weight j := by unfold weight; positivity
  have B : ((j:ℝ)+1)/weight j≤1 := (div_le_iff₀ (weight_pos j)).2 (by unfold weight; linarith)
  have C : 0≤(1-x)*y := mul_nonneg (by linarith) hy
  unfold hinge
  refine ⟨le_max_left _ _,max_le hx0 ?_,?_⟩
  · unfold hingeRaw; linarith only [mul_nonneg C A]
  · apply le_trans _ (le_max_right _ _)
    unfold hingeRaw raw
    have E:=mul_le_mul_of_nonneg_left B C
    rw [mul_one] at E
    linarith only [E]

theorem quantile_minimizes (q : ℕ→ℝ) (hq : Antitone q) (m r : ℕ) (hr : r<m)
    (p k : ℝ) (hk : 0≤k)
    (hp1 : (∑ j∈range r,weight j)≤p)
    (hp2 : p≤∑ j∈range (r+1),weight j) :
    penalty q m p (max 0 (q r))≤penalty q m p k := by
  let t:=max 0 (q r)
  have ht0 : 0≤t := le_max_left _ _
  have W : ∀ j,0≤weight j := fun j=>(weight_pos j).le
  rcases le_total k t with H|H
  · by_cases ht : t=0
    · have hkt : k=t := le_antisymm H (ht.symm ▸ hk)
      simp [hkt,t]
    · have htpos : 0<t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have qt : q r=t := by
        dsimp [t] at htpos ⊢
        have hq0 : 0≤q r := by
          by_contra! h
          rw [max_eq_left h.le] at htpos
          linarith
        rw [max_eq_right hq0]
      have hsum : (∑ j∈range (r+1),weight j)*(t-k)≤
          ∑ j∈range m,weight j*(max 0 (q j-k)-max 0 (q j-t)) := by
        rw [Finset.sum_mul]
        calc
          _ ≤ ∑ j∈range (r+1),weight j*(max 0 (q j-k)-max 0 (q j-t)) := by
            apply sum_le_sum
            intro j hj
            have h : j≤r := Nat.lt_succ_iff.mp (mem_range.mp hj)
            have qj : t≤q j := qt ▸ hq h
            rw [max_eq_right (by linarith : 0≤q j-k),max_eq_right (by linarith : 0≤q j-t)]
            ring_nf; exact le_rfl
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_of_lt hr)) fun j _ _=>by
            exact mul_nonneg (W j) (sub_nonneg.mpr (max_le_max_left 0 (by linarith)))
      have hp := mul_le_mul_of_nonneg_right hp2 (sub_nonneg.mpr H)
      unfold penalty
      change p*t+_≤_
      simp only [mul_sub,sum_sub_distrib] at hsum
      linarith
  · have hsum : (∑ j∈range m,weight j*(max 0 (q j-t)-max 0 (q j-k)))≤
        (∑ j∈range r,weight j)*(k-t) := by
      rw [Finset.sum_mul]
      have he : (∑ j∈range m,weight j*(max 0 (q j-t)-max 0 (q j-k)))=
          ∑ j∈range r,weight j*(max 0 (q j-t)-max 0 (q j-k)) := by
        symm
        apply sum_subset (range_mono hr.le)
        intro j hj hn
        have h : r≤j := Nat.le_of_not_gt (fun z=>hn (mem_range.mpr z))
        have hqj : q j≤t := (hq h).trans (le_max_right _ _)
        rw [max_eq_left (by linarith : q j-t≤0),max_eq_left (by linarith : q j-k≤0),sub_self,mul_zero]
      rw [he]
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (W j)
      have G : max 0 (q j-t)≤max 0 (q j-k)+(k-t) := by
        apply max_le
        · linarith [le_max_left 0 (q j-k)]
        · linarith [le_max_right 0 (q j-k)]
      linarith
    have hp := mul_le_mul_of_nonneg_right hp1 (sub_nonneg.mpr H)
    unfold penalty
    change p*t+_≤_
    simp only [mul_sub,sum_sub_distrib] at hsum
    linarith

theorem err_hinges (j : ℕ) (x y ka kb : ℝ) (ha : raw x y≤ka) (hb : raw y x≤kb) :
    err x y ka kb j=weight j*(max 0 (hingeRaw j x y-ka)+max 0 (hingeRaw j y x-kb)) := by
  have env_eq (x y ka : ℝ) :
      env x ka (cutoff j y)=cutoff j y+ka+max 0 (hingeRaw j x y-ka) := by
    have Hdiff : 1+x*cutoff j y-(cutoff j y+ka)=hingeRaw j x y-ka := by
      unfold cutoff hingeRaw
      ring
    unfold env
    rcases le_total 0 (hingeRaw j x y-ka) with H|H
    · rw [max_eq_right H,max_eq_left (by linarith only [Hdiff,H])]
      linarith
    · rw [max_eq_left H,max_eq_right (by linarith only [Hdiff,H])]
      ring
  have A:=env_eq x y ka
  have B:=env_eq y x kb
  unfold err
  rw [env_last x y ka ha,env_last y x kb hb,A,B]
  unfold cutoff weight
  field_simp
  <;> ring

#print axioms quantile_minimizes
#print axioms err_hinges
end
end ManySure
