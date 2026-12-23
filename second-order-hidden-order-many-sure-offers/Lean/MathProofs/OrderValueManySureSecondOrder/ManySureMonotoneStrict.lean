import MathProofs.OrderValueManySureSecondOrder.ManySureMonotoneEndpoints
namespace ManySure
open Finset Set Filter Topology
noncomputable section

def diagP (r : ℕ) (y : ℝ) := 2*α (r+1)*y*(1-y)
def diagE (r : ℕ) (y : ℝ) := 2*E (r+1)*y*(1-y)
def diagD (y : ℝ) := 2+2*y
def diagC (r : ℕ) (y : ℝ) := 2*(1+(2-α (r+1))*y+α (r+1)*y^2)
def closedBpD (l : ℕ) (y : ℝ) := 2+(1+3*α l)*y+α l*y^2
def closedBpC (r l : ℕ) (y : ℝ) := 2*(1+(1+α l+α l*(1-α (r+1))/2)*y+α l*(1+α (r+1)/2)*y^2)

theorem diag_closed_repr (m r : ℕ) (y : ℝ) :
    (diagQ m r).val y/((m:ℝ)+1)=lossAt m (diagP r y) (diagE r y) (diagD y) (diagC r y) := by
  unfold Quad.val Quad.qn Quad.qd diagQ diagP diagE diagD diagC lossAt T
  dsimp only
  rw [div_div]
  congr 1 <;> ring

theorem bp_closed_repr (m r l : ℕ) (y : ℝ) :
    (bpQ m r l).val y/((m:ℝ)+1)=lossAt m (bpP r l y) (bpE r l y) (closedBpD l y) (closedBpC r l y) := by
  unfold Quad.val Quad.qn Quad.qd bpQ bpP bpE closedBpD closedBpC lossAt T
  dsimp only
  rw [div_div]
  congr 1 <;> ring

theorem alpha_strict_one (j : ℕ) : α j<1 := by
  unfold α
  apply (div_lt_iff₀ (show 0<(j:ℝ)+1 by positivity)).2
  linarith

theorem diag_closed_strict (m r : ℕ) (hr : r<m) (y : ℝ)
    (hy0 : 0<y) (hy1 : y<1) :
    (diagQ (m+1) r).val y/((m:ℝ)+2)<(diagQ m r).val y/((m:ℝ)+1) := by
  have M:0<m:=by omega
  rw [show (m:ℝ)+2=((m+1:ℕ):ℝ)+1 by push_cast;ring,diag_closed_repr,diag_closed_repr]
  have A:0<α (r+1):=by unfold α;positivity
  have Aa:=alpha_strict_one (r+1)
  have EA:=E_nonneg (r+1)
  have Y:0<1-y:=by linarith
  apply lossAt_step_strict m M
  · unfold diagP;positivity
  · unfold diagE;positivity
  · unfold diagD;positivity
  · unfold diagC diagD
    have H:=mul_pos (sub_pos.mpr Aa) hy0
    nlinarith [mul_nonneg A.le (sq_nonneg y)]
  · unfold diagP diagE
    have G:=E_le_alpha m (r+1) (by omega)
    have H:=mul_le_mul_of_nonneg_right G (show 0≤2*y*(1-y) by positivity)
    nlinarith only [H]

theorem bp_closed_strict (m r l : ℕ) (hr : r<m) (hl : l≤r+1) (hL : 0<l) (y : ℝ)
    (hy0 : 0<y) (hy1 : y≤1) :
    (bpQ (m+1) r l).val y/((m:ℝ)+2)<(bpQ m r l).val y/((m:ℝ)+1) := by
  have M:0<m:=by omega
  rw [show (m:ℝ)+2=((m+1:ℕ):ℝ)+1 by push_cast;ring,bp_closed_repr,bp_closed_repr]
  have A:0<α l:=by unfold α;positivity
  have B:=α_nonneg (r+1)
  have B1:=alpha_strict_one (r+1)
  have A1:=α_le_one l
  have C:=E_nonneg l
  have D:=E_nonneg (r+1)
  have Y:0≤1-y:=by linarith
  apply lossAt_step_strict m M
  · unfold bpP;positivity
  · unfold bpE;positivity
  · unfold closedBpD;positivity
  · unfold closedBpD closedBpC
    have H : 0<1-α l*α (r+1) := by nlinarith [mul_le_mul_of_nonneg_right A1 B]
    have K:=mul_pos H hy0
    have J:=mul_nonneg (mul_nonneg A.le (show 0≤1+α (r+1) by positivity)) (sq_nonneg y)
    nlinarith only [K,J]
  · unfold bpP bpE
    have eA:=E_le_alpha m l (by omega)
    have eB:=E_le_alpha m (r+1) (by omega)
    have E' := mul_le_mul_of_nonneg_right eB (show 0≤α l*(1-y) by positivity)
    have G:=mul_le_mul_of_nonneg_left (add_le_add eA E') hy0.le
    nlinarith only [G]

def restrictedCandidates (m : ℕ) : Finset ℝ :=
  (range m).biUnion (fun r=>insert (diagQ (m+1) r).best
    ((range (r+2)).image (fun l=>(bpQ (m+1) r l).best)))

theorem restricted_nonempty (m : ℕ) (hm : 0<m) : (restrictedCandidates m).Nonempty := by
  classical
  refine ⟨(diagQ (m+1) 0).best,?_⟩
  unfold restrictedCandidates
  exact mem_biUnion.mpr ⟨0,mem_range.mpr hm,mem_insert_self _ _⟩

theorem restrict_max (m : ℕ) (hm : 2≤m) :
    lossSup (m+1)=(restrictedCandidates m).max' (restricted_nonempty m (by omega)) := by
  classical
  apply le_antisymm
  · rw [exact_env_sup (m+1)]
    apply csSup_le (envLosses_nonempty (m+1))
    rintro v ⟨x,y,ka,kb,H,rfl⟩
    have sort_bound : ∀ a b k j : ℝ, feasible a b k j → a≤b →
        lossEnv (m+1) a b k j≤(restrictedCandidates m).max' (restricted_nonempty m (by omega)) := by
      intro a b k j F hab
      have max0 : 0≤(restrictedCandidates m).max' (restricted_nonempty m (by omega)) := by
        have E : (diagQ (m+1) 0).best∈restrictedCandidates m := by
          unfold restrictedCandidates
          exact mem_biUnion.mpr ⟨0,mem_range.mpr (by omega),mem_insert_self _ _⟩
        have K := (diagQ (m+1) 0).best_dominates (diagQ_valid (m+1) 0 (by omega)) 0 (by norm_num) (by norm_num)
        simp [Quad.val,Quad.qn] at K
        exact K.trans (le_max' _ _ E)
      by_cases hL : 0≤lossEnv (m+1) a b k j
      · obtain ⟨r,hr,G⟩:=common_quantile_previous m hm a b k j F hL
        have a0:=F.1.trans F.2.1
        have b0:=F.2.2.2.1.trans F.2.2.2.2.1
        have b1:=F.2.2.2.2.2.1
        obtain ⟨z,hz,hzL⟩:=endpoint_at_fixed_y (m+1) r a b a0 hab b1
        apply G.trans (hzL.trans ?_)
        rcases hz with h|⟨l,hl,h⟩
        · rw [h,diagQ_value (m+1) r (by omega) _ b0 b1]
          apply ((diagQ (m+1) r).best_dominates (diagQ_valid (m+1) r (by omega)) b b0 b1.le).trans
          apply le_max'
          unfold restrictedCandidates
          exact mem_biUnion.mpr ⟨r,mem_range.mpr hr,mem_insert_self _ _⟩
        · rw [h,bpQ_value (m+1) r l (by omega) hl _ b0 b1]
          apply ((bpQ (m+1) r l).best_dominates (bpQ_valid (m+1) r l (by omega) hl) b b0 b1.le).trans
          apply le_max'
          unfold restrictedCandidates
          exact mem_biUnion.mpr ⟨r,mem_range.mpr hr,mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr (by omega)))⟩
      · exact (le_of_not_ge hL).trans max0
    rcases le_total x y with h|h
    · exact sort_bound x y ka kb H h
    · rw [loss_env_symm];exact sort_bound y x kb ka (feasible_swap x y ka kb H) h
  · apply max'_le
    intro v hv
    unfold restrictedCandidates at hv
    obtain ⟨r,hr,hv⟩:=mem_biUnion.mp hv
    have hr':r<m:=mem_range.mp hr
    rcases mem_insert.mp hv with h|h
    · rw [h];exact diag_best_le_sup (m+1) r (by omega)
    · obtain ⟨l,hl,rfl⟩:=mem_image.mp h
      exact bp_best_le_sup (m+1) r l (by omega) (by have :=mem_range.mp hl;omega)

theorem loss_sup_ratio_strict_from_two (m : ℕ) (hm : 2≤m) :
    lossSup (m+1)/((m:ℝ)+2)<lossSup m/((m:ℝ)+1) := by
  classical
  have E:=restrict_max m hm
  have H : lossSup (m+1)∈restrictedCandidates m := by rw [E];exact max'_mem _ _
  have P:=loss_sup_pos (m+1) (by omega)
  unfold restrictedCandidates at H
  obtain ⟨r,hr,H⟩:=mem_biUnion.mp H
  have hr':r<m:=mem_range.mp hr
  rcases mem_insert.mp H with h|h
  · let q:=diagQ (m+1) r
    have Q:=q.arg_properties (diagQ_valid (m+1) r (by omega))
    have J : 0<q.val q.arg := by
      change 0<(diagQ (m+1) r).best
      rw [←h];exact P
    have J0:0<q.arg:=by
      by_contra! h
      have eq:=le_antisymm h Q.1
      rw [eq] at J;simp [Quad.val,Quad.qn] at J
    have J1:q.arg<1:=by
      by_contra! h
      have eq:=le_antisymm Q.2.1 h
      rw [eq] at J
      simp [q,diagQ,Quad.val,Quad.qn] at J
    rw [h]
    apply (diag_closed_strict m r hr' q.arg J0 J1).trans_le
    exact div_le_div_of_nonneg_right (((diagQ m r).best_dominates (diagQ_valid m r hr') q.arg J0.le J1.le).trans (diag_best_le_sup m r hr')) (by positivity)
  · obtain ⟨l,hl,h⟩:=mem_image.mp h
    have hl':l≤r+1:=by have :=mem_range.mp hl;omega
    let q:=bpQ (m+1) r l
    have Q:=q.arg_properties (bpQ_valid (m+1) r l (by omega) hl')
    have J : 0<q.val q.arg := by
      change 0<(bpQ (m+1) r l).best
      rw [h];exact P
    have J0:0<q.arg:=by
      by_contra! h
      have eq:=le_antisymm h Q.1
      rw [eq] at J;simp [Quad.val,Quad.qn] at J
    have L:0<l:=by
      by_contra! h
      have eq:l=0:=by omega
      simp [q,bpQ,eq,Quad.val,Quad.qn,T,α,ManySure.E_zero] at J
    rw [←h]
    apply (bp_closed_strict m r l hr' hl' L q.arg J0 Q.2.1).trans_le
    exact div_le_div_of_nonneg_right (((bpQ m r l).best_dominates (bpQ_valid m r l hr' hl') q.arg J0.le Q.2.1).trans (bp_best_le_sup m r l hr' hl')) (by positivity)

theorem exact_retention_strict_from_two (m : ℕ) (hm : 2≤m) :
    1-exactScaled m/((m:ℝ)+1)<1-exactScaled (m+1)/((m:ℝ)+2) := by
  rw [←exactScaled_eq m (by omega),←exactScaled_eq (m+1) (by omega)]
  exact sub_lt_sub_left (loss_sup_ratio_strict_from_two m hm) _

#print axioms restrict_max
#print axioms exact_retention_strict_from_two
end
end ManySure
