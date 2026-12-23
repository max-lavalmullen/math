import MathProofs.OrderValueManySureFinite.ManySureQuadraticMax
import MathProofs.OrderValueManySure.ManySureRelease
namespace ManySure
open Finset Set Filter Topology
open scoped BigOperators
noncomputable section

def diagQ (m r : ℕ) : Quad :=
  ⟨2*T m (r+1),2*T m (r+1),(m:ℝ)+2,2*((m:ℝ)+1)-(m:ℝ)*α (r+1),(m:ℝ)*α (r+1)⟩
def bpQ (m r l : ℕ) : Quad :=
  ⟨T m l+α l*T m (r+1),α l*T m (r+1),(m:ℝ)+2,
    ((m:ℝ)+1)+α l*((m:ℝ)+2)+α l*((m:ℝ)+2-(m:ℝ)*α (r+1))/2,
    α l*((m:ℝ)+1+(m:ℝ)*α (r+1)/2)⟩

theorem diagQ_valid (m r : ℕ) (hr : r<m) : (diagQ m r).valid := by
  have H:=T_nonneg m (r+1) (Nat.succ_le_of_lt hr)
  have A:=α_nonneg (r+1)
  have B:=α_le_one (r+1)
  have m0 : 0≤(m:ℝ) := by positivity
  have M:=mul_le_mul_of_nonneg_left B m0
  unfold Quad.valid diagQ
  dsimp only
  exact ⟨by positivity,le_rfl,by positivity,by linarith,by positivity⟩

theorem bpQ_valid (m r l : ℕ) (hr : r<m) (hl : l≤r+1) : (bpQ m r l).valid := by
  have H:=T_nonneg m (r+1) (Nat.succ_le_of_lt hr)
  have G:=T_nonneg m l (hl.trans (Nat.succ_le_of_lt hr))
  have A:=α_nonneg l
  have B:=α_nonneg (r+1)
  have m0 : 0≤(m:ℝ) := by positivity
  have M:=mul_le_mul_of_nonneg_left (α_le_one (r+1)) m0
  have D : 0≤(m:ℝ)+2-(m:ℝ)*α (r+1) := by linarith
  unfold Quad.valid bpQ
  dsimp only
  exact ⟨by positivity,by linarith,by positivity,by positivity,by positivity⟩

theorem diagQ_value (m r : ℕ) (hr : r<m) (y : ℝ) (hy0 : 0≤y) (hy1 : y<1) :
    qLoss m r y y=(diagQ m r).val y := by
  have H:=unit_feasible r y y hy0 hy1 hy0 hy1
  unfold qLoss
  rw [env_ratio m y y _ _ H,diag_num m r hr y hy0 hy1.le,diag_denom m r y hy0 hy1.le]
  unfold Quad.val Quad.qn Quad.qd diagQ
  dsimp only
  congr 1
  ring

theorem bpQ_value (m r l : ℕ) (hr : r<m) (hl : l≤r+1) (y : ℝ) (hy0 : 0≤y) (hy1 : y<1) :
    qLoss m r (bp l y) y=(bpQ m r l).val y := by
  have H:=unit_feasible r (bp l y) y (bp_nonneg l y hy0) (lt_of_le_of_lt (bp_le_y l y hy0) hy1) hy0 hy1
  unfold qLoss
  rw [env_ratio m (bp l y) y _ _ H]
  have dp:=bp_posden l y hy0
  have D:=denom_pos m (bp l y) y _ _ H
  have QD : (1+α l*y)*denom m (bp l y) y (hinge r (bp l y) y) (hinge r y (bp l y))=(bpQ m r l).qd y :=
    bp_denom m r l hl y hy0 hy1.le
  have QN : (1+α l*y)*num m (bp l y) y (hinge r (bp l y) y) (hinge r y (bp l y))=(bpQ m r l).qn y := by
    rw [bp_num m r l hr hl y hy0 hy1.le]
    unfold Quad.qn bpQ;dsimp only;ring
  unfold Quad.val
  rw [←QN,←QD]
  exact (mul_div_mul_left _ _ dp.ne').symm

theorem qloss_le_sup (m r : ℕ) (x y : ℝ) (hx0 : 0≤x) (hx1 : x<1) (hy0 : 0≤y) (hy1 : y<1) :
    qLoss m r x y≤lossSup m := by
  have F:=unit_feasible r x y hx0 hx1 hy0 hy1
  rcases F with ⟨a0,ax,x1,b0,by',y1,ha,hb⟩
  exact sup_ge_env m x y _ _ x1 y1 a0 b0 ax by' ha hb

theorem diag_best_le_sup (m r : ℕ) (hr : r<m) : (diagQ m r).best≤lossSup m := by
  have H:=diagQ_valid m r hr
  apply le_of_tendsto (quad_best_limit (diagQ m r) H)
  filter_upwards with n
  have y:=approxArg_bounds (diagQ m r) H n
  rw [←diagQ_value m r hr _ y.1 y.2]
  exact qloss_le_sup m r _ _ y.1 y.2 y.1 y.2

theorem bp_best_le_sup (m r l : ℕ) (hr : r<m) (hl : l≤r+1) : (bpQ m r l).best≤lossSup m := by
  have H:=bpQ_valid m r l hr hl
  apply le_of_tendsto (quad_best_limit (bpQ m r l) H)
  filter_upwards with n
  have y:=approxArg_bounds (bpQ m r l) H n
  rw [←bpQ_value m r l hr hl _ y.1 y.2]
  exact qloss_le_sup m r _ _ (bp_nonneg l _ y.1) (lt_of_le_of_lt (bp_le_y l _ y.1) y.2) y.1 y.2

def candidates (m : ℕ) : Finset ℝ :=
  (range m).biUnion (fun r=>insert (diagQ m r).best ((range (r+2)).image (fun l=>(bpQ m r l).best)))

theorem candidates_nonempty (m : ℕ) (hm : 0<m) : (candidates m).Nonempty := by
  classical
  refine ⟨(diagQ m 0).best,?_⟩
  unfold candidates
  exact mem_biUnion.mpr ⟨0,mem_range.mpr hm,mem_insert_self _ _⟩

def exactScaled (m : ℕ) : ℝ :=
  if h : 0<m then (candidates m).max' (candidates_nonempty m h) else 0

theorem exactScaled_eq (m : ℕ) (hm : 0<m) : lossSup m=exactScaled m := by
  classical
  unfold exactScaled
  rw [dif_pos hm]
  apply le_antisymm
  · rw [exact_endpoint_sup m hm]
    apply csSup_le (endpointLosses_nonempty m hm)
    rintro v ⟨r,hr,y,z,hy0,hy1,hz,rfl⟩
    rcases hz with rfl|⟨l,hl,rfl⟩
    · rw [diagQ_value m r hr _ hy0 hy1]
      apply (Quad.best_dominates _ (diagQ_valid m r hr) _ hy0 hy1.le).trans
      apply le_max'
      unfold candidates
      exact mem_biUnion.mpr ⟨r,mem_range.mpr hr,mem_insert_self _ _⟩
    · rw [bpQ_value m r l hr hl _ hy0 hy1]
      apply (Quad.best_dominates _ (bpQ_valid m r l hr hl) _ hy0 hy1.le).trans
      apply le_max'
      unfold candidates
      exact mem_biUnion.mpr ⟨r,mem_range.mpr hr,mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr (by omega)))⟩
  · apply max'_le
    intro v hv
    unfold candidates at hv
    obtain ⟨r,hr,hv⟩:=mem_biUnion.mp hv
    rcases mem_insert.mp hv with h|h
    · rw [h];exact diag_best_le_sup m r (mem_range.mp hr)
    · obtain ⟨l,hl,rfl⟩:=mem_image.mp h
      exact bp_best_le_sup m r l (mem_range.mp hr) (by have :=mem_range.mp hl;omega)

theorem exact_integrable_scaled_loss (m : ℕ) (hm : 0<m) : sSup (integralLosses m)=exactScaled m := by
  rw [exact_loss_sets]
  exact exactScaled_eq m hm

def retentionSet (m : ℕ) : Set ℝ :=
  (fun t : ℝ=>1-t/((m:ℝ)+1)) '' integralLosses m

theorem exact_integrable_retention (m : ℕ) (hm : 0<m) :
    IsGLB (retentionSet m) (1-exactScaled m/((m:ℝ)+1)) := by
  have P : 0<(m:ℝ)+1 := by positivity
  have E:=exact_integrable_scaled_loss m hm
  have B : BddAbove (integralLosses m) := by rw [exact_loss_sets];exact losses_bdd m
  have N : (integralLosses m).Nonempty := by rw [exact_loss_sets];exact losses_nonempty m
  constructor
  · rintro a ⟨t,ht,rfl⟩
    have H:=le_csSup B ht
    rw [E] at H
    exact sub_le_sub_left (div_le_div_of_nonneg_right H P.le) _
  · intro l hl
    have U : ( (m:ℝ)+1)*(1-l) ∈ upperBounds (integralLosses m) := by
      intro t ht
      have K:=hl (show (1-t/((m:ℝ)+1))∈retentionSet m from ⟨t,ht,rfl⟩)
      have W : t/((m:ℝ)+1)≤1-l := by linarith
      exact (div_le_iff₀ P).1 W |>.trans_eq (mul_comm _ _)
    have S:=csSup_le N U
    rw [E] at S
    have H : exactScaled m/((m:ℝ)+1)≤1-l := (div_le_iff₀ P).2 (S.trans_eq (mul_comm _ _))
    linarith

#print axioms exactScaled_eq
#print axioms exact_integrable_scaled_loss
#print axioms exact_integrable_retention
end
end ManySure
