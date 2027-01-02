import MathProofs.DecisionDispatchGridLimits
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
def biasedGridIndex (p:ℝ) (n:ℕ) (a:ℝ):ℕ:=⌊(n:ℝ)*p+a⌋₊
def biasedGridNode (p:ℝ) (n:ℕ) (a:ℝ):ℝ:=(biasedGridIndex p n a:ℝ)-(n:ℝ)*p
theorem biased_grid_bounds (p:ℝ) (n:ℕ) (a:ℝ) (hl:0≤(n:ℝ)*p+a) (hu:(n:ℝ)*p+a≤(n:ℝ)):
    biasedGridNode p n a≤a ∧ a-1<biasedGridNode p n a ∧ biasedGridIndex p n a≤n:=by
  have L:=Nat.floor_le hl
  have U:=Nat.lt_floor_add_one ((n:ℝ)*p+a)
  change (biasedGridIndex p n a:ℝ)≤_ at L
  change _<(biasedGridIndex p n a:ℝ)+1 at U
  unfold biasedGridNode
  exact ⟨by linarith,by linarith,by exact_mod_cast (L.trans hu)⟩
theorem biased_macro_grid_bounds (p t:ℝ) (n:ℕ) (hl: -p≤t) (hu:t≤1-p):
    biasedGridNode p n ((n:ℝ)*t)≤(n:ℝ)*t ∧
    (n:ℝ)*t-1<biasedGridNode p n ((n:ℝ)*t) ∧ biasedGridIndex p n ((n:ℝ)*t)≤n:=by
  apply biased_grid_bounds
  · nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) (show 0≤p+t by linarith)]
  · nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) (show 0≤1-p-t by linarith)]
theorem inv_sqrt_nat_zero : Tendsto (fun n:ℕ=>1/Real.sqrt (n:ℝ)) atTop (𝓝 0):=by
  have S:=Real.continuous_sqrt.continuousAt.tendsto.comp nat_real_inv_zero
  rw [Real.sqrt_zero] at S
  apply S.congr
  intro n
  change Real.sqrt (1/(n:ℝ))=1/Real.sqrt (n:ℝ)
  rw [one_div,Real.sqrt_inv,one_div]
theorem biased_macro_normalized_limit (p t:ℝ) (hl: -p≤t) (hu:t≤1-p):
    Tendsto (fun n:ℕ=>biasedGridNode p n ((n:ℝ)*t)/(n:ℝ)) atTop (𝓝 t):=by
  have L:=(tendsto_const_nhds (x:=t)).sub nat_real_inv_zero
  rw [sub_zero] at L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' L tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have N:0<(n:ℝ):=by exact_mod_cast hn
    apply (le_div_iff₀ N).mpr
    have B:=(biased_macro_grid_bounds p t n hl hu).2.1
    rw [sub_mul,div_mul_eq_mul_div,one_mul,div_self N.ne']
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have N:0<(n:ℝ):=by exact_mod_cast hn
    exact (div_le_iff₀ N).mpr (by simpa [mul_comm] using (biased_macro_grid_bounds p t n hl hu).1)
theorem biased_central_grid_eventual (p z:ℝ) (hp:0<p) (hp1:p<1):
    ∀ᶠ n:ℕ in atTop,0≤(n:ℝ)*p+Real.sqrt (n:ℝ)*z∧(n:ℝ)*p+Real.sqrt (n:ℝ)*z≤(n:ℝ):=by
  have T:=(inv_sqrt_nat_zero.const_mul z)
  rw [mul_zero] at T
  have L:∀ᶠ n:ℕ in atTop, -p<z*(1/Real.sqrt (n:ℝ)) :=
    (tendsto_const_nhds (x:= -p)).eventually_lt T (by linarith)
  have U:∀ᶠ n:ℕ in atTop,z*(1/Real.sqrt (n:ℝ))<1-p :=
    T.eventually_lt tendsto_const_nhds (by linarith)
  filter_upwards [L,U,eventually_gt_atTop (0:ℕ)] with n l u hn
  have N:0<(n:ℝ):=by exact_mod_cast hn
  have R:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.mpr N
  have H: z*(1/Real.sqrt (n:ℝ))*(n:ℝ)=Real.sqrt (n:ℝ)*z:=by
    field_simp [R.ne']
    calc
      z*(n:ℝ)=z*(Real.sqrt (n:ℝ))^2:=by rw [Real.sq_sqrt N.le]
      _=_:=by ring
  have a:=mul_le_mul_of_nonneg_right l.le N.le
  have b:=mul_le_mul_of_nonneg_right u.le N.le
  rw [H] at a b
  constructor <;> nlinarith
theorem biased_central_normalized_limit (p z:ℝ) (hp:0<p) (hp1:p<1):
    Tendsto (fun n:ℕ=>biasedGridNode p n (Real.sqrt (n:ℝ)*z)/Real.sqrt (n:ℝ)) atTop (𝓝 z):=by
  have L:=(tendsto_const_nhds (x:=z)).sub inv_sqrt_nat_zero
  rw [sub_zero] at L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' L tendsto_const_nhds ?_ ?_
  · filter_upwards [biased_central_grid_eventual p z hp hp1,eventually_gt_atTop (0:ℕ)] with n h hn
    have N:0<(n:ℝ):=by exact_mod_cast hn
    have R:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.mpr N
    apply (le_div_iff₀ R).mpr
    have B:=(biased_grid_bounds p n _ h.1 h.2).2.1
    rw [sub_mul,div_mul_eq_mul_div,one_mul,div_self R.ne']
    linarith
  · filter_upwards [biased_central_grid_eventual p z hp hp1,eventually_gt_atTop (0:ℕ)] with n h hn
    have N:0<(n:ℝ):=by exact_mod_cast hn
    have R:0<Real.sqrt (n:ℝ):=Real.sqrt_pos.mpr N
    exact (div_le_iff₀ R).mpr (by simpa [mul_comm] using (biased_grid_bounds p n _ h.1 h.2).1)
#print axioms biased_grid_bounds
#print axioms biased_macro_grid_bounds
#print axioms inv_sqrt_nat_zero
#print axioms biased_macro_normalized_limit
#print axioms biased_central_grid_eventual
#print axioms biased_central_normalized_limit
end
end DecisionDispatch
