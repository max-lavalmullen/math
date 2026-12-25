import MathProofs.OrderValueActiveSecondOrder.FourthOrderShiftParameters
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def fourthW (m:ℕ):ℝ:=Real.sqrt (Real.sqrt m)
def fourthU (m:ℕ):ℝ:=(fourthW m)⁻¹
def fourthC (m:ℕ):ℝ:=Real.sqrt (Real.sqrt (fourthU m))
def fourthN (m:ℕ):ℕ:=⌊(1/fourthC m^5:ℝ)⌋₊

theorem fourthW_pow (m:ℕ):fourthW m^4=(m:ℝ):=by
  unfold fourthW
  rw [show (Real.sqrt (Real.sqrt (m:ℝ)))^4=((Real.sqrt (Real.sqrt (m:ℝ)))^2)^2 by ring,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]

theorem fourthC_pow (m:ℕ):fourthC m^4=fourthU m:=by
  unfold fourthC
  rw [show (Real.sqrt (Real.sqrt (fourthU m)))^4=((Real.sqrt (Real.sqrt (fourthU m)))^2)^2 by ring,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by unfold fourthU fourthW;positivity)]

theorem fourthW_pos (m:ℕ)(hm:0<m):0<fourthW m:=by unfold fourthW;positivity
theorem fourthC_pos (m:ℕ)(hm:0<m):0<fourthC m:=by unfold fourthC fourthU;have:=fourthW_pos m hm;positivity
theorem fourthW_grows:Tendsto fourthW atTop atTop:=
  real_sqrt_grows.comp (real_sqrt_grows.comp tendsto_natCast_atTop_atTop)
theorem fourthU_limit:Tendsto fourthU atTop (𝓝 0):=tendsto_inv_atTop_zero.comp fourthW_grows
theorem fourthC_limit:Tendsto fourthC atTop (𝓝 0):=by
  have H:=Real.continuous_sqrt.continuousAt.tendsto.comp fourthU_limit
  have J:=Real.continuous_sqrt.continuousAt.tendsto.comp H
  simpa [fourthC,Function.comp_def] using J

theorem fourthN_scaled_limit:Tendsto (fun m:ℕ=>(fourthN m:ℝ)*fourthC m^5) atTop (𝓝 1):=by
  have I:Tendsto (fun m=>1-fourthC m^5) atTop (𝓝 1):=by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (fourthC_limit.pow 5)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' I tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with m mp
    have cp:=fourthC_pos m mp
    have H:=Nat.lt_floor_add_one (1/fourthC m^5)
    have J:=mul_lt_mul_of_pos_right H (pow_pos cp 5)
    rw [one_div_mul_cancel (pow_ne_zero _ cp.ne')] at J
    unfold fourthN
    linarith only [J,show ((↑⌊1/fourthC m^5⌋₊:ℝ)+1)*fourthC m^5=(↑⌊1/fourthC m^5⌋₊:ℝ)*fourthC m^5+fourthC m^5 by ring]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with m mp
    have cp:=fourthC_pos m mp
    unfold fourthN
    exact (le_div_iff₀ (pow_pos cp 5)).mp (Nat.floor_le (by positivity))

theorem fourth_crossing_k (m a N:ℕ)(ap:0<a)(am:a≤m)(rat:(m:ℝ)/(a:ℝ)≤N+1):
    ∃ k:ℕ,k≤N ∧ (k:ℝ)+1≤(m:ℝ)/a ∧ (m:ℝ)/a≤(k:ℝ)+2:=by
  let r:ℝ:=(m:ℝ)/a
  have aR:0<(a:ℝ):=by exact_mod_cast ap
  have r1:1≤r:=(one_le_div aR).mpr (by exact_mod_cast am)
  let k:=⌊r⌋₊-1
  have L:1≤⌊r⌋₊:=by apply (Nat.le_floor_iff (by positivity)).2;simpa using r1
  have E:(k:ℝ)+1=(⌊r⌋₊:ℝ):=by dsimp [k];rw [Nat.cast_sub L,Nat.cast_one];ring
  have H: (⌊r⌋₊:ℝ)≤r:=Nat.floor_le (by positivity)
  have J:r<(⌊r⌋₊:ℝ)+1:=Nat.lt_floor_add_one r
  have kn:k≤N:=by exact_mod_cast (show (k:ℝ)≤(N:ℝ) by dsimp [r] at H rat;linarith only [E,H,rat])
  exact ⟨k,kn,by rw [E];exact H,by linarith only [E,J]⟩

/-- All the integer parameters required for the triangular approximation
are valid for every sufficiently large integer active horizon. -/
theorem fourth_parameters_eventually (b α s:ℝ)(bp:0<b)(ap:0<α)(s0:0≤s):
    ∀ᶠ m:ℕ in atTop,
      let w:=fourthW m
      let t:=fourthT b s w
      let a:=refinedA α w
      let N:=fourthN m
      0<m ∧ 4≤t ∧ 0<a ∧ a<m ∧ t+N≤m ∧ 0<N ∧
        0<fourthU m^8 ∧ fourthU m^8≤1/2 ∧
        (m:ℝ)/(a:ℝ)≤(N:ℝ)+1:=by
  let w:=fourthW
  let v:=fun m=>fourthV b s (w m)
  let h:=fun m=>refinedQ α (w m)
  let t:=fun m=>fourthT b s (w m)
  let a:=fun m=>refinedA α (w m)
  let n:=fun m=>(fourthN m:ℝ)*fourthC m^5
  have W:=fourthW_grows
  have V: Tendsto v atTop (𝓝 b):=(fourth_V_limit b s bp s0).comp W
  have H: Tendsto h atTop (𝓝 α):=(refined_parameter_limits b α bp ap).2.2.2.comp W
  have N:Tendsto n atTop (𝓝 1):=fourthN_scaled_limit
  have T:Tendsto (fun m=>(t m:ℝ)) atTop atTop:=by
    apply (V.mul_atTop bp (tendsto_pow_atTop (by norm_num:2≠0) |>.comp W)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m mp
    have wp:=fourthW_pos m mp
    dsimp [v,t,fourthV,w];field_simp [wp.ne']
  have A:Tendsto (fun m=>(a m:ℝ)) atTop atTop:=by
    apply (H.mul_atTop ap (tendsto_pow_atTop (by norm_num:3≠0) |>.comp W)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m mp
    have wp:=fourthW_pos m mp
    dsimp [h,a,refinedQ,w];field_simp [wp.ne']
  have AR:Tendsto (fun m=>(a m:ℝ)/(m:ℝ)) atTop (𝓝 0):=by
    apply (show Tendsto (fun m=>h m*fourthU m) atTop (𝓝 0) by simpa using H.mul fourthU_limit).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m mp
    have wp:=fourthW_pos m mp
    dsimp [h,a,refinedQ,w,fourthU];rw [←fourthW_pow m];field_simp [wp.ne'] <;> ring <;> simp
  have TR:Tendsto (fun m=>((t m:ℝ)+(fourthN m:ℝ))/(m:ℝ)) atTop (𝓝 0):=by
    apply (show Tendsto (fun m=>v m*(fourthU m)^2+n m*(fourthC m)^11) atTop (𝓝 0) by simpa using (V.mul (fourthU_limit.pow 2)).add (N.mul (fourthC_limit.pow 11))).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m mp
    have wp:=fourthW_pos m mp
    have cp:=fourthC_pos m mp
    have E:fourthC m^16=1/(m:ℝ):=by
      rw [show fourthC m^16=(fourthC m^4)^4 by ring,fourthC_pow]
      unfold fourthU;rw [inv_pow,fourthW_pow,one_div]
    dsimp [v,t,n,w,fourthV]
    rw [show (fourthN m:ℝ)*fourthC m^5*fourthC m^11=(fourthN m:ℝ)*fourthC m^16 by ring,E,show (m:ℝ)=fourthW m^4 from (fourthW_pow m).symm]
    unfold fourthU
    field_simp [wp.ne'] <;> ring
  have KR:Tendsto (fun m:ℕ=>(m:ℝ)/(a m:ℝ)/(fourthN m:ℝ)) atTop (𝓝 0):=by
    apply (show Tendsto (fun m=>fourthC m/(h m*n m)) atTop (𝓝 0) by simpa using fourthC_limit.div (H.mul N) (by positivity)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ),N.eventually_const_lt (show (0:ℝ)<1 by norm_num), A.eventually_gt_atTop (0:ℝ)] with m mp npos apR
    have wp:=fourthW_pos m mp
    have cp:=fourthC_pos m mp
    have E:fourthC m^4*fourthW m=1:=by rw [fourthC_pow];unfold fourthU;field_simp [wp.ne']
    dsimp [h,n,a,refinedQ,w]
    rw [←fourthW_pow m]
    have Np:0<(fourthN m:ℝ):=by
      dsimp [n] at npos
      exact pos_of_mul_pos_left npos (by positivity)
    have F:fourthC m^5= (fourthW m)⁻¹*fourthC m:=by rw [pow_succ,fourthC_pow];rfl
    rw [F]
    field_simp [cp.ne',wp.ne',apR.ne',Np.ne'] <;> ring
  have P:Tendsto (fun m=>fourthU m^8) atTop (𝓝 0):=by simpa using fourthU_limit.pow 8
  filter_upwards [eventually_gt_atTop (0:ℕ),T.eventually_ge_atTop (4:ℝ),A.eventually_gt_atTop (0:ℝ),
    AR.eventually_lt_const (show (0:ℝ)<1 by norm_num),TR.eventually_lt_const (show (0:ℝ)<1 by norm_num),
    N.eventually_const_lt (show (0:ℝ)<1 by norm_num),P.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),
    KR.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with m mp t4 az ar tr nn ee kr
  have mR:0<(m:ℝ):=by exact_mod_cast mp
  have nR:0<(fourthN m:ℝ):=by
    by_contra! h
    have eq:(fourthN m:ℝ)=0:=le_antisymm h (Nat.cast_nonneg _)
    dsimp [n] at nn
    rw [eq,zero_mul] at nn;exact (lt_irrefl _ nn)
  have rr:(m:ℝ)/(a m:ℝ)<(fourthN m:ℝ):=by simpa using (div_lt_iff₀ nR).mp kr
  have ep:0<fourthU m^8:=by unfold fourthU;have:=fourthW_pos m mp;positivity
  exact ⟨mp,by exact_mod_cast t4,by exact_mod_cast az,by exact_mod_cast (by simpa using (div_lt_iff₀ mR).mp ar),by exact_mod_cast (show (t m:ℝ)+(fourthN m:ℝ)≤m by have J:=(div_lt_iff₀ mR).mp tr;linarith),by exact_mod_cast nR,ep,ee.le,by linarith only [rr]⟩

#print axioms fourthW_grows
#print axioms fourthN_scaled_limit
#print axioms fourth_crossing_k
#print axioms fourth_parameters_eventually
end
end HeterogeneousSure
end OrderValue
