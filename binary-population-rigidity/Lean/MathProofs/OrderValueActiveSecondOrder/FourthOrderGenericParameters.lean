import MathProofs.OrderValueActiveSecondOrder.FourthOrderActualMatching
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def fourthGenericV (t:ℕ→ℕ)(m:ℕ):ℝ:=(t m:ℝ)/(fourthW m)^2
def fourthGenericH (a:ℕ→ℕ)(m:ℕ):ℝ:=(a m:ℝ)/(fourthW m)^3

theorem fourth_generic_parameters (t a:ℕ→ℕ)(b α:ℝ)(bp:0<b)(ap:0<α)
    (V:Tendsto (fourthGenericV t) atTop (𝓝 b))(H:Tendsto (fourthGenericH a) atTop (𝓝 α)):
    ∀ᶠ m:ℕ in atTop,
      0<m ∧ 4≤t m ∧ 0<a m ∧ a m<m ∧ t m+fourthN m≤m ∧ 0<fourthN m ∧
        0<fourthU m^8 ∧ fourthU m^8≤1/2 ∧
        (m:ℝ)/(a m:ℝ)≤(fourthN m:ℝ)+1:=by
  let v:=fourthGenericV t
  let h:=fourthGenericH a
  let n:=fun m=>(fourthN m:ℝ)*fourthC m^5
  have W:=fourthW_grows
  have N:Tendsto n atTop (𝓝 1):=fourthN_scaled_limit
  have T:Tendsto (fun m=>(t m:ℝ)) atTop atTop:=by
    apply (V.mul_atTop bp (tendsto_pow_atTop (by norm_num:2≠0) |>.comp W)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m mp
    have wp:=fourthW_pos m mp
    dsimp [v,fourthGenericV];field_simp [wp.ne']
  have A:Tendsto (fun m=>(a m:ℝ)) atTop atTop:=by
    apply (H.mul_atTop ap (tendsto_pow_atTop (by norm_num:3≠0) |>.comp W)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m mp
    have wp:=fourthW_pos m mp
    dsimp [h,fourthGenericH];field_simp [wp.ne']
  have AR:Tendsto (fun m=>(a m:ℝ)/(m:ℝ)) atTop (𝓝 0):=by
    apply (show Tendsto (fun m=>h m*fourthU m) atTop (𝓝 0) by simpa using H.mul fourthU_limit).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m mp
    have wp:=fourthW_pos m mp
    dsimp [h,fourthGenericH,fourthU];rw [←fourthW_pow m];field_simp [wp.ne'] <;> ring <;> simp
  have TR:Tendsto (fun m=>((t m:ℝ)+(fourthN m:ℝ))/(m:ℝ)) atTop (𝓝 0):=by
    apply (show Tendsto (fun m=>v m*(fourthU m)^2+n m*(fourthC m)^11) atTop (𝓝 0) by simpa using (V.mul (fourthU_limit.pow 2)).add (N.mul (fourthC_limit.pow 11))).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m mp
    have wp:=fourthW_pos m mp
    have cp:=fourthC_pos m mp
    have E:fourthC m^16=1/(m:ℝ):=by
      rw [show fourthC m^16=(fourthC m^4)^4 by ring,fourthC_pow]
      unfold fourthU;rw [inv_pow,fourthW_pow,one_div]
    dsimp [v,n,fourthGenericV]
    rw [show (fourthN m:ℝ)*fourthC m^5*fourthC m^11=(fourthN m:ℝ)*fourthC m^16 by ring,E,show (m:ℝ)=fourthW m^4 from (fourthW_pow m).symm]
    unfold fourthU
    field_simp [wp.ne'] <;> ring
  have KR:Tendsto (fun m:ℕ=>(m:ℝ)/(a m:ℝ)/(fourthN m:ℝ)) atTop (𝓝 0):=by
    apply (show Tendsto (fun m=>fourthC m/(h m*n m)) atTop (𝓝 0) by simpa using fourthC_limit.div (H.mul N) (by positivity)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ),N.eventually_const_lt (show (0:ℝ)<1 by norm_num), A.eventually_gt_atTop (0:ℝ)] with m mp npos apR
    have wp:=fourthW_pos m mp
    have cp:=fourthC_pos m mp
    have E:fourthC m^4*fourthW m=1:=by rw [fourthC_pow];unfold fourthU;field_simp [wp.ne']
    dsimp [h,n,fourthGenericH]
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

#print axioms fourth_generic_parameters
end
end HeterogeneousSure
end OrderValue
