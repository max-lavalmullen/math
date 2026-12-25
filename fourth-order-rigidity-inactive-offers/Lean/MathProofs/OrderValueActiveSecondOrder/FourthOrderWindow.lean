import MathProofs.OrderValueActiveSecondOrder.FourthOrderPopulationLink
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem fourth_half_rank_limit (t:ℕ→ℕ)(u:ℕ→ℝ)(b:ℝ)
    (U:Tendsto u atTop (𝓝 0))(T:Tendsto (fun n=>(t n:ℝ)*u n^2) atTop (𝓝 b)):
    Tendsto (fun n:ℕ=>((t n/2:ℕ):ℝ)*u n^2) atTop (𝓝 (b/2)):=by
  have B:Tendsto (fun n=>(t n:ℝ)*u n^2/2) atTop (𝓝 (b/2)):=T.div_const _
  have E:Tendsto (fun n=>(t n:ℝ)*u n^2/2-u n^2/2) atTop (𝓝 (b/2)):=by simpa using B.sub ((U.pow 2).div_const 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' E B
  · exact Eventually.of_forall (fun n=>by
      have H:(t n:ℝ)≤2*((t n/2:ℕ):ℝ)+1:=by exact_mod_cast (show t n≤2*(t n/2)+1 by omega)
      have J:=mul_le_mul_of_nonneg_right H (sq_nonneg (u n))
      nlinarith only [J])
  · exact Eventually.of_forall (fun n=>by
      have H:2*((t n/2:ℕ):ℝ)≤t n:=by exact_mod_cast (show 2*(t n/2)≤t n by omega)
      have J:=mul_le_mul_of_nonneg_right H (sq_nonneg (u n))
      nlinarith only [J])

/-- The window k is large for the rare-layer transient but small for the
crossing and the entire population. It is integral at every horizon. -/
theorem fourth_window_eventual (m t:ℕ→ℕ)(b:ℝ)(bp:0<b)(M:Tendsto m atTop atTop)
    (T:Tendsto (fun n=>(t n:ℝ)*(fourthU (m n))^2) atTop (𝓝 b)):
    ∀ᶠ i:ℕ in atTop,
      0<m i ∧ 16≤fourthN (m i) ∧ fourthN (m i)<t i ∧
      0<t i/2 ∧ fourthN (m i)<m i:=by
  let c:=fun i=>fourthC (m i)
  let u:=fun i=>fourthU (m i)
  let k:=fun i=>fourthN (m i)
  let ν:=fun i=>(k i:ℝ)*(c i)^5
  have C:Tendsto c atTop (𝓝 0):=fourthC_limit.comp M
  have U:Tendsto u atTop (𝓝 0):=fourthU_limit.comp M
  have N:Tendsto ν atTop (𝓝 1):=fourthN_scaled_limit.comp M
  have Tn:=fourth_half_rank_limit t u b U T
  have K:Tendsto (fun i=>(k i:ℝ)*u i^2) atTop (𝓝 0):=by
    apply (show Tendsto (fun i=>ν i*c i^3) atTop (𝓝 0) by simpa using N.mul (C.pow 3)).congr
    intro i
    dsimp [ν,k,c,u]
    rw [←fourthC_pow (m i)]
    ring
  have KM:Tendsto (fun i=>(k i:ℝ)*(u i)^4) atTop (𝓝 0):=by
    apply (show Tendsto (fun i=>ν i*c i^11) atTop (𝓝 0) by simpa using N.mul (C.pow 11)).congr
    intro i
    dsimp [ν,k,c,u]
    rw [←fourthC_pow (m i)]
    ring
  have small:Tendsto (fun i=>16*(c i)^5) atTop (𝓝 0):=by simpa using (tendsto_const_nhds (x:=(16:ℝ))).mul (C.pow 5)
  filter_upwards [M.eventually_gt_atTop 0,(N.sub small).eventually_const_lt (show 0<(1:ℝ)-0 by norm_num),
    (T.sub K).eventually_const_lt (show 0<b-0 by linarith),
    Tn.eventually_const_lt (show 0<b/2 by positivity),
    KM.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with i mi K16 KT tn km
  have cp:0<c i:=fourthC_pos (m i) mi
  have up:0<u i:=by dsimp [u,fourthU];have:=fourthW_pos (m i) mi;positivity
  have L:16<(k i:ℝ):=by
    change 0<(k i:ℝ)*c i^5-16*c i^5 at K16
    by_contra! h
    linarith only [K16,mul_le_mul_of_nonneg_right h (pow_nonneg cp.le 5)]
  have J:(k i:ℝ)<t i:=by
    change 0<(t i:ℝ)*u i^2-(k i:ℝ)*u i^2 at KT
    by_contra! h
    linarith only [KT,mul_le_mul_of_nonneg_right h (sq_nonneg (u i))]
  have H:0<((t i/2:ℕ):ℝ):=(mul_pos_iff.mp tn).resolve_right (fun P=>not_lt_of_ge (sq_nonneg (u i)) P.2) |>.1
  have E:u i^4=(m i:ℝ)⁻¹:=by dsimp [u,fourthU];rw [inv_pow,fourthW_pow]
  have mr:0<(m i:ℝ):=by exact_mod_cast mi
  change (k i:ℝ)*u i^4<1 at km
  rw [E,←div_eq_mul_inv] at km
  have Z:(k i:ℝ)<m i:=by simpa using (div_lt_iff₀ mr).mp km
  exact ⟨mi,by exact_mod_cast L.le,by exact_mod_cast J,by exact_mod_cast H,by exact_mod_cast Z⟩

/-- Enough powers of the elementary no-hit bound make the truncation
error negligible even after fourth-order normalization. -/
theorem transient_power_tail (ρ:ℝ)(ρp:0<ρ)(ρ1:ρ≤1)(k:ℕ)(k16:16≤k):
    (1-ρ)^k≤(16/((k:ℝ)*ρ))^8:=by
  let n:=k/8
  have n8:8*n≤k:=by dsimp [n];omega
  have nL:(k:ℝ)≤16*(n:ℝ):=by exact_mod_cast (show k≤16*n by dsimp [n];omega)
  have kp:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have np:0<(n:ℝ):=by linarith only [nL,kp]
  have a0:0≤1-ρ:=sub_nonneg.mpr ρ1
  have a1:1-ρ≤1:=sub_le_self _ ρp.le
  have L:=pow_le_pow_of_le_one a0 a1 n8
  have H:=one_sub_pow_le_inverse_linear ρ ρp.le ρ1 n
  have J:(1-ρ)^n≤16/((k:ℝ)*ρ):=by
    apply H.trans
    have Q:0<(k:ℝ)*ρ:=by positivity
    have W:0<1+(n:ℝ)*ρ:=by positivity
    apply (div_le_div_iff₀ W Q).mpr
    nlinarith only [mul_le_mul_of_nonneg_right nL ρp.le]
  have R:=pow_le_pow_left₀ (pow_nonneg a0 _) J 8
  rw [←pow_mul,mul_comm n 8] at R
  exact L.trans R

theorem fourth_window_tail_limit (m:ℕ→ℕ)(ρ:ℕ→ℝ)(γ:ℝ)(γp:0<γ)
    (M:Tendsto m atTop atTop)
    (R:Tendsto (fun i=>ρ i/fourthU (m i)) atTop (𝓝 γ))
    (bounds:∀ᶠ i in atTop,0<ρ i ∧ ρ i≤1):
    Tendsto (fun i=>(1-ρ i)^(fourthN (m i))/fourthU (m i)) atTop (𝓝 0):=by
  let c:=fun i=>fourthC (m i)
  let u:=fun i=>fourthU (m i)
  let k:=fun i=>fourthN (m i)
  let ν:=fun i=>(k i:ℝ)*(c i)^5
  let r:=fun i=>ρ i/u i
  have C:Tendsto c atTop (𝓝 0):=fourthC_limit.comp M
  have N:Tendsto ν atTop (𝓝 1):=fourthN_scaled_limit.comp M
  have F:Tendsto (fun i=>(16:ℝ)^8*(c i)^4/((ν i*r i)^8)) atTop (𝓝 0):=by
    simpa using ((tendsto_const_nhds (x:=(16:ℝ)^8)).mul (C.pow 4)).div ((N.mul R).pow 8) (by positivity)
  have small:Tendsto (fun i=>16*(c i)^5) atTop (𝓝 0):=by simpa using (tendsto_const_nhds (x:=(16:ℝ))).mul (C.pow 5)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds F
  · filter_upwards [M.eventually_gt_atTop 0,bounds] with i mi bi
    have up:0<u i:=by dsimp [u,fourthU];have:=fourthW_pos (m i) mi;positivity
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr bi.2) _) up.le
  · filter_upwards [M.eventually_gt_atTop 0,bounds,(N.sub small).eventually_const_lt (show 0<(1:ℝ)-0 by norm_num)] with i mi bi K16
    have cp:0<c i:=fourthC_pos (m i) mi
    have up:0<u i:=by dsimp [u,fourthU];have:=fourthW_pos (m i) mi;positivity
    have L:16<(k i:ℝ):=by
      change 0<(k i:ℝ)*c i^5-16*c i^5 at K16
      by_contra! h
      linarith only [K16,mul_le_mul_of_nonneg_right h (pow_nonneg cp.le 5)]
    have Kp:0<(k i:ℝ):=by linarith
    have E:=transient_power_tail (ρ i) bi.1 bi.2 (k i) (by exact_mod_cast L.le)
    apply (div_le_div_of_nonneg_right E up.le).trans_eq
    change (16/((k i:ℝ)*ρ i))^8/u i=(16:ℝ)^8*(c i)^4/((ν i*r i)^8)
    have C4:c i^4=u i:=fourthC_pow (m i)
    dsimp [ν,r]
    rw [←C4]
    field_simp [cp.ne',Kp.ne',bi.1.ne'] <;> ring

#print axioms fourth_half_rank_limit
#print axioms fourth_window_eventual
#print axioms transient_power_tail
#print axioms fourth_window_tail_limit
end
end HeterogeneousSure
end OrderValue
