import MathProofs.OrderValueActiveSecondOrder.FourthOrderActualPopulationDataUniversal
import MathProofs.OrderValueActiveSecondOrder.FourthOrderActualSlacksUniversal
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology MeasureTheory
noncomputable section
set_option maxHeartbeats 0

theorem actual_fourth_physical_population_scales {Ω:ℕ→Type*}[∀ n,MeasurableSpace (Ω n)]
    (P:∀ n,Measure (Ω n))[∀ n,IsProbabilityMeasure (P n)] (X:∀ n,Ω n→ℝ)
    (hx:∀ n,Measurable (X n))(ix:∀ n,Integrable (X n) (P n))(px:∀ n,∀ᵐ w ∂P n,0≤X n w)
    (N:ℕ→ℕ)(v:∀ n,Fin (N n)→NNReal)(x b:∀ n,Fin (N n))(bx:∀ n,b n≠x n)
    (bounds:∀ n i,i≠x n → (v n i:ℝ)≤(v n (b n):ℝ))
    (β:ℝ)(bp:0<β)(β2:β^2=2/5):
    let F n:=integralStage (P n) (X n)
    let B n:ℝ:=v n (b n)
    let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
    let A n:=activeSet (F n) (B n) (v n) (U n)
    let G n:=oneRandomStages (F n) (v n) (x n)
    let m n:ℕ:=(A n).card
    let u n:=fourthU (m n)
    let price n:ℝ:=(m n:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n))
    Tendsto m atTop atTop →
    (∀ᶠ n in atTop,0<revealedOrder (G n)) →
    Tendsto (fun n=>(2/5-price n-(2*β/5)*(u n)^2-(4/(5*Real.sqrt β))*(u n)^3)/(u n)^4) atTop (𝓝 (-12/25)) →
    let d n:=xAvg (F n) (B n) (v n) (A n)
    let M n:=F n (top (v n) (A n))-B n
    (∀ᶠ n in atTop,0<d n ∧ 0<M n ∧ 0<u n ∧ d n≤B n ∧ B n≤3*d n) ∧
    Tendsto (fun n=>M n/(d n*(u n)^2)) atTop (𝓝 (1/β)) ∧
    Tendsto (fun n=>stageDefect (F n) (d n)/(M n*u n)) atTop (𝓝 0):=by
  dsimp only
  intro Mlim R sharp
  let F n:=integralStage (P n) (X n)
  let B n:ℝ:=v n (b n)
  let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
  let A n:=activeSet (F n) (B n) (v n) (U n)
  let m n:ℕ:=(A n).card
  let u n:=fourthU (m n)
  let d n:=xAvg (F n) (B n) (v n) (A n)
  let M n:=F n (top (v n) (A n))-B n
  let base0 n:=max 0 (F n (F n 0)-B n)
  let Y n:=average (fun i=>max 0 (surplus (F n) (B n) (v n i)-base0 n)) (A n)
  have UT:Tendsto u atTop (𝓝 0):=fourthU_limit.comp Mlim
  have up:∀ᶠ n in atTop,0<u n:=by
    filter_upwards [Mlim.eventually_gt_atTop 0] with n H
    unfold u fourthU
    have :=fourthW_pos (m n) H
    positivity
  obtain ⟨k,Q,spec,_,Cv,Yv,_,_,_,_,_,_,_⟩:=
    actual_fourth_sharp_rank_population_data P X hx ix px N v x b bx bounds β bp β2 Mlim R sharp
  let φ n:=k+n
  have dp:∀ᶠ n in atTop,0<d n:=by
    apply eventually_atTop.2
    refine ⟨k,?_⟩
    intro n hn
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hn
    exact (spec j).2.2.1
  have uQ:∀ n,(Q n).u=u (φ n):=by
    intro n;unfold FourthGlobalProfile.u u m;rw [(spec n).2.1]
  have capQ:∀ n,(Q n).cap=M (φ n)/d (φ n):=by
    intro n
    have H:=(spec n).2.2.2.2.2.2.1
    change (Q n).cap=subsetAvg (A (φ n)) (A (φ n)).card (fun T=>F (φ n) (top (v (φ n)) T)-B (φ n))/d (φ n) at H
    rw [H,subsetAvg_full]
  have YQ:∀ n,(Q n).Y=Y (φ n)/d (φ n):=fun n=>(spec n).2.2.2.2.1
  have unshift (f:ℕ→ℝ) (a:ℝ) (H:Tendsto (fun n=>f (φ n)) atTop (𝓝 a)):Tendsto f atTop (𝓝 a):=by
    apply (tendsto_add_atTop_iff_nat k).1
    simpa only [φ,Nat.add_comm k] using H
  have MC:Tendsto (fun n=>M n/(d n*(u n)^2)) atTop (𝓝 (1/β)):=by
    apply unshift
    apply Cv.congr
    intro n
    unfold FourthGlobalProfile.Mbar
    rw [capQ,uQ,div_div]
  have YC:Tendsto (fun n=>Y n/(d n*(u n)^3)) atTop (𝓝 (1/Real.sqrt β)):=by
    apply unshift
    apply Yv.congr
    intro n
    unfold FourthGlobalProfile.Ybar
    rw [YQ,uQ,div_div]
  have Y0:Tendsto (fun n=>Y n/d n) atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>Y n/(d n*(u n)^3)*(u n)^3) atTop (𝓝 0) by simpa using YC.mul (UT.pow 3)).congr'
    filter_upwards [dp,up] with n D U
    field_simp [D.ne',U.ne'] <;> ring
  obtain ⟨BS,_,DS,_,_,_,_⟩:=actual_fourth_sharp_slacks P X hx ix px N v x b bx bounds β bp β2 Mlim R sharp
  change Tendsto (fun n=>(m n:ℝ)*(base (F n) (B n)/d n-5/2-5/2*Y n/d n)) atTop (𝓝 0) at BS
  change Tendsto (fun n=>(m n:ℝ)*stageDefect (F n) (d n)/d n) atTop (𝓝 0) at DS
  have Minv:Tendsto (fun n=>(m n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp Mlim)
  have BS0:Tendsto (fun n=>base (F n) (B n)/d n-5/2-5/2*(Y n/d n)) atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>(m n:ℝ)*(base (F n) (B n)/d n-5/2-5/2*Y n/d n)*(m n:ℝ)⁻¹) atTop (𝓝 0) by simpa using BS.mul Minv).congr'
    filter_upwards [Mlim.eventually_gt_atTop 0] with n H
    have mn:0<(m n:ℝ):=by exact_mod_cast H
    field_simp [mn.ne'] <;> ring
  have Bbase:Tendsto (fun n=>base (F n) (B n)/d n) atTop (𝓝 (5/2)):=by
    apply (show Tendsto (fun n=>(base (F n) (B n)/d n-5/2-5/2*(Y n/d n))+5/2+5/2*(Y n/d n)) atTop (𝓝 (5/2)) by simpa using (BS0.add (tendsto_const_nhds (x:=(5/2:ℝ)))).add ((tendsto_const_nhds (x:=(5/2:ℝ))).mul Y0)).congr
    intro n;ring
  have Mp:∀ᶠ n in atTop,0<M n:=by
    filter_upwards [MC.eventually_const_lt (show 0<1/β by positivity),dp,up] with n H D U
    have pp:0<d n*(u n)^2:=mul_pos D (sq_pos_of_pos U)
    exact (div_pos_iff.mp H).resolve_right (fun h=>not_lt_of_ge pp.le h.2) |>.1
  have good:∀ᶠ n in atTop,0<d n ∧ 0<M n ∧ 0<u n ∧ d n≤B n ∧ B n≤3*d n:=by
    filter_upwards [dp,Mp,up,Mlim.eventually_gt_atTop 0,Bbase.eventually_lt_const (show (5/2:ℝ)<3 by norm_num)] with n D MP U0 mn B3
    have shape:=integrable_stage_shape (P n) (X n) (hx n) (ix n) (px n)
    have bd:B n≤base (F n) (B n):=by unfold base;linarith only [shape.lower (B n)]
    have dB:d n≤B n:=by
      unfold d xAvg
      apply average_le _ _ (card_pos.mp mn)
      intro i hi
      unfold deficit
      have z:0≤max (v n i:ℝ) (F n 0):=(NNReal.coe_nonneg _).trans (le_max_left _ _)
      linarith
    have Bupper:base (F n) (B n)<3*d n:=(div_lt_iff₀ D).mp B3
    exact ⟨D,MP,U0,dB,bd.trans Bupper.le⟩
  refine ⟨good,MC,?_⟩
  apply (show Tendsto (fun n=>((m n:ℝ)*stageDefect (F n) (d n)/d n)*u n/(M n/(d n*(u n)^2))) atTop (𝓝 0) by simpa using (DS.mul UT).div MC (one_div_ne_zero bp.ne')).congr'
  filter_upwards [good,Mlim.eventually_gt_atTop 0] with n H mn
  obtain ⟨D,MP,U0,_,_⟩:=H
  have wp:=fourthW_pos (m n) mn
  dsimp [u,fourthU]
  rw [←fourthW_pow (m n)]
  field_simp [D.ne',MP.ne',wp.ne'] <;> ring <;> simp

#print axioms actual_fourth_physical_population_scales
end
end HeterogeneousSure
end OrderValue
