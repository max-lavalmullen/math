import MathProofs.OrderValueActiveSecondOrder.FourthOrderActualPhysicalPopulationScales
import MathProofs.OrderValueActiveSecondOrder.FourthOrderPhysicalPopulationTransfer
import MathProofs.OrderValueActiveSecondOrder.FourthOrderPopulationTransport
import MathProofs.OrderValueActiveSecondOrder.FourthOrderActualPopulationRigidity
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology MeasureTheory
noncomputable section
set_option maxHeartbeats 0

theorem actual_fourth_sharp_sure_amount_rigidity {Ω:ℕ→Type*}[∀ n,MeasurableSpace (Ω n)]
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
    let L n:=B n-F n 0
    let K n:=top (v n) (A n)-L n
    let a (n:ℕ)(i:Fin (N n)):=(v n i:ℝ)-L n
    (∀ᶠ n in atTop,0<K n ∧ ∀ (i:Fin (N n)),i∈A n → 0≤a n i/K n ∧ a n i/K n≤1) ∧
    Tendsto (fun n=>K n/(d n*(u n)^2)) atTop (𝓝 (1/β)) ∧
    Tendsto (fun n=>average (a n) (A n)/(K n*u n)) atTop (𝓝 (Real.sqrt β)) ∧
    (∀ θ:ℝ,0<θ → θ<1 →
      Tendsto (fun n=>((A n).filter (fun i=>L n+θ*K n<(v n i:ℝ))).card/((m n:ℝ)*u n)) atTop (𝓝 (Real.sqrt β))) ∧
    (∀ θ:ℝ,0<θ → θ<1 →
      Tendsto (fun n=>average (fun i=>|a n i/K n-(if L n+θ*K n<(v n i:ℝ) then 1 else 0)|) (A n)/u n) atTop (𝓝 0)):=by
  dsimp only
  intro Mlim R sharp
  let F n:=integralStage (P n) (X n)
  let B n:ℝ:=v n (b n)
  let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
  let A n:=activeSet (F n) (B n) (v n) (U n)
  let m n:ℕ:=(A n).card
  let u n:=fourthU (m n)
  let d n:=xAvg (F n) (B n) (v n) (A n)
  let L n:=B n-F n 0
  let K n:=top (v n) (A n)-L n
  let a (n:ℕ)(i:Fin (N n)):=(v n i:ℝ)-L n
  let s (n:ℕ)(i:Fin (N n)):=F n (v n i)-B n
  let M n:=F n (top (v n) (A n))-B n
  let z n i:=s n i/M n
  let w n i:=a n i/K n
  let e n:=3*(stageDefect (F n) (d n))/M n
  let α:=Real.sqrt β
  have ap:0<α:=Real.sqrt_pos.2 bp
  have UT:Tendsto u atTop (𝓝 0):=fourthU_limit.comp Mlim
  obtain ⟨good,MC,DC⟩:=actual_fourth_physical_population_scales P X hx ix px N v x b bx bounds β bp β2 Mlim R sharp
  obtain ⟨_,Mean,Levels⟩:=actual_fourth_sharp_population_rigidity P X hx ix px N v x b bx bounds β bp β2 Mlim R sharp
  have E:∀ᶠ n in atTop,(A n).Nonempty ∧ 0<K n ∧ M n≤K n ∧ K n-M n≤3*stageDefect (F n) (d n) ∧
      0<u n ∧ 0≤e n ∧ (∀ i∈A n,0≤w n i ∧ w n i≤1) ∧ (∀ i∈A n,|z n i-w n i|≤e n):=by
    filter_upwards [good,Mlim.eventually_gt_atTop 0] with n H mn
    obtain ⟨D,MP,U0,dB,Bd⟩:=H
    have shape:=integrable_stage_shape (P n) (X n) (hx n) (ix n) (px n)
    have lip:=integralStage_lipschitz (P n) (X n) (ix n)
    have act:∀ i∈A n,B n≤F n (v n i):=fun i hi=>((active_mem (U n) i).mp hi).2
    have bd:∀ i∈A n,(v n i:ℝ)≤B n:=by
      intro i hi
      apply bounds n i
      have h:=((active_mem (U n) i).mp hi).1
      exact (mem_erase.mp (mem_erase.mp h).2).1
    have C:=sure_stage_population_transfer (F n) shape lip (A n) (v n) (B n) (d n) D dB Bd bd act MP
    have Kp:0<K n:=by dsimp [K,L];linarith only [C.1]
    have MK:M n≤K n:=by dsimp [M,K,L];linarith only [C.2.1]
    have KD:K n-M n≤3*stageDefect (F n) (d n):=by dsimp [K,L,M];linarith only [C.2.2.1]
    have D0:0≤stageDefect (F n) (d n):=by unfold stageDefect;linarith only [shape.upper (d n) D.le]
    refine ⟨card_pos.mp mn,Kp,MK,KD,U0,div_nonneg (by positivity) MP.le,?_,?_⟩
    · intro i hi
      have I:=C.2.2.2 i hi
      have A0:0≤a n i:=by dsimp [a,L];linarith only [I.1]
      have AK:a n i≤K n:=by dsimp [a,L,K];linarith only [I.2.1]
      exact ⟨div_nonneg A0 Kp.le,(div_le_one Kp).mpr AK⟩
    · intro i hi
      have I:=C.2.2.2 i hi
      have AK:((v n i:ℝ)+F n 0-B n)=a n i:=by dsimp [a,L];ring
      have KK:top (v n) (A n)+F n 0-B n=K n:=by dsimp [K,L];ring
      rw [AK,KK] at I
      rw [abs_sub_comm]
      exact I.2.2
  have Err:Tendsto (fun n=>e n/u n) atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>3*(stageDefect (F n) (d n)/(M n*u n))) atTop (𝓝 0) by simpa using (tendsto_const_nhds (x:=(3:ℝ))).mul DC).congr
    intro n;dsimp [e];ring
  have Kdiff:Tendsto (fun n=>(K n-M n)/M n) atTop (𝓝 0):=by
    have E0:Tendsto e atTop (𝓝 0):=by
      apply (show Tendsto (fun n=>e n/u n*u n) atTop (𝓝 0) by simpa using Err.mul UT).congr'
      filter_upwards [E] with n H
      field_simp [H.2.2.2.2.1.ne']
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds E0
    · filter_upwards [good,E] with n H J
      exact div_nonneg (sub_nonneg.mpr J.2.2.1) H.2.1.le
    · filter_upwards [good,E] with n H J
      exact div_le_div_of_nonneg_right J.2.2.2.1 H.2.1.le
  have KR:Tendsto (fun n=>K n/M n) atTop (𝓝 1):=by
    apply (show Tendsto (fun n=>(K n-M n)/M n+1) atTop (𝓝 1) by simpa using Kdiff.add (tendsto_const_nhds (x:=(1:ℝ)))).congr'
    filter_upwards [good] with n H
    have MP:M n≠0:=H.2.1.ne'
    change (K n-M n)/M n+1=K n/M n
    field_simp [MP] <;> ring
  have KC:Tendsto (fun n=>K n/(d n*(u n)^2)) atTop (𝓝 (1/β)):=by
    apply (show Tendsto (fun n=>K n/M n*(M n/(d n*(u n)^2))) atTop (𝓝 (1/β)) by simpa using KR.mul MC).congr'
    filter_upwards [good] with n H
    have MP:M n≠0:=H.2.1.ne'
    have DP:d n≠0:=H.1.ne'
    have UP:u n≠0:=H.2.2.1.ne'
    change K n/M n*(M n/(d n*(u n)^2))=K n/(d n*(u n)^2)
    field_simp [DP,MP,UP] <;> ring
  have MeanZ:Tendsto (fun n=>average (z n) (A n)/u n) atTop (𝓝 α):=by
    apply Mean.congr
    intro n
    change average (s n) (A n)/(M n*u n)=average (z n) (A n)/u n
    unfold average z
    rw [←sum_div]
    ring
  have LevelZ:∀ θ:ℝ,0<θ → θ<1 →
      Tendsto (fun n=>((A n).filter (fun i=>θ<z n i)).card/(((A n).card:ℝ)*u n)) atTop (𝓝 α):=by
    intro θ θp θ1
    apply (Levels θ θp θ1).congr'
    filter_upwards [good] with n H
    have sets:(A n).filter (fun i=>θ<z n i)=(A n).filter (fun i=>θ*M n<s n i):=by
      ext i
      simp only [mem_filter,z]
      exact and_congr_right (fun _=>lt_div_iff₀ (show 0<M n from H.2.1))
    rw [sets]
  obtain ⟨MeanW,LevelW,BinaryW⟩:=population_transport N A z w u e α ap UT
    (E.mono fun n H=>⟨H.1,H.2.2.2.2.1,H.2.2.2.2.2.1,H.2.2.2.2.2.2.1,H.2.2.2.2.2.2.2⟩) Err MeanZ LevelZ
  refine ⟨E.mono (fun n H=>⟨H.2.1,H.2.2.2.2.2.2.1⟩),KC,?_,?_,?_⟩
  · apply MeanW.congr
    intro n
    change average (w n) (A n)/u n=average (a n) (A n)/(K n*u n)
    unfold average w
    rw [←sum_div]
    ring
  · intro θ θp θ1
    apply (LevelW θ θp θ1).congr'
    filter_upwards [E] with n H
    have sets:(A n).filter (fun i=>θ<w n i)=(A n).filter (fun i=>L n+θ*K n<(v n i:ℝ)):=by
      ext i
      simp only [mem_filter,w,lt_div_iff₀ H.2.1,a]
      constructor <;> intro J <;> exact ⟨J.1,by linarith only [J.2]⟩
    rw [sets]
  · intro θ θp θ1
    apply (BinaryW θ θp θ1).congr'
    filter_upwards [E] with n H
    have eq:∀ i,θ<w n i↔L n+θ*K n<(v n i:ℝ):=by
      intro i
      simp only [w,lt_div_iff₀ H.2.1,a]
      constructor <;> intro J <;> linarith
    change average (fun i=>|w n i-(if θ<w n i then 1 else 0)|) (A n)/u n=average (fun i=>|a n i/K n-(if L n+θ*K n<(v n i:ℝ) then 1 else 0)|) (A n)/u n
    simp only [eq,w]

#print axioms actual_fourth_sharp_sure_amount_rigidity
end
end HeterogeneousSure
end OrderValue
