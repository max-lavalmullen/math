import MathProofs.OrderValueRareFiniteCentral
import MathProofs.OrderValueRareLowFinite
import MathProofs.OrderValueRareSmallMeanGap
import MathProofs.OrderValueRareFiniteLocalOptimal
import MathProofs.OrderValueRareFiniteTentShift
import MathProofs.OrderValueRareFiniteLocalize
import MathProofs.OrderValueRareUniformExactFinite
import MathProofs.OrderValueRareHighContinuation
import MathProofs.OrderValueRareSignedError

namespace OrderValue
open MeasureTheory
noncomputable section

/-- Every lower bound on the compact shifted curve (below its explicit
upper test level) is valid for all finite shoulder laws. -/
theorem rare_shifted_global_finite :
    ∃ ε : ℝ, 0<ε ∧ ∀ {n : ℕ} (Y : Law n) (b1 : mu Y≤1)
      {a e c : ℝ} (a0 : 0≤a) (a1 : a≤1) (e0 : 0<e) (e1 : e≤1), e≤ε →
      c≤optRetain+e/40 →
      (∀ p : ℝ, 1/4≤p → p≤13/50 → c≤shiftHidden p e/shiftRevealed p e) →
      c*rF (stop (rare a e a0 e0 e1)) (stop Y) (fun t=>max 1 t) ≤
        hF (stop (rare a e a0 e0 e1)) (stop Y) (fun t=>max 1 t) := by
  obtain ⟨δ,d0,compact⟩ := rare_central_narrow_transfer (C:=2) (by norm_num)
  refine ⟨min δ (1/6000),lt_min d0 (by norm_num),?_⟩
  intro n Y b1 a e c a0 a1 e0 e1 ee cU cL
  have sml : e≤1/6000 := ee.trans (min_le_right _ _)
  have sm : e≤1/100 := by linarith only [sml]
  let P := atomicMeasure Y
  let G := integralStage P nonnegId
  let F := fun t : ℝ=>t+a
  let Z := fun t : ℝ=>max 1 t
  let S := stop (rare a e a0 e0 e1)
  let H := hF F G Z
  let R := rF F G Z
  let He := hF S G Z
  let Re := rF S G Z
  have GY : G=stop Y := atomic_nonnegId_stage Y
  have bG : G 0≤1 := by rw [GY,stop_zero_eq]; exact b1
  have iy : Integrable nonnegId P := integrable_atomic Y nonnegId
  have hy : Measurable nonnegId := measurable_id.max measurable_const
  have pos (t : ℝ) : 0≤nonnegId t := le_max_right t 0
  have oneR : 1≤Re := rare_revealed_one_le P nonnegId iy a e a0 e0 e1
  have Re0 : 0≤Re := by linarith only [oneR]
  have SX : mu (rare a e a0 e0 e1)=a := by
    unfold rare
    rw [(two_calc e 0 (a/e) 0 e0.le e1 le_rfl (div_nonneg a0 e0.le)).1,
        mul_zero,zero_add,mul_div_cancel₀ _ e0.ne']
  have Sbox (t : ℝ) (ht : 0≤t) : 0≤S t ∧ S t≤t+1 := by
    have T := stop_le_mean_plus (rare a e a0 e0 e1) t ht
    rw [SX] at T
    exact ⟨ht.trans (stop_ge_level _ _), by linarith only [T,a1]⟩
  have Gbox (t : ℝ) (ht : 0≤t) : 0≤G t ∧ G t≤t+1 := by
    rw [GY]
    have T := stop_le_mean_plus Y t ht
    exact ⟨ht.trans (stop_ge_level _ _),by linarith only [T,b1]⟩
  have Zbox (t : ℝ) (ht : 0≤t) : 0≤Z t ∧ Z t≤t+1 :=
    ⟨zero_le_one.trans (le_max_left _ _),max_le (by linarith only [ht]) (by linarith)⟩
  have Re3 : Re≤3 := (stage_triplet_box Sbox Gbox Zbox).2.2.2
  have cB : c*Re≤optRetain*Re+3*e/40 := by
    have A := mul_le_mul_of_nonneg_right cU Re0
    have B := mul_le_mul_of_nonneg_left Re3 (div_nonneg e0.le (by norm_num : (0:ℝ)≤40))
    nlinarith only [A,B]
  suffices E : c*Re≤He by simpa only [Re,He,S,Z,GY] using E
  by_cases spike : 2*e≤a
  swap
  · have sa : 3*e/40≤1-optRetain-a := by
      linarith only [lt_of_not_ge spike,sm,optRetain_le_twentyfour_twentyfifths]
    have V := rare_small_mean_gap P nonnegId iy a0 e0 e1
    change optRetain*Re+(1-optRetain-a)≤He at V
    linarith only [V,sa,cB]
  have strict (k : ℝ) (k0 : 0≤k) (k1 : k≤1) (kg : 27/28≤k)
      (base : k*R≤H) : c*Re≤He := by
    have T := rare_scaled_transfer P nonnegId iy bG a0 a1 e0 e1 spike k0 k1 base
    change k*Re≤He+((5-3*k)/6)*e at T
    have D := mul_le_mul_of_nonneg_right optRetain_le_twentyfour_twentyfifths Re0
    have C := mul_le_mul_of_nonneg_right kg Re0
    have J := mul_le_mul_of_nonneg_left oneR (show (0:ℝ)≤27/28-24/25 by norm_num)
    have K := mul_le_mul_of_nonneg_right (show (5-3*k)/6≤(5-3*(27/28:ℝ))/6 by
      linarith only [kg]) e0.le
    linarith only [T,D,C,J,K,sm,cB]
  by_cases high : 1<stop Y a
  · apply strict (27/28) (by norm_num) (by norm_num) le_rfl
    simpa only [R,H,GY,F,Z] using rare_limit_high_finite Y a0 a1 b1 high.le
  by_cases low : a+mu Y<1
  · apply strict (48/49) (by norm_num) (by norm_num) (by norm_num)
    simpa only [R,H,GY,F,Z] using rare_limit_low_finite Y a0 a1 low.le
  have ap : 0<a := by linarith only [spike,e0]
  let v : CentralVector := ![a,2*tailTent Y a/a,mu Y,stop Y a,tailGain Y,H,R]
  have raw := finite_affine_central_tuple Y ap a1 b1
    (le_of_not_gt high) (le_of_not_gt low)
  have Hv : H=hF F (stop Y) Z := by dsimp only [H]; rw [GY]
  have Rv : R=rF F (stop Y) Z := by dsimp only [R]; rw [GY]
  have vOK : (∀ i, v i∈Set.Icc 0 3) ∧ v∈centralConstraints := by
    simpa only [v,Hv,Rv,F,Z] using raw
  have err := rare_signed_spike_error P nonnegId iy bG a0 e0 e1
  change H-optRetain*R-e≤He-optRetain*Re at err
  have err' : centralGap v-2*e≤He-c*Re := by
    have C : centralGap v=H-optRetain*R := rfl
    rw [C]
    linarith only [err,e0,cB]
  have loc : v∈centralNarrowWindow → 0≤He-c*Re := by
    intro wv
    have lo : (251/1000:ℝ)<2*tailTent Y a/a := wv.1.2
    have hi : 2*tailTent Y a/a<259/1000 := wv.2
    have ww := wv.1.1
    simp only [centralWindow,v,Set.mem_inter_iff,Set.mem_setOf_eq,
      Matrix.cons_val_succ,Matrix.cons_val_zero] at ww
    rcases ww with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,al⟩,_⟩,_⟩,_⟩,wl⟩,ab⟩
    change 2/5<a at al
    change stop Y a<1 at wl
    change 6/5<a+mu Y at ab
    have adj := abs_le.mp (rare_finite_tent_weight_shift Y al.le a1 e0.le sm)
    let p := finiteSpikeTentWeight Y a e
    have pl : (1/4:ℝ)≤p := by linarith only [adj.1,lo,sml]
    have pu : p≤13/50 := by linarith only [adj.2,hi,sml]
    have cap := mul_le_mul_of_nonneg_left b1 e0.le
    have above : 1≤a+(1-e)*mu Y := by nlinarith only [ab,cap,sm]
    have q : 0<rF S (stop Y) Z := by rw [←GY]; linarith only [oneR]
    have L := rare_finite_local_optimal Y a0 a1 e0 sm spike b1 wl.le above pl pu q
    change shiftHidden p e/shiftRevealed p e≤hF S (stop Y) Z/rF S (stop Y) Z at L
    rw [←GY] at L
    change shiftHidden p e/shiftRevealed p e≤He/Re at L
    exact sub_nonneg.mpr ((le_div_iff₀ (by linarith only [oneR])).mp ((cL p pl pu).trans L))
  have result := compact e (ee.trans (min_le_left _ _)) v vOK.1 vOK.2
    (He-c*Re) err' loc
  linarith only [result]

#print axioms rare_shifted_global_finite
end
end OrderValue
