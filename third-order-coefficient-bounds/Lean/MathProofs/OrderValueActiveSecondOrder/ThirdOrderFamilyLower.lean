import MathProofs.OrderValueActiveSecondOrder.ThirdOrderMesoscopicLimit
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderMesoscopicActual
import MathProofs.OrderValueActiveSecondOrder.IntegerParameters
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

def mesoscopicFamilyRank (z δ K b:ℝ)(t:ℕ):Prop:=
  1≤t ∧
  ((t:ℝ)/z-b)^2≤72*K*(δ*((5/2)*((z^2+1)*(z^2+2))/z^4+90*K/z)-b) ∧
  ∀ k:ℕ,k≤t → ((z^2-(t:ℝ))*(z^2-(t:ℝ)+1)/2)*(k:ℝ)*((k:ℝ)+1)≤3*z^4*(t:ℝ) →
    ((z^2-(t:ℝ))*(z^2-(t:ℝ)+1)/2)*(k:ℝ)/(5*z^3*(t:ℝ)^2)≤
      δ*((5/2)*((z^2+1)*(z^2+2))/z^4+90*K/z)-b

/-- The uniform lower correction improves to a strictly positive explicit
asymptotic constant on every second-order sharp family. -/
theorem mesoscopic_family_lower (z w δ:ℕ→ℝ)(K b c:ℝ)(bp:0<b)
    (hz:Tendsto z atTop atTop)(hw:Tendsto w atTop atTop)
    (hδ:Tendsto δ atTop (𝓝 (2*b/5)))(hwz:∀ᶠ n in atTop,w n^2=z n)
    (H:∀ᶠ n in atTop,∃ t:ℕ,mesoscopicFamilyRank (z n) (δ n) K b t)
    (hc:c<Real.sqrt (6*b)/(25*b^2)):
    ∀ᶠ n in atTop,c≤w n*(δ n-2*b/5):=by
  classical
  let t (n:ℕ):ℕ:=if h:∃ t:ℕ,mesoscopicFamilyRank (z n) (δ n) K b t then Classical.choose h else 0
  have ht:∀ᶠ n in atTop,mesoscopicFamilyRank (z n) (δ n) K b (t n):=by
    filter_upwards [H] with n hn
    simp only [t,dif_pos hn]
    exact Classical.choose_spec hn
  have T:Tendsto (fun n=>(t n:ℝ)/z n) atTop (𝓝 b):=
    crossing_rigidity_limit z (fun n=>(t n:ℝ)/z n) δ K b hz hδ (ht.mono fun _ h=>by convert h.2.1 using 1 <;> ring)
  let a:ℝ:=Real.sqrt (6*b)
  have ap:0<a:=by dsimp [a];positivity
  have a2:a^2=6*b:=Real.sq_sqrt (by positivity)
  have cut:c*(25*b^2)<a:=(lt_div_iff₀ (by positivity)).mp hc
  let α:ℝ:=(max 0 (c*(25*b^2))+a)/2
  have mx:max 0 (c*(25*b^2))<a:=max_lt ap cut
  have αp:0<α:=by dsimp [α];linarith [le_max_left 0 (c*(25*b^2))]
  have αa:α<a:=by dsimp [α];linarith
  have α2:α^2<6*b:=by nlinarith only [a2,mul_pos (sub_pos.mpr αa) (add_pos ap αp)]
  have cα:c<α/(25*b^2):=by
    apply (lt_div_iff₀ (by positivity)).mpr
    dsimp [α];linarith [le_max_right 0 (c*(25*b^2))]
  let k (n:ℕ):ℕ:=secondZ α (w n)
  have R:Tendsto (fun n=>(k n:ℝ)/w n) atTop (𝓝 α):=(secondZ_ratio_limit α αp).comp hw
  have kt:∀ᶠ n in atTop,k n≤t n:=by
    filter_upwards [T.eventually_const_lt (show b/2<b by linarith),
      R.eventually_lt_const (show α<α+1 by linarith),hw.eventually (eventually_gt_atTop (max 1 (2*(α+1)/b))),hwz] with n Tn Rn wn zn
    have wp:0<w n:=lt_trans zero_lt_one ((le_max_left _ _).trans_lt wn)
    have zp:0<z n:=by rw [←zn];positivity
    have L: (b/2)*z n<(t n:ℝ):=(lt_div_iff₀ zp).mp Tn
    have U:(k n:ℝ)<(α+1)*w n:=(div_lt_iff₀ wp).mp Rn
    have E:2*(α+1)<w n*b:=(div_lt_iff₀ bp).mp ((le_max_right _ _).trans_lt wn)
    have Q:(α+1)*w n<(b/2)*z n:=by rw [←zn];nlinarith only [mul_pos (sub_pos.mpr E) wp]
    exact_mod_cast (U.trans (Q.trans L)).le
  apply mesoscopic_lower_limit z w (fun n=>(t n:ℝ)) (fun n=>(k n:ℝ)) δ K b α c bp αp α2 cα hw T R hδ hwz
  filter_upwards [ht,kt] with n hn hkt
  dsimp only
  intro h
  have J:=hn.2.2 (k n) hkt h
  simpa only [←pow_mul, Nat.reduceMul] using J

/-- The family theorem covers arbitrary nonnegative integrable laws and
allows any number of inactive labels. The actual hidden and revealed
optimal expected values, not a surrogate profile, define the correction. -/
theorem actual_integrable_family_lower {Ω:ℕ→Type*}[∀ n,MeasurableSpace (Ω n)]
    (P:∀ n,Measure (Ω n))[∀ n,IsProbabilityMeasure (P n)] (X:∀ n,Ω n→ℝ)
    (hx:∀ n,Measurable (X n))(ix:∀ n,Integrable (X n) (P n))(px:∀ n,∀ᵐ w ∂P n,0≤X n w)
    (N:ℕ→ℕ)(v:∀ n,Fin (N n)→NNReal)(x b:∀ n,Fin (N n))(bx:∀ n,b n≠x n)
    (bounds:∀ n i,i≠x n→(v n i:ℝ)≤(v n (b n):ℝ))
    (z w:ℕ→ℝ)(β K c:ℝ)(bp:0<β)(β2:β^2=2/5)(Kp:0<K)(Kb:2*β/5<K)
    (hz:Tendsto z atTop atTop)(hw:Tendsto w atTop atTop)(hwz:∀ᶠ n in atTop,w n^2=z n):
    let F n:=integralStage (P n) (X n)
    let B n:ℝ:=v n (b n)
    let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
    let S n:=activeSet (F n) (B n) (v n) (U n)
    let G n:=oneRandomStages (F n) (v n) (x n)
    let δ n:=z n*(2/5-((S n).card:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n)))
    (∀ᶠ n in atTop,z n^2=((S n).card:ℝ) ∧ (S n).Nonempty ∧ 0<revealedOrder (G n)) →
    Tendsto δ atTop (𝓝 (2*β/5)) →
    c<Real.sqrt (6*β)/(25*β^2) →
    ∀ᶠ n in atTop,c≤w n*(δ n-2*β/5):=by
  dsimp only
  let F n:=integralStage (P n) (X n)
  let B n:ℝ:=v n (b n)
  let U n:=((Finset.univ:Finset (Fin (N n))).erase (x n)).erase (b n)
  let S n:=activeSet (F n) (B n) (v n) (U n)
  let G n:=oneRandomStages (F n) (v n) (x n)
  let δ n:=z n*(2/5-((S n).card:ℝ)*(1-hiddenOrder (G n)/revealedOrder (G n)))
  intro H hδ hc
  apply mesoscopic_family_lower z w δ K β c bp hz hw hδ hwz _ hc
  filter_upwards [H,hz.eventually (eventually_gt_atTop (max 0 (5*K))),hδ.eventually_lt_const Kb] with n hn zn dn
  have zp:0<z n:=(le_max_left _ _).trans_lt zn
  have Kz:K<z n/5:=by linarith [(le_max_right 0 (5*K)).trans_lt zn]
  obtain ⟨t,t1,tm,lo,hi,displ,all⟩:=actual_integrable_mesoscopic_bound (P n) (X n) (hx n) (ix n) (px n) (v n) (x n) (b n) (bx n) (bounds n)
    (z n) β (δ n) K zp hn.1 bp β2 Kp dn.le Kz (le_refl _) hn.2.1 hn.2.2
  refine ⟨t,t1,?_,?_⟩
  · rw [←hn.1] at displ
    simpa only [←pow_mul, Nat.reduceMul] using displ
  · intro k kt h
    rw [hn.1] at h
    have J:=all k kt h
    rw [←hn.1] at J
    simpa only [←pow_mul, Nat.reduceMul] using J

#print axioms mesoscopic_family_lower
#print axioms actual_integrable_family_lower
end
end HeterogeneousSure
end OrderValue
