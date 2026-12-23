import MathProofs.ThreeWiseSharp.EvenTVCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace EvenTVBalance
open Set
noncomputable section

theorem normalized_logs_eq_odds (a k r l : ℝ) (ha : 0<a) (hb : 0<1-a)
    (hk : 1≤k) (hr : 1≤r) (hs : (k+r)*a=1) (hl : 0≤l) (hf : l<r*a) :
    logB (k+r) (l/a) k - logA (k+r) (l/(1-a)) k =
      weightedOdds a k r l - weightedOdds a k r 0 := by
  let x := a+l/k
  let y := a-l/r
  let b := 1-a
  have hk0 : 0<k := by linarith
  have hr0 : 0<r := by linarith
  have hxs : 0<x := ha.trans_le (by dsimp [x]; linarith [div_nonneg hl hk0.le])
  have hys : 0<y := sub_pos.mpr ((div_lt_iff₀ hr0).mpr (by linarith only [hf,show r*a=a*r by ring]))
  have hsxy : k*x+r*y=1 := by
    dsimp [x,y]
    nlinarith only [div_mul_cancel₀ l hk0.ne',div_mul_cancel₀ l hr0.ne',hs]
  have hsum : x+y≤1 := by
    nlinarith only [hsxy,mul_nonneg (sub_nonneg.mpr hk) hxs.le,mul_nonneg (sub_nonneg.mpr hr) hys.le]
  have hxc : 0<1-x := by linarith
  have hyc : 0<1-y := by linarith
  have h1 : Real.log (1+(l/a)/k)=Real.log x-Real.log a := by
    rw [show 1+(l/a)/k=x/a by dsimp [x]; field_simp [ha.ne',hk0.ne'] <;> ring_nf <;> simp,Real.log_div hxs.ne' ha.ne']
  have h2 : Real.log (1+(-(l/a))/r)=Real.log y-Real.log a := by
    rw [show 1+(-(l/a))/r=y/a by dsimp [y]; field_simp [ha.ne',hr0.ne'] <;> ring,Real.log_div hys.ne' ha.ne']
  have h3 : Real.log (1+(-(l/b))/k)=Real.log (1-x)-Real.log b := by
    rw [show 1+(-(l/b))/k=(1-x)/b by
      dsimp [x,b]; field_simp [hb.ne',hk0.ne'] <;> ring,Real.log_div hxc.ne' hb.ne']
  have h4 : Real.log (1+(l/b)/r)=Real.log (1-y)-Real.log b := by
    rw [show 1+(l/b)/r=(1-y)/b by
      dsimp [y,b]; field_simp [hb.ne',hr0.ne'] <;> ring,Real.log_div hyc.ne' hb.ne']
  unfold logA logB scaledLog
  rw [add_sub_cancel_left,h1,h2]
  change k*(Real.log x-Real.log a)+r*(Real.log y-Real.log a)-
    (k*Real.log (1+(-(l/b))/k)+r*Real.log (1+(l/b)/r))=_
  rw [h3,h4]
  simp only [weightedOdds,logOdds,zero_div,add_zero,sub_zero]
  change _ = k*(Real.log x-Real.log (1-x))+r*(Real.log y-Real.log (1-y))-
    (k*(Real.log a-Real.log b)+r*(Real.log a-Real.log b))
  ring

theorem normalized_logs_order (a k r l : ℝ) (ha : 0<a) (hb : 0<1-a)
    (hk : 1≤k) (hr : 1≤r) (hs : (k+r)*a=1) (hl : 0≤l) (hf : l<r*a) :
    logB (k+r) (l/a) k≤logA (k+r) (l/(1-a)) k := by
  apply sub_nonpos.mp
  rw [normalized_logs_eq_odds a k r l ha hb hk hr hs hl hf]
  exact sub_nonpos.mpr (weightedOdds_le_uniform a k r l hk hr ha hs hl hf)

theorem square_scaling (u b k r : ℝ) (hk : k≠0) (hr : r≠0) :
    (((b*u)/k)^2-((b*u)/r)^2)/2=b^2*((u/k)^2-(u/r)^2)/2 := by
  field_simp [hk,hr]
  ring

theorem weighted_derivative_compare (A B c hA hB t : ℝ)
    (hA0 : 0≤A) (hB0 : 0≤B) (ht : 0≤t) (hAB : B*c≤A)
    (hlo : t≤hA) (hhi : hB≤c*t) : B*hB≤A*hA := by
  have H1 := mul_le_mul_of_nonneg_left hhi hB0
  have H2 := mul_le_mul_of_nonneg_right hAB ht
  have H3 := mul_le_mul_of_nonneg_left hlo hA0
  nlinarith only [H1,H2,H3]


theorem square_power_scale (n : ℕ) (hn : 2≤n) (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    a^n*(b/a)^2≤b^n := by
  let m := n-2
  have hm : n=m+2 := by omega
  rw [hm,pow_add,pow_add]
  have he : a^m*a^2*(b/a)^2=a^m*b^2 := by field_simp [ha.ne']; ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hab _) (sq_nonneg _)

def expBranchA (n : ℕ) (l k : ℝ) : ℝ :=
  let b := 1-1/(n:ℝ)
  b^n*Real.exp (logA n (l/b) k)

def expBranchB (n : ℕ) (l k : ℝ) : ℝ :=
  let a := 1/(n:ℝ)
  a^n*Real.exp (logB n (l/a) k)

theorem lower_count_continuous_monotonicity (n : ℕ) (hn : 4≤n) (l p q : ℝ)
    (hl : 0≤l) (hL : l<1-1/(n:ℝ)) (hp : 1≤p) (hpq : p≤q)
    (hq : 2*q≤n) (hfeas : l<(n-q)/(n:ℝ)) :
    expBranchA n l p-expBranchB n l p ≤ expBranchA n l q-expBranchB n l q := by
  let a := 1/(n:ℝ)
  let b := 1-a
  let u := l/b
  let v := l/a
  let β := b/a
  let F := fun k => expBranchA n l k-expBranchB n l k
  have hn₀ : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ha : 0<a := one_div_pos.mpr hn₀
  have hab : a≤b := by
    have h : (4:ℝ)≤n := by exact_mod_cast hn
    unfold a b
    have h' : 1/(n:ℝ)≤1/4 := by exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h
    linarith
  have hb : 0<b := ha.trans_le hab
  have haN : (n:ℝ)*a=1 := by dsimp [a]; field_simp [hn₀.ne']
  have hu : 0≤u := div_nonneg hl hb.le
  have hv : 0≤v := div_nonneg hl ha.le
  have hu1 : u<1 := (div_lt_one hb).mpr hL
  have hlv : v < n-q := by
    apply (div_lt_iff₀ ha).mpr
    simpa [a,mul_one_div] using hfeas
  have hvu : v=β*u := by dsimp [v,β,u]; field_simp [ha.ne',hb.ne'] <;> ring
  have hP (k : ℝ) (hk : k∈Icc p q) :
      0<k ∧ 1≤n-k ∧ k≤n-k ∧ u<k ∧ v<n-k := by
    have h₀ : (4:ℝ)≤n := by exact_mod_cast hn
    refine ⟨by linarith [hk.1],by linarith [hk.2],by linarith [hk.2],
      by linarith [hk.1],by linarith [hk.2]⟩
  have H (k : ℝ) (hk : k∈Icc p q) :
      HasDerivAt F (expBranchA n l k*deriv (logA n u) k-
        expBranchB n l k*deriv (logB n v) k) k := by
    obtain ⟨k0,r1,kr,ku,kv⟩:=hP k hk
    have hr : k<n := by linarith
    have hA := logA_deriv n u k k0 hr hu ku
    have hB := logB_deriv n v k k0 hr hv kv
    rw [hA.deriv,hB.deriv]
    unfold F expBranchA expBranchB
    change HasDerivAt (fun z=>b^n*Real.exp (logA n u z)-a^n*Real.exp (logB n v z)) _ k
    convert ((hA.exp).const_mul (b^n)).sub ((hB.exp).const_mul (a^n)) using 1 <;> ring
  have hsign (k : ℝ) (hk : k∈Icc p q) :
      0≤expBranchA n l k*deriv (logA n u) k-expBranchB n l k*deriv (logB n v) k := by
    obtain ⟨k0,r1,kr,ku,kv⟩:=hP k hk
    have hr : k<n := by linarith
    have tr : 0<n-k := by linarith
    have htA := logA_derivative_lower n k u k0 hr hu ku
    have htB := logB_derivative_upper n k v k0 hr hv kv
    let E := ((u/k)^2-(u/(n-k))^2)/2
    have hEq : ((v/k)^2-(v/(n-k))^2)/2=β^2*E := by
      rw [hvu,square_scaling u β k (n-k) k0.ne' tr.ne']
      unfold E; ring
    rw [hEq] at htB
    have hE : 0≤E := by
      dsimp [E]
      have H := div_le_div_of_nonneg_left hu k0 kr
      have H' : 0≤u/(n-k)+u/k := add_nonneg (div_nonneg hu tr.le) (div_nonneg hu k0.le)
      nlinarith only [mul_nonneg (sub_nonneg.mpr H) H']
    have hlFeas : l<(n-k)*a := by
      have H := (div_lt_iff₀ ha).mp kv
      simpa [v,mul_comm] using H
    have hlog := normalized_logs_order a k (n-k) l ha hb (hp.trans hk.1) r1
      (by rw [show k+(n-k)=(n:ℝ) by ring]; exact haN) hl hlFeas
    rw [show k+(n-k)=(n:ℝ) by ring] at hlog
    have hB_le_A : expBranchB n l k*β^2≤expBranchA n l k := by
      have hB2 := square_power_scale n (by omega) a b ha hab
      have he := Real.exp_le_exp.mpr hlog
      calc
        _ = (a^n*β^2)*Real.exp (logB n v k) := by unfold expBranchB; change (a^n*Real.exp (logB n v k))*β^2=_; ring
        _ ≤ b^n*Real.exp (logA n u k) := mul_le_mul hB2 he (Real.exp_pos _).le (pow_nonneg hb.le _)
        _ = _ := rfl
    have hA₀ : 0≤expBranchA n l k := by unfold expBranchA; change 0≤b^n*_; positivity
    have hB₀ : 0≤expBranchB n l k := by unfold expBranchB; change 0≤a^n*_; positivity
    exact sub_nonneg.mpr (weighted_derivative_compare _ _ _ _ _ _ hA₀ hB₀ hE hB_le_A htA htB)
  have hm : MonotoneOn F (Icc p q) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun k hk=>(H k hk).continuousAt.continuousWithinAt
    · exact fun k hk=>(H k (interior_subset hk)).differentiableAt.differentiableWithinAt
    · intro k hk
      rw [(H k (interior_subset hk)).deriv]
      exact hsign k (interior_subset hk)
  exact hm (show p∈Icc p q from ⟨le_rfl,hpq⟩) (show q∈Icc p q from ⟨hpq,le_rfl⟩) hpq

#print axioms normalized_logs_order
#print axioms lower_count_continuous_monotonicity
end
end EvenTVBalance
