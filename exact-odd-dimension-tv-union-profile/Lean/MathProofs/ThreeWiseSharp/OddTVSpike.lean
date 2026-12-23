import MathProofs.ThreeWiseSharp.OddTVThree

namespace OddTVBranch
open scoped BigOperators
open Finset Set
open EvenTVBalance
open MathProofs.CorrelationGapAlmostIndependent
open MathProofs.CorrelationGapFinite (expect hit)
noncomputable section

def nearRadius (m : ℕ) : ℝ := (base m/2)^m

theorem near_radius_le (m : ℕ) (hm : 0<m) : nearRadius m≤base m/2 := by
  have h := (base_lt_one m hm).le
  have h0 : 0≤base m/2 := div_nonneg (base_nonneg m) (by norm_num)
  have h1 : base m/2≤1 := by linarith
  have hE : m=m-1+1 := by omega
  have H : (base m/2)^(m-1)≤1 := pow_le_one₀ h0 h1
  unfold nearRadius
  have E := congrArg (fun n : ℕ => (base m/2)^n) hE
  change (base m/2)^m=(base m/2)^(m-1+1) at E
  rw [E,pow_succ]
  simpa using mul_le_mul_of_nonneg_right H h0

theorem indicator_right_negative (m j : ℕ) (hm : 2≤m) (hj0 : 0<j) (hj : j<m)
    (l : ℝ) (hl : 0≤l) (hL : l<nearRadius m) :
    indicator (base m) l (low m j l) (j-1) (m-j) (right m l)<0 := by
  let a := base m
  let c := a/2
  let v := low m j l
  have ha : 0<a := base_pos m
  have ha1 : a<1 := base_lt_one m (by omega)
  have hc : 0<c := by dsimp [c]; linarith
  have hc1 : c<1 := by dsimp [c]; linarith
  have hlc : l<c := hL.trans_le (near_radius_le m (by omega))
  have hhalf : l<1/2 := by dsimp [c] at hlc; linarith
  have hr : (1:ℝ)≤((m-j:ℕ):ℝ) := by exact_mod_cast (show 1≤m-j by omega)
  have Hv : c≤v := by
    have HD : l/((m-j:ℕ):ℝ)≤l := div_le_self hl hr
    change a/2 ≤ a-l/((m-j:ℕ):ℝ)
    change l<a/2 at hlc
    linarith only [HD,hlc]
  have hv0 : 0≤v := hc.le.trans Hv
  have hv1 : v<1 := by
    have hvle : v≤a := sub_le_self _ (div_nonneg hl (by linarith))
    linarith
  have haod : c≤a/(1-a) := by
    apply (le_div_iff₀ (sub_pos.mpr ha1)).mpr
    dsimp [c]
    nlinarith only [sq_nonneg a,ha.le]
  have hvod : c≤v/(1-v) := by
    apply (le_div_iff₀ (sub_pos.mpr hv1)).mpr
    nlinarith only [Hv,mul_nonneg hc.le hv0]
  have hpow : c^(m-1)≤(a/(1-a))^(j-1)*(v/(1-v))^(m-j) := by
    have E : j-1+(m-j)=m-1 := by omega
    rw [←E,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hc.le haod _) (pow_le_pow_left₀ hc.le hvod _)
      (pow_nonneg hc.le _) (pow_nonneg (div_nonneg ha.le (sub_pos.mpr ha1).le) _)
  have hu : l/(1-l)≤2*l := by
    apply (div_le_iff₀ (show 0<1-l by linarith)).mpr
    nlinarith only [mul_nonneg hl (show 0≤1-2*l by linarith)]
  have hsmall : 2*l<c^(m-1) := by
    have HE : m=m-1+1 := by omega
    have H := mul_lt_mul_of_pos_left hL (show (0:ℝ)<2 by norm_num)
    change 2*l<2*c^m at H
    have E : c^m=c^(m-1)*c := by conv_lhs => rw [HE,pow_succ]
    rw [E] at H
    exact H.trans_le (by
      have P := mul_nonneg (pow_nonneg hc.le (m-1)) (show 0≤1-2*c by dsimp [c]; linarith)
      nlinarith only [P])
  have hm0 : ((j-1+1:ℕ):ℝ)≠0 := by positivity
  have hs : middle a l (j-1) (a+l)=a := by unfold middle; simp
  change (a+l-middle a l (j-1) (a+l))/(1-(a+l-middle a l (j-1) (a+l))) -
      (middle a l (j-1) (a+l)/(1-middle a l (j-1) (a+l)))^(j-1)*(v/(1-v))^(m-j)<0
  rw [hs,add_sub_cancel_left]
  exact sub_neg.mpr ((hu.trans_lt hsmall).trans_le hpow)

theorem at_right_is_branch_min (m j : ℕ) (hm : 2≤m) (hj : j<m)
    (l : ℝ) (hl : 0≤l) (hL : l<nearRadius m)
    (hF : l≤((m-j:ℕ):ℝ)*base m) (t u v : ℝ) (T : Feasible m j l t u v) :
    candidate m j l (right m l)≤levelScore m j t u v := by
  obtain ⟨w,hw,_,hRule,hMin⟩ := branch_certificate m j hj l hl hF
  by_cases e : j=0
  · rcases hRule with H|H
    · simpa only [candidate,H.2] using hMin t u v T
    · exact False.elim ((Nat.ne_of_gt H.1) e)
  · have hJ : 0<j := Nat.pos_of_ne_zero e
    have hi : right m l∈Icc (left m j l) (right m l) := ⟨window_nonempty m j l hl,le_rfl⟩
    have V := window_to_feasible m j hj l _ hl hF hi
    have U := window_to_feasible m j hj l _ hl hF hw
    have hA := base_pos m
    have hAl := base_lt_one m (by omega)
    have hmid (p : ℝ) : middle (base m) l (j-1) p=high m j l p := by
      simp [middle,high,e,show j-1+1=j by omega]
    have hmidHi : high m j l (right m l)=base m := by
      rw [←hmid]
      simp [middle,right]
    have hRight := indicator_right_negative m j hm hJ hj l hl hL
    have hnot : ¬0 ≤ indicator (base m) l (low m j l) (j-1) (m-j) w := by
      rcases lt_or_eq_of_le hw.2 with H|H
      · have h : middle (base m) l (j-1) w<1 := by
          rw [hmid]
          have U' : w<1 := H.trans_le V.wone
          exact U.uw.trans_lt U'
        have L : w-middle (base m) l (j-1) w<1 := by
          rw [hmid]
          linarith only [U.wone,U.ua,hA]
        have R : right m l-middle (base m) l (j-1) (right m l)<1 := by
          rw [hmid,hmidHi]
          linarith only [V.wone,hA]
        have D := branch_sign_strict (base m) l (low m j l) (j-1) (m-j) w (right m l)
          H V.vzero (V.va.trans_lt hAl) (by rw [hmid,hmidHi]; exact hA.le) h L R
        change indicator (base m) l (low m j l) (j-1) (m-j) w <
          indicator (base m) l (low m j l) (j-1) (m-j) (right m l) at D
        exact not_le.mpr (D.trans hRight)
      · rw [H]; exact not_le.mpr hRight
    have E : w=right m l := by
      rcases hRule with H|⟨_,H⟩
      · exact False.elim (e H.1)
      · rcases H with H|H|H
        · exact False.elim (hnot (H.1.symm ▸ H.2))
        · exact H.1
        · exact False.elim (hnot (by rw [H.1]))
    simpa only [candidate,E] using hMin t u v T

theorem homogeneous_best_at_right (m j : ℕ) (hm : m=2 ∨ 4≤m) (hj : j<m)
    (l : ℝ) (hl : 0≤l) (hF : l≤((m-j:ℕ):ℝ)*base m) :
    candidate m 0 l (right m l)≤candidate m j l (right m l) := by
  let w := right m l
  let u := high m j l w
  let v := low m j l
  have hw : w∈Icc (left m j l) (right m l) := ⟨window_nonempty m j l hl,le_rfl⟩
  have F := window_to_feasible m j hj l w hl hF hw
  obtain ⟨x,hx,hs,_,hx0,_,hE⟩ := odd_level_attained m j l w u v F
  let y := residual m 0 x
  let b := low m 0 l
  have S : (∑ i,y i)=(m:ℝ)*b := by
    have HM : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
    have G := residual_sum m 0 x
    change (∑ i,y i)=(∑ i,x i)-x 0 at G
    rw [hs,hx0] at G
    have K : (m:ℝ)*(l/(m:ℝ))=l := by rw [mul_comm,div_mul_cancel₀ _ HM.ne']
    have A : ((m:ℝ)+1)*base m=1 := by simpa using sum_base m
    dsimp [b,low,w,right] at G ⊢
    nlinarith only [G,K,A]
  have hscore : fullScore univ (fun _ : Fin m=>b)≤fullScore univ y := by
    rcases hm with h|h
    · subst m
      have E (f : Fin 2→ℝ) : fullScore univ f=∑ i,f i := by
        unfold fullScore
        rw [Fin.prod_univ_two,Fin.prod_univ_two,Fin.sum_univ_two]
        ring
      rw [E,E,S]
      simp
    · have H : (∑ i,y i)≤1 := by
        unfold y
        rw [residual_sum,hs]
        linarith only [(hx 0).1]
      have J := group_average_score (I:=Fin m) (by simpa using h) univ b y
        (fun i=>hx _) H (by simpa using S)
      have E : constantOn (Finset.univ : Finset (Fin m)) b y=(fun _=>b) := by
        funext i
        unfold constantOn
        rw [if_pos (Finset.mem_univ i)]
      rw [E] at J
      exact J
  have hG : candidate m 0 l w=w+(1-w)*fullScore univ (fun _ : Fin m=>b) := by
    unfold candidate levelScore fullScore
    simp [b,prod_const]
  change candidate m 0 l w≤levelScore m j w u v
  rw [hG,←hE,oddScore,hx0]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hscore (sub_nonneg.mpr F.wone)) _

theorem near_zero_spike_profile (m : ℕ) (hm : 2≤m) (ho : Odd (m+1))
    (l : ℝ) (hl : 0≤l) (hL : l<nearRadius m) :
    (∀ x : Fin (m+1)→ℝ, (∀ i,0≤x i ∧ x i≤1) → (∑ i,x i)=1 →
      halfVariation (m+1) x=l →
      ∃ q : Law (Fin (m+1)), IsAlmostIndependent x q ∧
        candidate m 0 l (right m l)≤expect q (hit univ)) ∧
    ∃ x : Fin (m+1)→ℝ, (∀ i,0≤x i ∧ x i≤1) ∧ (∑ i,x i)=1 ∧ halfVariation (m+1) x=l ∧
      x 0=right m l ∧ (∀ i : Fin m,x i.succ=low m 0 l) ∧
      (∃ q : Law (Fin (m+1)), IsAlmostIndependent x q ∧ expect q (hit univ)=candidate m 0 l (right m l)) ∧
      ∀ q : Law (Fin (m+1)), IsAlmostIndependent x q → expect q (hit univ)≤candidate m 0 l (right m l) := by
  have hm' : m=2 ∨ 4≤m := by
    obtain ⟨r,hr⟩ := ho
    omega
  have hMax : l≤(m:ℝ)*base m := by
    have H := hL.le.trans (near_radius_le m (by omega))
    have HM : (1:ℝ)≤m := by exact_mod_cast (show 1≤m by omega)
    nlinarith only [H,mul_nonneg (sub_nonneg.mpr HM) (base_nonneg m),base_nonneg m]
  constructor
  · intro x hx hs hv
    obtain ⟨k,_,hk⟩ := exists_max_image (univ : Finset (Fin (m+1))) x univ_nonempty
    have hk' : ∀ i,x i≤x k := fun i=>hk i (mem_univ i)
    obtain ⟨j,t,u,v,hj,F,J⟩ := level_lower_strict_count m hm' x hx hs k hk' l hv
    have ⟨h1,h2⟩ := mem_filter.mp hj
    have R := at_right_is_branch_min m j hm (mem_range.mp h1) l hl hL h2 t u v F
    have S := homogeneous_best_at_right m j hm' (mem_range.mp h1) l hl h2
    obtain ⟨q,hq,hE,_⟩ := odd_best_union_score m (by omega) ho x hx hs.le k hk'
    exact ⟨q,hq,((S.trans R).trans J).trans_eq hE.symm⟩
  · let w := right m l
    let b := low m 0 l
    let x : Fin (m+1)→ℝ := Fin.cases w (fun _=>b)
    have hw : w∈Icc (left m 0 l) (right m l) := ⟨window_nonempty m 0 l hl,le_rfl⟩
    have F := window_to_feasible m 0 (by omega) l w hl (by simpa using hMax) hw
    have hx : ∀ i,0≤x i ∧ x i≤1 := Fin.cases
      ⟨(base_nonneg m).trans F.wa,F.wone⟩
      (fun _=>⟨F.vzero,(F.va.trans F.wa).trans F.wone⟩)
    have hM : ∀ i,x i≤x 0 := Fin.cases le_rfl (fun _=>F.va.trans F.wa)
    have A : ((m:ℝ)+1)*base m=1 := by simpa using sum_base m
    have FN := F.lowerMass
    change ((m-0:ℕ):ℝ)*(base m-b)=l at FN
    simp only [Nat.sub_zero] at FN
    have hs : (∑ i,x i)=1 := by
      rw [Fin.sum_univ_succ]
      change w+(∑ _i : Fin m,b)=1
      simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      have E : w=base m+l := rfl
      nlinarith only [A,FN,E]
    have HV : halfVariation (m+1) x=l := by
      unfold halfVariation
      rw [Fin.sum_univ_succ]
      change (|w-base m|+(∑ _i : Fin m,|b-base m|))/2=l
      rw [abs_of_nonneg (sub_nonneg.mpr F.wa)]
      simp only [abs_of_nonpos (sub_nonpos.mpr (show b≤base m from F.va)),
        neg_sub,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      have E : w=base m+l := rfl
      linarith only [FN,E]
    obtain ⟨q,hq,hE,hall⟩ := odd_best_union_score m (by omega) ho x hx hs.le 0 hM
    have heq : oddScore m 0 x=candidate m 0 l w := by
      unfold oddScore candidate levelScore
      have R : residual m 0 x=(fun _=>b) := rfl
      rw [R]
      change w+(1-w)*fullScore univ (fun _ : Fin m=>b)=_
      unfold fullScore
      simp [b,prod_const]
    have E := hE.trans heq
    exact ⟨x,hx,hs,HV,rfl,fun _=>rfl,⟨q,hq,E⟩,fun p hp=>(hall p hp).trans_eq E⟩

theorem spike_slope (m : ℕ) (hm : 0<m) :
    HasDerivAt (fun l=>candidate m 0 l (right m l)) (-(base m)^(m-1)) 0 := by
  let a := base m
  have hM : (0:ℝ)<m := by exact_mod_cast hm
  have hA : ((m:ℝ)+1)*a=1 := by simpa [a] using sum_base m
  have hU (l : ℝ) : (1-(a+l))/(m:ℝ)=a-l/(m:ℝ) := by
    apply (div_eq_iff hM.ne').mpr
    have H := div_mul_cancel₀ l hM.ne'
    nlinarith only [hA,H]
  have he : (fun l=>candidate m 0 l (right m l))=
      fun l=>ParityBalance.oddHit m 1 (a+l) := by
    funext l
    unfold candidate levelScore right low ParityBalance.oddHit
    simp only [pow_zero,one_mul,Nat.sub_zero]
    rw [hU l]
  have hh := (ParityBalance.hasDerivAt_oddHit m hm 1 (a+0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_add a)
  have U0 : (1-a)/(m:ℝ)=a := by simpa only [add_zero,zero_div,sub_zero] using hU 0
  have E : ParityBalance.oddSlope m 1 (a+0)= -a^(m-1) := by
    unfold ParityBalance.oddSlope
    rw [add_zero,U0]
    ring
  rw [he]
  have K : (-(a^(m-1)))*1= -(a^(m-1)) := by ring
  rw [E,K] at hh
  exact hh

#print axioms indicator_right_negative
#print axioms at_right_is_branch_min
#print axioms near_zero_spike_profile
#print axioms spike_slope
end
end OddTVBranch
