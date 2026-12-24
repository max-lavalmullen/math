import MathProofs.OrderValueSureSymmetry.HeterogeneousGroupBound
import MathProofs.OrderValueSureSymmetry.SymmetryWitnessNumbers
import MathProofs.OrderValueHeterogeneousSure.RepeatedActual
import Mathlib.Order.Interval.Finset.Fin
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 0

/-- Extends the repeated-family comparison to every fourth-power horizon. -/
theorem repeated_family_second_order (k:ℕ)(hk:20≤k) {n:ℕ}(X:Law n)(a b:ℝ)(ha:0≤a)(hab:a≤b):
    (1-(2/5-2/(5*(k:ℝ)^2))/(k:ℝ)^4)*revealedFamily X a b (k^4)≤
      hiddenFamily X a b (k^4):=by
  let m:=k^4
  have kR:20≤(k:ℝ):=by exact_mod_cast hk
  have kP:0<(k:ℝ):=by linarith
  have m4:4≤m:=by dsimp [m]; have h:=Nat.pow_le_pow_left hk 4;omega
  obtain ⟨j,hj,hmax⟩:=Finset.exists_max_image (range (m+1)) (loss m) (by simp)
  have jm:j≤m:=by have J:=mem_range.mp hj;omega
  have maxJ:∀ i≤m,loss m i≤loss m j:=fun i hi=>hmax i (mem_range.mpr (by omega))
  have L:=family_bound m j jm maxJ X a b ha hab
  have Z:4≤(k:ℝ)^2:=by nlinarith only [sq_nonneg ((k:ℝ)-20),kR]
  have K:=repeated_scaled_second_order m j m4 jm ((k:ℝ)^2) Z (by dsimp [m];push_cast;ring)
  dsimp [m] at K
  push_cast at K
  have bound:loss m j≤(2/5-2/(5*(k:ℝ)^2))/(k:ℝ)^4:=by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [K]
  have R:=revealed_family_nonneg X a b m (ha.trans hab)
  have Q:=mul_le_mul_of_nonneg_right (sub_le_sub_left bound 1) R
  exact Q.trans L

/-- A useful transport wrapper: the highest sure amount is specified by
its value, while the actual recurrences retain their original projections. -/
theorem group_actual_estimates_at {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{U:Finset α}{B:ℝ}
    (q:ℝ)(q0:0≤q)(q1:q≤1)
    (z:ℕ)(hz:0<z)(hm:z≤U.card)
    (p:α→Prop)[DecidablePred p]
    (a:NNReal)(ha:(a:ℝ)=1+1/(z:ℝ))
    (M:Recurrences F c B U)(hB0:B=1+q)(hF:StageShape F)
    (hc:∀ i∈U,c i=if p i then a else 1)
    (h0:F 0=1)(h1:F 1=1+q)(hA:F a=1+q+q/(z:ℝ))
    (hB:F (1+q)≤1+q*(1+q))(small:2*(1+1/(z:ℝ))≤2+q):
    ((U.card:ℝ)+1)*((U.card:ℝ)+2)*(M.RB U-M.HB U)≥
      q*((U.card:ℝ)-((z:ℝ)-1)/2-
        2*((U.card:ℝ)+1)/((groupCount p U:ℝ)+1)-
        (groupCount (fun i=>¬p i) U:ℝ)/((groupCount p U:ℝ)+1))-
        (groupCount p U:ℝ)/(z:ℝ) ∧
      M.RB U≤5/2+1/(2*(z:ℝ)):=by
  subst B
  exact group_actual_estimates q q0 q1 z hz hm p a ha M hF hc h0 h1 hA hB small

/-- Actual finite-law lower panels, not relaxed stages. The total panel
has k^4+2 distinct labels. -/
theorem infinite_heterogeneous_witness (k:ℕ)(hk:20≤k):
    ∃ (X:Law 2)(B:NNReal)(c:Fin (k^4+2)→NNReal),
      let x:Fin (k^4+2):=⟨0,by omega⟩
      let b:Fin (k^4+2):=⟨1,by omega⟩
      let G:=oneRandomStages (stop X) c x
      c b=B ∧ (∀ i, i≠x→c i≤B) ∧
      0<revealedOrder G ∧
      (activeSet (stop X) B c (((univ:Finset (Fin (k^4+2))).erase x).erase b)).card=k^4 ∧
      2/5-2/(5*(k:ℝ)^2)<(k:ℝ)^4*(1-hiddenOrder G/revealedOrder G):=by
  let m:=k^4
  let z:=k^2
  let aN:=k^3
  have kR:20≤(k:ℝ):=by exact_mod_cast hk
  have kp:0<(k:ℝ):=by linarith
  have k1:1≤k:=by omega
  have k1R:1≤(k:ℝ):=by exact_mod_cast k1
  have zm:z≤m:=by dsimp [z,m];exact Nat.pow_le_pow_right k1 (by decide)
  have alt:aN<m:=by dsimp [aN,m];exact Nat.pow_lt_pow_right (by omega : 1<k) (by decide)
  have am:aN≤m:=alt.le
  have zp:0<z:=by dsimp [z];positivity
  have zR:4≤(z:ℝ):=by dsimp [z];push_cast;nlinarith only [sq_nonneg ((k:ℝ)-20),kR]
  let e:ℝ:=1/(k:ℝ)^6
  have ep:0<e:=by positivity
  have eL:e≤1/2:=by
    dsimp [e]
    apply (div_le_iff₀ (by positivity)).mpr
    have H:=pow_le_pow_left₀ (by norm_num : 0≤(20:ℝ)) kR 6
    norm_num at H
    linarith
  let q:ℝ:=1-e
  have q0:0≤q:=by dsimp [q];linarith
  have q1:q≤1:=by dsimp [q];linarith
  let B:NNReal:=⟨1+q,by positivity⟩
  let a:NNReal:=⟨1+1/(z:ℝ),by positivity⟩
  have aB:a≤B:=by
    change 1+1/(z:ℝ)≤1+q
    have I:1/(z:ℝ)≤1/4:=by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    dsimp [q];linarith
  have B1:1≤B:=by change (1:ℝ)≤1+q;linarith
  let X:Law 2:=spike e ep (by linarith)
  have invE:1/e=(k:ℝ)^6:=by dsimp [e];field_simp
  have invLarge:2≤1/e:=by
    rw [invE]
    have H:=pow_le_pow_left₀ (by norm_num : 0≤(20:ℝ)) kR 6
    norm_num at H
    linarith
  have stage(t:ℝ)(t0:0≤t)(t2:t≤2):stop X t=1+q*t:=by
    unfold X q
    exact spike_stop e ep (by linarith) t t0 (t2.trans invLarge)
  have a2:(a:ℝ)≤2:=by
    change 1+1/(z:ℝ)≤2
    have I:1/(z:ℝ)≤1:= (div_le_one (by positivity)).mpr (by linarith)
    linarith
  let x:Fin (m+2):=⟨0,by omega⟩
  let b:Fin (m+2):=⟨1,by omega⟩
  let t:Fin (m+2):=⟨aN+2,by omega⟩ -- use endpoint only if aN<m
  let P (i:Fin (m+2)):Prop:=i.val<aN+2
  let c (i:Fin (m+2)):NNReal:=if i=b then B else if P i then a else 1
  let U:=((univ:Finset (Fin (m+2))).erase x).erase b
  let G:=oneRandomStages (stop X) c x
  have bx:b≠x:=by intro H;have V:=congrArg Fin.val H;change (1:ℕ)=0 at V;omega
  have xu:x∉U:=by simp [U]
  have bu:b∉U:=by simp [U]
  have cb:c b=B:=by simp [c]
  have hc:∀ i∈U,c i=if P i then a else 1:=by intro i hi;simp [c,(mem_erase.mp hi).1]
  have up:∀ i,c i≤B:=by
    intro i
    unfold c
    split
    · rfl
    · split
      · exact aB
      · exact B1
  have UC:U.card=m:=by
    unfold U
    rw [card_erase_of_mem (by simp [bx]),card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin]
    omega
  have hiCount:groupCount P U=aN:=by
    unfold groupCount
    have hset:U.filter P=((Iio t).erase x).erase b:=by
      ext i
      simp only [U,mem_filter,mem_erase,mem_univ,and_true,mem_Iio]
      change (i≠b ∧ i≠x) ∧ i.val<aN+2 ↔ i≠b ∧ i≠x ∧ i<t
      change (i≠b ∧ i≠x) ∧ i.val<aN+2 ↔ i≠b ∧ i≠x ∧ i.val<aN+2
      tauto
    have xT:x∈Iio t:=by rw [mem_Iio];change 0<aN+2;omega
    have bT:b∈(Iio t).erase x:=mem_erase.mpr ⟨bx,by rw [mem_Iio];change 1<aN+2;omega⟩
    rw [hset,card_erase_of_mem bT,card_erase_of_mem xT,Fin.card_Iio]
    change aN+2-1-1=aN
    omega
  have loCount:groupCount (fun i=>¬P i) U=m-aN:=by
    have H:=groupCount_add P U
    rw [hiCount,UC] at H
    omega
  let M:=actualRecurrences (stop X) (finite_stage_shape X) c x b bx U xu bu (fun i hi=>by rw [cb];exact_mod_cast up i)
  have H0:stop X 0=1:=by rw [stage] <;> norm_num
  have H1:stop X 1=1+q:=by rw [stage] <;> norm_num
  have HA:stop X a=1+q+q/(z:ℝ):=by rw [stage _ (NNReal.coe_nonneg _) a2];change 1+q*(1+1/(z:ℝ))=_;ring
  have HB:stop X (1+q)≤1+q*(1+q):=by rw [stage] <;> linarith
  have small:2*(1+1/(z:ℝ))≤2+q:=by
    have I:1/(z:ℝ)≤1/4:=by apply (div_le_iff₀ (by positivity)).mpr;linarith
    dsimp [q];linarith
  have EST:=group_actual_estimates_at q q0 q1 z zp (by rw [UC];exact zm) P a rfl M (by rw [cb];rfl)
      (finite_stage_shape X) hc H0 H1 HA HB small
  rw [UC,hiCount,loCount] at EST
  have loCast:((m-aN:ℕ):ℝ)=(k:ℝ)^4-(k:ℝ)^3:=by rw [Nat.cast_sub am];dsimp [m,aN];push_cast;rfl
  have Rpos:0<M.RB U:=by
    have step:∀ S⊆U,B≤M.RB S:=by
      intro S
      induction S using Finset.strongInductionOn with
      | _ S ih =>
        intro hs
        have E:=M.rb_rec S hs
        have R:=r_ge M S hs
        have cbR:(c b:ℝ)=B:=congrArg (fun v:NNReal=>(v:ℝ)) cb
        have Ec:((S.card:ℝ)+2)*M.RB S=stop X B+M.R S+∑ i∈S,M.RB (S.erase i):=
          E.trans (congrArg (fun v:ℝ=>stop X v+M.R S+∑ i∈S,M.RB (S.erase i)) cbR)
        have Rc:(B:ℝ)≤M.R S:=cbR.symm.le.trans R
        have Q:((S.card:ℝ))*(B:ℝ)≤∑ i∈S,M.RB (S.erase i):=by
          calc
            _=∑ i∈S,(B:ℝ):=by simp
            _≤_:=by
              apply sum_le_sum
              intro i hi
              exact ih _ (erase_ssubset hi) ((erase_subset i S).trans hs)
        have Bt:(B:ℝ)≤stop X B:=(finite_stage_shape X).lower _
        have coeff:0<(S.card:ℝ)+2:=by positivity
        apply (mul_le_mul_left coeff).mp
        linarith only [Ec,Rc,Q,Bt]
    exact lt_of_lt_of_le (by change 0<1+q;positivity) (step U Subset.rfl)
  have N:=group_numeric_lower (k:ℝ) kR
  have D:=EST.1
  have R:=EST.2
  rw [loCast] at D
  dsimp [m,aN,z,q,e] at D R
  push_cast at D R
  have DL:=N.trans D
  have strict:=group_numeric_retention (k:ℝ) (M.RB U) (M.HB U) kR Rpos DL R
  have full:insert b (insert x U)=univ:=by ext i;simp [U];tauto
  have Hval:M.HB U=hiddenOrder G:=by
    change hidSet G (insert b (insert x U))=hiddenOrder G
    rw [full]
    simp [hiddenOrder,hidSet]
  have Rval:M.RB U=revealedOrder G:=by
    change revTest G id (insert b (insert x U))=revealedOrder G
    rw [full]
    simp [revealedOrder,revTest]
  have active:activeSet (stop X) B c U=U:=by
    ext i
    rw [active_mem]
    constructor
    · exact And.left
    · intro hi
      refine ⟨hi,?_⟩
      rw [hc i hi]
      split
      · rw [HA]
        change 1+q≤1+q+q/(z:ℝ)
        exact le_add_of_nonneg_right (by positivity)
      · change (1+q:ℝ)≤stop X 1
        rw [H1]
  refine ⟨X,B,c,cb,fun i _=>up i,?_,?_,?_⟩
  · rw [←Rval];exact Rpos
  · change (activeSet (stop X) B c U).card=m
    rw [active,UC]
  · rw [←Rval,←Hval];exact strict

#print axioms repeated_family_second_order
#print axioms infinite_heterogeneous_witness
end
end HeterogeneousSure
end OrderValue
