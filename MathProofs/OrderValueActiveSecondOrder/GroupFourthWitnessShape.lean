import MathProofs.OrderValueSureSymmetry.InfiniteGroupWitness
import MathProofs.OrderValueSureSymmetry.GroupFourthActual
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 0

/-- Realizability of the exact rank-sum identities at arbitrary finite horizons. -/
theorem heterogeneous_group_exact_shape (m z aN:ℕ)(hz:4≤z)(zm:z≤m)(alt:aN<m)
    (e:ℝ)(ep:0<e)(eL:e≤1/2):
    ∃ (X:Law 2)(B:NNReal)(c:Fin (m+2)→NNReal),
      let x:Fin (m+2):=⟨0,by omega⟩
      let b:Fin (m+2):=⟨1,by omega⟩
      let U:=((univ:Finset (Fin (m+2))).erase x).erase b
      let P (i:Fin (m+2)):Prop:=i.val<aN+2
      let G:=oneRandomStages (stop X) c x
      let q:=1-e
      X=spike e ep (by linarith) ∧ (B:ℝ)=1+q ∧
      (∀ i∈U,(c i:ℝ)=if P i then 1+1/(z:ℝ) else 1) ∧
      c b=B ∧ (∀ i, i≠x→c i≤B) ∧
      0<revealedOrder G ∧ (activeSet (stop X) B c U).card=m ∧
      U.card=m ∧ groupCount P U=aN ∧
      (((m:ℝ)+1)*((m:ℝ)+2)*(revealedOrder G-hiddenOrder G)=
        ∑ j∈range m,subsetAvg U (j+1) (groupGap q (1/(z:ℝ)) (j+1) P)) ∧
      (((m:ℝ)+1)*((m:ℝ)+2)*(revealedOrder G-(1+q+1+q*(1+q))/2)=
        ∑ j∈range m,subsetAvg U (j+1) (fun T=>(((j:ℝ)+2)*q*(1/(z:ℝ))*(groupCount P T:ℝ))/((groupCount P T:ℝ)+1))):=by
  have am:aN≤m:=alt.le
  have zp:0<z:=by omega
  have zR:4≤(z:ℝ):=by exact_mod_cast hz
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
  have invLarge:2≤1/e:=by
    apply (le_div_iff₀ ep).mpr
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
  have HB:stop X (1+q)=1+q*(1+q):=by rw [stage] <;> linarith
  have small:2*(1+1/(z:ℝ))≤2+q:=by
    have I:1/(z:ℝ)≤1/4:=by apply (div_le_iff₀ (by positivity)).mpr;linarith
    dsimp [q];linarith
  have EST:=group_actual_exact_payoffs_at q q0 q1 z zp (by rw [UC];exact zm) P a rfl M (by rw [cb];rfl)
      (finite_stage_shape X) hc H0 H1 HA HB small
  obtain ⟨EG,ER⟩:=EST
  rw [UC] at EG ER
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
  refine ⟨X,B,c,rfl,rfl,?_,cb,fun i _=>up i,?_,?_,UC,hiCount,?_,?_⟩
  · intro i hi
    rw [hc i hi]
    split <;> rfl
  · rw [←Rval];exact Rpos
  · change (activeSet (stop X) B c U).card=m
    rw [active,UC]
  · rw [←Rval,←Hval]
    exact EG
  · rw [←Rval]
    exact ER

#print axioms heterogeneous_group_exact_shape
end
end HeterogeneousSure
end OrderValue
