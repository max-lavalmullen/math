import MathProofs.DecisionDispatchResidualLimits
import MathProofs.DecisionDispatchFourthBound
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
def feedbackR (q:ℝ) (n:ℕ):ℝ:=(1-q)/((n:ℝ)-1)
def feedbackD (q:ℝ) (n:ℕ):ℝ:=q-feedbackR q n
theorem feedback_r_zero (q:ℝ):Tendsto (feedbackR q) atTop (𝓝 0):=by
  have A:Tendsto (fun n:ℕ=>(n:ℝ)-1) atTop atTop:=
    (by simpa [sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-1:ℝ) (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop)))
  have B:=tendsto_inv_atTop_zero.comp A
  simpa [feedbackR,div_eq_mul_inv] using B.const_mul (1-q)
theorem feedback_d_limit (q:ℝ):Tendsto (feedbackD q) atTop (𝓝 q):=by
  simpa [feedbackD] using (tendsto_const_nhds (x:=q)).sub (feedback_r_zero q)
theorem feedback_mass_eventual (q:ℝ) (hq:0<q) (hu:q<1):
    ∀ᶠ n:ℕ in atTop,0<feedbackR q n ∧ 0<feedbackD q n ∧
      feedbackD q n+(n:ℝ)*feedbackR q n=1:=by
  have D:=(tendsto_const_nhds (x:=(0:ℝ))).eventually_lt (feedback_d_limit q) hq
  filter_upwards [D,eventually_gt_atTop (1:ℕ)] with n hd hn
  have N:(1:ℝ)<(n:ℝ):=by exact_mod_cast hn
  refine ⟨div_pos (sub_pos.mpr hu) (sub_pos.mpr N),hd,?_⟩
  unfold feedbackD feedbackR
  field_simp [show (n:ℝ)-1≠0 by linarith]
  <;> ring
theorem feedback_nr_limit (q:ℝ) (hq:0<q) (hu:q<1):
    Tendsto (fun n:ℕ=>(n:ℝ)*feedbackR q n) atTop (𝓝 (1-q)):=by
  have T:=(tendsto_const_nhds (x:=(1:ℝ))).sub (feedback_d_limit q)
  apply T.congr'
  filter_upwards [feedback_mass_eventual q hq hu] with n h
  linarith [h.2.2]
theorem tail_excess_limit (θ q:ℝ) (ht:0<θ) (ht1:θ≤1) (hq:0<q) (hq1:q<1):
    Tendsto (fun n:ℕ=>sliceExcess n (feedbackR q n) (feedbackD q n) (tailNode θ n))
      atTop (𝓝 ((1-θ)*max ((1-q)*θ-q) 0)):=by
  have T:=tail_round_limit θ ht.le ht1
  have R:=feedback_nr_limit q hq hq1
  have D:=feedback_d_limit q
  have V:=(((tendsto_const_nhds (x:=(1:ℝ))).sub T).mul
    (((R.mul T).sub D).max (tendsto_const_nhds (x:=(0:ℝ)))))
  apply V.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have N:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  unfold sliceExcess tailNode
  have E:(n:ℝ)*feedbackR q n*(roundMagnitude n (θ*(n:ℝ))/(n:ℝ))=
      feedbackR q n*roundMagnitude n (θ*(n:ℝ)):=by field_simp <;> ring
  rw [E]
  field_simp
  <;> ring
theorem scaled_tail_lower_limit (θ q δ:ℝ) (ht:0<θ) (ht1:θ≤1) (hq:0<q) (hq1:q<1):
    Tendsto (fun n:ℕ=>(n:ℝ)^2*tailMass θ δ n*
      sliceExcess n (feedbackR q n) (feedbackD q n) (tailNode θ n)/2) atTop
      (𝓝 (((2-δ)/θ^4)*((1-θ)*max ((1-q)*θ-q) 0)/2)):=by
  have H:=tail_excess_limit θ q ht ht1 hq hq1
  have V:=((H.const_mul ((2-δ)/θ^4)).div_const 2)
  apply V.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have N:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  unfold tailMass
  field_simp [ht.ne',N]
  <;> ring
/-- Exact eventually feasible four/five-wise law with prescribed macroscopic
tail. Every sufficiently large integer dimension is covered. -/
theorem eventually_fourth_operational_lower (k:ℕ) (hk:4≤k) (hku:k≤5)
    (θ q δ:ℝ) (ht:0<θ) (ht1:θ≤1) (hq:0<q) (hq1:q<1) (hd:0<δ) (hd1:δ<1):
    ∀ᶠ n:ℕ in atTop,
      ∃ (ν:Fin 4×(Equiv.Perm (Fin n))×Bool→ℝ) (G:Fin 4×(Equiv.Perm (Fin n))×Bool→Fin n→Bool),
      (∀ w,0≤ν w)∧(∑ w,ν w=1)∧marginalUniform ν G k∧
      ∃ enc dec,
        (1+feedbackD q n+feedbackR q n+tailMass θ δ n*
          sliceExcess n (feedbackR q n) (feedbackD q n) (tailNode θ n))/2≤
        dispatchSuccess ν (fun _=>1/(n:ℝ)) (symmetricQuery (feedbackR q n) (feedbackD q n)) G enc dec:=by
  have H:=residual_eventually_positive θ δ ht ht1 hd hd1
  have E:=(tail_mass_zero θ δ ht).eventually_lt (tendsto_const_nhds (x:=(1:ℝ))) (by norm_num)
  filter_upwards [H,E,feedback_mass_eventual q hq hq1,eventually_ge_atTop (2:ℕ)] with n h he channel hn
  let a:=residualNode 0 n
  let b:=residualNode 1 n
  let c:=residualNode 2 n
  let t:=tailNode θ n
  let e:=tailMass θ δ n
  let m:=residualMean θ δ n
  let v:=residualSecond θ δ n
  let r:=feedbackR q n
  let d:=feedbackD q n
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have n2:2≤(n:ℝ):=by exact_mod_cast hn
  have ep:0≤e:=by dsimp [e,tailMass];exact div_nonneg (by linarith) (by positivity)
  have en:1-e≠0:=by change e<1 at he;linarith
  have el:e<1:=he
  obtain ⟨hab,hbc,ha,hb,hc⟩:=h
  change a^2/(n:ℝ)<b^2/(n:ℝ) at hab
  change b^2/(n:ℝ)<c^2/(n:ℝ) at hbc
  have mdef:(1-e)*m+e*(t^2/(n:ℝ))=1:=by
    change (1-e)*((1-e*t^2/(n:ℝ))/(1-e))+e*(t^2/(n:ℝ))=1
    field_simp [en]
    <;> ring
  have vdef:(1-e)*v+e*(t^2/(n:ℝ))^2=
      ((n:ℝ)^2+4*(Nat.choose n 2:ℝ))/(n:ℝ)^2:=by
    rw [fourth_normalized_moment n (by omega)]
    change (1-e)*((3-2/(n:ℝ)-e*(t^2/(n:ℝ))^2)/(1-e))+e*(t^2/(n:ℝ))^2=_
    field_simp [en,np.ne']
    <;> ring
  have Gs(x:ℝ)(hx:0≤x)(hxn:x≤(n:ℝ)):
      ∃ j:ℕ,j ≤ n ∧ residualNode x n = |(n:ℝ)-2*(j:ℝ)|:=by
    have Z:Real.sqrt ((n:ℝ)*x)≤(n:ℝ):=by
      nlinarith [Real.sq_sqrt (mul_nonneg np.le hx),Real.sqrt_nonneg ((n:ℝ)*x),mul_le_mul_of_nonneg_left hxn np.le]
    have U:=round_magnitude_bounds n _ (Real.sqrt_nonneg _) Z
    exact ⟨_,U.2.2.1,U.2.2.2⟩
  have Gt:∃ j:ℕ,j ≤ n ∧ t = |(n:ℝ)-2*(j:ℝ)|:=by
    have U:=round_magnitude_bounds n (θ*(n:ℝ)) (mul_nonneg ht.le np.le) (by nlinarith)
    exact ⟨_,U.2.2.1,U.2.2.2⟩
  let K:Fin 4→ℝ:=![a,b,c,t]
  have grid(i:Fin 4):∃ j:ℕ,j ≤ n ∧ K i = |(n:ℝ)-2*(j:ℝ)|:=by
    fin_cases i
    · exact Gs 0 (by norm_num) np.le
    · exact Gs 1 (by norm_num) (by linarith)
    · exact Gs 2 (by norm_num) n2
    · exact Gt
  have KB(i:Fin 4):0≤K i ∧ K i≤(n:ℝ):=by
    obtain ⟨j,hj,J⟩:=grid i
    rw [J];constructor
    · exact abs_nonneg _
    · rw [abs_le]
      have A:(j:ℝ)≤(n:ℝ):=by exact_mod_cast hj
      constructor <;> linarith
  obtain ⟨p,pn,ps,pe,p2,p4⟩:=four_atom_residual_law (n:ℝ) a b c t e m v _ np ep el hab hbc mdef vdef ha.le hb.le hc.le
  have G(i:Fin 4):∃ j:ℕ,j ≤ Fintype.card (Fin n)∧K i = |(Fintype.card (Fin n):ℝ)-2*(j:ℝ)|:=by simpa using grid i
  have mass:d+(Fintype.card (Fin n):ℝ)*r=1:=by simpa using channel.2.2
  have moments:∀ z:ℕ,z≤k→Even z→(∑ i,p i*(K i)^z)=iidMagnitudeMoment z (Fin n):=by
    intro z hz ev
    have Z:z=0∨z=2∨z=4:=by obtain ⟨j,hj⟩:=ev;omega
    rcases Z with w|w|w
    · subst z;unfold iidMagnitudeMoment;simp [ps,uniform_facts_sum]
    · subst z;rw [iid_magnitude_second];simpa [K] using p2
    · subst z;rw [iid_magnitude_fourth];simpa [K] using p4
  obtain ⟨ν,G,νn,νs,GM,enc,dec,V⟩:=attain_magnitude_moments p K k pn ps G moments (by omega) (by simp;omega) r d mass
  refine ⟨ν,G,νn,νs,GM,enc,dec,?_⟩
  have B:=four_atom_score_lower p a b c t n r d e pn ps pe p2 np channel.1.le channel.2.1.le channel.2.2 KB
  simp only [Fintype.card_fin] at V
  change _≤_
  rw [V]
  change (1+d+r+e*sliceExcess n r d t)/2≤_
  change d+r+e*sliceExcess n r d t≤∑ i,p i*sliceScore n r d (K i) at B
  linarith
#print axioms eventually_fourth_operational_lower
#print axioms feedback_r_zero
#print axioms feedback_d_limit
#print axioms feedback_mass_eventual
#print axioms feedback_nr_limit
#print axioms tail_excess_limit
#print axioms scaled_tail_lower_limit
end
end DecisionDispatch
