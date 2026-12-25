import MathProofs.OrderValueActiveSecondOrder.FourthOrderLayerIIDMoment
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- Two no-hit moments identify the mesoscopic layer density. The result
uses no bound on the rescaled density q/u. -/
theorem layer_bad_mass_limit {k:ℕ→ℕ}(w q:∀ n,Fin (k n)→ℝ)
    (u:ℕ→ℝ)(r:ℕ→ℕ)(α:ℝ)(ap:0<α)
    (U:Tendsto u atTop (𝓝 0))(up:∀ᶠ n in atTop,0<u n)
    (R:Tendsto (fun n=>(r n:ℝ)*u n) atTop (𝓝 1))
    (bounds:∀ᶠ n in atTop,(∀ i,0≤w n i) ∧ (∑ i,w n i=1) ∧
      (∀ i,0≤q n i ∧ q n i≤1))
    (first:Tendsto (fun n=>∑ i,w n i*(1-q n i)^(r n)) atTop (𝓝 (Real.exp (-α))))
    (second:Tendsto (fun n=>∑ i,w n i*((1-q n i)^(r n))^2) atTop (𝓝 ((Real.exp (-α))^2)))
    (ε:ℝ)(ep:0<ε)(ea:ε<α):
    Tendsto (fun n=>∑ i∈univ.filter (fun i:Fin (k n)=>ε≤|q n i/u n-α|),w n i) atTop (𝓝 0):=by
  classical
  let c:=Real.exp (-α)
  let a:=α-ε
  let b:=α+ε
  have ap':0<a:=by dsimp [a];linarith
  have bp:0<b:=by dsimp [b];positivity
  have L: Tendsto (fun n=>(1-a*u n)^(r n)) atTop (𝓝 (Real.exp (-a))):=by
    apply rank_no_hit_exponential
    · simpa using (tendsto_const_nhds (x:=a)).mul U
    · apply (show Tendsto (fun n=>a*((r n:ℝ)*u n)) atTop (𝓝 a) by simpa using (tendsto_const_nhds (x:=a)).mul R).congr
      intro n;ring
    · have Z:Tendsto (fun n=>a*u n) atTop (𝓝 0):=by simpa using (tendsto_const_nhds (x:=a)).mul U
      filter_upwards [up,Z.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n P Q
      exact ⟨mul_nonneg ap'.le P.le,Q⟩
  have H: Tendsto (fun n=>(1-b*u n)^(r n)) atTop (𝓝 (Real.exp (-b))):=by
    apply rank_no_hit_exponential
    · simpa using (tendsto_const_nhds (x:=b)).mul U
    · apply (show Tendsto (fun n=>b*((r n:ℝ)*u n)) atTop (𝓝 b) by simpa using (tendsto_const_nhds (x:=b)).mul R).congr
      intro n;ring
    · have Z:Tendsto (fun n=>b*u n) atTop (𝓝 0):=by simpa using (tendsto_const_nhds (x:=b)).mul U
      filter_upwards [up,Z.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n P Q
      exact ⟨mul_nonneg bp.le P.le,Q⟩
  have hi: c<Real.exp (-a):=Real.exp_lt_exp.mpr (by dsimp [a];linarith)
  have lo: Real.exp (-b)<c:=Real.exp_lt_exp.mpr (by dsimp [b];linarith)
  let δ:=min (Real.exp (-a)-c) (c-Real.exp (-b))/2
  have dp:0<δ:=div_pos (lt_min (sub_pos.mpr hi) (sub_pos.mpr lo)) (by norm_num)
  have LD:c+δ<Real.exp (-a):=by
    have I:=min_le_left (Real.exp (-a)-c) (c-Real.exp (-b))
    dsimp [δ];linarith
  have HD:Real.exp (-b)<c-δ:=by
    have I:=min_le_right (Real.exp (-a)-c) (c-Real.exp (-b))
    dsimp [δ];linarith
  have V:Tendsto (fun n=>(∑ i,w n i*((1-q n i)^(r n))^2)-
      2*c*(∑ i,w n i*(1-q n i)^(r n))+c^2) atTop (𝓝 0):=by
    convert (second.sub ((tendsto_const_nhds (x:=2*c)).mul first)).add (tendsto_const_nhds (x:=c^2)) using 1 <;> dsimp [c] <;> ring
  have J:Tendsto (fun n=>((∑ i,w n i*((1-q n i)^(r n))^2)-
      2*c*(∑ i,w n i*(1-q n i)^(r n))+c^2)/δ^2) atTop (𝓝 0):=by
    simpa [dp.ne'] using V.div_const (δ^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds J
  · filter_upwards [bounds] with n Q
    exact sum_nonneg (fun i hi=>Q.1 i)
  · have Z:Tendsto (fun n=>b*u n) atTop (𝓝 0):=by simpa using (tendsto_const_nhds (x:=b)).mul U
    filter_upwards [bounds,up,L.eventually_const_lt LD,H.eventually_lt_const HD,
      Z.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n Q P LE HE B
    have bU:b*u n≤1:=B.le
    have A:univ.filter (fun i:Fin (k n)=>ε≤|q n i/u n-α|)⊆
        univ.filter (fun i:Fin (k n)=>δ≤|(1-q n i)^(r n)-c|):=by
      intro i hi
      have I:ε≤|q n i/u n-α|:=(mem_filter.mp hi).2
      have Qb:=Q.2.2 i
      rw [le_abs] at I
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases I with I|I
      · have qi:b*u n≤q n i:=by
          apply (le_div_iff₀ P).mp
          dsimp [b];linarith
        have bpow:(1-q n i)^(r n)≤(1-b*u n)^(r n):=
          pow_le_pow_left₀ (sub_nonneg.mpr Qb.2) (by linarith) _
        apply (neg_le_abs _).trans'
        linarith only [HE,bpow]
      · have qi:q n i≤a*u n:=by
          apply (div_le_iff₀ P).mp
          dsimp [a];linarith
        have apow:(1-a*u n)^(r n)≤(1-q n i)^(r n):=
          pow_le_pow_left₀ (sub_nonneg.mpr (show a*u n≤1 by dsimp [a,b] at *;nlinarith only [bU,P.le,ep])) (by linarith) _
        apply (le_abs_self _).trans'
        linarith only [LE,apow]
    have K:=sum_le_sum_of_subset_of_nonneg A (fun i _ _=>Q.1 i)
    have W:=weighted_noHit_variance_bound univ (w n) (fun i=>(1-q n i)^(r n)) c δ dp (fun i _=>Q.1 i) Q.2.1
    apply (le_div_iff₀ (sq_pos_of_pos dp)).mpr
    exact (mul_le_mul_of_nonneg_right K (sq_nonneg _)).trans W

#print axioms layer_bad_mass_limit
end
end HeterogeneousSure
end OrderValue
