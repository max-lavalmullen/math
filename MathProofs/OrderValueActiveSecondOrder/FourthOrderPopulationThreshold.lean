import MathProofs.OrderValueActiveSecondOrder.FourthOrderLayerThreshold
import MathProofs.OrderValueActiveSecondOrder.FourthOrderLayerSplit
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 0

/-- Two mesoscopic expected maxima of an arbitrary changing finite
population identify the size of every fixed interior upper level set. -/
theorem population_threshold_from_ranks (N:ℕ→ℕ)(A:∀ n,Finset (Fin (N n)))
    (y:∀ n,Fin (N n)→NNReal)(u:ℕ→ℝ)(r:ℕ→ℕ)(α θ:ℝ)
    (ap:0<α)(tp:0<θ)(t1:θ<1)
    (ne:∀ n,(A n).Nonempty)(Mp:∀ n,0<top (y n) (A n))
    (U:Tendsto u atTop (𝓝 0))(up:∀ᶠ n in atTop,0<u n)
    (R:Tendsto (fun n=>(r n:ℝ)*u n) atTop (𝓝 1))
    (rp:∀ᶠ n in atTop,0<r n ∧ 2*r n<(A n).card)
    (err1:Tendsto (fun n=>(r n:ℝ)^2/(((A n).card:ℝ)-(r n:ℝ))) atTop (𝓝 0))
    (err2:Tendsto (fun n=>((2*r n:ℕ):ℝ)^2/(((A n).card:ℝ)-((2*r n:ℕ):ℝ))) atTop (𝓝 0))
    (rank1:Tendsto (fun n=>subsetAvg (A n) (r n) (top (y n))/top (y n) (A n)) atTop (𝓝 (1-Real.exp (-α))))
    (rank2:Tendsto (fun n=>subsetAvg (A n) (2*r n) (top (y n))/top (y n) (A n)) atTop (𝓝 (1-(Real.exp (-α))^2))):
    Tendsto (fun n=>((A n).filter (fun i=>θ*top (y n) (A n)<(y n i:ℝ))).card/
      (((A n).card:ℝ)*u n)) atTop (𝓝 α):=by
  classical
  let M n:=top (y n) (A n)
  let m n:ℕ:=(A n).card
  let s n:NNReal:=Real.toNNReal (θ*M n)
  let L n:Finset (Fin (N n)):=(A n).filter (fun i=>y n i≤s n)
  have ss:∀ n,(s n:ℝ)=θ*M n:=fun n=>Real.coe_toNNReal _ (mul_nonneg tp.le (Mp n).le)
  have sp:∀ n,0<s n:=by
    intro n;exact_mod_cast (show 0<(s n:ℝ) by rw [ss];exact mul_pos tp (Mp n))
  have sM:∀ n,(s n:ℝ)<M n:=by
    intro n;rw [ss];exact (mul_lt_iff_lt_one_left (Mp n)).mpr t1
  have E n:=top_layer_split (A n) (y n) (s n) (ne n) (sp n) (sM n)
  dsimp only at E
  choose k h w l W0 Lm W1 Low High WL WH Rank using E
  let q (n:ℕ)(i:Fin (k n+h n)):ℝ:=((m n:ℝ)-(l n i:ℝ))/(m n:ℝ)
  let x n:ℝ:=((m n:ℝ)-(L n).card)/(m n:ℝ)
  have mp:∀ n,0<m n:=fun n=>card_pos.mpr (ne n)
  have mpR:∀ n,0<(m n:ℝ):=fun n=>by exact_mod_cast mp n
  have qb:∀ n i,0≤q n i ∧ q n i≤1:=by
    intro n i
    dsimp [q]
    constructor
    · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (Lm n i).le)) (mpR n).le
    · apply (div_le_one (mpR n)).mpr
      linarith only [Nat.cast_nonneg (α:=ℝ) (l n i)]
  have split:∀ n,
      (∀ i:Fin (k n),x n≤q n (Fin.castAdd (h n) i)) ∧
      (∀ i:Fin (h n),q n (Fin.natAdd (k n) i)≤x n) ∧
      (∑ i:Fin (k n),w n (Fin.castAdd (h n) i))=θ ∧
      (∑ i:Fin (h n),w n (Fin.natAdd (k n) i))=1-θ:=by
    intro n
    refine ⟨?_,?_,?_,?_⟩
    · intro i
      apply div_le_div_of_nonneg_right _ (mpR n).le
      exact sub_le_sub_left (by exact_mod_cast Low n i) _
    · intro i
      apply div_le_div_of_nonneg_right _ (mpR n).le
      exact sub_le_sub_left (by exact_mod_cast High n i) _
    · rw [WL,ss]
      change θ*M n/M n=θ
      rw [mul_div_assoc,div_self (show M n≠0 from (Mp n).ne'),mul_one]
    · rw [WH,ss]
      field_simp [(Mp n).ne']
      <;> ring
  have missEq(n t:ℕ)(tm:t≤m n):
      (∑ i,w n i*noHitLow (l n i) (m n) t)=1-subsetAvg (A n) t (top (y n))/M n:=by
    have H:=Rank n t tm
    change subsetAvg (A n) t (top (y n))/M n=∑ i,w n i*(1-noHitLow (l n i) (m n) t) at H
    simp_rw [mul_sub,mul_one] at H
    rw [sum_sub_distrib,W1] at H
    linarith
  have Miss1:Tendsto (fun n=>∑ i,w n i*noHitLow (l n i) (m n) (r n)) atTop (𝓝 (Real.exp (-α))):=by
    apply (show Tendsto (fun n=>1-subsetAvg (A n) (r n) (top (y n))/M n) atTop (𝓝 (Real.exp (-α))) by simpa [M] using (tendsto_const_nhds (x:=(1:ℝ))).sub rank1).congr'
    filter_upwards [rp] with n H
    exact (missEq n (r n) (by dsimp [m];omega)).symm
  have Miss2:Tendsto (fun n=>∑ i,w n i*noHitLow (l n i) (m n) (2*r n)) atTop (𝓝 ((Real.exp (-α))^2)):=by
    apply (show Tendsto (fun n=>1-subsetAvg (A n) (2*r n) (top (y n))/M n) atTop (𝓝 ((Real.exp (-α))^2)) by simpa [M] using (tendsto_const_nhds (x:=(1:ℝ))).sub rank2).congr'
    filter_upwards [rp] with n H
    exact (missEq n (2*r n) (by dsimp [m];omega)).symm
  have First:=layer_noHit_family w l m r (Real.exp (-α)) (by
    filter_upwards [rp] with n H
    exact ⟨mp n,by dsimp [m];omega,fun i=>(Lm n i).le,W0 n,W1 n⟩) err1 Miss1
  have Second0:=layer_noHit_family w l m (fun n=>2*r n) ((Real.exp (-α))^2) (by
    filter_upwards [rp] with n H
    exact ⟨mp n,H.2,fun i=>(Lm n i).le,W0 n,W1 n⟩) err2 Miss2
  have Second:Tendsto (fun n=>∑ i,w n i*((1-q n i)^(r n))^2) atTop (𝓝 ((Real.exp (-α))^2)):=by
    apply Second0.congr
    intro n
    apply sum_congr rfl
    intro i hi
    change w n i*(1-q n i)^(2*r n)=w n i*((1-q n i)^(r n))^2
    rw [mul_comm 2 (r n),pow_mul]
  have C:=layer_threshold_limit k h w q u r α θ ap tp t1 x U up R
    (Eventually.of_forall fun n=>⟨W0 n,W1 n,qb n⟩)
    (Eventually.of_forall split) First Second
  apply C.congr'
  filter_upwards [up] with n P
  have Lcomp:(A n).filter (fun i=>θ*M n<(y n i:ℝ))=(A n).filter (fun i=>s n<y n i):=by
    ext i
    simp only [mem_filter]
    rw [←ss]
    exact and_congr_right (fun _=>NNReal.coe_lt_coe)
  have cardEq:((A n).filter (fun i=>s n<y n i)).card+(L n).card=m n:=by
    have T:=groupCount_add (fun i=>s n<y n i) (A n)
    unfold groupCount at T
    rw [show (A n).filter (fun i=>¬s n<y n i)=L n by ext i;simp [L,not_lt]] at T
    exact T
  have cardR:(((A n).filter (fun i=>s n<y n i)).card:ℝ)=(m n:ℝ)-(L n).card:=by
    have T:((((A n).filter (fun i=>s n<y n i)).card:ℝ)+((L n).card:ℝ))=(m n:ℝ):=by exact_mod_cast cardEq
    linarith
  change x n/u n=(((A n).filter (fun i=>θ*M n<(y n i:ℝ))).card:ℝ)/((m n:ℝ)*u n)
  rw [Lcomp,cardR]
  dsimp [x]
  rw [div_div]

#print axioms population_threshold_from_ranks
end
end HeterogeneousSure
end OrderValue
