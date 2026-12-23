import MathProofs.OrderValueSureFallback.FallbackRevealed
import Mathlib.Analysis.Convex.Jensen
namespace Fallback
open OrderValue ManySure Finset Filter Topology
noncomputable section

theorem avg_reverse {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : List ι→ℝ) :
    avg S (fun L=>f L.reverse)=avg S f := by unfold avg;rw [sum_reverse]

theorem avg_first_mul {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : List ι→ℝ) :
    avg S f*(S.card:ℝ)=∑ i∈S,avg (S.erase i) (fun L=>f (i::L)) := by
  rw [←avg_reverse S f,avg_last_mul]
  apply sum_congr rfl
  intro i hi
  rw [←avg_reverse (S.erase i) (fun L=>f (i::L))]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]

theorem avg_const {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ℝ) :
    avg S (fun _=>x)=x := by
  unfold avg
  rw [sum_const,nsmul_eq_mul,ps_card,mul_div_cancel_left₀ x (by positivity)]

theorem avg_ge {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : List ι→ℝ) (x : ℝ)
    (H:∀ L∈ps S,x≤f L) : x≤avg S f := by
  rw [←avg_const S x]
  unfold avg
  exact div_le_div_of_nonneg_right (sum_le_sum H) (by positivity)

theorem avg_jensen {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : List ι→ℝ)
    (g : ℝ→ℝ) (hg : ConvexOn ℝ Set.univ g) :
    g (avg S f)≤avg S (fun L=>g (f L)) := by
  have P: (S.card.factorial:ℝ)≠0:=by positivity
  have H := hg.map_sum_le (t:=ps S) (w:=fun _ => (S.card.factorial:ℝ)⁻¹) (p:=f)
    (fun _ _=>by positivity) (by simp [sum_const,nsmul_eq_mul,ps_card,P]) (by simp)
  unfold avg
  simp only [smul_eq_mul,←mul_sum,div_eq_inv_mul] at H ⊢
  exact H

theorem hidden_le_revealed {n : ℕ} (F : Fin n→ℝ→ℝ) (hF : stageOK F)
    (cv : ∀ i,ConvexOn ℝ Set.univ (F i))
    (t : ℝ) (k : ℕ) (S : Finset (Fin n)) (hc:S.card=k) :
    hiddenSeeded F t k S≤avg S (seeded F t) := by
  induction k generalizing S with
  | zero=>have h:=card_eq_zero.mp hc;subst S;simp [avg,ps,seeded,hiddenSeeded]
  | succ k ih=>
    have P:0<(S.card:ℝ):=by rw [hc];positivity
    rw [hiddenSeeded,div_le_iff₀ P,avg_first_mul]
    apply sum_le_sum
    intro i hi
    have H:=ih (S.erase i) (by rw [card_erase_of_mem hi,hc];omega)
    exact (sub_nonneg.mp (hF i _ _ H).1).trans (avg_jensen (S.erase i) (seeded F t) (F i) (cv i))

theorem actual_ge_one {n : ℕ} (F : Fin n→ℝ→ℝ) (g : ∀ i t,1≤F i t)
    (S : Finset (Fin n)) (hS:S.Nonempty) : 1≤avg S (revealedStage F) := by
  apply avg_ge
  intro L hL
  cases L with
  | nil=>obtain ⟨i,hi⟩:=hS;exfalso;simpa using ((mem_ps S []).1 hL).2 i |>.2 hi
  | cons i L=>exact g i _

theorem ratio_diff (H R h r e : ℝ) (hH : H≤h) (hR : R≤r)
    (H' : h-H≤e) (R' : r-R≤e) (hp : 0≤H) (hr : 1≤R) (hc : H≤R) :
    |h/r-H/R|≤e := by
  have R0 : 0<R:=by linarith
  have r0 : 0<r:=by linarith
  have e0 : 0≤e:=by linarith
  have RD : 0<R*r:=by positivity
  have EQ : h/r-H/R=((h-H)*R-H*(r-R))/(R*r) := by field_simp [R0.ne',r0.ne'];ring
  rw [EQ,abs_le,le_div_iff₀ RD,div_le_iff₀ RD]
  constructor
  · have K:=mul_le_mul_of_nonneg_left R' hp
    have J:=mul_le_mul_of_nonneg_right hc e0
    have L:=mul_nonneg (sub_nonneg.mpr hH) R0.le
    have M:=mul_nonneg (mul_nonneg e0 R0.le) (show 0≤r-1 by linarith)
    nlinarith only [K,J,L,M]
  · have K:=mul_le_mul_of_nonneg_right H' R0.le
    have J:=mul_nonneg hp (sub_nonneg.mpr hR)
    have M:=mul_nonneg (mul_nonneg e0 R0.le) (show 0≤r-1 by linarith)
    nlinarith only [K,J,M]

theorem complete_ratio_bound {n : ℕ} (F : Fin n→ℝ→ℝ)
    (hF:stageOK F) (cv : ∀ i,ConvexOn ℝ Set.univ (F i)) (g : ∀ i t,1≤F i t)
    (p : Fin n→Prop) [DecidablePred p] (sureF : ∀ i,¬p i→F i=sure)
    (S : Finset (Fin n)) (hS:S.Nonempty) :
    |baseHidden F (S.filter p)/baseRevealed F (S.filter p)-
      hiddenStage F S.card S/avg S (revealedStage F)|≤((S.filter p).card:ℝ)/(S.card:ℝ) := by
  have H:=hidden_uniform_bound F hF (fun i t _=>g i t) p sureF S hS
  have R:=revealed_uniform_bound F hF (fun i t _=>g i t) p sureF S hS
  have J:=hidden_le_revealed F hF cv 0 S.card S rfl
  rw [hidden_zero] at J
  have J' : hiddenStage F S.card S≤avg S (revealedStage F) := by
    apply J.trans_eq
    unfold avg
    congr 1
    exact sum_congr rfl fun L _=>(revealed_eq_seeded F L).symm
  have hp:0≤hiddenStage F S.card S:=by
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (card_pos.mpr hS))
    rw [hk,hiddenStage]
    exact div_nonneg (sum_nonneg fun i _=>(g i _).trans' (by norm_num)) (by positivity)
  exact ratio_diff _ _ _ _ _ (sub_nonneg.mp H.1) (sub_nonneg.mp R.1) H.2 R.2 hp (actual_ge_one F g S hS) J'

#print axioms hidden_le_revealed
#print axioms complete_ratio_bound
end
end Fallback
