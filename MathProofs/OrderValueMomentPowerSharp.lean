import MathProofs.OrderValueMomentPowerTangent
namespace OrderValue
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def powerEnvelopeStage {n:ℕ}(X:Law n)(q:ℝ)(k:ℕ):ℝ:=∑ i,X.p i*powerPanelEnvelope q k (X.x i)
theorem powerEnvelopeStage_zero {n:ℕ}(X:Law n)(q:ℝ):
    powerEnvelopeStage X q 0=tangentSlope q (tangentAtom 0)*mu X-q*(tangentAtom 0)^(q+1):=by
  unfold powerEnvelopeStage mu
  simp only [powerPanelEnvelope,powerTangent,mul_sub,sum_sub_distrib,←sum_mul,X.mass,one_mul]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  ring

theorem powerEnvelopeStage_succ {n:ℕ}(X:Law n)(q:ℝ)(k:ℕ):
    powerEnvelopeStage X q (k+1)=powerEnvelopeStage X q k+slopeJump q k*(stop X (crossStrike q k)-crossStrike q k):=by
  unfold powerEnvelopeStage stop
  simp only [powerPanelEnvelope,mul_add,sum_add_distrib]
  have E(i:Fin n):max 0 (X.x i-crossStrike q k)=max (X.x i) (crossStrike q k)-crossStrike q k:=by
    rcases le_total (X.x i) (crossStrike q k) with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right h,sub_self]
    · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left h]
  simp only [E]
  have T: (∑ i,X.p i*(slopeJump q k*(max (X.x i) (crossStrike q k)-crossStrike q k)))=
      slopeJump q k*(∑ i,X.p i*max (X.x i) (crossStrike q k))-slopeJump q k*crossStrike q k:=by
    calc
      _=∑ i,(slopeJump q k*(X.p i*max (X.x i) (crossStrike q k))-X.p i*(slopeJump q k*crossStrike q k)):=by
        apply sum_congr rfl;intro i hi;ring
      _=slopeJump q k*(∑ i,X.p i*max (X.x i) (crossStrike q k))-slopeJump q k*crossStrike q k:=by
        rw [sum_sub_distrib,←mul_sum,←sum_mul,X.mass,one_mul]
  rw [T]
  ring

theorem powerEnvelopeStage_panel_eq {m n:ℕ}(X:Law m)(Y:Law n)(q:ℝ)(k:ℕ)
    (hmean:mu X=mu Y)(hpanel:∀ j:Fin k,stop X (crossStrike q j.val)=stop Y (crossStrike q j.val)):
    powerEnvelopeStage X q k=powerEnvelopeStage Y q k:=by
  induction k with
  | zero=>simp only [powerEnvelopeStage_zero,hmean]
  | succ k ih=>
    rw [powerEnvelopeStage_succ,powerEnvelopeStage_succ,ih (fun j=>hpanel ⟨j.val,by omega⟩)]
    exact congrArg (fun t:ℝ=> powerEnvelopeStage Y q k+slopeJump q k*(t-crossStrike q k)) (hpanel ⟨k,by omega⟩)

def tangentPanelLaw (k:ℕ):Law (k+1) where
  p:=fun _=>1/((k+1:ℕ):ℝ)
  x:=fun i=>tangentAtom i.val
  pp:=fun _=>by positivity
  xp:=fun i=>(tangentAtom_pos i.val).le
  mass:=by simp [Finset.sum_const,nsmul_eq_mul] <;> field_simp

theorem tangentPanelLaw_pos (k:ℕ)(i:Fin (k+1)):0<(tangentPanelLaw k).p i:=by unfold tangentPanelLaw;positivity
theorem tangentPanelLaw_envelope (q:ℝ)(hq:0<q)(k:ℕ):
    powerEnvelopeStage (tangentPanelLaw k) q k=panelPowerMoment (tangentPanelLaw k) (q+1):=by
  unfold powerEnvelopeStage panelPowerMoment
  apply sum_congr rfl
  intro j hj
  change (tangentPanelLaw k).p j*powerPanelEnvelope q k (tangentAtom j.val)=(tangentPanelLaw k).p j*(tangentAtom j.val)^(q+1)
  rw [(powerPanelEnvelope_eq_iff q hq k _ (tangentAtom_pos _).le).2 ⟨j,rfl⟩]

theorem powerPanel_moment_forces_atoms {m:ℕ}(q:ℝ)(hq:0<q)(k:ℕ)(X:Law m)
    (hm:mu X=mu (tangentPanelLaw k))
    (ht:∀ j:Fin k,stop X (crossStrike q j.val)=stop (tangentPanelLaw k) (crossStrike q j.val))
    (h2:panelPowerMoment X (q+1)≤panelPowerMoment (tangentPanelLaw k) (q+1)):
    ∀ i:Fin m,0<X.p i→∃ j:Fin (k+1),X.x i=tangentAtom j.val:=by
  have E:=powerEnvelopeStage_panel_eq X (tangentPanelLaw k) q k hm ht
  rw [tangentPanelLaw_envelope q hq k] at E
  have H: ∑ i,X.p i*((X.x i)^(q+1)-powerPanelEnvelope q k (X.x i))≤0:=by
    simp only [mul_sub,sum_sub_distrib]
    change panelPowerMoment X (q+1)-powerEnvelopeStage X q k≤0
    rw [E]
    exact sub_nonpos.mpr h2
  intro i hi
  have N(j:Fin m):0≤X.p j*((X.x j)^(q+1)-powerPanelEnvelope q k (X.x j)):=mul_nonneg (X.pp j) (sub_nonneg.mpr (powerPanelEnvelope_le q hq k _ (X.xp j)))
  have L: X.p i*((X.x i)^(q+1)-powerPanelEnvelope q k (X.x i))≤0:=
    (single_le_sum (fun j _=>N j) (mem_univ i)).trans H
  have Q:(X.x i)^(q+1)-powerPanelEnvelope q k (X.x i)≤0:=by
    by_contra H
    exact (not_lt_of_ge L) (mul_pos hi (lt_of_not_ge H))
  exact (powerPanelEnvelope_eq_iff q hq k _ (X.xp i)).1 (le_antisymm (powerPanelEnvelope_le q hq k _ (X.xp i)) (sub_nonpos.mp Q))

def tangentBoundary (q:ℝ):ℕ→ℝ
  | 0=>0
  | j+1=>crossStrike q j

theorem tangentBoundary_lt_atom (q:ℝ)(hq:0<q)(j:ℕ):
    tangentBoundary q j<tangentAtom j:=by
  cases j with
  | zero=>exact tangentAtom_pos 0
  | succ j=>exact (crossStrike_bounds q hq j).2

theorem atom_lt_nextBoundary (q:ℝ)(hq:0<q)(j:ℕ):
    tangentAtom j<tangentBoundary q (j+1):=(crossStrike_bounds q hq j).1

theorem atom_lt_boundary_iff (q:ℝ)(hq:0<q)(i j:ℕ):
    tangentAtom i<tangentBoundary q j ↔ i<j:=by
  constructor
  · intro h
    by_contra H
    have H':j≤ i:=by omega
    exact (not_lt.mpr ((tangentBoundary_lt_atom q hq j).le.trans (tangentAtom_le H'))) h
  · intro h
    cases j with
    | zero=>omega
    | succ j=>
      exact (tangentAtom_le (by omega:i≤j)).trans_lt (atom_lt_nextBoundary q hq j)

theorem tangent_atom_stop_diff (q:ℝ)(hq:0<q)(j l:ℕ):
    max (tangentAtom l) (tangentBoundary q (j+1))-max (tangentAtom l) (tangentBoundary q j)=
    (tangentAtom j-tangentBoundary q j)*(if tangentAtom l<tangentBoundary q j then 1 else 0)+
    (tangentBoundary q (j+1)-tangentAtom j)*(if tangentAtom l<tangentBoundary q (j+1) then 1 else 0):=by
  rcases lt_trichotomy l j with h|h|h
  · have A: tangentAtom l<tangentBoundary q j:=(atom_lt_boundary_iff q hq _ _).2 h
    have B: tangentAtom l<tangentBoundary q (j+1):=(atom_lt_boundary_iff q hq _ _).2 (by omega)
    simp only [max_eq_right A.le,max_eq_right B.le,if_pos A,if_pos B,mul_one]
    ring
  · subst l
    have A: tangentBoundary q j<tangentAtom j:=tangentBoundary_lt_atom q hq j
    have B: tangentAtom j<tangentBoundary q (j+1):=atom_lt_nextBoundary q hq j
    simp only [max_eq_left A.le,max_eq_right B.le,if_pos B,if_neg (not_lt.mpr A.le),mul_one,mul_zero,zero_add]
  · have A:tangentBoundary q j≤tangentAtom l:=le_of_not_gt (fun H=>by have E: l<j:=(atom_lt_boundary_iff q hq _ _).1 H;omega)
    have B:tangentBoundary q (j+1)≤tangentAtom l:=le_of_not_gt (fun H=>by have E:l<j+1:=(atom_lt_boundary_iff q hq _ _).1 H;omega)
    simp only [max_eq_left A,max_eq_left B,if_neg (not_lt.mpr A),if_neg (not_lt.mpr B),sub_self,mul_zero,add_zero]

def tangentCumulative {n:ℕ}(X:Law n)(q:ℝ)(j:ℕ):ℝ:=∑ i,if X.x i<tangentBoundary q j then X.p i else 0

theorem tangent_law_stop_diff {n k:ℕ}(X:Law n)(q:ℝ)(hq:0<q)
    (h:∀ i,0<X.p i→∃ l:Fin (k+1),X.x i=tangentAtom l.val)(j:ℕ):
    stop X (tangentBoundary q (j+1))-stop X (tangentBoundary q j)=
    (tangentAtom j-tangentBoundary q j)*tangentCumulative X q j+
    (tangentBoundary q (j+1)-tangentAtom j)*tangentCumulative X q (j+1):=by
  unfold stop tangentCumulative
  rw [←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases z:X.p i=0
  · simp [z]
  · obtain ⟨l,hl⟩:=h i (lt_of_le_of_ne (X.pp i) (Ne.symm z))
    rw [hl,←mul_sub,tangent_atom_stop_diff q hq j l.val]
    split_ifs <;> ring

theorem tangentLaw_support (k:ℕ):∀ i,0<(tangentPanelLaw k).p i→∃ l:Fin (k+1),(tangentPanelLaw k).x i=tangentAtom l.val:=by
  intro i hi
  exact ⟨i,rfl⟩

theorem tangentCumulative_zero {n:ℕ}(X:Law n)(q:ℝ):tangentCumulative X q 0=0:=by
  unfold tangentCumulative tangentBoundary
  simp only [not_lt.mpr (X.xp _),if_false,sum_const_zero]

theorem tangentCumulative_last {n k:ℕ}(X:Law n)(q:ℝ)(hq:0<q)
    (h:∀ i,0<X.p i→∃ l:Fin (k+1),X.x i=tangentAtom l.val):
    tangentCumulative X q (k+1)=1:=by
  unfold tangentCumulative
  rw [←X.mass]
  apply sum_congr rfl
  intro i hi
  by_cases z:X.p i=0
  · simp [z]
  · obtain ⟨l,hl⟩:=h i (lt_of_le_of_ne (X.pp i) (Ne.symm z))
    rw [hl,if_pos ((atom_lt_boundary_iff q hq _ _).2 l.isLt)]

theorem powerPanel_cumulative_match {m:ℕ}(q:ℝ)(hq:0<q)(k:ℕ)(X:Law m)
    (hm:mu X=mu (tangentPanelLaw k))
    (ht:∀ j:Fin k,stop X (crossStrike q j.val)=stop (tangentPanelLaw k) (crossStrike q j.val))
    (hs:∀ i,0<X.p i→∃ l:Fin (k+1),X.x i=tangentAtom l.val):
    ∀ j≤k+1,tangentCumulative X q j=tangentCumulative (tangentPanelLaw k) q j:=by
  have E(j:ℕ)(hj:j≤k):stop X (tangentBoundary q j)=stop (tangentPanelLaw k) (tangentBoundary q j):=by
    cases j with
    | zero=>simpa [tangentBoundary,stop_zero_eq] using hm
    | succ j=>exact ht ⟨j,by omega⟩
  intro j hj
  by_cases h:j=k+1
  · rw [h,tangentCumulative_last X q hq hs,tangentCumulative_last _ q hq (tangentLaw_support k)]
  have U:j≤k:=by omega
  clear h hj
  induction j with
  | zero=>rw [tangentCumulative_zero,tangentCumulative_zero]
  | succ j ih=>
    have h1:=tangent_law_stop_diff X q hq hs j
    have h2:=tangent_law_stop_diff (tangentPanelLaw k) q hq (tangentLaw_support k) j
    rw [E (j+1) U,E j (by omega)] at h1
    have H:=ih (by omega)
    rw [H] at h1
    have P:0<tangentBoundary q (j+1)-tangentAtom j:=sub_pos.mpr (atom_lt_nextBoundary q hq j)
    have Q:(tangentBoundary q (j+1)-tangentAtom j)*tangentCumulative X q (j+1)=
      (tangentBoundary q (j+1)-tangentAtom j)*tangentCumulative (tangentPanelLaw k) q (j+1):=by linarith only [h1,h2]
    exact mul_left_cancel₀ P.ne' Q

theorem tangentPanel_cumulative_strict (q:ℝ)(hq:0<q)(k:ℕ)(j:Fin (k+1)):
    tangentCumulative (tangentPanelLaw k) q j.val < tangentCumulative (tangentPanelLaw k) q (j.val+1):=by
  unfold tangentCumulative
  apply sum_lt_sum
  · intro i hi
    have T:tangentBoundary q j.val≤tangentBoundary q (j.val+1):=
      (tangentBoundary_lt_atom q hq j.val).le.trans (atom_lt_nextBoundary q hq j.val).le
    split_ifs with a b <;> try linarith [(tangentPanelLaw k).pp i]
  · refine ⟨j,mem_univ _,?_⟩
    have A:tangentBoundary q j.val<tangentAtom j.val:=tangentBoundary_lt_atom q hq j.val
    have B:tangentAtom j.val<tangentBoundary q (j.val+1):=atom_lt_nextBoundary q hq j.val
    change (if tangentAtom j.val<tangentBoundary q j.val then (tangentPanelLaw k).p j else 0)<
      (if tangentAtom j.val<tangentBoundary q (j.val+1) then (tangentPanelLaw k).p j else 0)
    rw [if_neg (not_lt.mpr A.le),if_pos B]
    exact tangentPanelLaw_pos k j

theorem tangent_law_mass_each {m k:ℕ}(X:Law m)(q:ℝ)(hq:0<q)
    (hs:∀ i,0<X.p i→∃ l:Fin (k+1),X.x i=tangentAtom l.val)
    (H:∀ j≤k+1,tangentCumulative X q j=tangentCumulative (tangentPanelLaw k) q j):
    ∀ j:Fin (k+1),∃ i:Fin m,0<X.p i ∧ X.x i=tangentAtom j.val:=by
  intro j
  by_contra hn
  have E:tangentCumulative X q j.val=tangentCumulative X q (j.val+1):=by
    unfold tangentCumulative
    apply sum_congr rfl
    intro i hi
    by_cases z:X.p i=0
    · simp [z]
    · have hp:0<X.p i:=lt_of_le_of_ne (X.pp i) (Ne.symm z)
      obtain ⟨l,hl⟩:=hs i hp
      have ne:l.val≠j.val:=by
        intro h
        apply hn
        exact ⟨i,hp,by rwa [h] at hl⟩
      rcases lt_or_gt_of_ne ne with a|a
      · rw [hl,if_pos ((atom_lt_boundary_iff q hq _ _).2 a),
          if_pos ((atom_lt_boundary_iff q hq _ _).2 (by omega))]
      · rw [hl,if_neg (fun H=>by have J: l.val<j.val:=(atom_lt_boundary_iff q hq _ _).1 H;omega),
          if_neg (fun H=>by have J:l.val<j.val+1:=(atom_lt_boundary_iff q hq _ _).1 H;omega)]
  rw [H _ (by omega),H _ (by omega)] at E
  exact (ne_of_lt (tangentPanel_cumulative_strict q hq k j)) E

theorem powerMomentPanel_requires_kPlusOne {m:ℕ}(q:ℝ)(hq:0<q)(k:ℕ)(X:Law m)
    (hm:mu X=mu (tangentPanelLaw k))
    (ht:∀ j:Fin k,stop X (crossStrike q j.val)=stop (tangentPanelLaw k) (crossStrike q j.val))
    (h2:panelPowerMoment X (q+1)≤panelPowerMoment (tangentPanelLaw k) (q+1)):k+1≤m:=by
  classical
  have hs:=powerPanel_moment_forces_atoms q hq k X hm ht h2
  have C:=powerPanel_cumulative_match q hq k X hm ht hs
  choose i hp hx using tangent_law_mass_each X q hq hs C
  have I:Function.Injective i:=by
    intro a b h
    have E:=hx a
    rw [h,hx b] at E
    apply Fin.ext
    unfold tangentAtom at E
    exact_mod_cast (show (a.val:ℝ)=b.val by linarith)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective i I

#print axioms powerPanel_moment_forces_atoms
#print axioms tangent_law_stop_diff
#print axioms powerPanel_cumulative_match
#print axioms powerMomentPanel_requires_kPlusOne
end
end OrderValue
