import MathProofs.OrderValueHorizonExactReduction
namespace OrderValue
open Finset
noncomputable section
set_option maxHeartbeats 1500000

def oddPanelAtom (j:ℕ):ℝ:=2*(j:ℝ)+1

def evenPanelStrike (j:ℕ):ℝ:=2*(j:ℝ)

/-- Convex piecewise-linear lower envelope of the square: the initial
tangent at 1 and one slope-jump of 4 at each even strike. -/
def squarePanelEnvelope : ℕ→ℝ→ℝ
  | 0,x=>2*x-1
  | k+1,x=>squarePanelEnvelope k x+4*max 0 (x-evenPanelStrike (k+1))

theorem squarePanelEnvelope_tail (k:ℕ)(x:ℝ)(hx:evenPanelStrike k≤x):
    squarePanelEnvelope k x=2*oddPanelAtom k*x-(oddPanelAtom k)^2:=by
  induction k with
  | zero=>norm_num [squarePanelEnvelope,oddPanelAtom] <;> ring
  | succ k ih=>
    have h:evenPanelStrike k≤x:=by
      unfold evenPanelStrike at hx ⊢
      push_cast at hx
      linarith
    simp only [squarePanelEnvelope,ih h,max_eq_right (sub_nonneg.mpr hx)]
    unfold oddPanelAtom evenPanelStrike
    push_cast
    ring

theorem squarePanelEnvelope_le (k:ℕ)(x:ℝ):squarePanelEnvelope k x≤x^2:=by
  induction k with
  | zero=>simp only [squarePanelEnvelope];nlinarith only [sq_nonneg (x-1)]
  | succ k ih=>
    by_cases h:evenPanelStrike (k+1)≤x
    · rw [squarePanelEnvelope_tail _ _ h]
      nlinarith only [sq_nonneg (x-oddPanelAtom (k+1))]
    · simp [squarePanelEnvelope,max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
      exact ih

theorem squarePanelEnvelope_eq_iff (k:ℕ)(x:ℝ):
    squarePanelEnvelope k x=x^2 ↔ ∃ j:Fin (k+1),x=oddPanelAtom j.val:=by
  induction k with
  | zero=>
    simp only [squarePanelEnvelope]
    constructor
    · intro h
      have E:(x-1)^2=0:=by nlinarith
      have E':x-1=0:=sq_eq_zero_iff.mp E
      exact ⟨0,by unfold oddPanelAtom;norm_num;linarith⟩
    · rintro ⟨j,rfl⟩
      have J:j.val=0:=by omega
      norm_num [oddPanelAtom,J]
  | succ k ih=>
    by_cases h:evenPanelStrike (k+1)≤x
    · rw [squarePanelEnvelope_tail _ _ h]
      constructor
      · intro H
        have E:(x-oddPanelAtom (k+1))^2=0:=by nlinarith
        exact ⟨⟨k+1,by omega⟩,sub_eq_zero.mp (sq_eq_zero_iff.mp E)⟩
      · rintro ⟨j,hj⟩
        have J:j.val=k+1:=by
          by_contra hn
          have jle:j.val≤k:=by omega
          have jc:(j.val:ℝ)≤k:=by exact_mod_cast jle
          unfold evenPanelStrike at h
          rw [hj] at h
          unfold oddPanelAtom at h
          push_cast at h
          linarith
        rw [hj,J];ring
    · have h' :x≤evenPanelStrike (k+1):=le_of_not_ge h
      rw [squarePanelEnvelope,max_eq_left (sub_nonpos.mpr h'),mul_zero,add_zero,ih]
      constructor
      · rintro ⟨j,hj⟩
        exact ⟨⟨j.val,by omega⟩,hj⟩
      · rintro ⟨j,hj⟩
        have J:j.val<k+1:=by
          by_contra H
          have E:j.val=k+1:=by omega
          apply h
          rw [hj,E]
          unfold evenPanelStrike oddPanelAtom
          linarith
        exact ⟨⟨j.val,J⟩,hj⟩

def panelSquareMoment {n:ℕ}(X:Law n):ℝ:=∑ i,X.p i*(X.x i)^2
def envelopeStage {n:ℕ}(X:Law n)(k:ℕ):ℝ:=∑ i,X.p i*squarePanelEnvelope k (X.x i)

theorem envelopeStage_zero {n:ℕ}(X:Law n):envelopeStage X 0=2*mu X-1:=by
  unfold envelopeStage mu
  simp only [squarePanelEnvelope,mul_sub,sum_sub_distrib,mul_one,X.mass]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  ring

theorem envelopeStage_succ {n:ℕ}(X:Law n)(k:ℕ):
    envelopeStage X (k+1)=envelopeStage X k+4*(stop X (evenPanelStrike (k+1))-evenPanelStrike (k+1)):=by
  unfold envelopeStage stop
  simp only [squarePanelEnvelope,mul_add,sum_add_distrib]
  have E(i:Fin n):max 0 (X.x i-evenPanelStrike (k+1))=max (X.x i) (evenPanelStrike (k+1))-evenPanelStrike (k+1):=by
    rcases le_total (X.x i) (evenPanelStrike (k+1)) with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right h,sub_self]
    · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left h]
  simp only [E]
  have T: (∑ i,X.p i*(4*(max (X.x i) (evenPanelStrike (k+1))-evenPanelStrike (k+1))))=
      4*(∑ i,X.p i*max (X.x i) (evenPanelStrike (k+1)))-4*evenPanelStrike (k+1):=by
    calc
      _ = ∑ i,(4*(X.p i*max (X.x i) (evenPanelStrike (k+1)))-X.p i*(4*evenPanelStrike (k+1))):=by
        apply sum_congr rfl;intro i hi;ring
      _=4*(∑ i,X.p i*max (X.x i) (evenPanelStrike (k+1)))-4*evenPanelStrike (k+1):=by
        rw [sum_sub_distrib,←mul_sum,←sum_mul,X.mass,one_mul]
  rw [T]
  ring

theorem envelopeStage_panel_eq {m n:ℕ}(X:Law m)(Y:Law n)(k:ℕ)
    (hmean:mu X=mu Y)(hpanel:∀ j:Fin k,stop X (evenPanelStrike (j.val+1))=stop Y (evenPanelStrike (j.val+1))):
    envelopeStage X k=envelopeStage Y k:=by
  induction k with
  | zero=>simp only [envelopeStage_zero,hmean]
  | succ k ih=>
    rw [envelopeStage_succ,envelopeStage_succ,ih (fun j=>hpanel ⟨j.val,by omega⟩)]
    exact congrArg (fun t:ℝ=> envelopeStage Y k+4*(t-evenPanelStrike (k+1))) (hpanel ⟨k,by omega⟩)

def oddPanelLaw (k:ℕ):Law (k+1) where
  p:=fun _=>1/((k+1:ℕ):ℝ)
  x:=fun i=>oddPanelAtom i.val
  pp:=fun _=>by positivity
  xp:=fun i=>by unfold oddPanelAtom;positivity
  mass:=by simp [Finset.sum_const,nsmul_eq_mul] <;> field_simp

theorem oddPanelLaw_p (k:ℕ)(i:Fin (k+1)):0<(oddPanelLaw k).p i:=by unfold oddPanelLaw;positivity
theorem oddPanelLaw_envelope (k:ℕ):envelopeStage (oddPanelLaw k) k=panelSquareMoment (oddPanelLaw k):=by
  unfold envelopeStage panelSquareMoment
  apply sum_congr rfl
  intro j hj
  change (oddPanelLaw k).p j*squarePanelEnvelope k (oddPanelAtom j.val)=(oddPanelLaw k).p j*(oddPanelAtom j.val)^2
  rw [(squarePanelEnvelope_eq_iff k (oddPanelAtom j.val)).2 ⟨j,rfl⟩]

theorem squarePanel_moment_forces_atoms {m:ℕ}(k:ℕ)(X:Law m)
    (hm:mu X=mu (oddPanelLaw k))
    (ht:∀ j:Fin k,stop X (evenPanelStrike (j.val+1))=stop (oddPanelLaw k) (evenPanelStrike (j.val+1)))
    (h2:panelSquareMoment X≤panelSquareMoment (oddPanelLaw k)):
    ∀ i:Fin m,0<X.p i→∃ j:Fin (k+1),X.x i=oddPanelAtom j.val:=by
  have E:=envelopeStage_panel_eq X (oddPanelLaw k) k hm ht
  rw [oddPanelLaw_envelope] at E
  have H: ∑ i,X.p i*((X.x i)^2-squarePanelEnvelope k (X.x i))≤0:=by
    simp only [mul_sub,sum_sub_distrib]
    change panelSquareMoment X-envelopeStage X k≤0
    rw [E]
    exact sub_nonpos.mpr h2
  intro i hi
  have N(j:Fin m):0≤X.p j*((X.x j)^2-squarePanelEnvelope k (X.x j)):=mul_nonneg (X.pp j) (sub_nonneg.mpr (squarePanelEnvelope_le _ _))
  have L: X.p i*((X.x i)^2-squarePanelEnvelope k (X.x i))≤0:=
    (single_le_sum (fun j _=>N j) (mem_univ i)).trans H
  have Q:(X.x i)^2-squarePanelEnvelope k (X.x i)≤0:=by
    by_contra H
    exact (not_lt_of_ge L) (mul_pos hi (lt_of_not_ge H))
  exact (squarePanelEnvelope_eq_iff _ _).1 (le_antisymm (squarePanelEnvelope_le _ _) (sub_nonpos.mp Q))
#print axioms squarePanelEnvelope_le
#print axioms squarePanelEnvelope_eq_iff
#print axioms envelopeStage_panel_eq
#print axioms squarePanel_moment_forces_atoms
/-- At odd-valued support, the adjacent-stop increment is the sum of
the two cumulative masses at the even boundaries. -/
def evenCumulative {n:ℕ}(X:Law n)(j:ℕ):ℝ:=
  ∑ i,if X.x i<evenPanelStrike j then X.p i else 0

theorem odd_atom_stop_diff (j l:ℕ):
    max (oddPanelAtom l) (evenPanelStrike (j+1))-max (oddPanelAtom l) (evenPanelStrike j)=
    (if oddPanelAtom l<evenPanelStrike (j+1) then 1 else 0)+(if oddPanelAtom l<evenPanelStrike j then 1 else 0):=by
  rcases lt_trichotomy l j with h|h|h
  · have L:(l:ℝ)+1≤j:=by exact_mod_cast h
    have A:oddPanelAtom l<evenPanelStrike j:=by unfold oddPanelAtom evenPanelStrike;linarith
    have B:oddPanelAtom l<evenPanelStrike (j+1):=by unfold oddPanelAtom evenPanelStrike;push_cast;linarith
    simp only [max_eq_right A.le,max_eq_right B.le,if_pos A,if_pos B]
    unfold evenPanelStrike
    push_cast
    ring
  · subst l
    have A:evenPanelStrike j<oddPanelAtom j:=by unfold oddPanelAtom evenPanelStrike;linarith
    have B:oddPanelAtom j<evenPanelStrike (j+1):=by unfold oddPanelAtom evenPanelStrike;push_cast;linarith
    simp only [max_eq_left A.le,max_eq_right B.le,if_pos B,if_neg (not_lt.mpr A.le),add_zero]
    unfold evenPanelStrike oddPanelAtom
    push_cast
    ring
  · have L:(j:ℝ)+1≤l:=by exact_mod_cast h
    have A:evenPanelStrike j<oddPanelAtom l:=by unfold oddPanelAtom evenPanelStrike;linarith
    have B:evenPanelStrike (j+1)<oddPanelAtom l:=by unfold oddPanelAtom evenPanelStrike;push_cast;linarith
    simp only [max_eq_left A.le,max_eq_left B.le,if_neg (not_lt.mpr A.le),if_neg (not_lt.mpr B.le),sub_self,add_zero]

theorem odd_law_stop_diff {n k:ℕ}(X:Law n)(h:∀ i,0<X.p i→∃ l:Fin (k+1),X.x i=oddPanelAtom l.val)(j:ℕ):
    stop X (evenPanelStrike (j+1))-stop X (evenPanelStrike j)=evenCumulative X (j+1)+evenCumulative X j:=by
  unfold stop evenCumulative
  rw [←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases z:X.p i=0
  · simp [z]
  · obtain ⟨l,hl⟩:=h i (lt_of_le_of_ne (X.pp i) (Ne.symm z))
    rw [hl,←mul_sub,odd_atom_stop_diff]
    split_ifs <;> ring

theorem oddLaw_support (k:ℕ):∀ i,0<(oddPanelLaw k).p i→∃ l:Fin (k+1),(oddPanelLaw k).x i=oddPanelAtom l.val:=by
  intro i hi
  exact ⟨i,rfl⟩

theorem evenCumulative_zero {n:ℕ}(X:Law n):evenCumulative X 0=0:=by
  unfold evenCumulative evenPanelStrike
  simp only [Nat.cast_zero,mul_zero,not_lt.mpr (X.xp _),if_false,sum_const_zero]

theorem evenCumulative_last {n k:ℕ}(X:Law n)(h:∀ i,0<X.p i→∃ l:Fin (k+1),X.x i=oddPanelAtom l.val):
    evenCumulative X (k+1)=1:=by
  unfold evenCumulative
  rw [←X.mass]
  apply sum_congr rfl
  intro i hi
  by_cases z:X.p i=0
  · simp [z]
  · obtain ⟨l,hl⟩:=h i (lt_of_le_of_ne (X.pp i) (Ne.symm z))
    have L:(l.val:ℝ)≤k:=by exact_mod_cast (show l.val≤k by omega)
    rw [hl,if_pos]
    unfold oddPanelAtom evenPanelStrike
    push_cast
    linarith

theorem squarePanel_cumulative_match {m:ℕ}(k:ℕ)(X:Law m)
    (hm:mu X=mu (oddPanelLaw k))
    (ht:∀ j:Fin k,stop X (evenPanelStrike (j.val+1))=stop (oddPanelLaw k) (evenPanelStrike (j.val+1)))
    (hs:∀ i,0<X.p i→∃ l:Fin (k+1),X.x i=oddPanelAtom l.val):
    ∀ j≤k+1,evenCumulative X j=evenCumulative (oddPanelLaw k) j:=by
  have E(j:ℕ)(hj:j≤k):stop X (evenPanelStrike j)=stop (oddPanelLaw k) (evenPanelStrike j):=by
    cases j with
    | zero=>simpa [evenPanelStrike,stop_zero_eq] using hm
    | succ j=>exact ht ⟨j,by omega⟩
  intro j hj
  by_cases h:j=k+1
  · rw [h,evenCumulative_last X hs,evenCumulative_last _ (oddLaw_support k)]
  have U:j≤k:=by omega
  clear h hj
  induction j with
  | zero=>rw [evenCumulative_zero,evenCumulative_zero]
  | succ j ih=>
    have h1:=odd_law_stop_diff X hs j
    have h2:=odd_law_stop_diff (oddPanelLaw k) (oddLaw_support k) j
    rw [E (j+1) U,E j (by omega)] at h1
    have H:=ih (by omega)
    linarith

theorem oddPanel_cumulative_strict (k:ℕ)(j:Fin (k+1)):
    evenCumulative (oddPanelLaw k) j.val < evenCumulative (oddPanelLaw k) (j.val+1):=by
  unfold evenCumulative
  apply sum_lt_sum
  · intro i hi
    have T:evenPanelStrike j.val≤evenPanelStrike (j.val+1):=by unfold evenPanelStrike;push_cast;linarith
    split_ifs with a b <;> try linarith [(oddPanelLaw k).pp i]
  · refine ⟨j,mem_univ _,?_⟩
    have A:evenPanelStrike j.val<oddPanelAtom j.val:=by unfold oddPanelAtom evenPanelStrike;linarith
    have B:oddPanelAtom j.val<evenPanelStrike (j.val+1):=by unfold oddPanelAtom evenPanelStrike;push_cast;linarith
    change (if oddPanelAtom j.val<evenPanelStrike j.val then (oddPanelLaw k).p j else 0)<
      (if oddPanelAtom j.val<evenPanelStrike (j.val+1) then (oddPanelLaw k).p j else 0)
    rw [if_neg (not_lt.mpr A.le),if_pos B]
    exact oddPanelLaw_p k j

theorem odd_law_mass_each {m k:ℕ}(X:Law m)
    (hs:∀ i,0<X.p i→∃ l:Fin (k+1),X.x i=oddPanelAtom l.val)
    (H:∀ j≤k+1,evenCumulative X j=evenCumulative (oddPanelLaw k) j):
    ∀ j:Fin (k+1),∃ i:Fin m,0<X.p i ∧ X.x i=oddPanelAtom j.val:=by
  intro j
  by_contra hn
  have E:evenCumulative X j.val=evenCumulative X (j.val+1):=by
    unfold evenCumulative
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
      · have L:(l.val:ℝ)+1≤j.val:=by exact_mod_cast a
        have A:oddPanelAtom l.val<evenPanelStrike j.val:=by unfold oddPanelAtom evenPanelStrike;linarith
        have B:oddPanelAtom l.val<evenPanelStrike (j.val+1):=by unfold oddPanelAtom evenPanelStrike;push_cast;linarith
        rw [hl,if_pos A,if_pos B]
      · have L:(j.val:ℝ)+1≤l.val:=by exact_mod_cast a
        have A:evenPanelStrike j.val<oddPanelAtom l.val:=by unfold oddPanelAtom evenPanelStrike;linarith
        have B:evenPanelStrike (j.val+1)<oddPanelAtom l.val:=by unfold oddPanelAtom evenPanelStrike;push_cast;linarith
        rw [hl,if_neg (not_lt.mpr A.le),if_neg (not_lt.mpr B.le)]
  rw [H _ (by omega),H _ (by omega)] at E
  exact (ne_of_lt (oddPanel_cumulative_strict k j)) E

/-- With a second-moment upper bound, the generic k+1 support reduction is
sharp for every k, in contrast to unconstrained panels. -/
theorem squareMomentPanel_requires_kPlusOne {m:ℕ}(k:ℕ)(X:Law m)
    (hm:mu X=mu (oddPanelLaw k))
    (ht:∀ j:Fin k,stop X (evenPanelStrike (j.val+1))=stop (oddPanelLaw k) (evenPanelStrike (j.val+1)))
    (h2:panelSquareMoment X≤panelSquareMoment (oddPanelLaw k)):k+1≤m:=by
  classical
  have hs:=squarePanel_moment_forces_atoms k X hm ht h2
  have C:=squarePanel_cumulative_match k X hm ht hs
  choose i hp hx using odd_law_mass_each X hs C
  have I:Function.Injective i:=by
    intro a b h
    have E:=hx a
    rw [h,hx b] at E
    apply Fin.ext
    unfold oddPanelAtom at E
    exact_mod_cast (show (a.val:ℝ)=b.val by linarith)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective i I

#print axioms odd_law_stop_diff
#print axioms squarePanel_cumulative_match
#print axioms squareMomentPanel_requires_kPlusOne
end
end OrderValue
