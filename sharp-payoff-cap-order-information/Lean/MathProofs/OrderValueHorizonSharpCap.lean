import MathProofs.OrderValueHorizonApproximationRate
namespace OrderValue
open MeasureTheory Filter Topology Set Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Mean-proportional mass regularization, unlike uniform mass smoothing,
requires no cardinality factor in the cap. -/
def capData {n k:ℕ}(D:HorizonMomentData n k)(m:Fin n→ℝ)(B:ℝ):HorizonMomentData n k :=
  (fun i j => (1-m i/B)*D.1 i j + D.2.1 i j/B,D.2)

theorem capMass_nonneg {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)(i:Fin n)(j:Fin k):
    0≤(capData D m B).1 i j:=by
  change 0≤(1-m i/B)*D.1 i j+D.2.1 i j/B
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hB).2 (hm i))) (free_coords h i j).1.1)
    (div_nonneg (free_coords h i j).2.1.1 hB.le)

theorem capMass_sum {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(i:Fin n):
    (∑ j,(capData D m B).1 i j)=1:=by
  change ∑ j,((1-m i/B)*D.1 i j+D.2.1 i j/B)=1
  rw [sum_add_distrib,←mul_sum,←sum_div,show (∑ j,D.1 i j)=1 from (free_sums h i).1,
    show (∑ j,D.2.1 i j)=m i from (free_sums h i).2]
  ring

theorem capMass_bounds {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)(i:Fin n)(j:Fin k):
    D.2.1 i j≤B*(capData D m B).1 i j:=by
  change D.2.1 i j≤B*((1-m i/B)*D.1 i j+D.2.1 i j/B)
  have A:0≤(1-m i/B)*D.1 i j:=mul_nonneg (sub_nonneg.mpr ((div_le_one hB).2 (hm i))) (free_coords h i j).1.1
  have E:B*(D.2.1 i j/B)=D.2.1 i j:=by field_simp
  nlinarith only [mul_nonneg hB.le A,E]

def capLaw {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)(i:Fin n):Law k where
  p:=(capData D m B).1 i
  x:=fun j=>D.2.1 i j/(capData D m B).1 i j
  pp:=capMass_nonneg h hB hm i
  xp:=fun j=>div_nonneg (free_coords h i j).2.1.1 (capMass_nonneg h hB hm i j)
  mass:=capMass_sum h hB i

theorem capLaw_bound {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)(i:Fin n)(j:Fin k):
    (capLaw h hB hm i).x j≤B:=by
  change D.2.1 i j/(capData D m B).1 i j≤B
  rcases eq_or_lt_of_le (capMass_nonneg h hB hm i j) with H|H
  · rw [←H,div_zero]; exact hB.le
  · apply (div_le_iff₀ H).2
    exact capMass_bounds h hB hm i j

theorem capLaw_product {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)(i:Fin n)(j:Fin k):
    (capLaw h hB hm i).p j*(capLaw h hB hm i).x j=D.2.1 i j:=by
  change (capData D m B).1 i j*(D.2.1 i j/(capData D m B).1 i j)=_
  rcases eq_or_lt_of_le (capMass_nonneg h hB hm i j) with H|H
  · rw [←H,zero_mul]
    have K:=capMass_bounds h hB hm i j
    rw [←H,mul_zero] at K
    exact le_antisymm (free_coords h i j).2.1.1 K
  · field_simp

theorem capLaw_mean {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)(i:Fin n):
    mu (capLaw h hB hm i)=m i:=by
  unfold mu
  simp only [capLaw_product h hB hm i]
  exact (free_sums h i).2

theorem capData_eq {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B):
    freeData (capLaw h hB hm)=capData D m B:=by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext i j
      exact capLaw_product h hB hm i j
    · funext i j
      exact (free_coords h i j).2.2.symm

theorem capData_admissible {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B):
    capData D m B∈freeAdmissible m:=by
  rw [←capData_eq h hB hm]
  exact freeData_admissible m _ (capLaw_mean h hB hm)

theorem capStage_lower {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)(i:Fin n)
    {t:ℝ}(ht:0≤t):
    momStage D i t-m i/B*t≤momStage (capData D m B) i t:=by
  have E0:0≤m i/B:=div_nonneg (by rw [←(free_sums h i).2]; exact sum_nonneg (fun j _=>(free_coords h i j).2.1.1)) hB.le
  unfold momStage
  calc
    _ = ∑ j,(max (D.2.1 i j) (D.1 i j*t)-m i/B*D.1 i j*t):=by
      rw [sum_sub_distrib,←sum_mul,←mul_sum,show (∑ j,D.1 i j)=1 from (free_sums h i).1,mul_one]
    _ ≤ _ :=by
      apply sum_le_sum
      intro j hj
      change max (D.2.1 i j) (D.1 i j*t)-m i/B*D.1 i j*t≤
        max (D.2.1 i j) (((1-m i/B)*D.1 i j+D.2.1 i j/B)*t)
      rw [←max_sub_sub_right]
      apply max_le
      · exact (sub_le_self _ (mul_nonneg (mul_nonneg E0 (free_coords h i j).1.1) ht)).trans (le_max_left _ _)
      · apply le_trans _ (le_max_right _ _)
        nlinarith only [mul_nonneg (div_nonneg (free_coords h i j).2.1.1 hB.le) ht]

/-- Every mean-preserving cap regularization moves the stage function
downwards, not just close in absolute value. -/
theorem capStage_upper {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)(i:Fin n)
    {t:ℝ}(ht:0≤t):
    momStage (capData D m B) i t≤momStage D i t:=by
  by_cases Z:m i=0
  · have ZB:∀ j,D.2.1 i j=0:=fun j=>le_antisymm ((free_coords h i j).2.1.2.trans_eq Z) (free_coords h i j).2.1.1
    unfold momStage
    apply sum_le_sum; intro j hj
    change max (D.2.1 i j) (((1-m i/B)*D.1 i j+D.2.1 i j/B)*t)≤_
    simp [Z,ZB j]
  · have m0:0<m i:=lt_of_le_of_ne (by rw [←(free_sums h i).2]; exact sum_nonneg (fun j _=>(free_coords h i j).2.1.1)) (Ne.symm Z)
    let e:=m i/B
    have e0:0≤e:=div_nonneg m0.le hB.le
    have e1:e≤1:=(div_le_one hB).2 (hm i)
    have C (j:Fin k):D.2.1 i j/B=e*(D.2.1 i j/m i):=by dsimp [e]; field_simp [m0.ne',hB.ne']; ring
    have S (j:Fin k):max (D.2.1 i j) ((capData D m B).1 i j*t)≤
        (1-e)*max (D.2.1 i j) (D.1 i j*t)+e*(D.2.1 i j/m i)*max (m i) t:=by
      have A:0≤D.2.1 i j/m i:=div_nonneg (free_coords h i j).2.1.1 m0.le
      have I:(D.2.1 i j/m i)*m i=D.2.1 i j:=by field_simp
      apply max_le
      · have L:=mul_le_mul_of_nonneg_left (le_max_left (D.2.1 i j) (D.1 i j*t)) (sub_nonneg.mpr e1)
        have R:=mul_le_mul_of_nonneg_left (le_max_left (m i) t) (mul_nonneg e0 A)
        nlinarith only [L,R,I,congrArg (fun z=>e*z) I]
      · change ((1-e)*D.1 i j+D.2.1 i j/B)*t≤_
        rw [C j]
        have L:=mul_le_mul_of_nonneg_left (le_max_right (D.2.1 i j) (D.1 i j*t)) (sub_nonneg.mpr e1)
        have R:=mul_le_mul_of_nonneg_left (le_max_right (m i) t) (mul_nonneg e0 A)
        nlinarith only [L,R]
    have MS:m i≤momStage D i t:=by
      unfold momStage
      rw [←show (∑ j,D.2.1 i j)=m i from (free_sums h i).2]
      exact sum_le_sum (fun j _=>le_max_left _ _)
    have TS:t≤momStage D i t:=by
      unfold momStage
      calc
        t = ∑ j,D.1 i j*t:=by rw [←sum_mul,show (∑ j,D.1 i j)=1 from (free_sums h i).1,one_mul]
        _ ≤ _:=sum_le_sum (fun j _=>le_max_right _ _)
    calc
      _ ≤ ∑ j,((1-e)*max (D.2.1 i j) (D.1 i j*t)+e*(D.2.1 i j/m i)*max (m i) t):=sum_le_sum (fun j _=>S j)
      _ = (1-e)*momStage D i t+e*max (m i) t:=by
        unfold momStage
        rw [sum_add_distrib,←mul_sum,←sum_mul,←mul_sum,←sum_div,show (∑ j,D.2.1 i j)=m i from (free_sums h i).2,div_self m0.ne',mul_one]
      _ ≤ _:=by nlinarith only [mul_le_mul_of_nonneg_left (max_le MS TS) e0]

theorem mean_nonneg_of_free {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n):0≤m i:=by
  rw [←(free_sums h i).2]
  exact sum_nonneg (fun j _=>(free_coords h i j).2.1.1)

theorem freeStage_mono {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n){t u:ℝ}(ht:t≤u):
    momStage D i t≤momStage D i u:=by
  exact sum_le_sum (fun j _=>max_le_max_left _ (mul_le_mul_of_nonneg_left ht (free_coords h i j).1.1))

def capError {n:ℕ}(m:Fin n→ℝ)(B:ℝ)(S:Finset (Fin n)):ℝ:=
  (∑ i∈S,m i)-B*(1-∏ i∈S,(1-m i/B))

theorem capError_empty {n:ℕ}(m:Fin n→ℝ)(B:ℝ):capError m B ∅=0:=by simp [capError]
theorem capError_erase {n:ℕ}(m:Fin n→ℝ){B:ℝ}(hB:0<B)
    {S:Finset (Fin n)}{i:Fin n}(hi:i∈S):
    capError m B S=(1-m i/B)*capError m B (S.erase i)+m i/B*(∑ j∈S.erase i,m j):=by
  unfold capError
  have E:=sum_erase_add S m hi
  have P:=prod_erase_mul S (fun j=>1-m j/B) hi
  rw [←E,←P]
  field_simp
  ring

theorem capError_nonneg {n:ℕ}{m:Fin n→ℝ}{B:ℝ}(hB:0<B)
    (m0:∀ i,0≤m i)(hm:∀ i,m i≤B)(S:Finset (Fin n)):0≤capError m B S:=by
  induction S using Finset.induction_on with
  | empty=>simp [capError]
  | @insert i S hi ih=>
    rw [capError_erase m hB (mem_insert_self i S),erase_insert hi]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hB).2 (hm i))) ih)
      (mul_nonneg (div_nonneg (m0 i) hB.le) (sum_nonneg fun j _=>m0 j))

theorem capStage_pair {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)(i:Fin n)
    {t u s A:ℝ}(hu:0≤u)(hut:u≤t)(hT:t≤s)(hA:t-u≤A):
    0≤momStage D i t-momStage (capData D m B) i u ∧
    momStage D i t-momStage (capData D m B) i u≤(1-m i/B)*A+m i/B*s:=by
  have mono:=freeStage_mono h i hut
  have up:=capStage_upper h hB hm i hu
  have lo:=capStage_lower h hB hm i hu
  have lip:=freeStage_lip h i t u
  rw [abs_of_nonneg (sub_nonneg.mpr mono),abs_of_nonneg (sub_nonneg.mpr hut)] at lip
  have e0:0≤m i/B:=div_nonneg (mean_nonneg_of_free h i) hB.le
  have e1:0≤1-m i/B:=sub_nonneg.mpr ((div_le_one hB).2 (hm i))
  refine ⟨by linarith only [mono,up],?_⟩
  have T:=mul_le_mul_of_nonneg_left hT e0
  have Q:=mul_le_mul_of_nonneg_left hA e1
  nlinarith only [lo,lip,T,Q]

theorem hidden_stage_sum_bounds {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(l:ℕ)(S:Finset (Fin n)):
    0≤hiddenStage (momStage D) l S ∧ hiddenStage (momStage D) l S≤∑ i∈S,m i:=by
  induction l generalizing S with
  | zero=>exact ⟨by simp [hiddenStage],by simpa [hiddenStage] using (sum_nonneg fun i (_:i∈S)=>mean_nonneg_of_free h i)⟩
  | succ l ih=>
    simp only [hiddenStage]
    constructor
    · exact div_nonneg (sum_nonneg (fun i _=>freeStage_nonneg h i _)) (Nat.cast_nonneg _)
    · by_cases T:S.card=0
      · have E:S=∅:=card_eq_zero.mp T
        simp [E]
      · have C:(0:ℝ)<S.card:=by exact_mod_cast Nat.pos_of_ne_zero T
        apply (div_le_iff₀ C).2
        calc
          _ ≤ ∑ i∈S,(∑ j∈S,m j):=by
            apply sum_le_sum
            intro i hi
            have H:=ih (S.erase i)
            have U:=freeStage_upper h i H.1
            have E:=sum_erase_add S m hi
            linarith only [U,H.2,E]
          _ = _ :=by rw [sum_const,nsmul_eq_mul]; ring

theorem hidden_cap_error {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)
    (l:ℕ)(S:Finset (Fin n)):
    0≤hiddenStage (momStage D) l S-hiddenStage (momStage (capData D m B)) l S ∧
    hiddenStage (momStage D) l S-hiddenStage (momStage (capData D m B)) l S≤capError m B S:=by
  have G:=capData_admissible h hB hm
  induction l generalizing S with
  | zero=>simp only [hiddenStage,sub_self,le_refl,true_and]; exact capError_nonneg hB (mean_nonneg_of_free h) hm S
  | succ l ih=>
    simp only [hiddenStage,←sub_div,←sum_sub_distrib]
    by_cases C:S.card=0
    · have E:S=∅:=card_eq_zero.mp C
      simp [E,capError_empty]
    · have CP:(0:ℝ)<S.card:=by exact_mod_cast Nat.pos_of_ne_zero C
      have P (i:Fin n)(hi:i∈S):0≤momStage D i (hiddenStage (momStage D) l (S.erase i))-
          momStage (capData D m B) i (hiddenStage (momStage (capData D m B)) l (S.erase i)) ∧
          momStage D i (hiddenStage (momStage D) l (S.erase i))-
          momStage (capData D m B) i (hiddenStage (momStage (capData D m B)) l (S.erase i))≤capError m B S:=by
        have I:=ih (S.erase i)
        have H:=hidden_stage_sum_bounds h l (S.erase i)
        have U:=hidden_stage_sum_bounds G l (S.erase i)
        have E:=capStage_pair h hB hm i U.1 (sub_nonneg.mp I.1) H.2 I.2
        rw [←capError_erase m hB hi] at E
        exact E
      constructor
      · exact div_nonneg (sum_nonneg (fun i hi=>(P i hi).1)) CP.le
      · apply (div_le_iff₀ CP).2
        calc
          _ ≤ ∑ i∈S,capError m B S:=sum_le_sum (fun i hi=>(P i hi).2)
          _ = _:=by rw [sum_const,nsmul_eq_mul]; ring

theorem revealed_stage_sum_bounds {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(L:List (Fin n))(ND:L.Nodup):
    0≤revealedStage (momStage D) L ∧ revealedStage (momStage D) L≤∑ i∈L.toFinset,m i:=by
  induction L with
  | nil=>simp [revealedStage]
  | cons i L ih=>
    have H:=ih (List.nodup_cons.mp ND).2
    have I:i∉L.toFinset:=by simpa using (List.nodup_cons.mp ND).1
    simp only [revealedStage,List.toFinset_cons,sum_insert I]
    exact ⟨freeStage_nonneg h _ _,by linarith only [freeStage_upper h i H.1,H.2]⟩

theorem revealed_cap_error {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)
    (L:List (Fin n))(ND:L.Nodup):
    0≤revealedStage (momStage D) L-revealedStage (momStage (capData D m B)) L ∧
    revealedStage (momStage D) L-revealedStage (momStage (capData D m B)) L≤capError m B L.toFinset:=by
  have G:=capData_admissible h hB hm
  induction L with
  | nil=>simp [revealedStage,capError_empty]
  | cons i L ih=>
    have I:i∉L.toFinset:=by simpa using (List.nodup_cons.mp ND).1
    have P:=ih (List.nodup_cons.mp ND).2
    have H:=revealed_stage_sum_bounds h L (List.nodup_cons.mp ND).2
    have U:=revealed_stage_sum_bounds G L (List.nodup_cons.mp ND).2
    have E:=capStage_pair h hB hm i U.1 (sub_nonneg.mp P.1) H.2 P.2
    have C:=capError_erase m hB (S:=insert i L.toFinset) (mem_insert_self i L.toFinset)
    rw [erase_insert I] at C
    simpa only [revealedStage,List.toFinset_cons,C] using E

theorem revealedOrder_diff_bounds {n:ℕ}{F G:Fin n→ℝ→ℝ}{A C:ℝ}
    (h:∀ L:List (Fin n),L.Nodup→L.toFinset=Finset.univ→
      A≤revealedStage F L-revealedStage G L ∧ revealedStage F L-revealedStage G L≤C):
    A≤revealedOrder F-revealedOrder G ∧ revealedOrder F-revealedOrder G≤C:=by
  let L:=((Finset.univ:Finset (Fin n)).toList.permutations)
  have H (l:List (Fin n))(hl:l∈L):
      A≤revealedStage F l-revealedStage G l ∧ revealedStage F l-revealedStage G l≤C:=by
    have P:=List.mem_permutations.mp hl
    have N:l.Nodup:=P.nodup_iff.mpr (Finset.nodup_toList _)
    have T:l.toFinset=Finset.univ:=by
      ext i
      simpa only [List.mem_toFinset,Finset.mem_toList] using P.mem_iff (a:=i)
    exact h l N T
  have K (L':List (List (Fin n)))(h':∀ l∈L',
      A≤revealedStage F l-revealedStage G l ∧ revealedStage F l-revealedStage G l≤C):
      A*L'.length≤(L'.map (revealedStage F)).sum-(L'.map (revealedStage G)).sum ∧
      (L'.map (revealedStage F)).sum-(L'.map (revealedStage G)).sum≤C*L'.length:=by
    induction L' with
    | nil=>simp
    | cons l L' ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      have E:=h' l (by simp)
      have I:=ih (fun l hl=>h' l (by simp [hl]))
      constructor <;> linarith only [E.1,E.2,I.1,I.2]
  have P:L.length=n.factorial:=by simp [L,List.length_permutations]
  have B:=K L H
  rw [P] at B
  unfold revealedOrder
  change A≤(L.map (revealedStage F)).sum/(n.factorial:ℝ)-(L.map (revealedStage G)).sum/(n.factorial:ℝ) ∧ _
  rw [←sub_div]
  have fact:(0:ℝ)<n.factorial:=by positivity
  exact ⟨(le_div_iff₀ fact).2 B.1,(div_le_iff₀ fact).2 B.2⟩

/-- Exact uniform error on the full joint attainable region. -/
theorem compactified_sharp_cap_upper {n k:ℕ}{m:Fin n→ℝ}
    (D:HorizonMomentData n k)(h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B):
    ∃ W:Fin n→Law k, (∀ i,mu (W i)=m i) ∧ (∀ i j,(W i).x j≤B) ∧
    (0≤momHidden D-hiddenOrder (fun i=>stop (W i)) ∧ momHidden D-hiddenOrder (fun i=>stop (W i))≤capError m B Finset.univ) ∧
    (0≤momRevealed D-revealedOrder (fun i=>stop (W i)) ∧ momRevealed D-revealedOrder (fun i=>stop (W i))≤capError m B Finset.univ):=by
  let W:=capLaw h hB hm
  have E:(fun i=>stop (W i))=momStage (capData D m B):=by
    rw [←capData_eq h hB hm,freeData_stage]
  refine ⟨W,capLaw_mean h hB hm,capLaw_bound h hB hm,?_,?_⟩
  · rw [E]
    exact hidden_cap_error h hB hm n Finset.univ
  · rw [E]
    exact revealedOrder_diff_bounds (fun L N T=>by simpa only [T] using revealed_cap_error h hB hm L N)

def capBenchmark {n:ℕ}(m:Fin n→ℝ)(B:ℝ)(S:Finset (Fin n)):ℝ:=
  B*(1-∏ i∈S,(1-m i/B))

theorem capBenchmark_bounds {n:ℕ}{m:Fin n→ℝ}{B:ℝ}(hB:0<B)
    (m0:∀ i,0≤m i)(hm:∀ i,m i≤B)(S:Finset (Fin n)):
    0≤capBenchmark m B S ∧ capBenchmark m B S≤B:=by
  have P0:0≤∏ i∈S,(1-m i/B):=prod_nonneg (fun i _=>sub_nonneg.mpr ((div_le_one hB).2 (hm i)))
  have P1:∏ i∈S,(1-m i/B)≤1:=prod_le_one (fun i _=>sub_nonneg.mpr ((div_le_one hB).2 (hm i)))
    (fun i _=>sub_le_self _ (div_nonneg (m0 i) hB.le))
  unfold capBenchmark
  exact ⟨mul_nonneg hB.le (sub_nonneg.mpr P1),by nlinarith only [mul_nonneg hB.le P0]⟩

theorem capBenchmark_erase {n:ℕ}(m:Fin n→ℝ){B:ℝ}(hB:0<B)
    {S:Finset (Fin n)}{i:Fin n}(hi:i∈S):
    capBenchmark m B S=m i+(1-m i/B)*capBenchmark m B (S.erase i):=by
  unfold capBenchmark
  rw [←prod_erase_mul S (fun j=>1-m j/B) hi]
  field_simp
  ring

theorem bounded_stage_chord {k:ℕ}(W:Law k){B t:ℝ}(hB:0<B)(ht:0≤t)(hT:t≤B)
    (hb:∀ j,W.x j≤B):stop W t≤mu W+(1-mu W/B)*t:=by
  unfold stop
  calc
    _ ≤ ∑ j,W.p j*(W.x j+(1-W.x j/B)*t):=by
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (W.pp j)
      apply max_le
      · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ((div_le_one hB).2 (hb j))) ht)
      · have A:0≤W.x j*(1-t/B):=mul_nonneg (W.xp j) (sub_nonneg.mpr ((div_le_one hB).2 hT))
        calc
          t ≤ t+W.x j*(1-t/B):=le_add_of_nonneg_right A
          _ = _:=by ring
    _ = _ :=by
      unfold mu
      calc
        _ = ∑ j,(W.p j*W.x j+(W.p j-W.p j*W.x j/B)*t):=by
          apply sum_congr rfl
          intro j hj
          ring
        _ = _:=by rw [sum_add_distrib,←sum_mul,sum_sub_distrib,←sum_div,W.mass]

theorem bounded_hidden_benchmark {n k:ℕ}{m:Fin n→ℝ}(W:Fin n→Law k)
    {B:ℝ}(hB:0<B)(hm:∀ i,mu (W i)=m i)(hb:∀ i j,(W i).x j≤B)
    (m0:∀ i,0≤m i)(m1:∀ i,m i≤B)(l:ℕ)(S:Finset (Fin n)):
    0≤hiddenStage (fun i=>stop (W i)) l S ∧
    hiddenStage (fun i=>stop (W i)) l S≤capBenchmark m B S:=by
  induction l generalizing S with
  | zero=>exact ⟨by simp [hiddenStage],by simpa [hiddenStage] using (capBenchmark_bounds hB m0 m1 S).1⟩
  | succ l ih=>
    simp only [hiddenStage]
    constructor
    · exact div_nonneg (sum_nonneg (fun i _=>sum_nonneg (fun j _=>mul_nonneg ((W i).pp j) ((W i).xp j |>.trans (le_max_left _ _))))) (Nat.cast_nonneg _)
    · by_cases T:S.card=0
      · have E:S=∅:=card_eq_zero.mp T
        simp [E,capBenchmark]
      · have C:(0:ℝ)<S.card:=by exact_mod_cast Nat.pos_of_ne_zero T
        apply (div_le_iff₀ C).2
        calc
          _ ≤ ∑ i∈S,capBenchmark m B S:=by
            apply sum_le_sum
            intro i hi
            have H:=ih (S.erase i)
            have U:=bounded_stage_chord (W i) hB H.1 (H.2.trans (capBenchmark_bounds hB m0 m1 _).2) (hb i)
            rw [hm i] at U
            rw [capBenchmark_erase m hB hi]
            exact U.trans (add_le_add_left (mul_le_mul_of_nonneg_left H.2 (sub_nonneg.mpr ((div_le_one hB).2 (m1 i)))) _)
          _ = _:=by rw [sum_const,nsmul_eq_mul]; ring

theorem bounded_revealed_benchmark {n k:ℕ}{m:Fin n→ℝ}(W:Fin n→Law k)
    {B:ℝ}(hB:0<B)(hm:∀ i,mu (W i)=m i)(hb:∀ i j,(W i).x j≤B)
    (m0:∀ i,0≤m i)(m1:∀ i,m i≤B)(L:List (Fin n))(ND:L.Nodup):
    0≤revealedStage (fun i=>stop (W i)) L ∧
    revealedStage (fun i=>stop (W i)) L≤capBenchmark m B L.toFinset:=by
  induction L with
  | nil=>simp [revealedStage,capBenchmark]
  | cons i L ih=>
    have H:=ih (List.nodup_cons.mp ND).2
    have I:i∉L.toFinset:=by simpa using (List.nodup_cons.mp ND).1
    have U:=bounded_stage_chord (W i) hB H.1 (H.2.trans (capBenchmark_bounds hB m0 m1 _).2) (hb i)
    rw [hm i] at U
    simp only [revealedStage,List.toFinset_cons]
    have C:=capBenchmark_erase m hB (S:=insert i L.toFinset) (mem_insert_self i L.toFinset)
    rw [erase_insert I] at C
    rw [C]
    exact ⟨sum_nonneg (fun j _=>mul_nonneg ((W i).pp j) ((W i).xp j |>.trans (le_max_left _ _))),
      U.trans (add_le_add_left (mul_le_mul_of_nonneg_left H.2 (sub_nonneg.mpr ((div_le_one hB).2 (m1 i)))) _)⟩

def pureGhost {n k:ℕ}(m:Fin n→ℝ):HorizonMomentData n k:=
  (fun _ j=>if j.val=0 then 1 else 0,
    fun i j=>if j.val=1 then m i else 0,0)

theorem pureGhost_admissible {n k:ℕ}{m:Fin n→ℝ}(hk:2≤k)
    (m0:∀ i,0≤m i):pureGhost (k:=k) m∈freeAdmissible m:=by
  refine ⟨?_,?_⟩
  · unfold freeBox momBox
    refine ⟨?_,?_,?_⟩
    · intro i hi j hj
      change 0≤(if j.val=0 then 1 else 0:ℝ) ∧ (if j.val=0 then 1 else 0:ℝ)≤1 
      split_ifs <;> norm_num
    · intro i hi j hj
      change 0≤(if j.val=1 then m i else 0) ∧ (if j.val=1 then m i else 0)≤m i 
      split_ifs <;> simp [m0 i]
    · intro i hi j hj
      simp [pureGhost]
  · apply mem_iInter.mpr
    intro i
    change (∑ j:Fin k, (if j.val=0 then 1 else 0:ℝ))=1 ∧
      (∑ j:Fin k,(if j.val=1 then m i else 0))=m i
    have H0:0<k:=by omega
    have H1:1<k:=by omega
    have E0 (j:Fin k):j.val=0 ↔ j=⟨0,H0⟩:=by simp [Fin.ext_iff]
    have E1 (j:Fin k):j.val=1 ↔ j=⟨1,H1⟩:=by simp [Fin.ext_iff]
    simp [E0,E1]

theorem pureGhost_stage {n k:ℕ}{m:Fin n→ℝ}(hk:2≤k)(m0:∀ i,0≤m i)
    (i:Fin n){t:ℝ}(ht:0≤t):
    momStage (pureGhost (k:=k) m) i t=m i+t:=by
  have H0:0<k:=by omega
  have H1:1<k:=by omega
  have E0 (j:Fin k):j.val=0 ↔ j=⟨0,H0⟩:=by simp [Fin.ext_iff]
  have E1 (j:Fin k):j.val=1 ↔ j=⟨1,H1⟩:=by simp [Fin.ext_iff]
  calc
    _ = ∑ j:Fin k,((if j.val=1 then m i else 0)+(if j.val=0 then t else 0)):=by
      unfold momStage pureGhost
      apply sum_congr rfl
      intro j hj
      simp only
      split_ifs with H H' <;> simp_all
    _ = _ :=by rw [sum_add_distrib]; simp [E0,E1]

theorem pureGhost_hidden {n k:ℕ}{m:Fin n→ℝ}(hk:2≤k)(m0:∀ i,0≤m i)
    (l:ℕ)(S:Finset (Fin n))(hl:S.card≤l):
    hiddenStage (momStage (pureGhost (k:=k) m)) l S=∑ i∈S,m i:=by
  induction l generalizing S with
  | zero=>have E:S=∅:=card_eq_zero.mp (Nat.eq_zero_of_le_zero hl); simp [E,hiddenStage]
  | succ l ih=>
    by_cases C:S.card=0
    · have E:S=∅:=card_eq_zero.mp C; simp [E,hiddenStage]
    · have CP:(0:ℝ)<S.card:=by exact_mod_cast Nat.pos_of_ne_zero C
      unfold hiddenStage
      apply (div_eq_iff CP.ne').2
      calc
        _ = ∑ i∈S,(∑ j∈S,m j):=by
          apply sum_congr rfl
          intro i hi
          have E:(S.erase i).card≤l:=by rw [card_erase_of_mem hi]; omega
          rw [ih _ E,pureGhost_stage hk m0 i (sum_nonneg (fun j _=>m0 j))]
          have J:=sum_erase_add S m hi
          linarith only [J]
        _ = _:=by rw [sum_const,nsmul_eq_mul]; ring

theorem pureGhost_revealed {n k:ℕ}{m:Fin n→ℝ}(hk:2≤k)(m0:∀ i,0≤m i)
    (L:List (Fin n))(ND:L.Nodup):
    revealedStage (momStage (pureGhost (k:=k) m)) L=∑ i∈L.toFinset,m i:=by
  induction L with
  | nil=>simp [revealedStage]
  | cons i L ih=>
    have H:=ih (List.nodup_cons.mp ND).2
    have I:i∉L.toFinset:=by simpa using (List.nodup_cons.mp ND).1
    simp only [revealedStage,List.toFinset_cons,sum_insert I,H,pureGhost_stage hk m0 i (sum_nonneg (fun j _=>m0 j))]

/-- At the pure escaped-mean boundary, both coordinates are separated from
every payoff-capped law by the same sharp error. -/
theorem compactified_sharp_cap_lower {n k:ℕ}{m:Fin n→ℝ}(hk:2≤k)
    {B:ℝ}(hB:0<B)(m0:∀ i,0≤m i)(m1:∀ i,m i≤B):
    ∃ D:HorizonMomentData n k,D∈freeAdmissible m ∧
      (∀ W:Fin n→Law k, (∀ i,mu (W i)=m i)→(∀ i j,(W i).x j≤B)→
        capError m B Finset.univ≤momHidden D-hiddenOrder (fun i=>stop (W i)) ∧
        capError m B Finset.univ≤momRevealed D-revealedOrder (fun i=>stop (W i))):=by
  refine ⟨pureGhost m,pureGhost_admissible hk m0,?_⟩
  intro W E Q
  constructor
  · have H:=bounded_hidden_benchmark W hB E Q m0 m1 n Finset.univ
    unfold momHidden hiddenOrder
    rw [pureGhost_hidden hk m0 n Finset.univ (by simp)]
    unfold capError
    change (∑ i:Fin n,m i)-capBenchmark m B Finset.univ≤_
    linarith only [H.2]
  · have A (L:List (Fin n))(ND:L.Nodup)(T:L.toFinset=Finset.univ):
        capError m B Finset.univ≤revealedStage (momStage (pureGhost (k:=k) m)) L-revealedStage (fun i=>stop (W i)) L ∧
        revealedStage (momStage (pureGhost (k:=k) m)) L-revealedStage (fun i=>stop (W i)) L≤∑ i:Fin n,m i:=by
      have H:=bounded_revealed_benchmark W hB E Q m0 m1 L ND
      rw [T] at H
      rw [pureGhost_revealed hk m0 L ND,T]
      unfold capError
      change (∑ i:Fin n,m i)-capBenchmark m B Finset.univ≤_ ∧ _
      constructor <;> linarith only [H.1,H.2]
    exact (revealedOrder_diff_bounds A).1

theorem abstract_hidden_benchmark {n:ℕ}{m:Fin n→ℝ}(F:Fin n→ℝ→ℝ)
    {B:ℝ}(hB:0<B)(hb:∀ i t,0≤t→t≤B→0≤F i t ∧ F i t≤m i+(1-m i/B)*t)
    (m0:∀ i,0≤m i)(m1:∀ i,m i≤B)(l:ℕ)(S:Finset (Fin n)):
    0≤hiddenStage F l S ∧
    hiddenStage F l S≤capBenchmark m B S:=by
  induction l generalizing S with
  | zero=>exact ⟨by simp [hiddenStage],by simpa [hiddenStage] using (capBenchmark_bounds hB m0 m1 S).1⟩
  | succ l ih=>
    simp only [hiddenStage]
    constructor
    · apply div_nonneg _ (Nat.cast_nonneg _)
      apply sum_nonneg
      intro i hi
      have H:=ih (S.erase i)
      exact (hb i _ H.1 (H.2.trans (capBenchmark_bounds hB m0 m1 _).2)).1
    · by_cases T:S.card=0
      · have E:S=∅:=card_eq_zero.mp T
        simp [E,capBenchmark]
      · have C:(0:ℝ)<S.card:=by exact_mod_cast Nat.pos_of_ne_zero T
        apply (div_le_iff₀ C).2
        calc
          _ ≤ ∑ i∈S,capBenchmark m B S:=by
            apply sum_le_sum
            intro i hi
            have H:=ih (S.erase i)
            have U:=(hb i _ H.1 (H.2.trans (capBenchmark_bounds hB m0 m1 _).2)).2
            rw [capBenchmark_erase m hB hi]
            exact U.trans (add_le_add_left (mul_le_mul_of_nonneg_left H.2 (sub_nonneg.mpr ((div_le_one hB).2 (m1 i)))) _)
          _ = _:=by rw [sum_const,nsmul_eq_mul]; ring

theorem abstract_revealed_benchmark {n:ℕ}{m:Fin n→ℝ}(F:Fin n→ℝ→ℝ)
    {B:ℝ}(hB:0<B)(hb:∀ i t,0≤t→t≤B→0≤F i t ∧ F i t≤m i+(1-m i/B)*t)
    (m0:∀ i,0≤m i)(m1:∀ i,m i≤B)(L:List (Fin n))(ND:L.Nodup):
    0≤revealedStage F L ∧
    revealedStage F L≤capBenchmark m B L.toFinset:=by
  induction L with
  | nil=>simp [revealedStage,capBenchmark]
  | cons i L ih=>
    have H:=ih (List.nodup_cons.mp ND).2
    have I:i∉L.toFinset:=by simpa using (List.nodup_cons.mp ND).1
    have V:=hb i _ H.1 (H.2.trans (capBenchmark_bounds hB m0 m1 _).2)
    have U:=V.2
    simp only [revealedStage,List.toFinset_cons]
    have C:=capBenchmark_erase m hB (S:=insert i L.toFinset) (mem_insert_self i L.toFinset)
    rw [erase_insert I] at C
    rw [C]
    exact ⟨V.1,
      U.trans (add_le_add_left (mul_le_mul_of_nonneg_left H.2 (sub_nonneg.mpr ((div_le_one hB).2 (m1 i)))) _)⟩

theorem horizonSize_ge_two {n:ℕ}(hn:2≤n):2≤horizonSize n:=by
  unfold horizonSize sharpPanelSize horizonPanelBound
  have E:1∈Finset.Icc 1 (n-1):=by simp; omega
  have M:(n-1).descFactorial 1≤∑ r∈Finset.Icc 1 (n-1),(n-1).descFactorial r:=
    single_le_sum (fun _ _=>Nat.zero_le _) E
  simp at M
  omega

theorem integral_bounded_stage_chord {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)
    [IsProbabilityMeasure P] (X:Ω→ℝ)(ix:Integrable X P)
    {B t m:ℝ}(hB:0<B)(ht:0≤t)(hT:t≤B)
    (pb:∀ᵐ x ∂P,0≤X x ∧ X x≤B)(hm:integralStage P X 0=m):
    0 ≤ integralStage P X t ∧ integralStage P X t≤m+(1-m/B)*t:=by
  have M:(∫ x,X x ∂P)=m:=by
    rw [←hm]
    unfold integralStage
    apply integral_congr_ae
    filter_upwards [pb] with x hx
    exact (max_eq_left hx.1).symm
  constructor
  · exact integral_nonneg_of_ae (Eventually.of_forall (fun x=>ht.trans (le_max_right _ _)))
  · let G:Ω→ℝ:=fun x=>X x+(1-X x/B)*t
    have I:Integrable G P:=ix.add (((integrable_const 1).sub (ix.div_const B)).mul_const t)
    have E:∀ᵐ x ∂P,max (X x) t≤G x:=by
      filter_upwards [pb] with x hx
      apply max_le
      · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ((div_le_one hB).2 hx.2)) ht)
      · have A:0≤X x*(1-t/B):=mul_nonneg hx.1 (sub_nonneg.mpr ((div_le_one hB).2 hT))
        calc
          t ≤ t+X x*(1-t/B):=le_add_of_nonneg_right A
          _ = G x:=by dsimp [G]; ring
    have R:=integral_mono_ae (integrable_stage_max P ix t) I E
    apply R.trans
    have J:Integrable (fun x:Ω=>1-X x/B) P:=(integrable_const 1).sub (ix.div_const B)
    have K:Integrable (fun x:Ω=>(1-X x/B)*t) P:=J.mul_const t
    have I1:(∫ x,G x ∂P)=(∫ x,X x ∂P)+(∫ x,(1-X x/B)*t ∂P):=integral_add ix K
    have I2:(∫ x,(1-X x/B)*t ∂P)=(∫ x,1-X x/B ∂P)*t:=by rw [integral_mul_const]
    have I3:(∫ x,1-X x/B ∂P)=(∫ _ : Ω, (1:ℝ) ∂P)-(∫ x,X x/B ∂P):=integral_sub (integrable_const 1) (ix.div_const B)
    have I4:(∫ x,X x/B ∂P)=(∫ x,X x ∂P)/B:=by rw [integral_div]
    rw [I1,I2,I3,I4,integral_const,M]
    simp


theorem integral_cap_sharp_lower {n:ℕ}{m:Fin n→ℝ}(hn:2≤n)
    {B:ℝ}(hB:0<B)(m0:∀ i,0≤m i)(m1:∀ i,m i≤B):
    ∃ D:HorizonMomentData n (horizonSize n),D∈freeAdmissible m ∧
      ∀ (P:Fin n→Measure ℝ)(X:Fin n→ℝ→ℝ),
        (∀ i,IsProbabilityMeasure (P i))→(∀ i,Integrable (X i) (P i))→
        (∀ i,∀ᵐ x ∂P i,0≤X i x ∧ X i x≤B)→(∀ i,integralStage (P i) (X i) 0=m i)→
        capError m B Finset.univ≤momHidden D-hiddenOrder (fun i=>integralStage (P i) (X i)) ∧
        capError m B Finset.univ≤momRevealed D-revealedOrder (fun i=>integralStage (P i) (X i)):=by
  have hk:=horizonSize_ge_two hn
  refine ⟨pureGhost m,pureGhost_admissible hk m0,?_⟩
  intro P X prob ix px mx
  letI : ∀ i,IsProbabilityMeasure (P i):=prob
  let F:=fun i=>integralStage (P i) (X i)
  have st (i:Fin n)(t:ℝ)(ht:0≤t)(hT:t≤B):0≤F i t ∧ F i t≤m i+(1-m i/B)*t:=
    integral_bounded_stage_chord (P i) (X i) (ix i) hB ht hT (px i) (mx i)
  constructor
  · have H:=abstract_hidden_benchmark F hB st m0 m1 n Finset.univ
    unfold momHidden hiddenOrder
    rw [pureGhost_hidden hk m0 n Finset.univ (by simp)]
    unfold capError
    change (∑ i:Fin n,m i)-capBenchmark m B Finset.univ≤_
    linarith only [H.2]
  · have A (L:List (Fin n))(ND:L.Nodup)(T:L.toFinset=Finset.univ):
        capError m B Finset.univ≤revealedStage (momStage (pureGhost (k:=horizonSize n) m)) L-revealedStage F L ∧
        revealedStage (momStage (pureGhost (k:=horizonSize n) m)) L-revealedStage F L≤∑ i:Fin n,m i:=by
      have H:=abstract_revealed_benchmark F hB st m0 m1 L ND
      rw [T] at H
      rw [pureGhost_revealed hk m0 L ND,T]
      unfold capError
      change (∑ i:Fin n,m i)-capBenchmark m B Finset.univ≤_ ∧ _
      constructor <;> linarith only [H.1,H.2]
    exact (revealedOrder_diff_bounds A).1

/-- Sharp one-sided distance from the unrestricted closed payoff region to
the capped region, with no change in means or number of compression slots. -/
theorem closure_sharp_cap_upper {n:ℕ}{m:Fin n→ℝ}{B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)
    (y:ℝ×ℝ)(hy:y∈closure (horizonPairs m)):
    ∃ W:Fin n→Law (horizonSize n),(∀ i,mu (W i)=m i) ∧ (∀ i j,(W i).x j≤B) ∧
      (0≤y.1-hiddenOrder (fun i=>stop (W i)) ∧ y.1-hiddenOrder (fun i=>stop (W i))≤capError m B Finset.univ) ∧
      (0≤y.2-revealedOrder (fun i=>stop (W i)) ∧ y.2-revealedOrder (fun i=>stop (W i))≤capError m B Finset.univ):=by
  rw [horizonPairs_closure_eq] at hy
  obtain ⟨D,hD,rfl⟩:=hy
  exact compactified_sharp_cap_upper D hD hB hm

theorem closure_sharp_cap_lower {n:ℕ}{m:Fin n→ℝ}(hn:2≤n)
    {B:ℝ}(hB:0<B)(m0:∀ i,0≤m i)(m1:∀ i,m i≤B):
    ∃ y:ℝ×ℝ,y∈closure (horizonPairs m) ∧
      ∀ (P:Fin n→Measure ℝ)(X:Fin n→ℝ→ℝ),
        (∀ i,IsProbabilityMeasure (P i))→(∀ i,Integrable (X i) (P i))→
        (∀ i,∀ᵐ x ∂P i,0≤X i x ∧ X i x≤B)→(∀ i,integralStage (P i) (X i) 0=m i)→
        capError m B Finset.univ≤y.1-hiddenOrder (fun i=>integralStage (P i) (X i)) ∧
        capError m B Finset.univ≤y.2-revealedOrder (fun i=>integralStage (P i) (X i)):=by
  obtain ⟨D,hD,H⟩:=integral_cap_sharp_lower hn hB m0 m1
  refine ⟨freeValues D,?_,H⟩
  rw [horizonPairs_closure_eq]
  exact ⟨D,hD,rfl⟩

#print axioms closure_sharp_cap_upper
#print axioms closure_sharp_cap_lower
#print axioms horizonSize_ge_two
#print axioms integral_bounded_stage_chord
#print axioms integral_cap_sharp_lower
#print axioms capLaw_bound
#print axioms capLaw_mean
#print axioms capStage_lower
#print axioms capStage_upper
#print axioms capError_erase
#print axioms hidden_cap_error
#print axioms revealed_cap_error
#print axioms compactified_sharp_cap_upper
#print axioms bounded_hidden_benchmark
#print axioms bounded_revealed_benchmark
#print axioms pureGhost_admissible
#print axioms pureGhost_stage
#print axioms compactified_sharp_cap_lower
end
end OrderValue
