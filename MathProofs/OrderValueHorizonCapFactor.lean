import MathProofs.OrderValueHorizonSharpCap
namespace OrderValue
open MeasureTheory Filter Topology Set Finset
noncomputable section
set_option maxHeartbeats 1500000

def capFactor {n:ℕ}(m:Fin n→ℝ)(B:ℝ)(S:Finset (Fin n)):ℝ:=
  ∏ i∈S,(1-m i/B)

theorem capFactor_bounds {n:ℕ}{m:Fin n→ℝ}{B:ℝ}(hB:0<B)
    (m0:∀ i,0≤m i)(m1:∀ i,m i≤B)(S:Finset (Fin n)):
    0≤capFactor m B S ∧ capFactor m B S≤1:=by
  constructor
  · exact prod_nonneg (fun i _=>sub_nonneg.mpr ((div_le_one hB).2 (m1 i)))
  · exact prod_le_one (fun i _=>sub_nonneg.mpr ((div_le_one hB).2 (m1 i)))
      (fun i _=>sub_le_self _ (div_nonneg (m0 i) hB.le))

theorem capFactor_erase {n:ℕ}(m:Fin n→ℝ)(B:ℝ)
    {S:Finset (Fin n)}{i:Fin n}(hi:i∈S):
    capFactor m B S=(1-m i/B)*capFactor m B (S.erase i):=by
  unfold capFactor
  rw [←prod_erase_mul S (fun j=>1-m j/B) hi,mul_comm]

theorem capFactor_union_bound {n:ℕ}{m:Fin n→ℝ}{B:ℝ}(hB:0<B)
    (m0:∀ i,0≤m i)(m1:∀ i,m i≤B)(S:Finset (Fin n)):
    1-capFactor m B S≤(∑ i∈S,m i)/B:=by
  induction S using Finset.induction_on with
  | empty=>simp [capFactor]
  | @insert i S hi ih=>
    rw [capFactor_erase m B (mem_insert_self i S),erase_insert hi,sum_insert hi,add_div]
    have E:=capFactor_bounds hB m0 m1 S
    have H:=mul_le_mul_of_nonneg_left E.2 (div_nonneg (m0 i) hB.le)
    linarith only [ih,H]

theorem freeStage_scale_lower {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n)(t:ℝ){c:ℝ}(c0:0≤c)(c1:c≤1):
    c*momStage D i t≤momStage D i (c*t):=by
  unfold momStage
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  rw [mul_max_of_nonneg _ _ c0]
  apply max_le_max
  · exact mul_le_of_le_one_left (free_coords h i j).2.1.1 c1
  · ring_nf; rfl

theorem capStage_relative {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)(i:Fin n)
    {c t u:ℝ}(c0:0≤c)(c1:c≤1)(ht:0≤t)(hu:c*t≤u):
    (1-m i/B)*c*momStage D i t≤momStage (capData D m B) i u:=by
  have E:=capData_admissible h hB hm
  have A:=capStage_lower h hB hm i ht
  have T:t≤momStage D i t:=by
    unfold momStage
    calc
      t = ∑ j,D.1 i j*t:=by rw [←sum_mul,show (∑ j,D.1 i j)=1 from (free_sums h i).1,one_mul]
      _ ≤ _:=sum_le_sum (fun j _=>le_max_right _ _)
  have e0:0≤m i/B:=div_nonneg (mean_nonneg_of_free h i) hB.le
  have H: (1-m i/B)*momStage D i t≤momStage (capData D m B) i t:=by
    linarith only [A,mul_le_mul_of_nonneg_left T e0]
  calc
    _ = c*((1-m i/B)*momStage D i t):=by ring
    _ ≤ c*momStage (capData D m B) i t:=mul_le_mul_of_nonneg_left H c0
    _ ≤ momStage (capData D m B) i (c*t):=freeStage_scale_lower E i t c0 c1
    _ ≤ _:=freeStage_mono E i hu

theorem hidden_cap_factor {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)
    (l:ℕ)(S:Finset (Fin n)):
    capFactor m B S*hiddenStage (momStage D) l S≤hiddenStage (momStage (capData D m B)) l S:=by
  induction l generalizing S with
  | zero=>simp [hiddenStage]
  | succ l ih=>
    simp only [hiddenStage,←mul_div_assoc,mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro i hi
    have C:=capFactor_bounds hB (mean_nonneg_of_free h) hm (S.erase i)
    have T:=hidden_stage_sum_bounds h l (S.erase i)
    have U:=capStage_relative h hB hm i C.1 C.2 T.1 (ih (S.erase i))
    rw [capFactor_erase m B hi]
    exact U

theorem revealed_cap_factor {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)
    (L:List (Fin n))(ND:L.Nodup):
    capFactor m B L.toFinset*revealedStage (momStage D) L≤revealedStage (momStage (capData D m B)) L:=by
  induction L with
  | nil=>simp [revealedStage]
  | cons i L ih=>
    have I:i∉L.toFinset:=by simpa using (List.nodup_cons.mp ND).1
    have P:=ih (List.nodup_cons.mp ND).2
    have H:=revealed_stage_sum_bounds h L (List.nodup_cons.mp ND).2
    have C:=capFactor_bounds hB (mean_nonneg_of_free h) hm L.toFinset
    have E:=capStage_relative h hB hm i C.1 C.2 H.1 P
    have K:=capFactor_erase m B (S:=insert i L.toFinset) (mem_insert_self i L.toFinset)
    rw [erase_insert I] at K
    simpa only [revealedStage,List.toFinset_cons,K] using E

theorem cap_factor_both_values {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B):
    capFactor m B Finset.univ*momHidden D≤momHidden (capData D m B) ∧
    capFactor m B Finset.univ*momRevealed D≤momRevealed (capData D m B):=by
  constructor
  · exact hidden_cap_factor h hB hm n Finset.univ
  · unfold momRevealed revealedOrder
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    let L:=((Finset.univ:Finset (Fin n)).toList.permutations)
    have P (l:List (Fin n))(hl:l∈L):
        capFactor m B Finset.univ*revealedStage (momStage D) l≤revealedStage (momStage (capData D m B)) l:=by
      have R:=List.mem_permutations.mp hl
      have N:l.Nodup:=R.nodup_iff.mpr (Finset.nodup_toList _)
      have T:l.toFinset=Finset.univ:=by
        ext i
        simpa only [List.mem_toFinset,Finset.mem_toList] using R.mem_iff (a:=i)
      simpa only [T] using revealed_cap_factor h hB hm l N
    have K (L':List (List (Fin n)))(h':∀ l∈L',capFactor m B Finset.univ*revealedStage (momStage D) l≤revealedStage (momStage (capData D m B)) l):
        capFactor m B Finset.univ*(L'.map (revealedStage (momStage D))).sum≤
          (L'.map (revealedStage (momStage (capData D m B)))).sum:=by
      induction L' with
      | nil=>simp
      | cons l L' ih=>
        simp only [List.map_cons,List.sum_cons,mul_add]
        exact add_le_add (h' l (by simp)) (ih (fun l hl=>h' l (by simp [hl])))
    exact K L P

theorem ratio_from_one_sided_factors {h r h' r' p:ℝ}
    (hr:0<r)(hr':0<r')(hp0:0≤p)(hp1:p≤1)
    (hh:0≤h)(hh':0≤h')(hH:h≤r)(hH':h'≤r')
    (hhup:h'≤h)(hrup:r'≤r)(hhlo:p*h≤h')(hrlo:p*r≤r'):
    |h/r-h'/r'|≤1-p:=by
  have A:p*(h/r)≤h'/r':=by
    apply (le_div_iff₀ hr').2
    have E:h/r≤h/r':=div_le_div_of_nonneg_left hh hr' hrup
    have F:p*(h/r)≤p*(h/r'):=mul_le_mul_of_nonneg_left E hp0
    have G:p*(h/r')=p*h/r':=by ring
    rw [G] at F
    exact (le_div_iff₀ hr').1 (F.trans ((div_le_div_iff_of_pos_right hr').2 hhlo))
  have C:p*(h'/r')≤h/r:=by
    apply (le_div_iff₀ hr).2
    have E:h'/r'*(p*r)≤h'/r'*r':=mul_le_mul_of_nonneg_left hrlo (div_nonneg hh' hr'.le)
    have F:h'/r'*r'=h':=by field_simp
    rw [F] at E
    nlinarith only [E,hhup]
  have Q:h/r≤1:=(div_le_one hr).2 hH
  have Q':h'/r'≤1:=(div_le_one hr').2 hH'
  apply abs_le.mpr
  constructor
  · have E:=mul_le_mul_of_nonneg_left Q' (sub_nonneg.mpr hp1)
    linarith only [C,E]
  · have E:=mul_le_mul_of_nonneg_left Q (sub_nonneg.mpr hp1)
    linarith only [A,E]

#print axioms capFactor_union_bound
#print axioms capStage_relative
#print axioms cap_factor_both_values
#print axioms ratio_from_one_sided_factors
end
end OrderValue
