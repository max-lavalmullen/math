import MathProofs.OrderValueHorizonJensen
import MathProofs.OrderValueHorizonCapFactor
import MathProofs.OrderValueHorizonGlobalCompact
namespace OrderValue
open MeasureTheory Filter Topology Set Finset
noncomputable section
set_option maxHeartbeats 1500000

theorem ratio_from_one_sided_additive {h r h' r' e:ℝ}
    (hr:0<r)(hr':0<r')(hh':0≤h')(hH':h'≤r')
    (hhup:0≤h-h')(hrup:0≤r-r')(hherr:h-h'≤e)(hrerr:r-r'≤e):
    |h/r-h'/r'|≤e/r:=by
  have Q:0≤h'/r':=div_nonneg hh' hr'.le
  have Q':h'/r'≤1:=(div_le_one hr').2 hH'
  have A:0≤(h'/r')*(r-r'):=mul_nonneg Q hrup
  have C:(h'/r')*(r-r')≤e:=
    (mul_le_of_le_one_left hrup Q').trans hrerr
  have K:(h/r-h'/r')*r=(h-h')-(h'/r')*(r-r'):=by field_simp;ring
  apply (le_div_iff₀ hr).2
  calc
    _ = |(h/r-h'/r')*r|:=by rw [abs_mul,abs_of_nonneg hr.le]
    _ = |(h-h')-(h'/r')*(r-r')|:=by rw [K]
    _ ≤ _:=abs_le.mpr ⟨by linarith only [hhup,C],by linarith only [hherr,A]⟩

/-- Ratio control combines the cardinality-free multiplicative estimate
with the exact sharp additive value-plane error from the preceding paper. -/
theorem compactified_cap_retention {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m){B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)(hp:∃ i,0<m i):
    |momRetention D-momRetention (capData D m B)|≤1-capFactor m B Finset.univ ∧
    ∀ i:Fin n,0<m i→|momRetention D-momRetention (capData D m B)|≤capError m B Finset.univ/m i:=by
  let G:=capData D m B
  have hG:=capData_admissible h hB hm
  obtain ⟨i,hi⟩:=hp
  have r0:0<momRevealed D:=hi.trans_le (freeRevealed_ge_mean h i)
  have r1:0<momRevealed G:=hi.trans_le (freeRevealed_ge_mean hG i)
  have nh0:0≤momHidden D:=(hidden_stage_sum_bounds h n Finset.univ).1
  have nh1:0≤momHidden G:=(hidden_stage_sum_bounds hG n Finset.univ).1
  have H:=hidden_cap_error h hB hm n Finset.univ
  have R:0≤momRevealed D-momRevealed G ∧ momRevealed D-momRevealed G≤capError m B Finset.univ:=
    revealedOrder_diff_bounds (fun L N T=>by simpa only [T] using revealed_cap_error h hB hm L N)
  have F:=cap_factor_both_values h hB hm
  have P:=capFactor_bounds hB (mean_nonneg_of_free h) hm Finset.univ
  have A:=compactified_hidden_le_revealed h
  have A':=compactified_hidden_le_revealed hG
  constructor
  · exact ratio_from_one_sided_factors r0 r1 P.1 P.2 nh0 nh1 A A' (sub_nonneg.mp H.1)
      (sub_nonneg.mp R.1) F.1 F.2
  · intro j hj
    have E:=ratio_from_one_sided_additive r0 r1 nh1 A' H.1 R.1 H.2 R.2
    exact E.trans (div_le_div_of_nonneg_left (capError_nonneg hB (mean_nonneg_of_free h) hm _) hj (freeRevealed_ge_mean h j))

theorem closure_cap_retention {n:ℕ}{m:Fin n→ℝ}{B:ℝ}(hB:0<B)(hm:∀ i,m i≤B)(hp:∃ i,0<m i)
    (y:ℝ×ℝ)(hy:y∈closure (horizonPairs m)):
    ∃ W:Fin n→Law (horizonSize n),(∀ i,mu (W i)=m i) ∧ (∀ i j,(W i).x j≤B) ∧
      |y.1/y.2-horizonRetention (fun i=>stop (W i))|≤1-capFactor m B Finset.univ ∧
      ∀ i:Fin n,0<m i→|y.1/y.2-horizonRetention (fun i=>stop (W i))|≤capError m B Finset.univ/m i:=by
  rw [horizonPairs_closure_eq] at hy
  obtain ⟨D,hD,rfl⟩:=hy
  let W:=capLaw hD hB hm
  have E:(fun i=>stop (W i))=momStage (capData D m B):=by
    rw [←capData_eq hD hB hm,freeData_stage]
  refine ⟨W,capLaw_mean hD hB hm,capLaw_bound hD hB hm,?_⟩
  rw [E]
  exact compactified_cap_retention hD hB hm hp

/-- A finite capped witness establishes an explicit interval for the
unrestricted fixed-mean greatest lower bound. No assumption of ordinary
attainment is needed. -/
theorem fixed_infimum_cap_witness {n:ℕ}(m:Fin n→ℝ)(m0:∀ i,0≤m i)(hp:∃ i,0<m i)
    {B:ℝ}(hB:0<B)(hm:∀ i,m i≤B):
    ∃ q:ℝ,(∀ y∈horizonPairs m,q≤y.1/y.2) ∧
      (∀ c:ℝ,(∀ y∈horizonPairs m,c≤y.1/y.2)→c≤q) ∧
      ∃ W:Fin n→Law (horizonSize n),(∀ i,mu (W i)=m i) ∧ (∀ i j,(W i).x j≤B) ∧
        0≤horizonRetention (fun i=>stop (W i))-q ∧
        horizonRetention (fun i=>stop (W i))-q≤1-capFactor m B Finset.univ ∧
        ∀ i:Fin n,0<m i→horizonRetention (fun j=>stop (W j))-q≤capError m B Finset.univ/m i:=by
  obtain ⟨D,hD,H,L,_⟩:=free_minimum_infimum m m0 hp
  have Y:freeValues D∈closure (horizonPairs m):=by
    rw [horizonPairs_closure_eq];exact ⟨D,hD,rfl⟩
  obtain ⟨W,MW,BW,E,F⟩:=closure_cap_retention hB hm hp (freeValues D) Y
  have V:(hiddenOrder (fun i=>stop (W i)),revealedOrder (fun i=>stop (W i)))∈horizonPairs m:=by
    rw [horizonPairs_exact];exact ⟨W,MW,rfl⟩
  have K:=H _ V
  change momRetention D≤horizonRetention (fun i=>stop (W i)) at K
  refine ⟨momRetention D,H,L,W,MW,BW,sub_nonneg.mpr K,?_,?_⟩
  · have T: momRetention D-horizonRetention (fun i=>stop (W i))≤0:=sub_nonpos.mpr K
    have R:=E
    change |momRetention D-horizonRetention (fun i=>stop (W i))|≤_ at R
    rw [abs_of_nonpos T,neg_sub] at R
    exact R
  · intro i hi
    have R:=F i hi
    change |momRetention D-horizonRetention (fun i=>stop (W i))|≤_ at R
    rw [abs_of_nonpos (sub_nonpos.mpr K),neg_sub] at R
    exact R

/-- The normalized unequal-mean global optimization problem has a capped
finite witness within 1/B of the exact unrestricted infimum, uniformly
in the horizon and the compression support size. -/
theorem normalized_global_cap_witness {n:ℕ}(hn:0<n){B:ℝ}(hB:1≤B):
    ∃ q:ℝ,(∀ y∈globalHorizonPairs n,q≤y.1/y.2) ∧
      (∀ c:ℝ,(∀ y∈globalHorizonPairs n,c≤y.1/y.2)→c≤q) ∧
      ∃ (m:Fin n→ℝ)(W:Fin n→Law (horizonSize n)),normalizedMeans m ∧
        (∀ i,mu (W i)=m i) ∧ (∀ i j,(W i).x j≤B) ∧
        0≤horizonRetention (fun i=>stop (W i))-q ∧
        horizonRetention (fun i=>stop (W i))-q≤1/B:=by
  obtain ⟨D,hD,H,L,_⟩:=globalHorizon_minimum hn
  obtain ⟨m,hm,hM⟩:=globalFree_equiv.mp hD
  have P:∃ i,0<m i:=by
    by_contra C
    push_neg at C
    have T:(∑ i,m i)≤0:=sum_nonpos (fun i _=>C i)
    linarith only [T,hm.2]
  have MB (i:Fin n):m i≤B:=by
    have V:m i≤∑ j,m j:=single_le_sum (fun j _=>hm.1 j) (mem_univ i)
    rw [hm.2] at V
    exact V.trans hB
  have B0:0<B:=zero_lt_one.trans_le hB
  have Y:freeValues D∈closure (horizonPairs m):=by
    rw [horizonPairs_closure_eq];exact ⟨D,hM,rfl⟩
  obtain ⟨W,MW,BW,E,_⟩:=closure_cap_retention B0 MB P (freeValues D) Y
  have V:(hiddenOrder (fun i=>stop (W i)),revealedOrder (fun i=>stop (W i)))∈globalHorizonPairs n:=by
    refine ⟨m,hm,?_⟩
    rw [horizonPairs_exact];exact ⟨W,MW,rfl⟩
  have K:=H _ V
  change momRetention D≤horizonRetention (fun i=>stop (W i)) at K
  have R:=E
  change |momRetention D-horizonRetention (fun i=>stop (W i))|≤_ at R
  rw [abs_of_nonpos (sub_nonpos.mpr K),neg_sub] at R
  have F:=capFactor_union_bound B0 hm.1 MB Finset.univ
  rw [hm.2] at F
  exact ⟨momRetention D,H,L,m,W,hm,MW,BW,sub_nonneg.mpr K,R.trans F⟩

#print axioms ratio_from_one_sided_additive
#print axioms compactified_cap_retention
#print axioms closure_cap_retention
#print axioms fixed_infimum_cap_witness
#print axioms normalized_global_cap_witness
end
end OrderValue
