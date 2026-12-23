import MathProofs.OrderValueHorizonEscape
namespace OrderValue
open MeasureTheory Filter Topology Set Finset
noncomputable section
set_option maxHeartbeats 1500000

def normalizedMeans {n:ℕ}(m:Fin n→ℝ):Prop:=
  (∀ i,0≤m i) ∧ ∑ i,m i=1

def globalBox {n k:ℕ}:Set (HorizonMomentData n k):=freeBox (fun _=>1)
def globalConstraints {n k:ℕ}:Set (HorizonMomentData n k):=
  (⋂ i:Fin n,{D | momMass D i=1}) ∩ {D | ∑ i,momMean D i=1}
def globalFree {n k:ℕ}:Set (HorizonMomentData n k):=globalBox∩globalConstraints

theorem globalFree_compact {n k:ℕ}:IsCompact (globalFree (n:=n) (k:=k)):=by
  have K:IsCompact (globalBox (n:=n) (k:=k)):=by
    unfold globalBox freeBox momBox
    exact (isCompact_univ_pi (fun _=>isCompact_univ_pi fun _=>isCompact_Icc)).prod
      ((isCompact_univ_pi (fun _=>isCompact_univ_pi fun _=>isCompact_Icc)).prod
        (isCompact_univ_pi (fun _=>isCompact_univ_pi fun _=>isCompact_Icc)))
  have C:IsClosed (globalConstraints (n:=n) (k:=k)):=by
    unfold globalConstraints
    apply IsClosed.inter
    · exact isClosed_iInter (fun i=>isClosed_eq (momMass_cont (k:=k) i) continuous_const)
    · apply isClosed_eq _ continuous_const
      exact continuous_finset_sum _ (fun i _=>momMean_cont (k:=k) i)
  exact K.inter_right C

theorem globalFree_equiv {n k:ℕ}{D:HorizonMomentData n k}:
    D∈globalFree ↔ ∃ m:Fin n→ℝ,normalizedMeans m∧D∈freeAdmissible m:=by
  constructor
  · intro H
    let m:=momMean D
    have B:(∀ i j,0≤D.2.1 i j):=fun i j=>(H.1.2.1 i (mem_univ i) j (mem_univ j)).1
    have N:∀ i,0≤m i:=fun i=>sum_nonneg (fun j _=>B i j)
    refine ⟨m,⟨N,H.2.2⟩,?_,?_⟩
    · refine ⟨H.1.1,?_,H.1.2.2⟩
      intro i hi j hj
      exact ⟨B i j,single_le_sum (fun l _=>B i l) (mem_univ j)⟩
    · apply mem_iInter.mpr
      intro i
      exact ⟨mem_iInter.mp H.2.1 i,rfl⟩
  · rintro ⟨m,⟨hm,hs⟩,H⟩
    refine ⟨⟨H.1.1,?_,H.1.2.2⟩,?_,?_⟩
    · intro i hi j hj
      have A: m i≤1:=by rw [←hs]; exact single_le_sum (fun l _=>hm l) (mem_univ i)
      exact ⟨(free_coords H i j).2.1.1,(free_coords H i j).2.1.2.trans A⟩
    · apply mem_iInter.mpr
      intro i
      exact (free_sums H i).1
    · change ∑ i,momMean D i=1
      calc
        (∑ i,momMean D i) = ∑ i,m i:=sum_congr rfl (fun i _=>(free_sums H i).2)
        _ = 1:=hs

def globalHorizonPairs (n:ℕ):Set (ℝ×ℝ):=
  {y | ∃ m:Fin n→ℝ,normalizedMeans m∧y∈horizonPairs m}

theorem globalHorizonPairs_closure (n:ℕ):
    closure (globalHorizonPairs n)=freeValues '' globalFree (n:=n) (k:=horizonSize n):=by
  apply subset_antisymm
  · apply closure_minimal _ (globalFree_compact.image freeValues_cont).isClosed
    rintro y ⟨m,hm,hy⟩
    have C:y∈closure (horizonPairs m):=subset_closure hy
    rw [horizonPairs_closure_eq] at C
    obtain ⟨D,hD,rfl⟩:=C
    exact ⟨D,globalFree_equiv.mpr ⟨m,hm,hD⟩,rfl⟩
  · rintro y ⟨D,hD,rfl⟩
    obtain ⟨m,hm,h⟩:=globalFree_equiv.mp hD
    have E:freeValues D∈closure (horizonPairs m):=by
      rw [horizonPairs_closure_eq]
      exact ⟨D,h,rfl⟩
    apply closure_mono _ E
    intro z hz
    exact ⟨m,hm,hz⟩

theorem globalFree_revealed_pos {n k:ℕ}{D:HorizonMomentData n k}
    (h:D∈globalFree):0<momRevealed D:=by
  obtain ⟨m,⟨hm,hs⟩,H⟩:=globalFree_equiv.mp h
  have P:∃ i,0<m i:=by
    by_contra C
    push_neg at C
    have E: (∑ i,m i)=0:=sum_eq_zero (fun i _=>le_antisymm (C i) (hm i))
    linarith
  obtain ⟨i,hi⟩:=P
  exact hi.trans_le (freeRevealed_ge_mean H i)

theorem globalFree_nonempty {n k:ℕ}(hn:0<n)(hk:0<k):
    (globalFree (n:=n) (k:=k)).Nonempty:=by
  let m:Fin n→ℝ:=fun _=>1/(n:ℝ)
  have N:normalizedMeans m:=by
    refine ⟨fun _=>by dsimp [m]; positivity,?_⟩
    simp [m,sum_const,nsmul_eq_mul,show (n:ℝ)≠0 by exact_mod_cast hn.ne']
  obtain ⟨D,H⟩:=free_nonempty m hk N.1
  exact ⟨D,globalFree_equiv.mpr ⟨m,N,H⟩⟩

theorem globalFree_retention_cont {n k:ℕ}:
    ContinuousOn (momRetention:HorizonMomentData n k→ℝ) globalFree:=
  momHidden_cont.continuousOn.div momRevealed_cont.continuousOn
    (fun _ h=>(globalFree_revealed_pos h).ne')

/-- The worst-case normalized problem over all mean vectors has an exact
compactified minimizer and ordinary finite witnesses approaching its value. -/
theorem globalHorizon_minimum {n:ℕ}(hn:0<n):
    ∃ D∈globalFree (n:=n) (k:=horizonSize n),
      (∀ y∈globalHorizonPairs n,momRetention D≤y.1/y.2) ∧
      (∀ c:ℝ,(∀ y∈globalHorizonPairs n,c≤y.1/y.2)→c≤momRetention D) ∧
      ∃ (m:Fin n→ℝ)(W:ℕ→Fin n→Law (horizonSize n)),normalizedMeans m ∧
        (∀ r i,mu (W r i)=m i) ∧
        Tendsto (fun r=>horizonRetention (fun i=>stop (W r i))) atTop (𝓝 (momRetention D)):=by
  obtain ⟨D,hD,min⟩:=globalFree_compact.exists_isMinOn
    (globalFree_nonempty hn (horizonSize_pos n)) globalFree_retention_cont
  obtain ⟨m,hm,h⟩:=globalFree_equiv.mp hD
  obtain ⟨W,M,B,T⟩:=freeValue_approximation m D h
  have TF:Tendsto (fun r=>hiddenOrder (fun i=>stop (W r i))) atTop (𝓝 (momHidden D)):=continuous_fst.continuousAt.tendsto.comp T
  have TR:Tendsto (fun r=>revealedOrder (fun i=>stop (W r i))) atTop (𝓝 (momRevealed D)):=continuous_snd.continuousAt.tendsto.comp T
  have tr:Tendsto (fun r=>horizonRetention (fun i=>stop (W r i))) atTop (𝓝 (momRetention D)):=TF.div TR (globalFree_revealed_pos hD).ne'
  refine ⟨D,hD,?_,?_,m,W,hm,M,tr⟩
  · rintro y ⟨m',hm',hy⟩
    rw [horizonPairs_exact_noEscape] at hy
    obtain ⟨D',⟨H',_⟩,rfl⟩:=hy
    exact min (globalFree_equiv.mpr ⟨m',hm',H'⟩)
  · intro c hc
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds tr
    intro r
    have A:(hiddenOrder (fun i=>stop (W r i)),revealedOrder (fun i=>stop (W r i)))∈globalHorizonPairs n:=by
      refine ⟨m,hm,?_⟩
      rw [horizonPairs_exact]
      exact ⟨W r,M r,rfl⟩
    exact hc _ A

#print axioms globalFree_equiv
#print axioms globalHorizonPairs_closure
#print axioms globalHorizon_minimum
end
end OrderValue
