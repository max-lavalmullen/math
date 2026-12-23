import MathProofs.OrderValueRareCompactCentral

namespace OrderValue
open Set
noncomputable section

def centralNarrowWindow : Set CentralVector :=
  centralWindow ∩ {t | 251/1000<t 1} ∩ {t | t 1<259/1000}

lemma optQ_narrow : (251/1000:ℝ)<optQ ∧ optQ<259/1000 := by
  have S0 : (1009/100:ℝ)≤Real.sqrt 102 := by
    nlinarith only [sqrt102_sq,Real.sqrt_nonneg (102:ℝ)]
  have S1 : Real.sqrt (102:ℝ)≤101/10 := by
    nlinarith only [sqrt102_sq,Real.sqrt_nonneg (102:ℝ)]
  unfold optQ
  exact ⟨by linarith only [S1],by linarith only [S0]⟩

lemma centralNarrowWindow_open : IsOpen centralNarrowWindow := by
  unfold centralNarrowWindow
  exact (centralWindow_open.inter (isOpen_lt continuous_const (continuous_apply 1))).inter
    (isOpen_lt (continuous_apply 1) continuous_const)

lemma central_zero_mem_narrow {t : CentralVector} (h : t∈centralConstraints)
    (z : centralGap t=0) : t∈centralNarrowWindow := by
  have W := centralGap_zero_mem_window h z
  simp only [centralConstraints,mem_inter_iff,mem_setOf_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨p0,p1⟩,bw⟩,df⟩,Hlow⟩,Dexact⟩,Dcap⟩,_⟩
  have eq : t 5≤optRetain*t 6 := by unfold centralGap at z; linarith only [z]
  obtain ⟨pe,_,_,_,_⟩ := rare_central_saturation p0 p1 bw df Hlow Dexact Dcap eq
  exact ⟨⟨W,by change 251/1000<t 1; rw [pe]; exact optQ_narrow.1⟩,
    by change t 1<259/1000; rw [pe]; exact optQ_narrow.2⟩

/-- A candidate with an O(e) perturbation need only be checked in the
narrow window that places the finite tent on a compact parameter interval. -/
theorem rare_central_narrow_transfer {C : ℝ} (hC : 0≤C) :
    ∃ ε : ℝ, 0<ε ∧ ∀ (e : ℝ), e≤ε →
      ∀ t : CentralVector, (∀ i, t i ∈ Icc 0 3) → t∈centralConstraints →
      ∀ s : ℝ, centralGap t-C*e≤s → (t∈centralNarrowWindow → 0≤s) → 0≤s := by
  let Box : Set CentralVector := Set.pi Set.univ (fun _ => Icc 0 3)
  have hc : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have K := hc.inter_right centralConstraints_closed
  have hn : ∀ t ∈ Box∩centralConstraints, 0≤centralGap t := fun _ ht => ht.2.2
  have hz : ∀ t ∈ Box∩centralConstraints, centralGap t=0 → t∈centralNarrowWindow :=
    fun _ ht eq => central_zero_mem_narrow ht.2 eq
  obtain ⟨ε,e0,T⟩ := compact_exact_after_small_perturbation K centralNarrowWindow_open
    continuous_centralGap.continuousOn hn hz hC
  refine ⟨ε,e0,?_⟩
  intro e ee t box h s err good
  exact T e ee t ⟨fun i _ => box i,h⟩ s err good

#print axioms rare_central_narrow_transfer
end
end OrderValue
