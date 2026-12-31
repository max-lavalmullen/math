import MathProofs.DecisionStoppingErasedLowPrimal
import MathProofs.DecisionStoppingErasedLowPrior
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice DecisionStoppingPathwiseTransfer
noncomputable section
variable {m l : ℕ}

theorem low_seed_equalizer (r p : ℝ) (R : 1 ≤ r) (P : 0 ≤ p) (PU : p < 1)
    (H : p*geoPrefix r (l+1)≤1) :
    (∀ u,0≤lowSeedWeight r p m l u) ∧ (∑ u,lowSeedWeight r p m l u=1) ∧
    ∀ k : Fin (m+l+1), (∑ u,lowSeedWeight r p m l u*markedGain r p (lowBook u.1) (lowMark u.1 u.2) k)=lowGain r p m (l+1) := by
  obtain ⟨WN,WS,VN,VS⟩ := lowWeight_laws (m:=m) r p R P PU H
  obtain ⟨G,GP,A,AE,A1,T⟩ := low_gain_properties r p R P PU m (l+1) (by omega) H
  have EP : 1-p≠0 := by linarith
  have AP : 1-earlyTotal r p m (l+1)≠0 := by linarith
  refine ⟨fun u=>mul_nonneg (WN _) (VN _),low_seed_sum r p WS VS,fun k=>?_⟩
  unfold markedGain
  rw [low_seed_average r p WS VS
    (fun i=>(if k∈pureBook (lowBook i) then 1 else 0)-(r-1)*(if bookLast (lowBook i) < k then 1 else 0))
    (fun i j=>(if k=lowMark i j then 1 else 0)-(r-1)*(if lowMark i j < k then 1 else 0))]
  by_cases h : k.val < m
  · let j : Fin m := ⟨k.val,h⟩
    have K : k=earlyDate l j := Fin.ext rfl
    rw [K]
    simp_rw [prefix_gain]
    simp only [mul_one,WS]
    change p+(1-p)*(∑ i,lowTailWeight r p m l i*(∑ z,lowMarkWeight r p m l z*singleGain r (lowMark i z) (earlyDate l j)))=_
    simp_rw [mark_early_average]
    rw [←sum_mul,WS,one_mul,earlyEffective_equalizer]
    field_simp
  · let j : Fin (l+1) := ⟨k.val-m,by omega⟩
    have K : k=lateDate m j := by apply Fin.ext;change k.val=m+(k.val-m);omega
    rw [K]
    simp_rw [tail_gain]
    change p*(∑ i,lowTailWeight r p m l i*singleGain r (lateDate m i) (lateDate m j))+
      (1-p)*(∑ i,lowTailWeight r p m l i*(∑ z,lowMarkWeight r p m l z*singleGain r (lowMark i z) (lateDate m j)))=_
    simp_rw [mark_tail_average,mul_sub,sum_sub_distrib]
    have X : (∑ i : Fin (l+1),lowTailWeight r p m l i*((1-earlyTotal r p m (l+1)/(1-p))*singleGain r (lateDate m i) (lateDate m j))) =
        (1-earlyTotal r p m (l+1)/(1-p))*(∑ i,lowTailWeight r p m l i*singleGain r (lateDate m i) (lateDate m j)) := by
      rw [mul_sum];apply sum_congr rfl;intro i _;ring
    rw [X,←sum_mul,WS,one_mul,tail_single_average]
    have E := tailEffective_equalizer r p m (l+1) j.val
    have F : tailEffective r p m (l+1) j.val-(r-1)*∑ i∈range j.val,tailEffective r p m (l+1) i =
      lowGain r p m (l+1)+(r-1)*earlyTotal r p m (l+1) := by linarith only [E]
    rw [F]
    field_simp
    ring

theorem noisy_low_achieves (r p : ℝ) (R : 1 ≤ r) (P : 0 ≤ p) (PU : p < 1)
    (H : p*geoPrefix r (l+1)≤1) :
    ∃ (π : Fin (l+1) × Option (Fin m)→ℝ)
      (E : (Fin (l+1) × Option (Fin m))→Fin (m+l+1)→Fin (m+1)→ℝ)
      (B : (Fin (l+1) × Option (Fin m))→Fin (m+1)→ℝ)
      (D : (Fin (l+1) × Option (Fin m))→Fin (m+1)→Fin (m+l+1)→ℝ),
      (∀ u,0≤π u)∧(∑ u,π u=1)∧(∀ u k z,0≤E u k z)∧(∀ u k,∑ z,E u k z=1)∧
      (∀ u z,0≤B u z)∧(∀ u,∑ z,B u z=1)∧(∀ u z k,0≤D u z k)∧(∀ u z,∑ k,D u z k=1)∧
      ∀ k,(∑ u,π u*noisyRisk r 1 p (E u) (B u) (D u) k)=1-lowGain r p m (l+1) := by
  obtain ⟨PN,PS,S⟩ := low_seed_equalizer (m:=m) r p R P PU H
  obtain ⟨E,B,D,EN,ES,BN,BS,DN,DS,V⟩ := arbitrary_mark_implements r p _ PS
    (fun u : Fin (l+1) × Option (Fin m)=>lowBook u.1) (fun u=>lowMarkIndex u.2)
  refine ⟨_,E,B,D,PN,PS,EN,ES,BN,BS,DN,DS,fun k=>?_⟩
  rw [V]
  simp_rw [lowMarkIndex_exact]
  rw [S]
#print axioms low_seed_equalizer
#print axioms noisy_low_achieves
end
end DecisionStoppingErasedAdvice
