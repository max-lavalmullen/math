import Mathlib.Tactic
import Mathlib.Analysis.Convex.Function
namespace DecisionDispatch
open Finset
noncomputable section

variable {J Ω :Type} [Fintype J] [DecidableEq J] [Fintype Ω]

def signObjective (p:Ω→ℝ) (z:Ω→J→ℝ) (s:J→ℝ):ℝ :=
  ∑ x,p x*|∑ i,s i*z x i|

theorem updated_sum (z:Ω→J→ℝ) (s:J→ℝ) (j:J) (x:Ω) (h:s j=0) (a:ℝ) :
    (∑ i,Function.update s j a i*z x i)=(∑ i,s i*z x i)+a*z x j := by
  rw [←sum_erase_add _ _ (mem_univ j),←sum_erase_add _ (fun i=>s i*z x i) (mem_univ j)]
  have E : (∑ i∈univ.erase j,Function.update s j a i*z x i)=∑ i∈univ.erase j,s i*z x i := by
    apply sum_congr rfl;intro i hi
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [E,Function.update_self,h,zero_mul,add_zero]

theorem complete_one_sign (p:Ω→ℝ) (pn:∀ x,0≤p x) (z:Ω→J→ℝ)
    (s:J→ℝ) (j:J) (h:s j=0) :
    ∃ a:ℝ,(a=1∨a= -1) ∧ signObjective p z s≤signObjective p z (Function.update s j a) := by
  have A : 2*signObjective p z s≤signObjective p z (Function.update s j 1)+signObjective p z (Function.update s j (-1)) := by
    unfold signObjective
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum;intro x _
    rw [updated_sum z s j x h 1,updated_sum z s j x h (-1)]
    let K:ℝ:=∑ i,s i*z x i
    have E : |K+z x j|+|K-z x j|≥2*|K| := by
      have T:=abs_add_le (K+z x j) (K-z x j)
      have R:(K+z x j)+(K-z x j)=2*K:=by ring
      rw [R,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at T
      linarith
    simp only [one_mul,neg_mul]
    change 2*(p x*|K|)≤p x*|K+z x j|+p x*|K-z x j|
    nlinarith [mul_le_mul_of_nonneg_left E (pn x)]
  by_cases B:signObjective p z s≤signObjective p z (Function.update s j 1)
  · exact ⟨1,Or.inl rfl,B⟩
  · exact ⟨-1,Or.inr rfl,by linarith⟩

theorem sign_completion (p:Ω→ℝ) (pn:∀ x,0≤p x) (z:Ω→J→ℝ) (s:J→ℝ)
    (hs:∀ i,s i=1∨s i= -1∨s i=0) :
    ∃ t:J→ℝ,(∀ i,t i=1∨t i= -1) ∧ signObjective p z s≤signObjective p z t := by
  classical
  have induct (K:Finset J) : ∀ s:J→ℝ,(∀ i,s i=1∨s i= -1∨s i=0)→
    ∃ t:J→ℝ,(∀ i∈K,t i=1∨t i= -1) ∧ (∀ i∉K,t i=s i) ∧ signObjective p z s≤signObjective p z t := by
    induction K using Finset.induction_on with
    | empty =>
      intro s _
      exact ⟨s,by simp,by simp,le_rfl⟩
    | @insert j K hj IH =>
      intro s H
      have P : ∃ a:ℝ,(a=1∨a= -1) ∧ signObjective p z s≤signObjective p z (Function.update s j a) := by
        rcases H j with h|h|h
        · refine ⟨1,Or.inl rfl,?_⟩
          have E:Function.update s j 1=s:=by
            funext i;by_cases e:i=j
            · subst i;simp [h]
            · rw [Function.update_of_ne e]
          rw [E]
        · refine ⟨-1,Or.inr rfl,?_⟩
          have E:Function.update s j (-1)=s:=by
            funext i;by_cases e:i=j
            · subst i;simp [h]
            · rw [Function.update_of_ne e]
          rw [E]
        · exact complete_one_sign p pn z s j h
      obtain ⟨a,ha,ha'⟩:=P
      let u:=Function.update s j a
      have U:∀ i,u i=1∨u i= -1∨u i=0 := by
        intro i
        by_cases e:i=j
        · subst i;simpa [u] using (ha.imp id Or.inl : a=1∨a= -1∨a=0)
        · simpa [u,Function.update_of_ne e] using H i
      obtain ⟨t,tK,tout,T⟩:=IH u U
      refine ⟨t,?_,?_,ha'.trans T⟩
      · intro i hi
        rcases mem_insert.mp hi with h|h
        · subst i;rw [tout j hj];simpa [u] using ha
        · exact tK i h
      · intro i hi
        have e:i≠j:=fun E=>hi (mem_insert.mpr (Or.inl E))
        have nk:i∉K:=fun H=>hi (mem_insert.mpr (Or.inr H))
        rw [tout i nk]
        simp [u,Function.update_of_ne e]
  obtain ⟨t,h,_,V⟩:=induct univ s hs
  exact ⟨t,fun i=>h i (mem_univ i),V⟩

#print axioms sign_completion
end
end DecisionDispatch
