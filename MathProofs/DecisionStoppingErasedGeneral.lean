import MathProofs.DecisionStoppingErasedBoundary
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice
noncomputable section

def GeneralErasedExact (a b p : ℝ) (n m : ℕ) (v : ℝ) : Prop :=
  (∀ (U : Type) [Fintype U] (π : U→ℝ) (E : U→Fin (n+1)→Fin (m+1)→ℝ)
      (B : U→Fin (m+1)→ℝ) (D : U→Fin (m+1)→Fin (n+1)→ℝ),
      FeasibleErased π E B D → ∃ k,v≤∑ u,π u*noisyRisk a b p (E u) (B u) (D u) k) ∧
  (∃ (U : Type) (FU : Fintype U) (π : U→ℝ) (E : U→Fin (n+1)→Fin (m+1)→ℝ)
      (B : U→Fin (m+1)→ℝ) (D : U→Fin (m+1)→Fin (n+1)→ℝ),
      @FeasibleErased U FU n m π E B D ∧ ∀ k, (@Finset.univ U FU).sum (fun u=>π u*noisyRisk a b p (E u) (B u) (D u) k)=v)

theorem noisyRisk_scale (a b p c : ℝ) {n m : ℕ} (E : Fin (n+1)→Fin (m+1)→ℝ)
    (B : Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ) (k : Fin (n+1)) :
    noisyRisk (c*a) (c*b) p E B D k=c*noisyRisk a b p E B D k := by
  unfold noisyRisk
  rw [privateRisk_scale,privateRisk_scale]
  ring

theorem noisyRisk_rev (a b p : ℝ) {n m : ℕ} (E : Fin (n+1)→Fin (m+1)→ℝ)
    (B : Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ) (k : Fin (n+1)) :
    noisyRisk b a p (fun k z=>E k.rev z) B (fun z j=>D z j.rev) k=noisyRisk a b p E B D k.rev := by
  unfold noisyRisk
  rw [privateRisk_rev]
  have W := privateRisk_rev a b (fun (_ : Fin (n+1))=>B) D k
  rw [W]

theorem general_erased_scale (a b p c v : ℝ) (C : 0≤c) (n m : ℕ)
    (H : GeneralErasedExact a b p n m v) : GeneralErasedExact (c*a) (c*b) p n m (c*v) := by
  have S {U : Type} [Fintype U] (π : U→ℝ) (E : U→Fin (n+1)→Fin (m+1)→ℝ)
      (B : U→Fin (m+1)→ℝ) (D : U→Fin (m+1)→Fin (n+1)→ℝ) (k : Fin (n+1)) :
      (∑ u,π u*noisyRisk (c*a) (c*b) p (E u) (B u) (D u) k)=c*(∑ u,π u*noisyRisk a b p (E u) (B u) (D u) k) := by
    simp_rw [noisyRisk_scale]
    rw [mul_sum];apply sum_congr rfl;intro u _;ring
  constructor
  · intro U I π E B D F
    obtain ⟨k,T⟩:=H.1 U π E B D F
    exact ⟨k,by rw [S];exact mul_le_mul_of_nonneg_left T C⟩
  · obtain ⟨U,I,π,E,B,D,F,T⟩:=H.2
    letI:=I
    exact ⟨U,I,π,E,B,D,F,fun k=>by rw [S,T k]⟩

theorem feasible_erased_rev {U : Type} [Fintype U] {n m : ℕ}
    (π : U→ℝ) (E : U→Fin (n+1)→Fin (m+1)→ℝ)
    (B : U→Fin (m+1)→ℝ) (D : U→Fin (m+1)→Fin (n+1)→ℝ)
    (F : FeasibleErased π E B D) : FeasibleErased π (fun u k z=>E u k.rev z) B (fun u z j=>D u z j.rev) := by
  obtain ⟨PN,PS,EN,ES,BN,BS,DN,DS⟩:=F
  exact ⟨PN,PS,fun u k=>EN u k.rev,fun u k=>ES u k.rev,BN,BS,fun u z j=>DN u z j.rev,
    fun u z=>by rw [show (∑ j : Fin (n+1),D u z j.rev)=∑ j,D u z j from Equiv.sum_comp Fin.revPerm (D u z),DS u z]⟩

theorem general_erased_rev (a b p v : ℝ) (n m : ℕ)
    (H : GeneralErasedExact a b p n m v) : GeneralErasedExact b a p n m v := by
  constructor
  · intro U I π E B D F
    obtain ⟨k,T⟩:=H.1 U π (fun u k z=>E u k.rev z) B (fun u z j=>D u z j.rev) (feasible_erased_rev π E B D F)
    exact ⟨k.rev,by simpa only [noisyRisk_rev] using T⟩
  · obtain ⟨U,I,π,E,B,D,F,T⟩:=H.2
    letI:=I
    exact ⟨U,I,π,fun u k z=>E u k.rev z,B,fun u z j=>D u z j.rev,feasible_erased_rev π E B D F,
      fun k=>by simp_rw [noisyRisk_rev];exact T k.rev⟩

theorem erased_exact_unnormalize (a b p : ℝ) (A : 0 < a) (B : 0 < b) (n m : ℕ) (g : ℝ)
    (H : ErasedExact (max a b/min a b) p n m g) :
    GeneralErasedExact a b p n m (min a b*(1-g)) := by
  let c:=min a b
  let r:=max a b/c
  have C : 0 < c := lt_min A B
  have T : GeneralErasedExact r 1 p n m (1-g):=H
  have V := general_erased_scale r 1 p c (1-g) C.le n m T
  have J : c*r=max a b := by dsimp [r];field_simp
  rw [J,mul_one] at V
  by_cases h : b≤a
  · simpa [c,max_eq_left h,min_eq_right h] using V
  · have h' : a≤b := le_of_not_ge h
    have W:=general_erased_rev _ _ _ _ n m V
    simpa [c,max_eq_right h',min_eq_left h'] using W

#print axioms noisyRisk_scale
#print axioms noisyRisk_rev
#print axioms general_erased_scale
#print axioms general_erased_rev
#print axioms erased_exact_unnormalize
end
end DecisionStoppingErasedAdvice
