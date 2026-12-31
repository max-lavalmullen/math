import MathProofs.DecisionStoppingAdvicePlateauPrimal
import MathProofs.DecisionStoppingAdviceSharedOperational
namespace DecisionStoppingAdvice
open Finset DecisionStoppingPathwiseTransfer
noncomputable section

def sharedUpper (a b : ℝ) (n m : ℕ) (v : ℝ) : Prop :=
  ∃ (U : Type) (I : Fintype U), letI := I
    ∃ (π : U→ℝ) (E : U→Fin (n+1)→Fin (m+1)→ℝ)
      (D : U→Fin (m+1)→Fin (n+1)→ℝ),
      (∀ u,0 ≤ π u) ∧ (∑ u,π u=1) ∧
      (∀ u k z,0 ≤ E u k z) ∧ (∀ u k,∑ z,E u k z=1) ∧
      (∀ u z j,0 ≤ D u z j) ∧ (∀ u z,∑ j,D u z j=1) ∧
      ∀ k,(∑ u,π u*privateRisk a b (E u) (D u) k) ≤ v

def sharedLower (a b : ℝ) (n m : ℕ) (v : ℝ) : Prop :=
  ∀ (U : Type) [Fintype U] (π : U→ℝ) (E : U→Fin (n+1)→Fin (m+1)→ℝ)
      (D : U→Fin (m+1)→Fin (n+1)→ℝ),
      (∀ u,0 ≤ π u) → (∑ u,π u=1) →
      (∀ u k z,0 ≤ E u k z) → (∀ u k,∑ z,E u k z=1) →
      (∀ u z j,0 ≤ D u z j) → (∀ u z,∑ j,D u z j=1) →
      ∃ k,v ≤ ∑ u,π u*privateRisk a b (E u) (D u) k

theorem shared_from_private (a b : ℝ) (A : 0 ≤ a) (B : 0 < b) (n m s : ℕ)
    (H : n+1 ≤ (m+1)*(s+1)) :
    sharedUpper a b n m (privateBound a b s) := by
  obtain ⟨E,D,EN,ES,DN,DS,T⟩ := private_upper (n:=n) (m:=m) (s:=s) a b A B H
  refine ⟨Unit,inferInstance,fun _=>1,fun _=>E,fun _=>D,?_,?_,fun _=>EN,fun _=>ES,fun _=>DN,fun _=>DS,?_⟩
  · intro;norm_num
  · simp
  · intro k;simpa using T k

theorem shared_plateau_upper (r : ℝ) (R : 1 ≤ r) (n m d : ℕ) (MN : m ≤ n)
    (H : d ≤ n-m)
    (Z0 : 0 ≤ plateauFirst r (m+1) (n+1-d) d)
    (ZG : plateauFirst r (m+1) (n+1-d) d ≤ plateauGain r (m+1) (n+1-d) d) :
    sharedUpper r 1 n m (1-plateauGain r (m+1) (n+1-d) d) := by
  by_cases E : m=n
  · subst m
    have D : d=0 := by omega
    subst d
    have G : plateauGain r (n+1) (n+1-0) 0=1 := by
      unfold plateauGain;norm_num [geoPrefix];field_simp
    rw [G,sub_self]
    have Q := shared_from_private r 1 (by linarith) (by norm_num) n n 0 (by omega)
    simpa [privateBound,geoSum] using Q
  · by_cases M : m=0
    · subst m
      have HD : d=n := by
        have := (plateau_gain_properties r R 1 (n+1-d) d (by omega) (by omega)).2.2.2.1.mp ZG
        norm_num at this
        omega
      subst d
      have G : plateauGain r 1 (n+1-n) n=1/geoSum r n := by
        have T : n+1-n=1 := by omega
        rw [T]
        unfold plateauGain geoSum
        simp only [Nat.cast_one,sub_self,zero_mul,zero_add,one_mul]
        rw [sum_range_succ]
        unfold geoPrefix
        congr 1
        ring
      have Q := shared_from_private r 1 (by linarith) (by norm_num) n 0 n (by omega)
      rw [G]
      simpa [privateBound] using Q
    · let q := n-d
      have K : q+d=n := by dsimp [q];omega
      have T : q+1=n+1-d := by dsimp [q];omega
      obtain ⟨π,A,B,PN,PS,AN,AS,BN,BS,F⟩ := plateau_primal_exact (q:=q) (d:=d) (m:=m) r R
        (by dsimp [q];omega) (by omega) (by omega) (by rw [T];exact Z0) (by rw [T];exact ZG)
      rw [←T,←K]
      exact ⟨PlateauSeed q d,inferInstance,π,A,B,PN,PS,AN,AS,BN,BS,fun k=>(F k).le⟩

theorem shared_plateau_lower (r : ℝ) (R : 1 ≤ r) (n m d : ℕ) (MN : m ≤ n) (H : d ≤ n-m) :
    sharedLower r 1 n m (1-plateauGain r (m+1) (n+1-d) d) := by
  intro U I π E D PN PS EN ES DN DS
  exact plateau_dual_exact r R d H MN π PN PS E D EN ES DN DS

theorem shared_plateau_exact (r : ℝ) (R : 1 ≤ r) (n m : ℕ) (MN : m ≤ n) :
    ∃ d ≤ n-m, (0 ≤ plateauFirst r (m+1) (n+1-d) d) ∧
      plateauFirst r (m+1) (n+1-d) d ≤ plateauGain r (m+1) (n+1-d) d ∧
      sharedUpper r 1 n m (1-plateauGain r (m+1) (n+1-d) d) ∧
      sharedLower r 1 n m (1-plateauGain r (m+1) (n+1-d) d) := by
  obtain ⟨d,H,Z0,ZG⟩ := plateau_exists r R (n+1) (m+1) (by omega) (by omega)
  have HD : d ≤ n-m := by omega
  exact ⟨d,HD,Z0,ZG,shared_plateau_upper r R n m d MN HD Z0 ZG,shared_plateau_lower r R n m d MN HD⟩

/-- Worst-type risk is monotone under pointwise loss and homogeneous in the
loss coefficients. This explicitly transfers both saddle directions. -/
theorem privateRisk_scale (a b c : ℝ) {n m : ℕ} (E : Fin (n+1)→Fin (m+1)→ℝ)
    (D : Fin (m+1)→Fin (n+1)→ℝ) (k : Fin (n+1)) :
    privateRisk (c*a) (c*b) E D k=c*privateRisk a b E D k := by
  have H (j k : Fin (n+1)) : feeGame (c*a) (c*b) j k=c*feeGame a b j k := by unfold feeGame;split_ifs <;> ring
  unfold privateRisk dateRisk
  simp_rw [H,mul_sum]
  apply sum_congr rfl;intro z _
  apply sum_congr rfl;intro j _;ring

theorem sharedUpper_scale (a b c v : ℝ) (C : 0 ≤ c) (n m : ℕ)
    (H : sharedUpper a b n m v) : sharedUpper (c*a) (c*b) n m (c*v) := by
  obtain ⟨U,I,π,E,D,PN,PS,EN,ES,DN,DS,F⟩ := H
  letI := I
  refine ⟨U,I,π,E,D,PN,PS,EN,ES,DN,DS,fun k=>?_⟩
  simp_rw [privateRisk_scale]
  have T : (∑ u,π u*(c*privateRisk a b (E u) (D u) k))=c*(∑ u,π u*privateRisk a b (E u) (D u) k) := by
    rw [mul_sum];apply sum_congr rfl;intro u _;ring
  rw [T];exact mul_le_mul_of_nonneg_left (F k) C

theorem sharedLower_scale (a b c v : ℝ) (C : 0 ≤ c) (n m : ℕ)
    (H : sharedLower a b n m v) : sharedLower (c*a) (c*b) n m (c*v) := by
  intro U I π E D PN PS EN ES DN DS
  obtain ⟨k,F⟩ := H U π E D PN PS EN ES DN DS
  refine ⟨k,?_⟩
  simp_rw [privateRisk_scale]
  calc
    c*v ≤ ∑ u,c*(π u*privateRisk a b (E u) (D u) k) := by
      rw [←mul_sum];exact mul_le_mul_of_nonneg_left F C
    _ = _ := by apply sum_congr rfl;intro u _;ring

theorem privateRisk_rev (a b : ℝ) {n m : ℕ} (E : Fin (n+1)→Fin (m+1)→ℝ)
    (D : Fin (m+1)→Fin (n+1)→ℝ) (k : Fin (n+1)) :
    privateRisk b a (fun k z=>E k.rev z) (fun z j=>D z j.rev) k=privateRisk a b E D k.rev := by
  unfold privateRisk dateRisk
  apply sum_congr rfl;intro z _;congr 1
  have H (j : Fin (n+1)) : feeGame b a j k=feeGame a b j.rev k.rev := by
    unfold feeGame
    simp only [Fin.rev_lt_rev]
    rcases lt_trichotomy j k with h|h|h
    · simp [h,not_lt.mpr h.le]
    · subst j;simp
    · simp [h,not_lt.mpr h.le]
  simp_rw [H]
  exact Equiv.sum_comp Fin.revPerm (fun j=>D z j*feeGame a b j k.rev)

theorem sharedUpper_rev (a b v : ℝ) (n m : ℕ) (H : sharedUpper a b n m v) :
    sharedUpper b a n m v := by
  obtain ⟨U,I,π,E,D,PN,PS,EN,ES,DN,DS,F⟩ := H
  letI := I
  refine ⟨U,I,π,fun u k z=>E u k.rev z,fun u z j=>D u z j.rev,PN,PS,
    fun u k=>EN u k.rev,fun u k=>ES u k.rev,fun u z j=>DN u z j.rev,?_,fun k=>?_⟩
  · intro u z;rw [show (∑ j : Fin (n+1),D u z j.rev)=∑ j,D u z j from Equiv.sum_comp Fin.revPerm (D u z)];exact DS u z
  · simp_rw [privateRisk_rev];exact F k.rev

theorem sharedLower_rev (a b v : ℝ) (n m : ℕ) (H : sharedLower a b n m v) :
    sharedLower b a n m v := by
  intro U I π E D PN PS EN ES DN DS
  have T (u : U) (z : Fin (m+1)) : ∑ j : Fin (n+1),D u z j.rev=1 := by
    rw [show (∑ j : Fin (n+1),D u z j.rev)=∑ j,D u z j from Equiv.sum_comp Fin.revPerm (D u z)]
    exact DS u z
  obtain ⟨k,F⟩ := H U π (fun u k z=>E u k.rev z) (fun u z j=>D u z j.rev) PN PS
    (fun u k=>EN u k.rev) (fun u k=>ES u k.rev) (fun u z j=>DN u z j.rev) T
  exact ⟨k.rev,by simpa only [privateRisk_rev] using F⟩

#print axioms shared_plateau_exact
#print axioms sharedUpper_scale
#print axioms sharedLower_scale
#print axioms sharedUpper_rev
#print axioms sharedLower_rev
end
end DecisionStoppingAdvice
