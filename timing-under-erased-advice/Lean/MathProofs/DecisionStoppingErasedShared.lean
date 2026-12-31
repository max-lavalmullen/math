import MathProofs.DecisionStoppingErasedAdvice
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice
noncomputable section
variable {n m : ℕ}
variable {U : Type*} [Fintype U]

def noisyShared (p : ℝ) (π : U→ℝ) (E : U→Fin (n+1)→Fin (m+1)→ℝ)
    (B : U→Fin (m+1)→ℝ) (D : U→Fin (m+1)→Fin (n+1)→ℝ) (k : Fin (n+1)) :=
  ∑ u,π u*noisyCorrect p (E u) (B u) (D u) k

def sharedGain (p : ℝ) (n m : ℕ) := (p*(m+1)+(1-p))/(n+1)

theorem erased_shared_upper_bound (p : ℝ) (P : 0 ≤ p)
    (π : U→ℝ) (E : U→Fin (n+1)→Fin (m+1)→ℝ) (B : U→Fin (m+1)→ℝ) (D : U→Fin (m+1)→Fin (n+1)→ℝ)
    (PN : ∀ u,0 ≤ π u) (PS : ∑ u,π u=1)
    (EN : ∀ u k z,0 ≤ E u k z) (ES : ∀ u k,∑ z,E u k z=1)
    (BS : ∀ u,∑ z,B u z=1) (DN : ∀ u z k,0 ≤ D u z k) (DS : ∀ u z,∑ k,D u z k=1) :
    ∃ k,noisyShared p π E B D k ≤ sharedGain p n m := by
  classical
  have H : ∑ k,noisyShared p π E B D k≤p*(m+1)+(1-p) := by
    unfold noisyShared;rw [sum_comm];simp_rw [←mul_sum]
    calc
      _ ≤ ∑ u,π u*(p*(m+1)+(1-p)) := sum_le_sum fun u _=>
        mul_le_mul_of_nonneg_left (noisy_sum_bound p P (E u) (B u) (D u) (EN u) (ES u) (BS u) (DN u) (DS u)) (PN u)
      _ = _ := by rw [←sum_mul,PS,one_mul]
  obtain ⟨k,_,hk⟩ := exists_min_image (univ : Finset (Fin (n+1))) (noisyShared p π E B D) (by simp)
  have T : (noisyShared p π E B D k)*(n+1:ℝ) ≤ p*(m+1)+(1-p) := by
    calc
      _ = ∑ j : Fin (n+1),noisyShared p π E B D k := by simp [mul_comm]
      _ ≤ _ := (sum_le_sum fun j _=>hk j (mem_univ _)).trans H
  exact ⟨k,(le_div_iff₀ (by positivity : 0 < (n+1:ℝ))).2 T⟩

theorem erased_shared_permutation_achieve (p : ℝ) (H : m ≤ n) :
    ∃ (π : Equiv.Perm (Fin (n+1))→ℝ)
      (E : Equiv.Perm (Fin (n+1))→Fin (n+1)→Fin (m+1)→ℝ)
      (B : Equiv.Perm (Fin (n+1))→Fin (m+1)→ℝ)
      (D : Equiv.Perm (Fin (n+1))→Fin (m+1)→Fin (n+1)→ℝ),
      (∀ u,0 ≤ π u)∧(∑ u,π u=1)∧
      (∀ u k z,0 ≤ E u k z)∧(∀ u k,∑ z,E u k z=1)∧
      (∀ u z,0 ≤ B u z)∧(∀ u,∑ z,B u z=1)∧
      (∀ u z k,0 ≤ D u z k)∧(∀ u z,∑ k,D u z k=1)∧
      ∀ k,noisyShared p π E B D k=sharedGain p n m := by
  classical
  let K := Fintype.card (Equiv.Perm (Fin (n+1)))
  let π : Equiv.Perm (Fin (n+1))→ℝ := fun _=>1/(K:ℝ)
  let E : Equiv.Perm (Fin (n+1))→Fin (n+1)→Fin (m+1)→ℝ := fun u k z=>if z=bookEncode H u k then 1 else 0
  let D : Equiv.Perm (Fin (n+1))→Fin (m+1)→Fin (n+1)→ℝ := fun u z k=>if permCode H u z=k then 1 else 0
  let B : Equiv.Perm (Fin (n+1))→Fin (m+1)→ℝ := fun _ z=>if z=0 then 1 else 0
  refine ⟨π,E,B,D,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u;positivity
  · simp [π,K]
  · intro u k z;unfold E;split <;> norm_num
  · intro u k;simp [E]
  · intro u z;unfold B;split <;> norm_num
  · intro u;simp [B]
  · intro u z k;unfold D;split <;> norm_num
  · intro u z;simp [D]
  · intro k
    have Q (u : Equiv.Perm (Fin (n+1))) : correct (E u) (D u) k=hit H u k := by
      unfold correct
      rw [sum_eq_single (bookEncode H u k)]
      · simpa [E,D] using bookEncode_hit H u k
      · intro z _ hz;simp [E,hz]
      · simp
    have T (u : Equiv.Perm (Fin (n+1))) : erasedCorrect (B u) (D u) k=hit (m:=0) (by omega : 0 ≤ n) u k := by
      unfold erasedCorrect
      rw [sum_eq_single 0]
      · simp [B,D,hit,book,permCode,Fin.castLE_zero,eq_comm]
      · intro z _ hz;simp [B,hz]
      · simp
    unfold noisyShared noisyCorrect
    simp_rw [Q,T,mul_add,sum_add_distrib]
    have P1 (x : ℝ) (f : Equiv.Perm (Fin (n+1))→ℝ) :
        ∑ u,π u*(x*f u)=x*((∑ u,f u)/(K:ℝ)) := by
      unfold π;rw [sum_div,mul_sum];apply sum_congr rfl;intro u _;ring
    rw [P1,P1,hit_probability H k,hit_probability (m:=0) (by omega : 0 ≤ n) k]
    unfold sharedGain
    ring

#print axioms erased_shared_upper_bound
#print axioms erased_shared_permutation_achieve
end
end DecisionStoppingErasedAdvice
