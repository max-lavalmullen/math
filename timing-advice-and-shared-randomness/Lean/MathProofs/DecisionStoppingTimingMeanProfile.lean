import MathProofs.DecisionStoppingTimingHorizonVector
import MathProofs.DecisionStoppingTimingHorizonErasureLaw
namespace DecisionStoppingTiming.Horizon
open Finset
noncomputable section

def meanProfileBound (v d:ℕ→ℝ) (n:ℕ):ℝ:=
  ∑ k ∈ range (n+1),max 0 (1-d k)*revealTimeMass v k

/-- A cumulative majorization theorem including the free initial stage. -/
theorem abel_mean_profile (h v a:ℕ→ℝ) (C:∀ k,partialMass h k≤v k)
    (A:∀ k,a (k+1)≤a k) (n:ℕ):
    (∑ k ∈ range (n+1),a k*h k)+a n*(v n-partialMass h n)≤
      ∑ k ∈ range (n+1),a k*revealTimeMass v k:=by
  induction n with
  | zero => simp [partialMass,revealTimeMass];ring_nf;exact le_rfl
  | succ n ih =>
    rw [sum_range_succ (f:=fun k=>a k*h k),sum_range_succ (f:=fun k=>a k*revealTimeMass v k)]
    have E:partialMass h (n+1)=partialMass h n+h (n+1):=by unfold partialMass;rw [sum_range_succ]
    rw [E]
    change _ ≤ (∑ k ∈ range (n+1),a k*revealTimeMass v k)+a (n+1)*(v (n+1)-v n)
    have L:=mul_le_mul_of_nonneg_right (A n) (sub_nonneg.mpr (C n))
    nlinarith only [ih,L]

theorem mean_profile_upper (h p v d:ℕ→ℝ) (n:ℕ)
    (H:∀ k,0≤h k ∧ h k≤p k) (C:∀ k,partialMass h k≤v k)
    (D:∀ k,0≤d k) (DM:∀ k,d k≤d (k+1)):
    partialMass h n-(∑ k ∈ range (n+1),d k*p k) ≤ meanProfileBound v d n:=by
  let a:ℕ→ℝ:=fun k=>max 0 (1-d k)
  have A:∀ k,a (k+1)≤a k:=fun k=>max_le_max_left _ (by linarith [DM k])
  have AN:∀ k,0≤a k:=fun k=>le_max_left _ _
  have Z:=abel_mean_profile h v a C A n
  have L:0≤a n*(v n-partialMass h n):=mul_nonneg (AN n) (sub_nonneg.mpr (C n))
  have V:partialMass h n-(∑ k ∈ range (n+1),d k*p k)≤∑ k ∈ range (n+1),a k*h k:=by
    unfold partialMass
    rw [←sum_sub_distrib]
    apply sum_le_sum
    intro k _
    have Q:=mul_le_mul_of_nonneg_left (H k).2 (D k)
    have R:=mul_le_mul_of_nonneg_right (show 1-d k≤a k from le_max_right _ _) (H k).1
    nlinarith only [Q,R]
  unfold meanProfileBound
  change _ ≤∑ k ∈ range (n+1),a k*revealTimeMass v k
  exact V.trans (by linarith only [Z,L])

/-- The extremal mean-profile witness: a random revelation rank, with an
additional never-revealing atom, is known at the start. Its process is
pathwise nondecreasing; the policy waits only for a profitable rank. -/
def profileAtom (v:ℕ→ℝ) (n:ℕ) (x:Fin (n+2)):ℝ:=
  if x.val≤n then revealTimeMass v x.val else 1-v n
def profileReward (n t:ℕ) (x:Fin (n+2)):ℝ:=if x.val ≤ min t n then 1 else 0
def profileStop (d:ℕ→ℝ) (n:ℕ) (x:Fin (n+2)):ℕ:=
  if x.val≤n ∧ d x.val≤1 then x.val else 0

theorem profileAtom_nonneg (v:ℕ→ℝ) (n:ℕ) (V:0≤v 0 ∧ v n≤1) (VM:Monotone v) (x:Fin (n+2)):
    0≤profileAtom v n x:=by
  unfold profileAtom
  split_ifs
  · exact revealTimeMass_nonneg v V.1 VM _
  · linarith [V.2]

theorem profileAtom_total (v:ℕ→ℝ) (n:ℕ):
    (∑ x:Fin (n+2),profileAtom v n x)=1:=by
  unfold profileAtom
  rw [Fin.sum_univ_eq_sum_range (fun i=>if i≤n then revealTimeMass v i else 1-v n),sum_range_succ]
  simp only [show ¬n+1≤n by omega,if_false]
  have E:(∑ i ∈ range (n+1),if i≤n then revealTimeMass v i else 1-v n)=
      ∑ i ∈ range (n+1),revealTimeMass v i:=by
    apply sum_congr rfl;intro i I;simp [Nat.lt_succ_iff.mp (mem_range.mp I)]
  rw [E,show (∑ i ∈ range (n+1),revealTimeMass v i)=v n from revealTimeMass_prefix v n]
  ring

theorem profileReward_mono (n:ℕ) (x:Fin (n+2)):Monotone (fun t=>profileReward n t x):=by
  intro i j H;unfold profileReward;dsimp
  split_ifs with A B
  · rfl
  · exfalso;exact B (A.trans (min_le_min_right _ H))
  · norm_num
  · rfl

theorem profileReward_mean (v:ℕ→ℝ) (n t:ℕ):
    (∑ x:Fin (n+2),profileAtom v n x*profileReward n t x)=v (min t n):=by
  unfold profileAtom profileReward
  rw [Fin.sum_univ_eq_sum_range (fun i=>(if i≤n then revealTimeMass v i else 1-v n)*(if i ≤ min t n then 1 else 0))]
  have E:(∑ k ∈ range (n+2),(if k≤n then revealTimeMass v k else 1-v n)*(if k ≤ min t n then 1 else 0))=
      ∑ k ∈ range (n+2),if k ≤ min t n then revealTimeMass v k else 0:=by
    apply sum_congr rfl
    intro k _
    by_cases H:k ≤ min t n
    · have L:k≤n:=H.trans (min_le_right _ _);simp [H,L]
    · simp [H]
  rw [E,←sum_filter]
  have Q:((range (n+2)).filter fun k=>k ≤ min t n)=range (min t n+1):=by
    ext k;simp only [mem_filter,mem_range];omega
  rw [Q]
  exact revealTimeMass_prefix v (min t n)

theorem profileStop_bound (d:ℕ→ℝ) (n:ℕ) (x:Fin (n+2)):profileStop d n x≤n:=by
  unfold profileStop;split_ifs with H
  · exact H.1
  · omega

theorem profileStop_exact (v d:ℕ→ℝ) (n:ℕ) (D0:d 0=0):
    (∑ x:Fin (n+2),profileAtom v n x*(profileReward n (profileStop d n x) x-d (profileStop d n x)))=
      meanProfileBound v d n:=by
  unfold meanProfileBound
  unfold profileAtom profileReward profileStop
  rw [Fin.sum_univ_eq_sum_range (fun i=>(if i≤n then revealTimeMass v i else 1-v n)*
      ((if i ≤ min (if i≤n ∧ d i≤1 then i else 0) n then 1 else 0)-d (if i≤n ∧ d i≤1 then i else 0))),sum_range_succ]
  have Z:¬n+1≤n:=by omega
  have Z':¬n+1 ≤ min 0 n:=by omega
  simp only [Z,false_and,if_false,Z',D0,sub_self,mul_zero,add_zero]
  apply sum_congr rfl
  intro i I
  have K:i≤n:=Nat.lt_succ_iff.mp (mem_range.mp I)
  simp only [K,true_and,if_true]
  by_cases H:d i≤1
  · rw [if_pos H,min_eq_left K,if_pos le_rfl,max_eq_right (sub_nonneg.mpr H)]
    ring
  · have A:i≠0:=fun E=>H (by rw [E,D0];norm_num)
    have B:¬i ≤ min 0 n:=by omega
    rw [if_neg H,if_neg B,D0,max_eq_left (by linarith only [le_of_not_ge H])]
    ring

#print axioms mean_profile_upper
#print axioms profileAtom_total
#print axioms profileReward_mean
#print axioms profileReward_mono
#print axioms profileStop_exact
end
end DecisionStoppingTiming.Horizon
