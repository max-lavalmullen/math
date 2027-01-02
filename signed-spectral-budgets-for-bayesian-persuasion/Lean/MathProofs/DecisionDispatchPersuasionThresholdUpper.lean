import MathProofs.DecisionDispatchPersuasionObedience
import MathProofs.DecisionDispatchPersuasionParityUpper
namespace DecisionDispatch
open Finset Filter Topology Set
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
/-- Outward-obedient recommendations need not have convergent posterior
means. Their limiting masses alone must satisfy the same odd budget as
exact target means. This is the adoption-demand frontier. -/
theorem persuasion_threshold_odd_necessary (p:ℝ) (hp:0 < p) (hp1:p<1) (s:ℕ)
    (b y:J→ℝ) (bn:∀ j,0≤b j) (yl:∀ j,-p≤y j) (yu:∀ j,y j≤1-p)
    (Ω:ℕ→Type) [∀ n,Fintype (Ω n)]
    (μ:∀ n,Ω n→ℝ) (F:∀ n,Ω n→Fin n→Bool) (w:∀ n,J→Ω n→ℝ) (q:ℕ→J→ℝ)
    (valid:∀ᶠ n:ℕ in atTop,
      (∀ i,0≤μ n i) ∧ (∑ i,μ n i=1) ∧
      biasedMarginal p (μ n) (F n) (2*(s+1)+1) ∧
      (∀ j i,0≤w n j i) ∧ (∀ i,∑ j,w n j i≤μ n i) ∧
      (∀ j,q n j*(∑ i,w n j i)=∑ i,w n j i*centeredFraction p (F n i)) ∧
      (∀ j,y j*(q n j-y j)≥0))
    (bm:∀ j,Tendsto (fun n:ℕ=>(n:ℝ)^(s+1)*(∑ i,w n j i)) atTop (𝓝 (b j))):
    ∃ x∈persuasionJoint p (1-p) (2*(s+1)) b y,
      x∈persuasionWedge p (1-p) (((s+1).factorial:ℝ)*(p*(1-p))^(s+1)):=by
  by_contra! N
  have bad:Disjoint (persuasionWedge p (1-p) (((s+1).factorial:ℝ)*(p*(1-p))^(s+1)))
      (persuasionJoint p (1-p) (2*(s+1)) b y):=Set.disjoint_left.mpr fun x hW hJ=>N x hJ hW
  obtain ⟨d,lo,hi,A,D,dom,H⟩:=persuasion_joint_dual_certificate p (1-p) _ (2*(s+1))
    hp (sub_pos.mpr hp1) b y bn yl yu bad
  obtain ⟨a,c,AC,mono,inc⟩:=persuasion_outward_minorants p (1-p) (2*(s+1)) d hp (sub_pos.mpr hp1)
    lo hi (by exact ⟨s+1,by omega⟩) (by omega) b y A D bn dom
  have D0:∀ j,c j≤0:=by
    intro j
    have Z:=AC j 0 (by linarith) (by linarith)
    simp at Z
    exact Z
  have L:(∑ j,b j*(a j*y j+c j))≤((s+1).factorial:ℝ)*(p*(1-p))^(s+1):=by
    apply persuasion_limit_price b y a c (fun (n:ℕ) j=>(n:ℝ)^(s+1)*(∑ i,w n j i)) (fun _=>y) _ (1+|d|) bn
      (by positivity) bm (fun _=>tendsto_const_nhds)
    intro δ ε δp ep
    obtain ⟨C,cp,small⟩:=persuasion_affine_small a c D0 δ δp
    filter_upwards [valid,persuasion_joint_odd_eventual_upper p hp hp1 s d C δ ε cp ep lo hi a c AC small δp.le] with n V U
    obtain ⟨mn,ms,M,wn,row,mean,out⟩:=V
    have K:=U (Ω n) (μ n) (F n) mn ms M (w n) (q n) wn row mean
    rw [mul_sum] at K
    refine (sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (sub_le_sub_right (mono j (q n j) (out j)) δ)
      (mul_nonneg (by positivity) (sum_nonneg fun i _=>wn j i))).trans ?_
    simpa [mul_assoc] using K
  exact H.not_ge (inc.trans L)
#print axioms persuasion_threshold_odd_necessary
end
end DecisionDispatch
