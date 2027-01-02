import MathProofs.DecisionDispatchPersuasionJointDual
import MathProofs.DecisionDispatchPersuasionOperationalUpper
namespace DecisionDispatch
open Set Finset Filter Topology
noncomputable section
variable {J:Type} [Fintype J]
/-- Necessity of the full odd posterior-moment region for any genuine
sequence of limited-independence experiments. No finite grid restriction. -/
theorem persuasion_odd_region_necessary (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ)
    (b y:J→ℝ) (bn:∀ j,0≤b j) (yl:∀ j,-p≤y j) (yu:∀ j,y j≤1-p)
    (Ω:ℕ→Type) [∀ n,Fintype (Ω n)]
    (μ:∀ n,Ω n→ℝ) (F:∀ n,Ω n→Fin n→Bool) (w:∀ n,J→Ω n→ℝ) (q:ℕ→J→ℝ)
    (valid:∀ᶠ n:ℕ in atTop,
      (∀ i,0≤μ n i) ∧ (∑ i,μ n i=1) ∧
      biasedMarginal p (μ n) (F n) (2*(s+1)+1) ∧
      (∀ j i,0≤w n j i) ∧ (∀ i,∑ j,w n j i≤μ n i) ∧
      (∀ j,q n j*(∑ i,w n j i)=∑ i,w n j i*centeredFraction p (F n i)))
    (bm:∀ j,Tendsto (fun n:ℕ=>(n:ℝ)^(s+1)*(∑ i,w n j i)) atTop (𝓝 (b j)))
    (ym:∀ j,Tendsto (fun n=>q n j) atTop (𝓝 (y j))):
    ∃ x∈persuasionJoint p (1-p) (2*(s+1)) b y,
      x∈persuasionWedge p (1-p) (((s+1).factorial:ℝ)*(p*(1-p))^(s+1)):=by
  by_contra! N
  have bad:Disjoint (persuasionWedge p (1-p) (((s+1).factorial:ℝ)*(p*(1-p))^(s+1)))
      (persuasionJoint p (1-p) (2*(s+1)) b y):=Set.disjoint_left.mpr fun x hW hJ=>N x hJ hW
  obtain ⟨d,lo,hi,A,D,dom,H⟩:=persuasion_joint_dual_certificate p (1-p) _ (2*(s+1))
    hp (sub_pos.mpr hp1) b y bn yl yu bad
  exact H.not_ge (persuasion_operational_upper p hp hp1 s d lo hi A D b y bn dom Ω μ F w q valid bm ym)
#print axioms persuasion_odd_region_necessary
end
end DecisionDispatch
