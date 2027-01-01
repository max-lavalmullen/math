import MathProofs.DecisionDispatchMomentLP
import MathProofs.DecisionDispatchMarginals
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
def lowFamily (k:ℕ):Finset (Finset J):=univ.filter fun T=>T.Nonempty∧T.card≤k
theorem low_family_membership (k:ℕ) (S:Finset J):S∈lowFamily k↔S.Nonempty∧S.card≤k:=by
  simp [lowFamily]
theorem low_family_singletons (k:ℕ) (hk:1≤k) (i:J):{i}∈lowFamily k:=by
  rw [low_family_membership];simp [hk]
theorem low_class_iff (k:ℕ) (p:(J→Bool)→ℝ) (pn:∀ x,0≤p x) (ps:∑ x,p x=1):
    WalshClass (lowFamily k) p (fun x i=>x i)↔momentsUniform p (fun x i=>x i) k := by
  constructor
  · intro H S hn hs
    exact H.2.2 S ((low_family_membership k S).mpr ⟨hn,hs⟩)
  · intro H
    refine ⟨pn,ps,?_⟩
    intro S hs
    obtain ⟨n,b⟩:=(low_family_membership k S).mp hs
    exact H S n b
/-- If the Fourier score has degree at most k then every k-wise uniform
law has exactly its independent-uniform expectation. -/
theorem low_degree_expectation (k:ℕ) (p:(J→Bool)→ℝ) (f:(J→Bool)→ℝ)
    (H:WalshClass (lowFamily k) p (fun x i=>x i))
    (degree:∀ S:Finset J,k<S.card→walshCoeff f S=0):
    (∑ x,p x*f x)=walshCoeff f ∅ := by
  rw [walsh_expect,sum_eq_single ∅]
  · simp [walsh,H.2.1]
  · intro S _ hs
    by_cases b:S.card≤k
    · rw [H.2.2 S ((low_family_membership k S).mpr ⟨nonempty_iff_ne_empty.mpr hs,b⟩),mul_zero]
    · rw [degree S (lt_of_not_ge b),zero_mul]
  · simp
/-- Conversely a single nonzero high-level coefficient has a feasible
constructive parity-tilt witness strictly above the uniform expectation. -/
theorem high_degree_witness (k:ℕ) (S:Finset J) (h:k<S.card) (f:(J→Bool)→ℝ)
    (nonzero:walshCoeff f S≠0):
    ∃ p:(J→Bool)→ℝ,WalshClass (lowFamily k) p (fun x i=>x i)∧
      walshCoeff f ∅<(∑ x,p x*f x) := by
  obtain ⟨p,pn,ps,pm,P⟩:=subset_tilt_witness S k h f
  refine ⟨p,(low_class_iff k p pn ps).mpr pm,?_⟩
  rw [P]
  linarith [abs_pos.mpr nonzero]
/-- Degree is exactly the threshold for dependence-insensitivity of the
operational one-bit problem. No optimization over encoders remains. -/
theorem dispatch_fourier_degree_criterion (k:ℕ) (hk:1≤k) (r d:ℝ)
    (hn:0<Fintype.card J) (mass:d+(Fintype.card J:ℝ)*r=1):
    (∀ (p:(J→Bool)→ℝ),WalshClass (lowFamily k) p (fun x i=>x i)→
      ∀ (e:J→(J→Bool)→Bool) (dec:J→Bool→Bool),
      dispatchSuccess p (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun x i=>x i) e dec
        ≤(1+iidSlice (J:=J) r d)/2) ↔
      (∀ S:Finset J,k<S.card→walshCoeff (factScore (J:=J) r d) S=0) := by
  constructor
  · intro H S hs
    by_contra hnz
    obtain ⟨p,hp,V⟩:=high_degree_witness k S hs (factScore r d) hnz
    obtain ⟨e,dec,E⟩:=moment_LP_attained (lowFamily k) (low_family_singletons k hk) p r d hn mass hp
    have U:=H p hp e dec
    rw [E] at U
    rw [fact_score_constant_coeff] at V
    linarith
  · intro H p hp e dec
    apply moment_LP_upper (lowFamily k) (low_family_singletons k hk) p (fun x i=>x i) r d _ hn mass hp _ e dec
    intro q hq
    rw [low_degree_expectation k q (factScore r d) hq H,fact_score_constant_coeff]
/-- Same degree criterion on actual uniform k-coordinate marginals. -/
theorem dispatch_marginal_degree_criterion (k:ℕ) (hk:1≤k) (r d:ℝ)
    (hn:0<Fintype.card J) (mass:d+(Fintype.card J:ℝ)*r=1):
    (∀ (p:(J→Bool)→ℝ),(∀ x,0≤p x)→(∑ x,p x=1)→marginalUniform p (fun x i=>x i) k→
      ∀ (e:J→(J→Bool)→Bool) (dec:J→Bool→Bool),
      dispatchSuccess p (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun x i=>x i) e dec
        ≤(1+iidSlice (J:=J) r d)/2) ↔
      (∀ S:Finset J,k<S.card→walshCoeff (factScore (J:=J) r d) S=0) := by
  rw [←dispatch_fourier_degree_criterion k hk r d hn mass]
  constructor
  · intro H p hp e dec
    exact H p hp.1 hp.2.1 ((marginal_moment_equivalence p _ k hp.2.1).mpr ((low_class_iff k p hp.1 hp.2.1).mp hp)) e dec
  · intro H p pn ps pm e dec
    exact H p ((low_class_iff k p pn ps).mpr ((marginal_moment_equivalence p _ k ps).mp pm)) e dec
#print axioms low_family_membership
#print axioms low_class_iff
#print axioms low_degree_expectation
#print axioms high_degree_witness
#print axioms dispatch_fourier_degree_criterion
#print axioms dispatch_marginal_degree_criterion
end
end DecisionDispatch
