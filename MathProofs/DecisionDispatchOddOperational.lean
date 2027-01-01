import MathProofs.DecisionDispatchOddCertificate
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
theorem odd_score_expectation (n k:ℕ) (hn:Fintype.card J=2*n+1) (hm:1 ≤ n)
    (hk:2*n-2≤k) (p:(J→Bool)→ℝ) (ps:∑ x,p x=1)
    (M:momentsUniform p (fun x i=>x i) k) (r d:ℝ) (i:J):
    (∑ x,p x*factScore r d x)=iidSlice (J:=J) r d+
      walshCoeff (factScore r d) (omitSet i)*(∑ j:J,remainingMoment p (omitSet j)) := by
  classical
  rw [walsh_expect]
  let A:Finset (Finset J):=univ.image omitSet
  have empty:∅∉A:=by
    intro H
    obtain ⟨j,_,E⟩:=mem_image.mp H
    exact (nonempty_iff_ne_empty.mp (omit_set_nonempty j (by omega))) E
  let g(S:Finset J):ℝ:=walshCoeff (factScore (J:=J) r d) S*remainingMoment p S
  change (∑ S:Finset J,g S)=_
  have E:∑ S∈insert ∅ A,g S=∑ S:Finset J,g S:=by
    apply sum_subset (subset_univ _)
    intro S _ snot
    have ne:S.Nonempty:=nonempty_iff_ne_empty.mpr (by intro H;subst S;exact snot (mem_insert_self _ _))
    rcases Nat.even_or_odd S.card with ev|od
    · have small:S.card≤k:=by
        have U:S.card≤Fintype.card J:=card_le_univ _
        by_contra! N
        have h:S.card=Fintype.card J-1:=by obtain ⟨j,Q⟩:=ev;omega
        obtain ⟨i,hi⟩:=omit_set_of_card S (by omega) h
        exact snot (mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,hi⟩))
      have Z:remainingMoment p S=0:=M S ne small
      simp [g,Z]
    · unfold g;rw [odd_walsh_zero _ _ (fact_score_even r d) od,zero_mul]
  rw [←E,sum_insert empty]
  have T:g ∅=iidSlice (J:=J) r d:=by simp [g,remainingMoment,walsh,ps,fact_score_constant_coeff]
  rw [T]
  unfold A
  rw [sum_image (fun i _ j _ h=>omit_set_injective h),mul_sum]
  congr 1
  apply sum_congr rfl;intro j _
  unfold g;rw [omit_coeff_symmetric r d j i]
theorem odd_known_score_upper (n k:ℕ) (hn:Fintype.card J=2*n+1) (hm:1 ≤ n)
    (hk:2*n-2≤k) (p:(J→Bool)→ℝ) (pn:∀ x,0≤p x) (ps:∑ x,p x=1)
    (M:momentsUniform p (fun x i=>x i) k) (r d:ℝ) (i:J):
    (∑ x,p x*factScore r d x) ≤ iidSlice (J:=J) r d+
      max (-walshCoeff (factScore r d) (omitSet i))
        ((Fintype.card J:ℝ)/((Fintype.card J:ℝ)-2)*walshCoeff (factScore r d) (omitSet i)):=by
  rw [odd_score_expectation n k hn hm hk p ps M r d i]
  obtain ⟨lo,hi⟩:=odd_envelope_from_positive (fun j=>remainingMoment p (omitSet j)) n hn hm
    (odd_high_density_positive n k hn hm hk p pn ps M)
  let C:=walshCoeff (factScore r d) (omitSet i)
  change iidSlice (J:=J) r d+C*(∑ j:J,remainingMoment p (omitSet j)) ≤ iidSlice (J:=J) r d+max (-C) ((Fintype.card J:ℝ)/((Fintype.card J:ℝ)-2)*C)
  by_cases h:0≤C
  · have Q:=mul_le_mul_of_nonneg_left hi h
    linarith [le_max_right (-C) ((Fintype.card J:ℝ)/((Fintype.card J:ℝ)-2)*C)]
  · have Q:=mul_le_mul_of_nonpos_left lo (le_of_not_ge h)
    linarith [le_max_left (-C) ((Fintype.card J:ℝ)/((Fintype.card J:ℝ)-2)*C)]
theorem odd_known_score_attained (n k:ℕ) (hn:Fintype.card J=2*n+1) (hm:1 ≤ n)
    (hk:k < 2*n) (r d:ℝ) (i:J):
    ∃ p:(J→Bool)→ℝ,WalshClass (lowFamily k) p (fun x i=>x i)∧
      (∑ x,p x*factScore r d x)=iidSlice (J:=J) r d+
        max (-walshCoeff (factScore r d) (omitSet i))
          ((Fintype.card J:ℝ)/((Fintype.card J:ℝ)-2)*walshCoeff (factScore r d) (omitSet i)):=by
  let C:=walshCoeff (factScore r d) (omitSet i)
  let N:ℝ:=Fintype.card J
  have P:2<N:=by dsimp [N];exact_mod_cast (show 2<Fintype.card J by omega)
  have Np:0<N:=by linarith
  have N2:0<N-2:=by linarith
  have hneg:(-1/N:ℝ)≤1/(N-2):=by
    have A:(-1/N:ℝ)≤0:=div_nonpos_of_nonpos_of_nonneg (by norm_num) Np.le
    exact A.trans (div_nonneg (by norm_num) N2.le)
  by_cases H:-C≤N/(N-2)*C
  · refine ⟨oddTilt (1/(N-2)),odd_tilt_low_moments n k hn hm hk _ ⟨hneg,le_rfl⟩,?_⟩
    rw [odd_tilt_payoff r d _ i,max_eq_right H]
    change _+1/(N-2)*N*C=_+N/(N-2)*C;ring
  · refine ⟨oddTilt (-1/N),odd_tilt_low_moments n k hn hm hk _ ⟨le_rfl,hneg⟩,?_⟩
    rw [odd_tilt_payoff r d _ i,max_eq_left (le_of_not_ge H)]
    change _+(-1/N)*N*C=_+(-C)
    field_simp
    <;> ring
/-- Exact odd high-order value, retaining the asymmetric phase in the
upper and lower direction. -/
theorem odd_high_order_random_upper {Ω U:Type} [Fintype Ω] [DecidableEq Ω] [Fintype U]
    (n k:ℕ) (hn:Fintype.card J=2*n+1) (hm:1 ≤ n) (hk:2*n-2≤k) (kpos:1≤k)
    (r d:ℝ) (mass:d+(Fintype.card J:ℝ)*r=1) (i:J)
    (μ:Ω→ℝ) (F:Ω→J→Bool) (pn:∀ x,0≤μ x) (ps:∑ x,μ x=1)
    (M:marginalUniform μ F k)
    (t:U→KnownRows J Ω) (w:U→ℝ) (wn:∀ u,0≤w u) (ws:∑ u,w u=1):
    (∑ u,w u*knownRandomSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F (t u))≤
      (1+iidSlice (J:=J) r d+
        max (-walshCoeff (factScore r d) (omitSet i))
          ((Fintype.card J:ℝ)/((Fintype.card J:ℝ)-2)*walshCoeff (factScore r d) (omitSet i)))/2:=by
  let B:=iidSlice (J:=J) r d+max (-walshCoeff (factScore r d) (omitSet i))
    ((Fintype.card J:ℝ)/((Fintype.card J:ℝ)-2)*walshCoeff (factScore r d) (omitSet i))
  have H:WalshClass (lowFamily k) μ F:=⟨pn,ps,fun S hs=>
    (marginal_moment_equivalence μ F k ps).mp M S ((low_family_membership k S).mp hs).1 ((low_family_membership k S).mp hs).2⟩
  have LP(p:(J→Bool)→ℝ) (hp:WalshClass (lowFamily k) p (fun x i=>x i)):
       ∑ x,p x*factScore r d x≤B:=
    odd_known_score_upper n k hn hm hk p hp.1 hp.2.1 ((low_class_iff k p hp.1 hp.2.1).mp hp) r d i
  have V:=dispatch_moment_random_upper (lowFamily k) (low_family_singletons k kpos) r d B (by omega) mass μ F H LP t w wn ws
  unfold B at V;linarith
theorem odd_high_order_marginal_attained (n k:ℕ) (hn:Fintype.card J=2*n+1) (hm:1 ≤ n)
    (hk:k < 2*n) (kpos:1≤k) (r d:ℝ) (mass:d+(Fintype.card J:ℝ)*r=1) (i:J):
    ∃ p:(J→Bool)→ℝ,(∀ x,0≤p x)∧(∑ x,p x=1)∧marginalUniform p (fun x i=>x i) k∧
      ∃ e dec,dispatchSuccess p (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun x i=>x i) e dec=
        (1+iidSlice (J:=J) r d+
        max (-walshCoeff (factScore r d) (omitSet i))
          ((Fintype.card J:ℝ)/((Fintype.card J:ℝ)-2)*walshCoeff (factScore r d) (omitSet i)))/2:=by
  obtain ⟨p,hp,V⟩:=odd_known_score_attained n k hn hm hk r d i
  obtain ⟨e,dec,E⟩:=moment_LP_attained (lowFamily k) (low_family_singletons k kpos) p r d (by omega) mass hp
  refine ⟨p,hp.1,hp.2.1,?_,e,dec,?_⟩
  · exact (marginal_moment_equivalence p (fun x i=>x i) k hp.2.1).mpr ((low_class_iff k p hp.1 hp.2.1).mp hp)
  · rw [E,V];ring
#print axioms odd_high_order_random_upper
#print axioms odd_high_order_marginal_attained
#print axioms odd_score_expectation
#print axioms odd_known_score_upper
#print axioms odd_known_score_attained
end
end DecisionDispatch
