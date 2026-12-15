import MathProofs.CorrelationGapDimensionInterlacing
import Mathlib.Tactic

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (productLaw weight expect hit total HasMarginals)
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The multiplier on a coordinate's failure probability when its marginal is raised. -/
def failureScale (x y : I → ℝ) (i : I) : ℝ :=
  if x i = 1 then 1 else (1-y i)/(1-x i)

omit [Fintype I] [DecidableEq I] in
theorem failureScale_spec (x y : I → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, x i ≤ y i ∧ y i ≤ 1) :
    ∀ i, 0 ≤ failureScale x y i ∧ failureScale x y i ≤ 1 ∧
      failureScale x y i * (1-x i) = 1-y i := by
  intro i
  by_cases e : x i=1
  · have hyi : y i=1 := by linarith [(hy i).1,(hy i).2]
    simp [failureScale,e,hyi]
  · have h0 : 0 < 1-x i := sub_pos.mpr (lt_of_le_of_ne (hx i).2 e)
    rw [failureScale,if_neg e]
    refine ⟨div_nonneg (by linarith [(hy i).2]) h0.le,(div_le_one h0).mpr ?_,div_mul_cancel₀ _ h0.ne'⟩
    linarith [(hy i).1]

/-- A parity law can be pushed toward larger marginals by independent successes.
The empty-cell probability is multiplied by the product of the failure scales. -/
theorem raise_marginals (p : Law I) (x y : I → ℝ)
    (hp : IsAlmostIndependent x p) (hcard : 1 < Fintype.card I)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, x i ≤ y i ∧ y i ≤ 1) :
    ∃ q, IsAlmostIndependent y q ∧
      q noneOn=(∏ i, failureScale x y i)*p noneOn ∧
      expect p (hit Finset.univ) ≤ expect q (hit Finset.univ) := by
  obtain ⟨δ,rfl⟩ := hp.eq_shift
  let K := ∏ i, failureScale x y i
  have hK0 : 0 ≤ K := Finset.prod_nonneg (fun i _ => (failureScale_spec x y hx hy i).1)
  have hK1 : K ≤ 1 := Finset.prod_le_one (fun i _ => (failureScale_spec x y hx hy i).1)
    (fun i _ => (failureScale_spec x y hx hy i).2.1)
  have point (S : Bundle I) : K*productLaw x S ≤ productLaw y S := by
    change (∏ i, failureScale x y i)*(∏ i, weight x i (S i)) ≤ ∏ i, weight y i (S i)
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro i _
      apply mul_nonneg (failureScale_spec x y hx hy i).1
      cases h : S i <;> simp [weight] <;> linarith [(hx i).1,(hx i).2]
    · intro i _
      cases h : S i
      · simpa [weight,h] using (failureScale_spec x y hx hy i).2.2.le
      · simp only [weight,if_true]
        exact (mul_le_of_le_one_left (hx i).1 (failureScale_spec x y hx hy i).2.1).trans (hy i).1
  let q := ParityShift y (K*δ)
  have hq0 (S) : 0 ≤ q S := by
    calc
      0 ≤ K*ParityShift x δ S := mul_nonneg hK0 (hp.1.nonneg S)
      _ = K*productLaw x S+(K*δ)*parity S := by unfold ParityShift; ring
      _ ≤ q S := add_le_add_right (point S) _
  have hq := shift_isAlmostIndependent y (K*δ) hcard hq0
  have hnone : q noneOn=K*ParityShift x δ noneOn := by
    have he : productLaw y (noneOn : Bundle I) = K*productLaw x (noneOn : Bundle I) := by
      change (∏ i, (1-y i)) = (∏ i, failureScale x y i)*(∏ i, (1-x i))
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => ((failureScale_spec x y hx hy i).2.2).symm
    unfold q ParityShift
    rw [he]
    ring
  refine ⟨q,hq,hnone,?_⟩
  rw [expect_full_hit _ hp.1.mass,expect_full_hit _ hq.1.mass]
  change 1 - ParityShift x δ noneOn ≤ 1 - q noneOn
  rw [hnone]
  exact sub_le_sub_left (mul_le_of_le_one_left (hp.1.nonneg _) hK1) 1

#print axioms failureScale_spec
#print axioms raise_marginals

/-- Independent probability of a proper union, bounded using a padded vector. -/
theorem proper_hit_bound (m : ℕ) (x : Fin (m+2) → ℝ) (hx : ∀ i,0 ≤ x i ∧ x i ≤ 1)
    (A : Finset (Fin (m+2))) (hA : A ≠ Finset.univ) :
    ParityBalance.independentRetention (m+1) 1 * min (∑ i ∈ A, x i) 1 ≤
      1 - ∏ i ∈ A, (1 - x i) := by
  classical
  let B := ParityBalance.independentRetention (m+1) 1
  have low (z : Fin (m+2) → ℝ) (hz : ∀ i,z i ≤ 1)
      (hpos : 0 < ∑ i ∈ A,z i) (hsmall : (∑ i ∈ A,z i) ≤ 1) :
      B*(∑ i ∈ A,z i) ≤ 1-(∏ i ∈ A,(1-z i)) := by
    obtain ⟨j,hj⟩ : ∃ j, j ∉ A := by
      by_contra! h
      exact hA (Finset.eq_univ_of_forall h)
    let a (i : Fin (m+2)) := if i ∈ A then z i else 0
    let y (i : Fin (m+1)) := a (j.succAbove i)
    have hAz : (Finset.univ.filter (fun i => i ∈ A)) = A := by ext i; simp
    have haj : a j = 0 := by simp [a,hj]
    have hsum : (∑ i,y i) = ∑ i ∈ A,z i := by
      have h₁ := Fin.sum_univ_succAbove a j
      change (∑ i,a i) = a j+∑ i,y i at h₁
      rw [haj,zero_add] at h₁
      rw [←h₁]
      simp only [a, ←Finset.sum_filter,hAz]
    have hprod : (∏ i,(1-y i)) = ∏ i ∈ A,(1-z i) := by
      have h₁ := Fin.prod_univ_succAbove (fun i => 1-a i) j
      change (∏ i,(1-a i)) = (1-a j)*∏ i,(1-y i) at h₁
      rw [haj,sub_zero,one_mul] at h₁
      rw [←h₁]
      have h₂ (i) : 1-a i = if i ∈ A then 1-z i else 1 := by
        by_cases h : i ∈ A <;> simp [a,h]
      simp only [h₂,←Finset.prod_filter,hAz]
    have hy (i) : y i ≤ 1 := by
      dsimp [y,a]
      split
      · exact hz _
      · norm_num
    have hh := ParityBalance.padded_hit_ge_uniform (m+1) (by omega) y 1 hy
      (hsum.symm ▸ hpos) (hsum.symm ▸ hsmall) le_rfl
    rw [hsum,hprod] at hh
    exact (le_div_iff₀ hpos).mp hh
  let t := ∑ i ∈ A,x i
  have ht0 : 0 ≤ t := Finset.sum_nonneg (fun i _ => (hx i).1)
  rcases eq_or_lt_of_le ht0 with h0 | ht
  · change B*min t 1 ≤ _
    rw [←h0,min_eq_left (by norm_num : (0:ℝ) ≤ 1),mul_zero]
    exact sub_nonneg.mpr (Finset.prod_le_one (fun i _ => sub_nonneg.mpr (hx i).2)
      (fun i _ => by linarith [(hx i).1]))
  · change B*min t 1 ≤ _
    by_cases ht1 : t ≤ 1
    · rw [min_eq_left ht1]
      exact low x (fun i => (hx i).2) ht ht1
    · rw [min_eq_right (le_of_not_ge ht1)]
      let y (i : Fin (m+2)) := x i/t
      have hy (i) : y i ≤ x i := div_le_self (hx i).1 (le_of_not_ge ht1)
      have hyt : (∑ i ∈ A,y i) = 1 := by
        simp only [y,←Finset.sum_div]
        exact div_self ht.ne'
      have hp := low y (fun i => (hy i).trans (hx i).2)
        (hyt.symm ▸ (by norm_num : (0:ℝ)<1)) hyt.le
      rw [hyt] at hp
      exact hp.trans (sub_le_sub_left (Finset.prod_le_prod
        (fun i _ => sub_nonneg.mpr (hx i).2) (fun i _ => sub_le_sub_left (hy i) 1)) 1)

theorem sharp_at_one_bounds (n : ℕ) (hn : 4 ≤ n) (R : ℝ) (h : SharpAt n 1 R) :
    0 < R ∧ R < ParityBalance.independentRetention (n-1) 1 := by
  obtain ⟨v,hv,hval⟩ := exists_sharpAt_with_dimension_value n hn 1 (by norm_num) le_rfl
  have hbase : 0 < ParityBalance.independentRetention n 1 := by
    unfold ParityBalance.independentRetention
    rw [div_one]
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : 0 < (n:ℝ) := by linarith
    have hh := div_pos (show (0:ℝ)<1 by norm_num) hn0
    have hk : 1/(n:ℝ) ≤ 1 := (div_le_one hn0).mpr (by linarith)
    apply sub_pos.mpr
    exact pow_lt_one₀ (sub_nonneg.mpr hk) (by linarith) (by omega)
  refine ⟨hbase.trans ((sharpAt_unique h hv).symm ▸ (ParityBalance.dimension_value_bounds hn
    (by norm_num : (0:ℝ)<1) le_rfl hval).1),?_⟩
  rcases eq_or_lt_of_le hn with h4 | hn5
  · subst n
    have hv4 : SharpAt 4 1 (11/16) := by
      intro r
      rw [sharp_even_fixed_total 4 (by omega) (by decide) 1 (by norm_num) le_rfl r]
      norm_num
    rw [sharpAt_unique h hv4]
    norm_num [ParityBalance.independentRetention]
  · have hdim : n-1+1=n := by omega
    obtain ⟨w,hw,_⟩ := exists_sharpAt_with_dimension_value (n-1) (by omega) 1 (by norm_num) le_rfl
    have h' : SharpAt (n-1+1) 1 R := hdim.symm ▸ h
    exact (sharpAt_interlacing (n-1) (by omega) 1 (by norm_num) le_rfl w R hw h').2.1

#print axioms proper_hit_bound
#print axioms sharp_at_one_bounds

theorem sharpAt_one_retains_low (n : ℕ) (hn : 4 ≤ n) (R : ℝ) (h : SharpAt n 1 R)
    (x : Fin n → ℝ) (hx : ∀ i,0 ≤ x i ∧ x i ≤ 1) (hs : 0 < total x) (hs' : total x ≤ 1) :
    retentionHolds x R := by
  rcases Nat.even_or_odd n with he | ho
  · have hR := (sharp_even_fixed_total n hn he 1 (by norm_num) le_rfl R).mp ((h R).mpr le_rfl)
    apply (sharp_even_low_total n hn he R).mpr _ x hx hs hs'
    simpa only [ParityBalance.parityUniform,mul_one] using hR
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+1 := ⟨n-1, by omega⟩
    have hm : 4 ≤ m := by
      have hb : m ≠ 3 := by
        intro hh
        subst m
        obtain ⟨k,hk⟩ := ho
        omega
      omega
    obtain ⟨t,ht,hroot,hfixed⟩ := sharp_odd_fixed_total m hm ho 1 (by norm_num) le_rfl
    obtain ⟨t',ht',hroot',hglobal⟩ := sharp_odd_low_total m hm ho
    have he : t=t' := (ParityBalance.oddSlope_strictMono m (by omega) 1 le_rfl).injOn
      ⟨ht.1.le,ht.2.le⟩ ⟨ht'.1.le,ht'.2.le⟩ (hroot.trans hroot'.symm)
    have hR := (hfixed R).mp ((h R).mpr le_rfl)
    apply (hglobal R).mpr _ x hx hs hs'
    simpa only [he,mul_one] using hR

private theorem full_hit_low (n : ℕ) (hn : 4 ≤ n) (R : ℝ) (h : SharpAt n 1 R)
    (x : Fin n → ℝ) (hx : ∀ i,0 ≤ x i ∧ x i ≤ 1)
    (hs : 0 < total x) (hs' : total x ≤ 1) :
    ∃ q, IsAlmostIndependent x q ∧ R*total x ≤ expect q (hit Finset.univ) := by
  have hret := sharpAt_one_retains_low n hn R h x hx hs hs'
  obtain ⟨q,hq,hle⟩ := hret (hit Finset.univ) (MathProofs.CorrelationGapFinite.singletonCompletion x)
    (hit_admissible _) (MathProofs.CorrelationGapFinite.singletonCompletion_marginals x (fun i => (hx i).1) hs')
  rw [expect_singletonCompletion_hit] at hle
  exact ⟨q,hq,hle⟩

theorem best_coverage_witness (n : ℕ) (hn : 4 ≤ n) (R : ℝ) (h : SharpAt n 1 R)
    (x : Fin n → ℝ) (hx : ∀ i,0 ≤ x i ∧ x i ≤ 1) :
    ∃ q, IsAlmostIndependent x q ∧
      ∀ A : Finset (Fin n), R*min (∑ i ∈ A,x i) 1 ≤ expect q (hit A) := by
  have hc : 1 < Fintype.card (Fin n) := by simp; omega
  obtain ⟨T,q,_,_,_,hq,hmax⟩ := attaining_shift x hx hc
  refine ⟨q,hq,?_⟩
  intro A
  by_cases hA : A=Finset.univ
  · subst A
    change R*min (total x) 1 ≤ _
    have hs0 : 0 ≤ total x := Finset.sum_nonneg (fun i _ => (hx i).1)
    rcases eq_or_lt_of_le hs0 with hsEq | hs
    · rw [←hsEq,min_eq_left (by norm_num : (0:ℝ)≤1),mul_zero]
      exact Finset.sum_nonneg (fun S _ => mul_nonneg (hq.1.nonneg S) (MathProofs.CorrelationGapFinite.hit_nonneg _ _))
    by_cases hxle : total x ≤ 1
    · rw [min_eq_left hxle]
      obtain ⟨p,hp,hle⟩ := full_hit_low n hn R h x hx hs hxle
      exact hle.trans (hmax p hp _)
    · let y (i : Fin n) := x i / total x
      have hxy (i) : y i ≤ x i := div_le_self (hx i).1 (le_of_not_ge hxle)
      have hy (i) : 0 ≤ y i ∧ y i ≤ 1 :=
        ⟨div_nonneg (hx i).1 hs.le,(hxy i).trans (hx i).2⟩
      have hys : total y=1 := by
        show (∑ i, x i/total x)=1
        rw [←Finset.sum_div]
        exact div_self hs.ne'
      obtain ⟨p,hp,hle⟩ := full_hit_low n hn R h y hy
        (hys.symm ▸ (by norm_num : (0:ℝ)<1)) hys.le
      obtain ⟨q',hq',_,hincr⟩ := raise_marginals p y x hp hc hy (fun i => ⟨hxy i,(hx i).2⟩)
      rw [min_eq_right (le_of_not_ge hxle),←hys]
      exact hle.trans (hincr.trans (hmax q' hq' _))
  · obtain ⟨δ,rfl⟩ := hq.eq_shift
    rw [expect_hit_proper_shift x δ hA,MathProofs.CorrelationGapFinite.productLaw_hit]
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
    have hb := (sharp_at_one_bounds (m+2) hn R h).2
    rw [show m+2-1=m+1 by omega] at hb
    have hpos : 0 ≤ min (∑ i ∈ A,x i) 1 := le_min (Finset.sum_nonneg (fun i _ => (hx i).1)) zero_le_one
    exact (mul_le_mul_of_nonneg_right hb.le hpos).trans (proper_hit_bound m x hx A hA)

#print axioms sharpAt_one_retains_low
#print axioms best_coverage_witness

def coverageValue (w : Finset I → ℝ) (S : Bundle I) : ℝ :=
  ∑ A : Finset I, w A * hit A S

theorem expect_coverageValue (p : Law I) (w : Finset I → ℝ) :
    expect p (coverageValue w) = ∑ A, w A * expect p (hit A) := by
  unfold expect coverageValue
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro S _
  ring

private theorem expect_hit_le_mass_one {p : Law I} {x : I → ℝ} (hp : HasMarginals p x)
    (A : Finset I) : expect p (hit A) ≤ 1 := by
  unfold expect
  calc
    _ ≤ ∑ S : Bundle I,p S := by
      apply Finset.sum_le_sum
      intro S _
      have h : hit A S ≤ 1 := by unfold hit; split <;> norm_num
      exact mul_le_of_le_one_right (hp.nonneg S) h
    _ = _ := hp.mass

def GlobalCoverageHolds (n : ℕ) (r : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i,0 ≤ x i ∧ x i ≤ 1) →
    ∃ q, IsAlmostIndependent x q ∧
      ∀ (p : Law (Fin n)) (w : Finset (Fin n) → ℝ), HasMarginals p x →
        (∀ A,0 ≤ w A) → r*expect p (coverageValue w) ≤ expect q (coverageValue w)

/-- The sharp low-total coefficient at total one is also the global coefficient
for nonnegative weighted coverage, with a universal witness at each vector. -/
theorem sharp_global_coverage (n : ℕ) (hn : 4 ≤ n) (R r : ℝ) (h : SharpAt n 1 R) :
    GlobalCoverageHolds n r ↔ r ≤ R := by
  constructor
  · intro hglob
    apply (h r).mp
    intro x hx ht
    have hc : 1 < Fintype.card (Fin n) := by simp; omega
    obtain ⟨T,hT,hmin,equiv⟩ := sharp_retention_union_only x hx hc
      (ht ▸ (show (0:ℝ)<1 by norm_num)) (ht ▸ (le_rfl : (1:ℝ) ≤ 1))
    obtain ⟨q,hq,hall⟩ := hglob x hx
    let p := MathProofs.CorrelationGapFinite.singletonCompletion x
    have hp : HasMarginals p x := MathProofs.CorrelationGapFinite.singletonCompletion_marginals
       x (fun i => (hx i).1) ht.le
    let w (A : Finset (Fin n)) : ℝ := if A=Finset.univ then 1 else 0
    have hw (A) : 0 ≤ w A := by unfold w; split <;> norm_num
    have hwf : coverageValue w = hit Finset.univ := by
      funext S
      simp [coverageValue,w,ite_mul]
    have hcov := hall p w hp hw
    rw [hwf,expect_singletonCompletion_hit] at hcov
    have hf : r*total x ≤ expect q (hit Finset.univ) := hcov
    obtain ⟨δ,rfl⟩ := hq.eq_shift
    have hnT := hq.1.nonneg T
    rw [expect_full_hit _ hq.1.mass] at hf
    apply (equiv r).mpr
    unfold ParityShift at hf hnT
    rw [parity_noneOn,mul_one] at hf
    rw [hT,mul_one] at hnT
    linarith only [hf,hnT]
  · intro hr x hx
    obtain ⟨q,hq,hA⟩ := best_coverage_witness n hn R h x hx
    have hR := (sharp_at_one_bounds n hn R h).1.le
    refine ⟨q,hq,?_⟩
    intro p w hp hw
    have htest (A : Finset (Fin n)) :
        r*expect p (hit A) ≤ expect q (hit A) := calc
      _ ≤ R*expect p (hit A) := mul_le_mul_of_nonneg_right hr
        (Finset.sum_nonneg (fun S _ => mul_nonneg (hp.nonneg S) (MathProofs.CorrelationGapFinite.hit_nonneg _ _)))
      _ ≤ R*min (∑ i ∈ A,x i) 1 := mul_le_mul_of_nonneg_left
        (le_min (expect_hit_le_marginal_sum hp A) (expect_hit_le_mass_one hp A)) hR
      _ ≤ _ := hA A
    rw [expect_coverageValue,expect_coverageValue,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro A _
    rw [← mul_assoc,mul_comm r (w A),mul_assoc]
    exact mul_le_mul_of_nonneg_left (htest A) (hw A)

#print axioms expect_coverageValue
#print axioms sharp_global_coverage

/-- Above total mass one, the best full hit is strictly larger than the
global coverage coefficient, with an explicit increase by thinning and raising. -/
theorem high_total_full_hit_margin (n : ℕ) (hn : 4 ≤ n) (R : ℝ) (h : SharpAt n 1 R)
    (x : Fin n → ℝ) (hx : ∀ i,0 ≤ x i ∧ x i ≤ 1) (hs : 1 < total x) :
    let y := fun i => x i/total x
    let K := ∏ i, failureScale y x i
    ∃ q, IsAlmostIndependent x q ∧
      R < 1-K*(1-R) ∧ 1-K*(1-R) ≤ expect q (hit Finset.univ) := by
  let y (i : Fin n) := x i/total x
  let K := ∏ i, failureScale y x i
  have hxys (i) : y i ≤ x i := div_le_self (hx i).1 hs.le
  have hy (i) : 0 ≤ y i ∧ y i ≤ 1 :=
    ⟨div_nonneg (hx i).1 (by linarith), (hxys i).trans (hx i).2⟩
  have hxy (i) : y i ≤ x i ∧ x i ≤ 1 := ⟨hxys i,(hx i).2⟩
  have hys : total y=1 := by
    show (∑ i, x i/total x)=1
    rw [←Finset.sum_div]
    change total x/total x=1
    exact div_self (by linarith)
  have hc : 1 < Fintype.card (Fin n) := by simp; omega
  obtain ⟨p,hp,hle⟩ := full_hit_low n hn R h y hy (hys.symm ▸ (by norm_num : (0:ℝ)<1)) hys.le
  rw [hys,mul_one,expect_full_hit _ hp.1.mass] at hle
  obtain ⟨q,hq,hqn,_⟩ := raise_marginals p y x hp hc hy hxy
  have hK0 : 0 ≤ K := Finset.prod_nonneg (fun i _ => (failureScale_spec y x hy hxy i).1)
  obtain ⟨j,hj⟩ : ∃ j, 0 < x j := by
    by_contra! hno
    have hz (i) : x i=0 := le_antisymm (hno i) (hx i).1
    have hz' : total x=0 := by simp [total,hz]
    linarith
  have hjy : y j < x j := by
    exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith only [mul_pos hj (sub_pos.mpr hs)])
  have hKj : failureScale y x j < 1 := by
    rw [failureScale,if_neg (ne_of_lt (hjy.trans_le (hx j).2))]
    apply (div_lt_one (by linarith [(hx j).2])).mpr
    linarith
  have hKlt : K < 1 := by
    let F := (Finset.univ : Finset (Fin n)).erase j
    have hf : ∏ i ∈ F, failureScale y x i ≤ 1 :=
      Finset.prod_le_one (fun i _ => (failureScale_spec y x hy hxy i).1)
        (fun i _ => (failureScale_spec y x hy hxy i).2.1)
    have he : (∏ i ∈ F, failureScale y x i) * failureScale y x j = K :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ _)
    rw [←he]
    exact (mul_le_of_le_one_left (failureScale_spec y x hy hxy j).1 hf).trans_lt hKj
  have hR1 : R < 1 := by
    apply (sharp_at_one_bounds n hn R h).2.trans_le
    unfold ParityBalance.independentRetention
    rw [div_one]
    have hn3 : (3:ℝ) ≤ (n-1:ℕ) := by exact_mod_cast (show 3≤n-1 by omega)
    have hh : 1/((n-1:ℕ):ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr hh) _)
  refine ⟨q,hq,?_,?_⟩
  · change R < 1-K*(1-R)
    nlinarith only [mul_pos (sub_pos.mpr hKlt) (sub_pos.mpr hR1)]
  · change 1-K*(1-R) ≤ expect q (hit Finset.univ)
    rw [expect_full_hit _ hq.1.mass,hqn]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith only [hle]) hK0) 1

#print axioms high_total_full_hit_margin

/-- A proper feature of positive marginal mass has strictly better retention
than the global coverage constant under every admissible independent law. -/
theorem proper_feature_strict (n : ℕ) (hn : 4 ≤ n) (R : ℝ) (h : SharpAt n 1 R)
    (x : Fin n → ℝ) (hx : ∀ i,0 ≤ x i ∧ x i ≤ 1)
    (A : Finset (Fin n)) (hA : A ≠ Finset.univ) (hpos : 0 < ∑ i ∈ A,x i)
    (q : Law (Fin n)) (hq : IsAlmostIndependent x q) :
    R*min (∑ i ∈ A,x i) 1 < expect q (hit A) := by
  obtain ⟨δ,rfl⟩ := hq.eq_shift
  rw [expect_hit_proper_shift x δ hA, MathProofs.CorrelationGapFinite.productLaw_hit]
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=m+2 := ⟨n-2,by omega⟩
  have hb := (sharp_at_one_bounds (m+2) hn R h).2
  rw [show m+2-1=m+1 by omega] at hb
  have hv : 0 < min (∑ i ∈ A,x i) 1 := lt_min hpos (by norm_num)
  exact (mul_lt_mul_of_pos_right hb hv).trans_le (proper_hit_bound m x hx A hA)

#print axioms proper_feature_strict
end
end MathProofs.CorrelationGapAlmostIndependent
