import MathProofs.CorrelationGapCoverageGlobal
import Mathlib.Probability.Distributions.Poisson
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Deriv

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (productLaw weight expect hit)
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The least even cell is at most 2^{-n}. Choose each smaller coordinate
weight; if the parity is wrong, flip the cheapest coordinate to change. -/
theorem even_cell_at_most_uniform (x : I → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hc : 2 ≤ Fintype.card I) :
    ∃ S : Bundle I, parity S = 1 ∧ productLaw x S ≤ (1/2)^(Fintype.card I) := by
  classical
  let z (i : I) := min (x i) (1-x i)
  let S : Bundle I := fun i => decide (x i ≤ 1-x i)
  have hz0 (i) : 0 ≤ z i := le_min (hx i).1 (by linarith [(hx i).2])
  have hzh (i) : z i ≤ 1/2 := by
    dsimp [z]
    by_cases hi : x i ≤ 1-x i
    · rw [min_eq_left hi]; linarith
    · rw [min_eq_right (le_of_not_ge hi)]; linarith
  have hsmall (i) : weight x i (S i) = z i := by
    by_cases hi : x i ≤ 1-x i
    · simp [weight,S,z,hi]
    · simp [weight,S,z,hi,min_eq_right (le_of_not_ge hi)]
  rcases parity_eq_one_or_neg_one S with hS | hS
  · refine ⟨S,hS,?_⟩
    unfold productLaw
    simp_rw [hsmall]
    calc
      _ ≤ ∏ _ : I, (1/2:ℝ) := Finset.prod_le_prod (fun i _ => hz0 i) (fun i _ => hzh i)
      _ = _ := by simp
  · obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset I) z
      (Finset.card_pos.mp (by simpa using (show 0 < Fintype.card I by omega)))
    let U := toggle j S
    have hU : parity U=1 := by rw [show U=toggle j S by rfl,parity_toggle,hS,neg_neg]
    have hflip : weight x j (U j)=1-z j := by
      rw [show U j = !(S j) by exact toggle_same j S]
      have hh := hsmall j
      cases hjb : S j <;> simp [weight,hjb] at hh ⊢ <;> linarith
    let E := (Finset.univ : Finset I).erase j
    have hj0 (i) (hi : i ∈ E) : weight x i (U i)=z i := by
      rw [show U i=S i from toggle_other (Finset.mem_erase.mp hi).1 S,hsmall]
    have hfactor : productLaw x U = (∏ i ∈ E,z i)*(1-z j) := by
      unfold productLaw
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),hflip]
      congr 1
      exact Finset.prod_congr rfl hj0
    have hprod : (∏ i ∈ E,z i) ≤ (z j)^((Fintype.card I)-1) := by
      calc
        _ ≤ ∏ i ∈ E,z j := Finset.prod_le_prod (fun i _ => hz0 i) (fun i _ => hj i (Finset.mem_univ _))
        _ = _ := by simp [E,Finset.card_erase_of_mem (Finset.mem_univ j)]
    have hdec : 0 < Fintype.card I-1 := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card I-1 ≠ 0 by omega)
    have hcard : Fintype.card I=k+2 := by omega
    have h1z : 0 ≤ 1-z j := by linarith [hzh j]
    refine ⟨U,hU,?_⟩
    rw [hfactor]
    calc
      _ ≤ (z j)^(Fintype.card I-1)*(1-z j) := mul_le_mul_of_nonneg_right hprod h1z
      _ = (z j)^k*(z j*(1-z j)) := by rw [hk,pow_succ]; ring
      _ ≤ (1/2)^k*(1/2)^2 := by
        apply mul_le_mul (pow_le_pow_left₀ (hz0 j) (hzh j) k) _ (mul_nonneg (hz0 j) h1z) (by positivity)
        nlinarith [sq_nonneg (z j-1/2)]
      _ = _ := by rw [hcard,pow_add]

#print axioms even_cell_at_most_uniform

def ones {n : ℕ} (S : Bundle (Fin n)) : ℕ := ∑ i, (S i).toNat

def signedCount (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ S : Bundle (Fin n), parity S*f (ones S)

theorem signedCount_succ (n : ℕ) (f : ℕ → ℝ) :
    signedCount (n+1) f = signedCount n (fun j => f j-f (j+1)) := by
  let e : Bool × Bundle (Fin n) ≃ Bundle (Fin (n+1)) := Fin.consEquiv (fun _ => Bool)
  unfold signedCount
  rw [←e.sum_comp (fun S => parity S*f (ones S)),Fintype.sum_prod_type,Fintype.sum_bool]
  have hpar (b : Bool) (S : Bundle (Fin n)) : parity (e (b,S)) = sign b*parity S := by
    unfold parity
    rw [Fin.prod_univ_succ]
    simp [e]
  have hones (b : Bool) (S : Bundle (Fin n)) : ones (e (b,S)) = b.toNat+ones S := by
    unfold ones
    rw [Fin.sum_univ_succ]
    simp [e]
  simp_rw [hpar,hones]
  simp only [sign, if_true, if_false, Bool.false_eq_true, neg_mul, one_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  simp [Bool.toNat]
  ring_nf

theorem signedCount_sub (n : ℕ) (f g : ℕ → ℝ) :
    signedCount n (fun j => f j-g j) = signedCount n f-signedCount n g := by
  simp [signedCount,mul_sub,Finset.sum_sub_distrib]

theorem signedCount_weight (n j : ℕ) :
    signedCount n (fun t => if t=j then 1 else 0) = (-1:ℝ)^j*(n.choose j:ℝ) := by
  induction n generalizing j with
  | zero =>
    rw [signedCount,Fintype.sum_unique]
    cases j <;> simp [parity,ones]
  | succ n ih =>
    rw [signedCount_succ,signedCount_sub]
    cases j with
    | zero =>
      simp [ih]
      simp [signedCount]
    | succ j =>
      simp only [show ∀ t : ℕ, t+1=j.succ ↔ t=j by intro t; omega]
      rw [ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ (-1:ℝ)]
      ring

theorem truncated_rank_parity (m k : ℕ) (hk : 0 < k) :
    signedCount (m+2) (fun t => ((min k t : ℕ):ℝ)) =
      (-1:ℝ)^k*(m.choose (k-1):ℝ) := by
  have hdiff (t : ℕ) :
      ((min k t : ℕ):ℝ)-((min k (t+1):ℕ):ℝ) -
        (((min k (t+1):ℕ):ℝ)-((min k (t+1+1):ℕ):ℝ)) =
          -(if t=k-1 then (1:ℝ) else 0) := by
    rcases lt_trichotomy (t+1) k with h | h | h
    · rw [min_eq_right (by omega : t ≤ k),min_eq_right (by omega : t+1 ≤ k),
        min_eq_right (by omega : t+1+1 ≤ k),if_neg (by omega : t ≠ k-1)]
      push_cast
      ring
    · rw [min_eq_right (by omega : t ≤ k),min_eq_left (by omega : k ≤ t+1),
        min_eq_left (by omega : k ≤ t+1+1),if_pos (by omega : t=k-1),←h]
      push_cast
      ring
    · simp [min_eq_left (by omega : k ≤ t),min_eq_left (by omega : k ≤ t+1),
        min_eq_left (by omega : k ≤ t+1+1),if_neg (by omega : t ≠ k-1)]
  have hn : signedCount (m+2) (fun t => ((min k t : ℕ):ℝ)) =
      -signedCount m (fun t => if t=k-1 then 1 else 0) := by
    rw [signedCount_succ,signedCount_succ]
    simp only [signedCount,hdiff,mul_neg,Finset.sum_neg_distrib]
  rw [hn,signedCount_weight]
  have hK := Nat.sub_add_cancel (show 1 ≤ k by omega)
  calc
    _ = (-1:ℝ)^(k-1+1)*(m.choose (k-1):ℝ) := by rw [pow_succ]; ring
    _ = _ := by rw [hK]

#print axioms signedCount_succ
#print axioms signedCount_weight
#print axioms truncated_rank_parity

theorem central_choose_bound (m j : ℕ) (hm : 3 ≤ m) :
    m.choose j ≤ 3*2^(m-3) := by
  obtain ⟨k,rfl⟩ : ∃ k, m=k+3 := ⟨m-3,by omega⟩
  simp only [Nat.add_sub_cancel]
  induction k generalizing j with
  | zero =>
    by_cases hj : j ≤ 3
    · interval_cases j <;> decide
    · rw [Nat.choose_eq_zero_of_lt (by omega : 0+3<j)]
      omega
  | succ k ih =>
    cases j with
    | zero =>
      simp only [Nat.choose_zero_right]
      have hz : 0 < (2:ℕ)^k.succ := by positivity
      omega
    | succ j =>
      rw [show k.succ+3=(k+3).succ by omega,Nat.choose_succ_succ,pow_succ]
      have a := ih j
      have b := ih j.succ
      omega

theorem poisson_rank_two_high_margin :
    (2:ℝ)/3 < 1-2*Real.exp (-2)-1/16 := by
  have h : (96:ℝ)/13 < Real.exp 2 := by
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (show 0 ≤ (2:ℝ) by norm_num) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hh : 2 / Real.exp 2 < (13:ℝ)/48 := by
    rw [div_lt_iff₀ (Real.exp_pos _)]
    linarith
  rw [Real.exp_neg,←div_eq_mul_inv]
  linarith only [hh]

theorem poisson_rank_two_low_margin :
    (13:ℝ)/16 < (2-(7/2)*Real.exp (-(3/2)))/(3/2) := by
  have h : (112:ℝ)/25 < Real.exp (3/2) := by
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (show 0 ≤ (3:ℝ)/2 by norm_num) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hh : (7/2:ℝ) / Real.exp (3/2) < (25:ℝ)/32 := by
    rw [div_lt_iff₀ (Real.exp_pos _)]
    linarith
  rw [Real.exp_neg,←div_eq_mul_inv]
  linarith only [hh]

#print axioms central_choose_bound
#print axioms poisson_rank_two_high_margin
#print axioms poisson_rank_two_low_margin

def truncatedRank {n : ℕ} (k : ℕ) (S : Bundle (Fin n)) : ℝ :=
  ((min k (ones S) : ℕ):ℝ)

theorem expect_rank_shift (m k : ℕ) (hk : 0 < k) (x : Fin (m+2) → ℝ) (δ : ℝ) :
    expect (ParityShift x δ) (truncatedRank k) =
      expect (productLaw x) (truncatedRank k)+δ*((-1:ℝ)^k*(m.choose (k-1):ℝ)) := by
  have h := truncated_rank_parity m k hk
  change (∑ S : Bundle (Fin (m+2)),parity S*truncatedRank k S) = _ at h
  unfold expect ParityShift
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum,h]

/-- The coverage-optimal parity endpoint loses at most the signed rank
coefficient times the uniform cell mass, for every truncation jointly. -/
theorem best_hit_rank_loss (m : ℕ) (x : Fin (m+2) → ℝ) (hx : ∀ i,0 ≤ x i ∧ x i ≤ 1) :
    ∃ q, IsAlmostIndependent x q ∧
      (∀ p,IsAlmostIndependent x p → ∀ A,expect p (hit A) ≤ expect q (hit A)) ∧
      ∀ k,0 < k → expect (productLaw x) (truncatedRank k)
        -(1/2:ℝ)^(m+2)*(m.choose (k-1):ℝ) ≤ expect q (truncatedRank k) := by
  have hc : 1 < Fintype.card (Fin (m+2)) := by simp
  obtain ⟨T,q,_,hT,rfl,hq,hmax⟩ := attaining_shift x hx hc
  refine ⟨_,hq,hmax,?_⟩
  obtain ⟨S,hS,hp⟩ := even_cell_at_most_uniform x hx (by simp)
  have hsmall : productLaw x T ≤ (1/2:ℝ)^(m+2) :=
    (hT S hS).trans (by simpa only [Fintype.card_fin] using hp)
  intro k hk
  rw [expect_rank_shift m k hk]
  have h0 : 0 ≤ productLaw x T := MathProofs.CorrelationGapFinite.productLaw_nonneg x hx T
  have hsign : (-1:ℝ)^k ≤ 1 := by
    have hh : |(-1:ℝ)^k| = 1 := by simp [abs_pow]
    exact (le_abs_self _).trans_eq hh
  have hC : 0 ≤ (m.choose (k-1):ℝ) := by positivity
  have hlo := (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hC hsign) h0).trans (mul_le_mul_of_nonneg_right hsmall hC)
  linarith only [hlo]

#print axioms expect_rank_shift
#print axioms best_hit_rank_loss

/-- At a fixed outside count, replacing a Bernoulli by any nonnegative
integer-valued count of the same mean cannot increase expected truncation. -/
theorem truncate_count_splitting {J : Type*} [Fintype J] (p : J → ℝ)
    (hp : ∀ i,0 ≤ p i) (hmass : ∑ i,p i=1) (Z : J → ℕ) (k t : ℕ) :
    (∑ i,p i*((min k (t+Z i):ℕ):ℝ)) ≤
      ((min k t:ℕ):ℝ)+(∑ i,p i*(Z i:ℝ))*
        (((min k (t+1):ℕ):ℝ)-((min k t:ℕ):ℝ)) := by
  have hpoint (v : ℕ) :
      ((min k (t+v):ℕ):ℝ) ≤ ((min k t:ℕ):ℝ)+(v:ℝ)*
        (((min k (t+1):ℕ):ℝ)-((min k t:ℕ):ℝ)) := by
    by_cases ht : t<k
    · rw [min_eq_right ht.le,min_eq_right (by omega : t+1≤k)]
      have hh : ((min k (t+v):ℕ):ℝ) ≤ ((t+v:ℕ):ℝ) := by exact_mod_cast min_le_right k (t+v)
      push_cast at hh ⊢
      linarith
    · have ht' : k≤t := le_of_not_gt ht
      simp [min_eq_left ht',min_eq_left (by omega : k≤t+1),min_eq_left (by omega : k≤t+v)]
  calc
    _ ≤ ∑ i,p i*(((min k t:ℕ):ℝ)+(Z i:ℝ)*
        (((min k (t+1):ℕ):ℝ)-((min k t:ℕ):ℝ))) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpoint (Z i)) (hp i))
    _ = _ := by
      simp only [mul_add,←mul_assoc,Finset.sum_add_distrib,←Finset.sum_mul,hmass,one_mul]

#print axioms truncate_count_splitting

theorem rank_poisson_tail_telescope (a : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k+1), (a-(j:ℝ))*a^j/(j.factorial:ℝ)) =
      a^(k+1)/(k.factorial:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,Nat.factorial_succ]
    push_cast
    have h0 : (k.factorial:ℝ) ≠ 0 := by positivity
    have h1 : (k:ℝ)+1 ≠ 0 := by positivity
    rw [show k.succ+1=k+1+1 by omega,pow_succ a (k+1)]
    field_simp
    ring

def poissonMeanAtom (k : ℕ) : ℝ := Real.exp (-(k:ℝ))*(k:ℝ)^k/(k.factorial:ℝ)

theorem poissonMeanAtom_succ_le (k : ℕ) (hk : 0 < k) :
    poissonMeanAtom (k+1) ≤ poissonMeanAtom k := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hpow : (1+1/(k:ℝ))^k ≤ Real.exp 1 := by
    calc
      _ ≤ (Real.exp (1/(k:ℝ)))^k := pow_le_pow_left₀ (by positivity)
        (by simpa [add_comm] using Real.add_one_le_exp (1/(k:ℝ))) _
      _ = _ := by rw [←Real.exp_nat_mul,mul_div_cancel₀ _ hk0.ne']
  have hmult : Real.exp (-1)*(1+1/(k:ℝ))^k ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-1)).le
    rwa [←Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  have hEq : poissonMeanAtom (k+1) =
      (Real.exp (-1)*(1+1/(k:ℝ))^k)*poissonMeanAtom k := by
    unfold poissonMeanAtom
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    rw [show -(k+1:ℝ) = -1+ -(k:ℝ) by ring,Real.exp_add]
    have hp : (1+1/(k:ℝ))^k*(k:ℝ)^k = ((k:ℝ)+1)^k := by
      rw [←mul_pow]
      congr 1
      field_simp <;> ring
    calc
      _ = Real.exp (-1)*Real.exp (-(k:ℝ))*((k:ℝ)+1)^k/(k.factorial:ℝ) := by
        field_simp <;> ring
      _ = _ := by rw [←hp]; ring
  rw [hEq]
  exact mul_le_of_le_one_left (by unfold poissonMeanAtom; positivity) hmult

#print axioms rank_poisson_tail_telescope
#print axioms poissonMeanAtom_succ_le

def rankPair (k j : ℕ) (a b : ℝ) : ℝ :=
  (1-a)*(1-b)*((min k j:ℕ):ℝ) +
    (a*(1-b)+(1-a)*b)*((min k (j+1):ℕ):ℝ) + a*b*((min k (j+2):ℕ):ℝ)

/-- Balancing two independent success probabilities with fixed sum can
only lower the truncated-count expectation, conditional on the other count. -/
theorem rankPair_balancing (k j : ℕ) (a b a' b' : ℝ)
    (hs : a'+b'=a+b) (hp : a*b≤a'*b') :
    rankPair k j a' b' ≤ rankPair k j a b := by
  have hcurv : ((min k (j+2):ℕ):ℝ)-2*((min k (j+1):ℕ):ℝ)+((min k j:ℕ):ℝ) ≤ 0 := by
    rcases lt_trichotomy (j+1) k with e | e | e
    · rw [min_eq_right (by omega : j+2≤k),min_eq_right e.le,min_eq_right (by omega : j≤k)]
      push_cast
      linarith
    · rw [min_eq_left (by omega : k≤j+2),min_eq_left e.ge,min_eq_right (by omega : j≤k),←e]
      push_cast
      linarith
    · rw [min_eq_left (by omega : k≤j+2),min_eq_left e.le,min_eq_left (by omega : k≤j)]
      linarith
  let f₀ : ℝ := ((min k j:ℕ):ℝ)
  let f₁ : ℝ := ((min k (j+1):ℕ):ℝ)
  let f₂ : ℝ := ((min k (j+2):ℕ):ℝ)
  have hform (u v : ℝ) : rankPair k j u v = f₀+(u+v)*(f₁-f₀)+u*v*(f₂-2*f₁+f₀) := by
    unfold rankPair
    dsimp [f₀,f₁,f₂]
    ring
  rw [hform,hform,hs]
  have hh : (a'*b'-a*b)*(f₂-2*f₁+f₀) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) hcurv
  nlinarith only [hh]

#print axioms rankPair_balancing

open ProbabilityTheory (poissonPMFReal poissonPMFRealSum)

theorem poisson_small_count_convolution (a b : NNReal) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), poissonPMFReal a j * poissonPMFReal b (n-j)) =
      poissonPMFReal (a+b) n := by
  unfold poissonPMFReal
  rw [NNReal.coe_add,neg_add,Real.exp_add,add_pow,mul_div_assoc,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
  have hfac : (n.choose j:ℝ)*(j.factorial:ℝ)*((n-j).factorial:ℝ) = (n.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have h1 : (j.factorial:ℝ) ≠ 0 := by positivity
  have h2 : ((n-j).factorial:ℝ) ≠ 0 := by positivity
  have h3 : (n.factorial:ℝ) ≠ 0 := by positivity
  have h4 : (n.choose j:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjn).ne'
  rw [←hfac]
  field_simp <;> ring

set_option maxHeartbeats 800000 in
theorem poisson_real_first_moment (a : NNReal) :
    HasSum (fun j : ℕ => (j:ℝ)*poissonPMFReal a j) (a:ℝ) := by
  have hshift (j : ℕ) :
      ((j+1:ℕ):ℝ)*poissonPMFReal a (j+1) = (a:ℝ)*poissonPMFReal a j := by
    unfold poissonPMFReal
    rw [pow_succ,Nat.factorial_succ]
    push_cast
    have h : (0:ℝ) < (j.factorial:ℝ) := by positivity
    field_simp <;> ring
  have hs := (poissonPMFRealSum a).mul_left (a:ℝ)
  rw [mul_one] at hs
  have hh : HasSum (fun j : ℕ => ((j+1:ℕ):ℝ)*poissonPMFReal a (j+1)) (a:ℝ) := by
    simpa only [hshift] using hs
  apply (hasSum_nat_add_iff' (f := fun j : ℕ => (j:ℝ)*poissonPMFReal a j) 1).mp
  simpa using hh

#print axioms poisson_small_count_convolution
#print axioms poisson_real_first_moment

theorem poisson_capped_mean_le (a : NNReal) (k : ℕ) :
    (∑' j : ℕ, ((min k j:ℕ):ℝ)*poissonPMFReal a j) ≤ (a:ℝ) := by
  have h := poisson_real_first_moment a
  have hpos (j : ℕ) : 0 ≤ ((min k j:ℕ):ℝ)*poissonPMFReal a j :=
    mul_nonneg (by positivity) ProbabilityTheory.poissonPMFReal_nonneg
  have hle (j : ℕ) : ((min k j:ℕ):ℝ)*poissonPMFReal a j ≤ (j:ℝ)*poissonPMFReal a j :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right k j)
      ProbabilityTheory.poissonPMFReal_nonneg
  have hs := Summable.of_nonneg_of_le hpos hle h.summable
  exact (hs.tsum_le_tsum hle h.summable).trans_eq h.tsum_eq

#print axioms poisson_capped_mean_le
end
end MathProofs.CorrelationGapAlmostIndependent

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open ProbabilityTheory (poissonPMFReal poissonPMFRealSum poissonPMFReal_nonneg)
noncomputable section

/-- Cap a Poisson count at k, keeping a finite outcome space. -/
def cappedPoisson (a : NNReal) (k : ℕ) (j : Fin (k+1)) : ℝ :=
  if (j:ℕ)<k then poissonPMFReal a j else 1-∑ i ∈ Finset.range k,poissonPMFReal a i

theorem cappedPoisson_small (a : NNReal) (k : ℕ) (i : Fin k) :
    cappedPoisson a k i.castSucc = poissonPMFReal a i := by
  simp [cappedPoisson,i.isLt]

theorem cappedPoisson_last (a : NNReal) (k : ℕ) :
    cappedPoisson a k (Fin.last k) = 1-∑ i ∈ Finset.range k,poissonPMFReal a i := by
  simp [cappedPoisson]

theorem cappedPoisson_nonneg (a : NNReal) (k : ℕ) (j : Fin (k+1)) :
    0 ≤ cappedPoisson a k j := by
  unfold cappedPoisson
  split
  · exact poissonPMFReal_nonneg
  · have h := poissonPMFRealSum a
    apply sub_nonneg.mpr
    exact (h.summable.sum_le_tsum _ (fun _ _ => poissonPMFReal_nonneg)).trans_eq h.tsum_eq

theorem cappedPoisson_mass (a : NNReal) (k : ℕ) : ∑ j, cappedPoisson a k j = 1 := by
  rw [Fin.sum_univ_castSucc,cappedPoisson_last]
  simp only [cappedPoisson_small,Fin.sum_univ_eq_sum_range]
  ring

theorem cappedPoisson_mean_formula (a : NNReal) (k : ℕ) :
    (∑ j : Fin (k+1), ((j:ℕ):ℝ)*cappedPoisson a k j) =
      ∑' j : ℕ,((min k j:ℕ):ℝ)*poissonPMFReal a j := by
  let p := poissonPMFReal a
  let f (j : ℕ) := ((min k j:ℕ):ℝ)*p j
  have hs := (poissonPMFRealSum a).summable
  have hF : Summable f := Summable.of_nonneg_of_le
    (fun j => mul_nonneg (by positivity) poissonPMFReal_nonneg)
    (fun j => mul_le_mul_of_nonneg_right
      (show ((min k j:ℕ):ℝ) ≤ j by exact_mod_cast min_le_right k j) poissonPMFReal_nonneg)
    (poisson_real_first_moment a).summable
  have hfirst :
      (∑ j ∈ Finset.range k, f j) = ∑ j ∈ Finset.range k, (j:ℝ)*p j := by
    apply Finset.sum_congr rfl
    intro j hj
    change ((min k j:ℕ):ℝ)*p j=(j:ℝ)*p j
    rw [min_eq_right (Finset.mem_range.mp hj).le]
  have htail : (∑' j, f (j+k)) = (k:ℝ)*(1-∑ j ∈ Finset.range k,p j) := by
    have hf (j) : f (j+k) = (k:ℝ)*p (j+k) := by
      change ((min k (j+k):ℕ):ℝ)*p (j+k)=(k:ℝ)*p (j+k)
      rw [min_eq_left (Nat.le_add_left ..)]
    have hsplit := hs.sum_add_tsum_nat_add k
    change (∑ i ∈ Finset.range k,p i)+(∑' i,p (i+k))=∑' i,p i at hsplit
    rw [(poissonPMFRealSum a).tsum_eq] at hsplit
    simp_rw [hf,tsum_mul_left]
    congr 1
    linarith only [hsplit]
  change _ = ∑' j, f j
  rw [←hF.sum_add_tsum_nat_add k,hfirst,htail,Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc,cappedPoisson_small,Fin.val_last,cappedPoisson_last]
  rw [Fin.sum_univ_eq_sum_range (fun j => (j:ℝ)*poissonPMFReal a j)]

theorem cappedPoisson_mean_le (a : NNReal) (k : ℕ) :
    (∑ j : Fin (k+1), ((j:ℕ):ℝ)*cappedPoisson a k j) ≤ (a:ℝ) := by
  rw [cappedPoisson_mean_formula]
  exact poisson_capped_mean_le a k

#print axioms cappedPoisson_nonneg
#print axioms cappedPoisson_mass
#print axioms cappedPoisson_mean_le

def saturatedAdd {k : ℕ} (i j : Fin (k+1)) : Fin (k+1) :=
  ⟨min k ((i:ℕ)+(j:ℕ)),(min_le_left _ _).trans_lt (Nat.lt_succ_self _)⟩

def cappedConvolution {k : ℕ} (p q : Fin (k+1) → ℝ) (r : Fin (k+1)) : ℝ :=
  ∑ i,∑ j, if saturatedAdd i j=r then p i*q j else 0

theorem cappedConvolution_mass {k : ℕ} (p q : Fin (k+1) → ℝ) :
    (∑ i,cappedConvolution p q i)=(∑ i,p i)*(∑ i,q i) := by
  unfold cappedConvolution
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp

theorem saturatedAdd_eq_iff_of_lt {k : ℕ} (i j r : Fin (k+1)) (hr : (r:ℕ)<k) :
    saturatedAdd i j=r ↔ (i:ℕ)+(j:ℕ)=(r:ℕ) := by
  rw [Fin.ext_iff]
  change min k ((i:ℕ)+(j:ℕ))=(r:ℕ) ↔ _
  constructor
  · intro h
    by_cases e : ((i:ℕ)+(j:ℕ)) ≤ k
    · rwa [min_eq_right e] at h
    · rw [min_eq_left (le_of_not_ge e)] at h
      omega
  · intro h
    rw [h,min_eq_right hr.le]

theorem cappedConvolution_at_small {k : ℕ} (p q : Fin (k+1) → ℝ)
    (r : Fin (k+1)) (hr : (r:ℕ) < k) :
    cappedConvolution p q r =
      ∑ i : Fin ((r:ℕ)+1), p ⟨i,i.isLt.trans_le (by omega)⟩ *
        q ⟨(r:ℕ)-(i:ℕ),(Nat.sub_le ..).trans_lt r.isLt⟩ := by
  classical
  unfold cappedConvolution
  let pr (i : Fin (k+1)) : ℝ :=
    if (i:ℕ) ≤ (r:ℕ) then p i*q ⟨(r:ℕ)-(i:ℕ),(Nat.sub_le ..).trans_lt r.isLt⟩ else 0
  have hcalc (i : Fin (k+1)) :
      (∑ j : Fin (k+1), if saturatedAdd i j=r then p i*q j else 0) = pr i := by
    by_cases hi : (i:ℕ) ≤ (r:ℕ)
    · let j₀ : Fin (k+1) := ⟨(r:ℕ)-(i:ℕ),(Nat.sub_le ..).trans_lt r.isLt⟩
      have he (j : Fin (k+1)) : saturatedAdd i j=r ↔ j=j₀ := by
        rw [saturatedAdd_eq_iff_of_lt i j r hr,Fin.ext_iff]
        change (i:ℕ)+(j:ℕ)=(r:ℕ) ↔ (j:ℕ)=(r:ℕ)-(i:ℕ)
        omega
      simp_rw [he]
      rw [show pr i=p i*q j₀ from if_pos hi]
      simp
    · have he (j : Fin (k+1)) : saturatedAdd i j≠r := by
        rw [Ne,(saturatedAdd_eq_iff_of_lt i j r hr)]
        omega
      rw [show pr i=0 from if_neg hi]
      simp [he]
  simp_rw [hcalc]
  let e : Fin ((r:ℕ)+1) ↪ Fin (k+1) :=
    ⟨fun i => ⟨i,i.isLt.trans_le (by omega)⟩,fun i j h =>
      Fin.ext (congrArg (fun z : Fin (k+1) => (z:ℕ)) h)⟩
  calc
    _ = ∑ i ∈ (Finset.univ.map e),pr i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hnot
      have hi : ¬ (i:ℕ) ≤ (r:ℕ) := by
        intro hh
        apply hnot
        exact Finset.mem_map.mpr ⟨⟨i,by omega⟩,Finset.mem_univ _,rfl⟩
      exact if_neg hi
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      have hi : (i:ℕ) ≤ (r:ℕ) := by have := i.isLt; omega
      exact if_pos hi

theorem cappedPoisson_convolution (a b : NNReal) (k : ℕ) :
    cappedConvolution (cappedPoisson a k) (cappedPoisson b k) = cappedPoisson (a+b) k := by
  have hs (r : Fin (k+1)) (hr : (r:ℕ)<k) :
      cappedConvolution (cappedPoisson a k) (cappedPoisson b k) r =
        cappedPoisson (a+b) k r := by
    rw [cappedConvolution_at_small _ _ r hr]
    have hk (i : Fin ((r:ℕ)+1)) : (i:ℕ)<k := by have := i.isLt; omega
    have hkr (i : Fin ((r:ℕ)+1)) : (r:ℕ)-(i:ℕ)<k := (Nat.sub_le ..).trans_lt hr
    simp only [cappedPoisson,hr,if_pos,Fin.val_mk,hk,hkr]
    rw [Fin.sum_univ_eq_sum_range (fun j => poissonPMFReal a j * poissonPMFReal b ((r:ℕ)-j))]
    exact poisson_small_count_convolution a b (r:ℕ)
  funext r
  by_cases hr : (r:ℕ) < k
  · exact hs r hr
  · have e : r=Fin.last k := Fin.ext (by have := r.isLt; simp; omega)
    subst r
    have hm := cappedConvolution_mass (cappedPoisson a k) (cappedPoisson b k)
    simp only [cappedPoisson_mass,mul_one] at hm
    have hq := cappedPoisson_mass (a+b) k
    rw [Fin.sum_univ_castSucc] at hm hq
    simp_rw [fun i : Fin k => hs i.castSucc i.isLt] at hm
    linarith only [hm,hq]

#print axioms cappedConvolution_at_small
#print axioms cappedPoisson_convolution
end
end MathProofs.CorrelationGapAlmostIndependent

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (productLaw weight)
open ProbabilityTheory (poissonPMFReal)
noncomputable section

def productTrunc {n : ℕ} (x : Fin n → ℝ) (k t : ℕ) : ℝ :=
  ∑ S : Bundle (Fin n), productLaw x S*((min k (t+ones S):ℕ):ℝ)

def poissonTrunc (a : NNReal) (k t : ℕ) : ℝ :=
  ∑ i : Fin (k+1),cappedPoisson a k i*((min k (t+(i:ℕ)):ℕ):ℝ)

theorem productTrunc_succ {n : ℕ} (x : Fin (n+1) → ℝ) (k t : ℕ) :
    productTrunc x k t =
      (1-x 0)*productTrunc (fun j => x j.succ) k t +
        x 0*productTrunc (fun j => x j.succ) k (t+1) := by
  let e : Bool × Bundle (Fin n) ≃ Bundle (Fin (n+1)) := Fin.consEquiv (fun _ => Bool)
  unfold productTrunc
  rw [←e.sum_comp (fun S => productLaw x S*((min k (t+ones S):ℕ):ℝ)),
    Fintype.sum_prod_type,Fintype.sum_bool]
  have hP (b : Bool) (S : Bundle (Fin n)) :
      productLaw x (e (b,S)) = weight x 0 b*productLaw (fun j => x j.succ) S := by
    unfold productLaw
    rw [Fin.prod_univ_succ]
    simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    rfl
  have hS (b : Bool) (S : Bundle (Fin n)) : ones (e (b,S)) = b.toNat+ones S := by
    unfold ones
    rw [Fin.sum_univ_succ]
    simp [e]
  simp_rw [hP,hS]
  simp only [weight,if_true,Bool.false_eq_true,if_false,show Bool.true.toNat=1 by rfl,
    show Bool.false.toNat=0 by rfl,add_zero,
    mul_assoc,←Finset.mul_sum]
  ring

theorem poissonTrunc_zero (k t : ℕ) :
    poissonTrunc 0 k t = ((min k t:ℕ):ℝ) := by
  by_cases hk : k=0
  · subst k
    simp [poissonTrunc]
  · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
    have hpm (j : ℕ) : poissonPMFReal 0 j = if j=0 then 1 else 0 := by
      cases j <;> simp [poissonPMFReal]
    have hlast : cappedPoisson 0 k (Fin.last k) = 0 := by
      rw [cappedPoisson_last]
      simp_rw [hpm]
      simp [hk0]
    have hz (i : Fin (k+1)) :
        cappedPoisson 0 k i = if i=0 then 1 else 0 := by
      by_cases hi : (i:ℕ)<k
      · rw [cappedPoisson,if_pos hi,hpm]
        by_cases ez : i=0
        · subst i; simp
        · have eny : (i:ℕ)≠0 := fun h => ez (Fin.ext (by simpa using h))
          simp [ez,eny]
      · have hi' : i=Fin.last k := Fin.ext (by have := i.isLt; simp; omega)
        subst i
        rw [hlast]
        have hn : Fin.last k ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hn]
    unfold poissonTrunc
    simp_rw [hz,ite_mul,one_mul,zero_mul]
    simp

theorem cappedConvolution_expect {k : ℕ} (p q : Fin (k+1) → ℝ) (f : Fin (k+1) → ℝ) :
    (∑ i,cappedConvolution p q i*f i) = ∑ j,∑ l,p j*q l*f (saturatedAdd j l) := by
  unfold cappedConvolution
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp

theorem poissonTrunc_step (a b : NNReal) (k t : ℕ) (ha : (a:ℝ) ≤ 1) :
    poissonTrunc (a+b) k t ≤ (1-(a:ℝ))*poissonTrunc b k t+(a:ℝ)*poissonTrunc b k (t+1) := by
  have hsum (i j : Fin (k+1)) :
      min k (t+(saturatedAdd i j:ℕ)) = min k (t+((i:ℕ)+(j:ℕ))) := by
    change min k (t+min k ((i:ℕ)+(j:ℕ))) = _
    by_cases h : (i:ℕ)+(j:ℕ)≤k
    · simp [min_eq_right h]
    · have e : k ≤ (i:ℕ)+(j:ℕ) := le_of_not_ge h
      simp only [min_eq_left e]
      rw [min_eq_left (by omega : k ≤ t+k),min_eq_left (by omega : k ≤ t+((i:ℕ)+(j:ℕ)))]
  unfold poissonTrunc
  rw [add_comm a b, ←cappedPoisson_convolution b a, cappedConvolution_expect]
  simp_rw [Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hs (j : Fin (k+1)) :
      ((min k (t+(saturatedAdd i j:ℕ)):ℕ):ℝ) =
        ((min k (t+(i:ℕ)+(j:ℕ)):ℕ):ℝ) := by rw [hsum,add_assoc]
  simp_rw [hs,mul_assoc]
  rw [←Finset.mul_sum]
  have hi := cappedPoisson_nonneg b k i
  have hsplit := truncate_count_splitting (cappedPoisson a k) (cappedPoisson_nonneg a k)
      (cappedPoisson_mass a k) (fun j => (j:ℕ)) k (t+(i:ℕ))
  have hslope : 0 ≤ ((min k (t+(i:ℕ)+1):ℕ):ℝ)-((min k (t+(i:ℕ)):ℕ):ℝ) := by
    exact sub_nonneg.mpr (by exact_mod_cast min_le_min le_rfl (Nat.le_succ (t+(i:ℕ))))
  have hmean0 : (∑ j : Fin (k+1), cappedPoisson a k j*((j:ℕ):ℝ)) ≤ (a:ℝ) := by
    simpa only [mul_comm] using cappedPoisson_mean_le a k
  have hmean := mul_le_mul_of_nonneg_right hmean0 hslope
  have hbound := hsplit.trans (add_le_add_left hmean _)
  have hh := mul_le_mul_of_nonneg_left hbound hi
  rw [show t+1+(i:ℕ)=t+(i:ℕ)+1 by omega]
  convert hh using 1 <;> push_cast <;> ring

set_option maxHeartbeats 1000000 in
theorem productTrunc_ge_poisson {n : ℕ} (x : Fin n → NNReal)
    (hx : ∀ i,(x i:ℝ)≤1) (k t : ℕ) :
    poissonTrunc (∑ i,x i) k t ≤ productTrunc (fun i => (x i:ℝ)) k t := by
  induction n generalizing t with
  | zero =>
    simp [productTrunc,productLaw,ones,Finset.univ_eq_empty,poissonTrunc_zero,Fintype.sum_unique]
  | succ n ih =>
    let y (i : Fin n) := x i.succ
    let z (i : Fin n) : ℝ := y i
    let u : NNReal := x 0
    let v : NNReal := ∑ i,y i
    have hu : (u:ℝ) ≤ 1 := hx 0
    have hu0 : 0 ≤ (u:ℝ) := NNReal.coe_nonneg _
    have hv (i : Fin n) : (y i:ℝ) ≤ 1 := hx i.succ
    have hleft : poissonTrunc v k t ≤ productTrunc z k t := ih y hv t
    have hright : poissonTrunc v k (t+1) ≤ productTrunc z k (t+1) := ih y hv (t+1)
    have hstep := poissonTrunc_step u v k t hu
    rw [Fin.sum_univ_succ,productTrunc_succ]
    change poissonTrunc (u+v) k t ≤ (1-(u:ℝ))*productTrunc z k t+(u:ℝ)*productTrunc z k (t+1)
    calc
      _ ≤ (1-(u:ℝ))*poissonTrunc v k t+(u:ℝ)*poissonTrunc v k (t+1) := hstep
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hu))
        (mul_le_mul_of_nonneg_left hright hu0)

#print axioms productTrunc_succ
#print axioms cappedConvolution_expect
#print axioms poissonTrunc_step
#print axioms productTrunc_ge_poisson
end
end MathProofs.CorrelationGapAlmostIndependent

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
noncomputable section

def poissonCellReal (j : ℕ) (s : ℝ) : ℝ := Real.exp (-s)*s^j/(j.factorial:ℝ)

def poissonCdfReal (k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k,poissonCellReal j s

def poissonRankReal (k : ℕ) (s : ℝ) : ℝ :=
  (k:ℝ)-∑ j ∈ Finset.range k, ((k:ℝ)-(j:ℝ))*poissonCellReal j s

theorem hasDerivAt_poissonCell_zero (s : ℝ) :
    HasDerivAt (poissonCellReal 0) (-poissonCellReal 0 s) s := by
  have he := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
  have hfun : poissonCellReal 0 = fun u => Real.exp (-u) := by funext u; simp [poissonCellReal]
  rw [hfun]
  simpa [Function.comp_def] using he

theorem hasDerivAt_poissonCell_succ (s : ℝ) (j : ℕ) :
    HasDerivAt (poissonCellReal (j+1)) (poissonCellReal j s-poissonCellReal (j+1) s) s := by
  have h := (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).mul
    ((hasDerivAt_id s).pow (j+1))).div_const ((j+1).factorial:ℝ)
  unfold poissonCellReal
  convert h using 1
  simp only [Nat.factorial_succ,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    id_eq,neg_mul,mul_one]
  have hF : (j.factorial:ℝ) ≠ 0 := by positivity
  have hJ : (j:ℝ)+1 ≠ 0 := by positivity
  field_simp <;> ring

theorem hasDerivAt_poissonCdf_succ (s : ℝ) (k : ℕ) :
    HasDerivAt (poissonCdfReal (k+1)) (-poissonCellReal k s) s := by
  induction k with
  | zero =>
    have hfun : poissonCdfReal 1=poissonCellReal 0 := by funext u; simp [poissonCdfReal]
    rw [hfun]
    exact hasDerivAt_poissonCell_zero s
  | succ k ih =>
    have h := ih.add (hasDerivAt_poissonCell_succ s k)
    have hfun : poissonCdfReal (k.succ+1) = fun u => poissonCdfReal (k+1) u+poissonCellReal (k+1) u := by
      funext u
      exact Finset.sum_range_succ _ _
    rw [hfun]
    convert h using 1
    ring

theorem poissonRankReal_succ (k : ℕ) (s : ℝ) :
    poissonRankReal (k+1) s = poissonRankReal k s + 1 - poissonCdfReal (k+1) s := by
  unfold poissonRankReal poissonCdfReal
  rw [Finset.sum_range_succ, Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
  have he (j : ℕ) : ((k:ℝ)+1-(j:ℝ))*poissonCellReal j s =
      ((k:ℝ)-(j:ℝ))*poissonCellReal j s+poissonCellReal j s := by ring
  simp_rw [he,Finset.sum_add_distrib]
  ring

theorem hasDerivAt_poissonRankReal (k : ℕ) (s : ℝ) :
    HasDerivAt (poissonRankReal k) (poissonCdfReal k s) s := by
  induction k with
  | zero =>
    have hfun : poissonRankReal 0=(fun _ => (0:ℝ)) := by funext u; simp [poissonRankReal]
    rw [hfun]
    simpa [poissonCdfReal] using hasDerivAt_const s (0:ℝ)
  | succ k ih =>
    have h := (ih.add_const 1).sub (hasDerivAt_poissonCdf_succ s k)
    have hfun : poissonRankReal (k+1) = fun u => poissonRankReal k u + 1 - poissonCdfReal (k+1) u :=
      funext (poissonRankReal_succ k)
    rw [hfun]
    convert h using 1
    rw [show poissonCdfReal (k+1) s = poissonCdfReal k s+poissonCellReal k s by exact Finset.sum_range_succ _ _]
    ring

theorem poissonCellReal_nonneg (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ poissonCellReal j s := by
  unfold poissonCellReal
  positivity

theorem poissonRankReal_mono (k : ℕ) : MonotoneOn (poissonRankReal k) (Set.Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := poissonCdfReal k) (convex_Ici _)
  · exact (continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_poissonRankReal k s).continuousAt)).continuousOn
  · intro s _
    exact (hasDerivAt_poissonRankReal k s).hasDerivWithinAt
  · intro s hs
    exact Finset.sum_nonneg (fun j _ => poissonCellReal_nonneg j (interior_subset hs))

theorem poissonRankReal_concave (k : ℕ) : ConcaveOn ℝ (Set.Ici 0) (poissonRankReal k) := by
  have hcont : Continuous (poissonRankReal k) :=
    continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_poissonRankReal k s).continuousAt)
  have hAnti : AntitoneOn (poissonCdfReal k) (Set.Ici 0) := by
    cases k with
    | zero => intro x _ y _ _; simp [poissonCdfReal]
    | succ k =>
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => -poissonCellReal k s) (convex_Ici _)
      · exact (continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_poissonCdf_succ s k).continuousAt)).continuousOn
      · intro s _
        exact (hasDerivAt_poissonCdf_succ s k).hasDerivWithinAt
      · intro s hs
        exact neg_nonpos.mpr (poissonCellReal_nonneg k (interior_subset hs))
  have hD : deriv (poissonRankReal k) = poissonCdfReal k := funext (fun s => (hasDerivAt_poissonRankReal k s).deriv)
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _) hcont.continuousOn
    (fun s _ => (hasDerivAt_poissonRankReal k s).differentiableAt.differentiableWithinAt)
  rw [hD]
  exact hAnti.mono interior_subset

theorem poissonRankReal_origin (k : ℕ) : poissonRankReal k 0 = 0 := by
  induction k with
  | zero => simp [poissonRankReal]
  | succ k ih =>
    rw [poissonRankReal_succ,ih]
    have h (j : ℕ) : poissonCellReal j 0 = if j=0 then 1 else 0 := by
      cases j <;> simp [poissonCellReal]
    simp [poissonCdfReal,h]

theorem poissonRankReal_ratio_antitone (k : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    poissonRankReal k t/t ≤ poissonRankReal k s/s := by
  have ht := hs.trans_le hst
  let a := s/t
  have ha0 : 0 ≤ a := div_nonneg hs.le ht.le
  have ha1 : a ≤ 1 := (div_le_one ht).mpr hst
  have he : a*t+(1-a)*0=s := by simp [a,div_mul_cancel₀ _ ht.ne']
  have h := (poissonRankReal_concave k).2 (show t ∈ Set.Ici (0:ℝ) from ht.le)
    (show (0:ℝ) ∈ Set.Ici 0 by simp) ha0 (sub_nonneg.mpr ha1) (by ring : a+(1-a)=1)
  have he' : a*t=s := by simpa using he
  simp only [smul_eq_mul,he,poissonRankReal_origin,mul_zero,add_zero] at h
  try rw [he'] at h
  apply (le_div_iff₀ hs).mpr
  calc
    _ = a*poissonRankReal k t := by dsimp [a]; ring
    _ ≤ _ := h

#print axioms hasDerivAt_poissonRankReal
#print axioms poissonRankReal_mono
#print axioms poissonRankReal_concave
#print axioms poissonRankReal_ratio_antitone

theorem poissonRankReal_mean (k : ℕ) (hk : 0 < k) :
    poissonRankReal k (k:ℝ)/(k:ℝ) = 1-poissonMeanAtom k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hk0 : (0:ℝ) < ((m+1:ℕ):ℝ) := by exact_mod_cast hk
  unfold poissonRankReal poissonMeanAtom
  have he :
      (∑ j ∈ Finset.range (m+1),(((m+1:ℕ):ℝ)-(j:ℝ))*poissonCellReal j ((m+1:ℕ):ℝ)) =
        Real.exp (-((m+1:ℕ):ℝ))*(((m+1:ℕ):ℝ)^(m+1)/(m.factorial:ℝ)) := by
    rw [←rank_poisson_tail_telescope ((m+1:ℕ):ℝ) m,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold poissonCellReal
    ring
  rw [he,Nat.factorial_succ]
  push_cast
  have hF : (m.factorial:ℝ) ≠ 0 := by positivity
  have hm1 : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp <;> (ring <;> simp)

theorem poissonRankReal_ratio_ge_mean (k : ℕ) (hk : 0 < k) (s : ℝ) (hs : 0 < s) :
    1-poissonMeanAtom k ≤ poissonRankReal k s/min (k:ℝ) s := by
  rw [←poissonRankReal_mean k hk]
  by_cases h : s ≤ (k:ℝ)
  · rw [min_eq_right h]
    exact poissonRankReal_ratio_antitone k hs h
  · have h' : (k:ℝ) ≤ s := le_of_not_ge h
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
    rw [min_eq_left h']
    exact div_le_div_of_nonneg_right
      (poissonRankReal_mono k hk0.le hs.le h') hk0.le

theorem poissonRankReal_ratio_ge_rank_two (k : ℕ) (hk : 2 ≤ k) (s : ℝ) (hs : 0 < s) :
    1-2*Real.exp (-2) ≤ poissonRankReal k s/min (k:ℝ) s := by
  have h : poissonMeanAtom k ≤ poissonMeanAtom 2 := by
    obtain ⟨m,rfl⟩ : ∃ m, k=m+2 := ⟨k-2,by omega⟩
    clear hk
    induction m with
    | zero => simp
    | succ m ih =>
      have h := poissonMeanAtom_succ_le (m+2) (by omega)
      have hstep : poissonMeanAtom (m.succ+2) ≤ poissonMeanAtom (m+2) := by convert h using 1 <;> omega
      exact hstep.trans ih
  have he : poissonMeanAtom 2=2*Real.exp (-2) := by norm_num [poissonMeanAtom,Nat.factorial_succ]; ring
  rw [he] at h
  exact (sub_le_sub_left h 1).trans (poissonRankReal_ratio_ge_mean k (by omega) s hs)

theorem poissonRankTwo_at_three_halves :
    poissonRankReal 2 (3/2)/(3/2) = (2-(7/2)*Real.exp (-(3/2)))/(3/2) := by
  norm_num [poissonRankReal,poissonCellReal,Finset.sum_range_succ,Nat.factorial_succ]
  ring

#print axioms poissonRankReal_mean
#print axioms poissonRankReal_ratio_ge_mean
#print axioms poissonRankReal_ratio_ge_rank_two
#print axioms poissonRankTwo_at_three_halves
end
end MathProofs.CorrelationGapAlmostIndependent

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators NNReal
open ProbabilityTheory (poissonPMFReal)
open MathProofs.CorrelationGapFinite (productLaw expect hit total HasMarginals Admissible included union inter empty bit compare_of_hit)
noncomputable section

theorem ones_mono {n} {S T : Bundle (Fin n)} (h : included S T) : ones S ≤ ones T := by
  unfold ones
  apply Finset.sum_le_sum
  intro i _
  cases hs : S i
  · simp
  · have hh := h i hs
    simp [hh]

theorem ones_union_inter {n} (S T : Bundle (Fin n)) :
    ones (union S T)+ones (inter S T)=ones S+ones T := by
  unfold ones
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hS : S i <;> cases hT : T i <;> simp [union,inter,hS,hT,Bool.toNat]

theorem truncatedRank_admissible {n} (k : ℕ) :
    Admissible (truncatedRank (n:=n) k) := by
  refine ⟨fun _ => by unfold truncatedRank; positivity, ?_, ?_⟩
  · intro S T h
    unfold truncatedRank
    exact_mod_cast min_le_min (le_refl k) (ones_mono h)
  · intro S T
    have huS : ones S ≤ ones (union S T) := ones_mono (by intro i h; simp [union,h])
    have huT : ones T ≤ ones (union S T) := ones_mono (by intro i h; simp [union,h])
    have hiS : ones (inter S T) ≤ ones S := ones_mono (by intro i h; change (S i && T i)=true at h; cases hs : S i <;> cases ht : T i <;> simp_all)
    have hiT : ones (inter S T) ≤ ones T := ones_mono (by intro i h; change (S i && T i)=true at h; cases hs : S i <;> cases ht : T i <;> simp_all)
    have h := ones_union_inter S T
    have hi : min k (ones (union S T))+min k (ones (inter S T)) ≤
        min k (ones S)+min k (ones T) := by omega
    unfold truncatedRank
    exact_mod_cast hi

theorem truncatedRank_empty {n} (k : ℕ) : truncatedRank (n:=n) k empty=0 := by
  simp [truncatedRank,ones,empty]

theorem expect_truncatedRank_upper {n} {x : Fin n → ℝ} {p : Law (Fin n)} (hp : HasMarginals p x) (k : ℕ) :
    expect p (truncatedRank k) ≤ min (k:ℝ) (total x) := by
  apply le_min
  · unfold expect
    calc
      _ ≤ ∑ S,p S*(k:ℝ) := Finset.sum_le_sum (fun S _ =>
        mul_le_mul_of_nonneg_left (show truncatedRank k S ≤ (k:ℝ) by
          unfold truncatedRank; exact_mod_cast min_le_left k (ones S)) (hp.nonneg S))
      _ = _ := by rw [← Finset.sum_mul,hp.mass,one_mul]
  · have hh (S : Bundle (Fin n)) : ((ones S:ℕ):ℝ)=∑ i,bit (S i) := by
      unfold ones
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      cases h : S i <;> simp [Bool.toNat,bit]
    unfold expect total
    calc
      _ ≤ ∑ S,p S*((ones S:ℕ):ℝ) := Finset.sum_le_sum (fun S _ =>
        mul_le_mul_of_nonneg_left (show truncatedRank k S ≤ ((ones S:ℕ):ℝ) by
          unfold truncatedRank; exact_mod_cast min_le_right k (ones S)) (hp.nonneg S))
      _ = _ := by
        simp_rw [hh, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => hp.first i)

theorem poissonTrunc_at_zero_eq_rankReal (a : NNReal) (k : ℕ) :
    poissonTrunc a k 0=poissonRankReal k a := by
  unfold poissonTrunc poissonRankReal
  rw [Fin.sum_univ_castSucc]
  simp only [cappedPoisson_small,cappedPoisson_last,Fin.coe_castSucc,Fin.val_last,zero_add,
    min_self]
  have h (i : Fin k) : min k (i:ℕ)=(i:ℕ) := min_eq_right i.isLt.le
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun j => poissonPMFReal a j*(j:ℝ))]
  have hc : (∑ j ∈ Finset.range k,poissonPMFReal a j*(j:ℝ)) = ∑ j ∈ Finset.range k,(j:ℝ)*poissonPMFReal a j :=
    Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  rw [hc]
  simp only [poissonCellReal,ProbabilityTheory.poissonPMFReal,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
  ring

theorem productRank_ge_poissonRank {n} (x : Fin n → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1) (k : ℕ) :
    poissonRankReal k (total x) ≤ expect (productLaw x) (truncatedRank k) := by
  let y : Fin n → NNReal := fun i => ⟨x i,(hx i).1⟩
  have hy : (↑(∑ i,y i):ℝ)=total x := by simp [y,total,NNReal.coe_sum]
  have hh := productTrunc_ge_poisson y (fun i => (hx i).2) k 0
  rw [poissonTrunc_at_zero_eq_rankReal,hy] at hh
  simpa only [productTrunc,expect,truncatedRank,zero_add] using hh

theorem parity_rank_penalty_le (n k : ℕ) (hn : 5≤n) :
    (1/2:ℝ)^n*((n-2).choose (k-1):ℝ) ≤ 3/32 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+5 := ⟨n-5,by omega⟩
  have hh := central_choose_bound (m+5-2) (k-1) (by omega)
  rw [show m+5-2-3=m by omega] at hh
  have hh' : ((m+5-2).choose (k-1):ℝ) ≤ 3*2^m := by exact_mod_cast hh
  calc
    _ ≤ (1/2:ℝ)^(m+5)*(3*2^m) := mul_le_mul_of_nonneg_left hh' (by positivity)
    _ = _ := by
      rw [pow_add]
      calc
        _ = ((1/2:ℝ)^m*2^m)*((1/2:ℝ)^5*3) := by ring
        _ = _ := by rw [←mul_pow]; norm_num

theorem sharpAt_one_le_two_thirds (n : ℕ) (hn : 6≤n) (R : ℝ) (h : SharpAt n 1 R) :
    R≤2/3 := by
  have hc : SharpAt 6 1 ((31032:ℝ)/46656) := by
    intro r
    rw [sharp_even_fixed_total 6 (by omega) (by decide) 1 (by norm_num) le_rfl r]
    norm_num
  have hj : ∀ m, 6≤m → ∀ v, SharpAt m 1 v → v≤(31032:ℝ)/46656 := by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base => intro v hv; rw [sharpAt_unique hv hc]
    | succ m hm ih =>
      intro v hv
      obtain ⟨u,hu,_⟩ := exists_sharpAt_with_dimension_value m (by omega) 1 (by norm_num) le_rfl
      have hi := sharpAt_interlacing m (by omega) 1 (by norm_num) le_rfl u v hu hv
      exact (hi.2.1.trans hi.2.2).le.trans (ih u hu)
  exact (hj n hn R h).trans (by norm_num)

theorem poissonRank_margin_large_dimension (n k : ℕ) (hn : 6≤n) (hk : 2≤k)
    (R s : ℝ) (h : SharpAt n 1 R) (hs : 1≤s) :
    R*min (k:ℝ) s+(1/2:ℝ)^n*((n-2).choose (k-1):ℝ) ≤ poissonRankReal k s := by
  have hR := sharpAt_one_le_two_thirds n hn R h
  have hpen := parity_rank_penalty_le n k (by omega)
  have hs0 : 0 < s := by linarith
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  by_cases hl : s ≤ 3/2
  · have hm : min (k:ℝ) s = s := min_eq_right (by linarith)
    have hM : ∀ j : ℕ, 2≤j → poissonRankReal 2 s ≤ poissonRankReal j s := by
      intro j hj
      induction j,hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj hi =>
        have hCDF : poissonCdfReal (j+1) s ≤ 1 := by
          let a : NNReal := ⟨s,hs0.le⟩
          have he := ProbabilityTheory.poissonPMFRealSum a
          exact (he.summable.sum_le_tsum _ (fun _ _ => ProbabilityTheory.poissonPMFReal_nonneg)).trans_eq he.tsum_eq
        rw [poissonRankReal_succ j s]
        linarith only [hi,hCDF]
    have hmono := hM k hk
    have hlow := poisson_rank_two_low_margin
    rw [←poissonRankTwo_at_three_halves] at hlow
    have hdiv := (hlow.trans_le (poissonRankReal_ratio_antitone 2 hs0 hl)).le
    have habs := (le_div_iff₀ hs0).mp hdiv
    rw [hm]
    have hc := mul_le_mul_of_nonneg_right hR hs0.le
    nlinarith only [hpen,hs,hmono,habs,hc]
  · have ht : (3:ℝ)/2 ≤ min (k:ℝ) s := le_min (by linarith) (le_of_not_ge hl)
    have ht0 : 0 < min (k:ℝ) s := by linarith
    have hg := (le_div_iff₀ ht0).mp (poissonRankReal_ratio_ge_rank_two k hk s hs0)
    have hh : R+(1:ℝ)/16 ≤ 1-2*Real.exp (-2) := by linarith only [hR,poisson_rank_two_high_margin]
    have hh' := mul_le_mul_of_nonneg_right hh ht0.le
    nlinarith only [hh',hg,ht,hpen]

#print axioms truncatedRank_admissible
#print axioms expect_truncatedRank_upper
#print axioms productRank_ge_poissonRank
#print axioms poissonRank_margin_large_dimension
end
end MathProofs.CorrelationGapAlmostIndependent

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (productLaw expect total bit hit weight)
noncomputable section

theorem productLaw_three_bits {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → ℝ) (a b c : I) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    expect (productLaw x) (fun S => bit (S a)*bit (S b)*bit (S c))=x a*x b*x c := by
  have h := moment_productLaw x ({a,b,c}:Finset I)
  have he (S : Bundle I) :
      (if ({a,b,c}:Finset I) ⊆ active S then (1:ℝ) else 0)= bit (S a)*bit (S b)*bit (S c) := by
    have hh : ({a,b,c}:Finset I) ⊆ active S ↔ S a=true ∧ S b=true ∧ S c=true := by
      simp [Finset.insert_subset_iff,mem_active]
    cases ha : S a <;> cases hb : S b <;> cases hc : S c <;> simp [hh,bit,ha,hb,hc]
  have hh : moment (productLaw x) ({a,b,c}:Finset I) =
      expect (productLaw x) (fun S => if ({a,b,c}:Finset I) ⊆ active S then 1 else 0) := by
    simp only [moment,expect,mul_ite,mul_one,mul_zero]
  rw [hh] at h
  simp only [he] at h
  rw [Finset.prod_insert (by simp [hab,hac]),Finset.prod_pair hbc] at h
  unfold expect
  convert h using 1 <;> ring

def thirdFour (x : Fin 4 → ℝ) : ℝ :=
  x 0*x 1*x 2+x 0*x 1*x 3+x 0*x 2*x 3+x 1*x 2*x 3

private theorem quad_boolean_rank2 (a b c d : Bool) :
    bit a+bit b+bit c+bit d-(bit a*bit b*bit c+bit a*bit b*bit d+bit a*bit c*bit d+bit b*bit c*bit d)
       ≤ ((min 2 (a.toNat+b.toNat+c.toNat+d.toNat):ℕ):ℝ) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [bit,Bool.toNat]

theorem rankTwoFour_lower_product (x : Fin 4 → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1) :
    total x-thirdFour x ≤ expect (productLaw x) (truncatedRank 2) := by
  let f (S : Bundle (Fin 4)) :=
    let b := fun i => bit (S i)
    b 0+b 1+b 2+b 3-(b 0*b 1*b 2+b 0*b 1*b 3+b 0*b 2*b 3+b 1*b 2*b 3)
  have hpoint (S : Bundle (Fin 4)) : f S ≤ truncatedRank 2 S := by
    have hs : ones S=(S 0).toNat+(S 1).toNat+(S 2).toNat+(S 3).toNat := by
      unfold ones
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,add_zero]
      change (S 0).toNat+((S 1).toNat+((S 2).toNat+(S 3).toNat))=_
      omega
    unfold truncatedRank
    rw [hs]
    exact quad_boolean_rank2 _ _ _ _
  have ht1 (i : Fin 4) : (∑ S,productLaw x S*bit (S i))=x i :=
    MathProofs.CorrelationGapFinite.productLaw_marginal x i
  have ht3 (a b c : Fin 4) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
      (∑ S,productLaw x S*(bit (S a)*bit (S b)*bit (S c)))=x a*x b*x c :=
    productLaw_three_bits x a b c hab hac hbc
  have hex : expect (productLaw x) f = total x-thirdFour x := by
    unfold expect f thirdFour total
    simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,ht1,
      ht3 0 1 2 (by decide) (by decide) (by decide),
      ht3 0 1 3 (by decide) (by decide) (by decide),
      ht3 0 2 3 (by decide) (by decide) (by decide),
      ht3 1 2 3 (by decide) (by decide) (by decide)]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,add_zero]
    change x 0+x 1+x 2+x 3-thirdFour x=x 0+(x 1+(x 2+x 3))-thirdFour x
    ring
  rw [←hex]
  exact Finset.sum_le_sum (fun S _ =>
    mul_le_mul_of_nonneg_left (hpoint S) (MathProofs.CorrelationGapFinite.productLaw_nonneg x hx S))

theorem thirdFour_le (x : Fin 4 → ℝ) (hx : ∀ i,0 ≤ x i) :
    thirdFour x ≤ (total x)^3/16 := by
  let u := (x 0+x 1)/2
  let v := (x 2+x 3)/2
  have hu : 0 ≤ u := by dsimp [u]; linarith [(hx 0),(hx 1)]
  have hv : 0 ≤ v := by dsimp [v]; linarith [(hx 2),(hx 3)]
  have h01 : x 0*x 1≤u^2 := by dsimp [u]; nlinarith [sq_nonneg (x 0-x 1)]
  have h23 : x 2*x 3≤v^2 := by dsimp [v]; nlinarith [sq_nonneg (x 2-x 3)]
  have hsum : total x=2*(u+v) := by
    unfold total
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,add_zero]
    change x 0+(x 1+(x 2+x 3))=_
    dsimp [u,v]
    ring
  calc
    _ = (x 0*x 1)*(2*v)+(x 2*x 3)*(2*u) := by unfold thirdFour; dsimp [u,v]; ring
    _ ≤ u^2*(2*v)+v^2*(2*u) := add_le_add
      (mul_le_mul_of_nonneg_right h01 (by positivity)) (mul_le_mul_of_nonneg_right h23 (by positivity))
    _ = (2*(u*v))*(u+v) := by ring
    _ ≤ ((u+v)^2/2)*(u+v) := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (u-v)]) (by positivity)
    _ = _ := by rw [hsum]; ring

theorem productTrunc_mono_offset {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1)
    (k t t' : ℕ) (ht : t≤t') : productTrunc x k t ≤ productTrunc x k t' := by
  unfold productTrunc
  apply Finset.sum_le_sum
  intro S _
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_min le_rfl (Nat.add_le_add_right ht _))
    (MathProofs.CorrelationGapFinite.productLaw_nonneg x hx S)

theorem productTrunc_mono_marginals {n : ℕ} (x y : Fin n → ℝ)
    (hx : ∀ i,0 ≤ x i ∧ x i ≤ y i) (hy : ∀ i,y i ≤ 1) (k t : ℕ) :
    productTrunc x k t ≤ productTrunc y k t := by
  induction n generalizing t with
  | zero =>
    have ee : x=y := by funext i; exact Fin.elim0 i
    rw [ee]
  | succ n ih =>
    let xx := fun j : Fin n => x j.succ
    let yy := fun j : Fin n => y j.succ
    rw [productTrunc_succ,productTrunc_succ]
    change (1-x 0)*productTrunc xx k t+x 0*productTrunc xx k (t+1) ≤
      (1-y 0)*productTrunc yy k t+y 0*productTrunc yy k (t+1)
    calc
      _ ≤ (1-x 0)*productTrunc yy k t+x 0*productTrunc yy k (t+1) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih xx yy (fun i => hx i.succ) (fun i => hy i.succ) t)
          (sub_nonneg.mpr ((hx 0).2.trans (hy 0)))) (mul_le_mul_of_nonneg_left
          (ih xx yy (fun i => hx i.succ) (fun i => hy i.succ) (t+1)) (hx 0).1)
      _ ≤ _ := by
        have hh := productTrunc_mono_offset yy (fun i => ⟨(hx i.succ).1.trans (hx i.succ).2,hy i.succ⟩)
          k t (t+1) (by omega)
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hx 0).2) (sub_nonneg.mpr hh)]

#print axioms productLaw_three_bits
#print axioms rankTwoFour_lower_product
#print axioms thirdFour_le
#print axioms productTrunc_mono_marginals

theorem fullEvenCellFour_at_most_mean (x : Fin 4 → ℝ) (hx : ∀ i,0≤x i) :
    ∃ S : Bundle (Fin 4), parity S=1 ∧ productLaw x S ≤ (total x/4)^4 := by
  refine ⟨allOn,by norm_num [parity,allOn,sign],?_⟩
  change (∏ i : Fin 4, weight x i true) ≤ _
  simpa [weight,total] using ParityBalance.product_le_mean_pow 4 (by omega) x hx

theorem fullEvenCellFive_at_most_mean (x : Fin 5 → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1) :
    ∃ S : Bundle (Fin 5), parity S=1 ∧ productLaw x S ≤ (total x/5)^4 := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5)) x (by simp)
  have hmax (i) : x i≤x j := hj i (Finset.mem_univ _)
  let S : Bundle (Fin 5) := toggle j allOn
  have hp : parity S=1 := by
    rw [show S=toggle j allOn by rfl,parity_toggle]
    norm_num [parity,allOn,sign]
  let y (i : Fin 4) := x (j.succAbove i)
  have hprod : productLaw x S=(1-x j)*(∏ i,y i) := by
    unfold productLaw
    rw [Fin.prod_univ_succAbove _ j]
    have hj' : S j=false := by simp [S,toggle_same,allOn]
    have hi' (i : Fin 4) : S (j.succAbove i)=true := by
      rw [show S (j.succAbove i)=allOn (j.succAbove i) from toggle_other (Fin.succAbove_ne j i) _]
      rfl
    simp only [hj',hi',weight,if_true,Bool.false_eq_true,if_false,y]
  have hsum : total x=x j+∑ i,y i := Fin.sum_univ_succAbove x j
  have hmax5 : total x ≤ (5:ℝ)*x j := by
    calc
      _ ≤ ∑ _ : Fin 5,x j := Finset.sum_le_sum (fun i _ => hmax i)
      _ = _ := by simp [nsmul_eq_mul]
  have hle : (∑ i,y i)/4 ≤ total x/5 := by linarith only [hsum,hmax5]
  have hy : ∀ i,0≤y i := fun i => (hx _).1
  have hy0 : 0 ≤ (∑ i,y i)/4 := div_nonneg (Finset.sum_nonneg (fun i _ => hy i)) (by norm_num)
  have hprod0 : 0 ≤ ∏ i,y i := Finset.prod_nonneg (fun i _ => hy i)
  refine ⟨S,hp,?_⟩
  rw [hprod]
  calc
    _ ≤ ∏ i,y i := mul_le_of_le_one_left hprod0 (by linarith [(hx j).1])
    _ ≤ ((∑ i,y i)/4)^4 := ParityBalance.product_le_mean_pow 4 (by omega) y hy
    _ ≤ _ := pow_le_pow_left₀ hy0 hle _

theorem sharpAt_one_four (R : ℝ) (h : SharpAt 4 1 R) : R=11/16 := by
  have hm : SharpAt 4 1 (11/16) := by
    intro r
    rw [sharp_even_fixed_total 4 (by omega) (by decide) 1 (by norm_num) le_rfl r]
    norm_num
  exact sharpAt_unique h hm

theorem sharpAt_one_five_upper (R : ℝ) (h : SharpAt 5 1 R) : R≤(4212:ℝ)/6250 := by
  obtain ⟨r,hr,hv⟩ := exists_sharpAt_with_dimension_value 5 (by omega) 1 (by norm_num) le_rfl
  rw [sharpAt_unique h hr]
  exact (ParityBalance.dimension_value_bounds (by omega : 4≤5) (by norm_num : (0:ℝ)<1)
    le_rfl hv).2.trans (by norm_num [ParityBalance.independentRetention])

#print axioms fullEvenCellFour_at_most_mean
#print axioms fullEvenCellFive_at_most_mean
#print axioms sharpAt_one_four
#print axioms sharpAt_one_five_upper

theorem rankTwoFour_product_at_least (x : Fin 4 → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1)
    (hs : 2 ≤ total x) :
    (3:ℝ)/2 ≤ expect (productLaw x) (truncatedRank 2) := by
  let s := total x
  let y (i : Fin 4) := 2*x i/s
  have hs0 : 0 < s := by change 2≤s at hs; linarith
  have hyx (i) : y i≤x i := by
    change 2*x i/s≤x i
    exact (div_le_iff₀ hs0).mpr (by nlinarith only [mul_nonneg (hx i).1 (sub_nonneg.mpr hs)])
  have hy (i) : 0≤y i ∧ y i≤1 := ⟨div_nonneg (mul_nonneg (by norm_num) (hx i).1) hs0.le,(hyx i).trans (hx i).2⟩
  have ht : total y=2 := by
    change (∑ i,2*x i/s)=2
    rw [←Finset.sum_div,←Finset.mul_sum]
    change 2*s/s=2
    exact mul_div_cancel_right₀ _ hs0.ne'
  have hm := productTrunc_mono_marginals y x (fun i => ⟨(hy i).1,hyx i⟩) (fun i => (hx i).2) 2 0
  simp only [productTrunc,expect,truncatedRank,zero_add] at hm
  have hE := rankTwoFour_lower_product y hy
  have h3 := thirdFour_le y (fun i => (hy i).1)
  rw [ht] at hE h3
  norm_num at h3
  exact (show (3:ℝ)/2≤expect (productLaw y) (truncatedRank 2) by linarith only [hE,h3]).trans hm

theorem rankFour_margin (k : ℕ) (hk : 2≤k) (hkn : k≤4)
    (x : Fin 4 → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1) (hs : 1≤total x)
    (d : ℝ) (hd0 : 0≤d) (hd : d≤(1/2)^4) (hdm : d≤(total x/4)^4) :
    (11/16:ℝ)*min (k:ℝ) (total x) ≤
       expect (productLaw x) (truncatedRank k)-d*((-1:ℝ)^k*(Nat.choose 2 (k-1):ℝ)) := by
  let s := total x
  have hs0 : 0 < s := by change 1≤s at hs; linarith
  by_cases h2 : k=2
  · subst k
    norm_num [Nat.choose] at hd ⊢
    by_cases hl : s≤2
    · rw [min_eq_right hl]
      have hE := rankTwoFour_lower_product x hx
      have h3 := thirdFour_le x (fun i => (hx i).1)
      have hsq : s^2≤4 := by nlinarith only [mul_nonneg hs0.le (sub_nonneg.mpr hl),hl]
      have h3bound : s^3/16≤s/4 := by nlinarith only [mul_le_mul_of_nonneg_right hsq hs0.le]
      have hdlin : 2*d≤s/16 := by
        have hp : s^3≤(2:ℝ)^3 := pow_le_pow_left₀ hs0.le hl 3
        have ht := mul_le_mul_of_nonneg_left hp hs0.le
        change d≤(s/4)^4 at hdm
        nlinarith only [ht,hdm]
      change s-thirdFour x≤_ at hE
      change thirdFour x≤s^3/16 at h3
      nlinarith only [hE,h3,h3bound,hdlin]
    · rw [min_eq_left (le_of_not_ge hl)]
      have hE := rankTwoFour_product_at_least x hx (le_of_not_ge hl)
      linarith only [hE,hd]
  · have hsign : (-1:ℝ)^k*(Nat.choose 2 (k-1):ℝ) ≤ 0 := by
      interval_cases k <;> norm_num [Nat.choose] at h2 ⊢
    have hE := productRank_ge_poissonRank x hx k
    have hG := poissonRankReal_ratio_ge_rank_two k hk s hs0
    have hm : 0 < min (k:ℝ) s := lt_min (by exact_mod_cast (show 0<k by omega)) hs0
    have hGe := (le_div_iff₀ hm).mp hG
    have hGm := mul_le_mul_of_nonneg_right (show (11/16:ℝ)≤1-2*Real.exp (-2) by
      linarith only [poisson_rank_two_high_margin]) hm.le
    exact (hGm.trans (hGe.trans hE)).trans (by linarith only [mul_nonpos_of_nonneg_of_nonpos hd0 hsign])

theorem rankFive_margin (k : ℕ) (hk : 2≤k) (hkn : k≤5)
    (x : Fin 5 → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1) (hs : 1≤total x)
    (d R : ℝ) (hR : SharpAt 5 1 R) (hd0 : 0≤d) (hd : d≤(1/2)^5)
    (hdm : d≤(total x/5)^4) :
    R*min (k:ℝ) (total x) ≤
       expect (productLaw x) (truncatedRank k)-d*((-1:ℝ)^k*(Nat.choose 3 (k-1):ℝ)) := by
  let s := total x
  have hs0 : 0 < s := by change 1≤s at hs; linarith
  have hkR : (2:ℝ)≤k := by exact_mod_cast hk
  have hRmax := sharpAt_one_five_upper R hR
  have hsign : (-1:ℝ)^k*(Nat.choose 3 (k-1):ℝ) ≤ 3 := by
    interval_cases k <;> norm_num [Nat.choose]
  have hpen := mul_le_mul_of_nonneg_left hsign hd0
  have hE := productRank_ge_poissonRank x hx k
  have hG := poissonRankReal_ratio_ge_rank_two k hk s hs0
  have hm : 0 < min (k:ℝ) s := lt_min (by linarith) hs0
  have hGe := ((le_div_iff₀ hm).mp hG).trans hE
  by_cases hl : s≤2
  · rw [min_eq_right (hl.trans hkR)] at hGe ⊢
    have hRgap : R+(24:ℝ)/625 ≤ 1-2*Real.exp (-2) := by
      linarith only [poisson_rank_two_high_margin,hRmax]
    have hRmul := mul_le_mul_of_nonneg_right hRgap hs0.le
    have hdlin : 3*d≤(24:ℝ)*s/625 := by
      have hp : s^3≤(2:ℝ)^3 := pow_le_pow_left₀ hs0.le hl 3
      have ht := mul_le_mul_of_nonneg_left hp hs0.le
      change d≤(s/5)^4 at hdm
      nlinarith only [ht,hdm]
    linarith only [hRmul,hGe,hpen,hdlin]
  · have hmt : (2:ℝ)≤min (k:ℝ) s := le_min hkR (le_of_not_ge hl)
    have hRgap : R+(3:ℝ)/64 ≤ 1-2*Real.exp (-2) := by
      linarith only [poisson_rank_two_high_margin,hRmax]
    have hRmul := mul_le_mul_of_nonneg_right hRgap hm.le
    have hdlin : 3*d≤(3:ℝ)/64*min (k:ℝ) s := by norm_num at hd; linarith only [hd,hmt]
    linarith only [hRmul,hGe,hpen,hdlin]

#print axioms rankTwoFour_product_at_least
#print axioms rankFour_margin
#print axioms rankFive_margin
end
end MathProofs.CorrelationGapAlmostIndependent

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (productLaw weight expect hit bit total HasMarginals compare_of_hit expect_shift)
noncomputable section

theorem truncatedRank_one {n : ℕ} :
    truncatedRank (n:=n) 1=hit Finset.univ := by
  funext S
  by_cases hh : ∃ i,S i=true
  · obtain ⟨i,hi⟩ := hh
    have hpos : 1 ≤ ones S := by
      unfold ones
      have h := Finset.single_le_sum (f := fun j => (S j).toNat)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      simpa [hi,Bool.toNat] using h
    have he : ∃ j,S j=true := ⟨i,hi⟩
    simp [truncatedRank,min_eq_left hpos,hit,he]
  · have hfalse (i) : S i=false := by
      cases hi : S i
      · rfl
      · exact (hh ⟨i,hi⟩).elim
    simp [truncatedRank,ones,hfalse,Bool.toNat,hit,hh]

/-- One law at each vector works for every individual feature and truncation. -/
theorem coverageRank_witness (n : ℕ) (hn : 4≤n) (R : ℝ) (h : SharpAt n 1 R)
    (x : Fin n → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1) :
    ∃ q, IsAlmostIndependent x q ∧
      (∀ A : Finset (Fin n),R*min (∑ i ∈ A,x i) 1 ≤ expect q (hit A)) ∧
      ∀ (p : Law (Fin n)) (k : Fin (n+1)), HasMarginals p x →
        R*expect p (truncatedRank (k:ℕ)) ≤ expect q (truncatedRank (k:ℕ)) := by
  have hR0 := (sharp_at_one_bounds n hn R h).1.le
  by_cases hs1 : total x≤1
  · obtain ⟨q,hq,hA⟩ := best_coverage_witness n hn R h x hx
    refine ⟨q,hq,hA,?_⟩
    intro p k hp
    apply compare_of_hit hR0 hp hq.1 _ _ (truncatedRank_admissible _) (truncatedRank_empty _)
    intro A
    have hsub : ∑ i ∈ A,x i ≤ total x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (hx i).1)
    simpa only [min_eq_left (hsub.trans hs1)] using hA A
  · have hs : 1≤total x := le_of_not_ge hs1
    have hc : 1 < Fintype.card (Fin n) := by simp; omega
    obtain ⟨T,q,_,hT,rfl,hq,hall⟩ := attaining_shift x hx hc
    obtain ⟨w,hw,hA⟩ := best_coverage_witness n hn R h x hx
    have hA' (A) : R*min (∑ i ∈ A,x i) 1 ≤
        expect (ParityShift x (-productLaw x T)) (hit A) := (hA A).trans (hall w hw A)
    refine ⟨_,hq,hA',?_⟩
    intro p k' hp
    let k : ℕ := k'
    have hkn : k≤n := by have := k'.isLt; change (k:ℕ)<n+1 at this; omega
    change R*expect p (truncatedRank k) ≤ expect (ParityShift x (-productLaw x T)) (truncatedRank k)
    by_cases hk : 2≤k
    · apply (mul_le_mul_of_nonneg_left (expect_truncatedRank_upper hp k) hR0).trans
      have hd0 := MathProofs.CorrelationGapFinite.productLaw_nonneg x hx T
      obtain ⟨U,hU,hUB⟩ := even_cell_at_most_uniform x hx (by simp; omega)
      have hd : productLaw x T ≤ (1/2:ℝ)^n := (hT U hU).trans (by simpa only [Fintype.card_fin] using hUB)
      rcases eq_or_lt_of_le hn with e4 | hn5
      · subst n
        obtain ⟨V,hV,hVB⟩ := fullEvenCellFour_at_most_mean x (fun i => (hx i).1)
        rw [sharpAt_one_four R h,expect_rank_shift 2 k (by omega)]
        have hu := rankFour_margin k hk hkn x hx hs (productLaw x T) hd0 hd ((hT V hV).trans hVB)
        linarith only [hu]
      · rcases eq_or_lt_of_le (show 5≤n by omega) with e5 | hn6
        · subst n
          obtain ⟨V,hV,hVB⟩ := fullEvenCellFive_at_most_mean x hx
          rw [expect_rank_shift 3 k (by omega)]
          have hu := rankFive_margin k hk hkn x hx hs (productLaw x T) R h hd0 hd ((hT V hV).trans hVB)
          linarith only [hu]
        · obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
          rw [expect_rank_shift m k (by omega)]
          have hm := poissonRank_margin_large_dimension (m+2) k (by omega) hk R (total x) h hs
          have hE := productRank_ge_poissonRank x hx k
          have hs1 : (-1:ℝ)^k ≤ 1 := (le_abs_self _).trans_eq (by simp [abs_pow])
          have hC : 0 ≤ (m.choose (k-1):ℝ) := by positivity
          have hl := (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hC hs1) hd0).trans
            (mul_le_mul_of_nonneg_right hd hC)
          rw [Nat.add_sub_cancel] at hm
          linarith only [hm,hE,hl]
    · have hk' : k=0 ∨ k=1 := by omega
      rcases hk' with he | he
      · simp [he,truncatedRank,expect]
      · rw [he,truncatedRank_one]
        have hup := expect_truncatedRank_upper hp 1
        rw [truncatedRank_one] at hup
        apply (mul_le_mul_of_nonneg_left hup hR0).trans
        simpa [total,min_comm] using hA' Finset.univ

def coverageRankValue {n : ℕ} (w : Finset (Fin n) → ℝ) (v : Fin (n+1)→ℝ) (S : Bundle (Fin n)) : ℝ :=
  coverageValue w S+∑ k : Fin (n+1), v k*truncatedRank (k:ℕ) S

theorem expect_coverageRankValue {n : ℕ} (p : Law (Fin n)) (w : Finset (Fin n) → ℝ) (v : Fin (n+1)→ℝ) :
    expect p (coverageRankValue w v) =
      (∑ A,w A*expect p (hit A))+∑ k : Fin (n+1),v k*expect p (truncatedRank (k:ℕ)) := by
  unfold expect coverageRankValue
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  · exact expect_coverageValue p w
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro S _
    ring

def GlobalCoverageRankHolds (n : ℕ) (r : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i,0≤x i ∧ x i≤1) →
    ∃ q, IsAlmostIndependent x q ∧
      ∀ (p : Law (Fin n)) (w : Finset (Fin n)→ℝ) (v : Fin (n+1)→ℝ),
        HasMarginals p x → (∀ A,0≤w A) → (∀ k,0≤v k) →
          r*expect p (coverageRankValue w v) ≤ expect q (coverageRankValue w v)

/-- For coverage together with nonnegative mixtures of all truncated ranks,
the sharp unrestricted-mass coefficient is still the mass-one coefficient. -/
theorem sharp_global_coverage_rank (n : ℕ) (hn : 4≤n) (R r : ℝ) (h : SharpAt n 1 R) :
    GlobalCoverageRankHolds n r ↔ r≤R := by
  constructor
  · intro H
    apply (sharp_global_coverage n hn R r h).mp
    intro x hx
    obtain ⟨q,hq,hh⟩ := H x hx
    refine ⟨q,hq,?_⟩
    intro p w hp hw
    have q := hh p w (fun _ => 0) hp hw (fun _ => le_rfl)
    have hzero : coverageRankValue w (fun _ => 0)=coverageValue w := by
      funext S
      simp [coverageRankValue]
    simpa only [hzero] using q
  · intro hr x hx
    obtain ⟨q,hq,hA,hk⟩ := coverageRank_witness n hn R h x hx
    have hR0 := (sharp_at_one_bounds n hn R h).1.le
    refine ⟨q,hq,?_⟩
    intro p w v hp hw hv
    have hit_nonneg_exp (A) : 0 ≤ expect p (hit A) := Finset.sum_nonneg
      (fun S _ => mul_nonneg (hp.nonneg S) (MathProofs.CorrelationGapFinite.hit_nonneg _ _))
    have hit_le_one (A) : expect p (hit A) ≤ 1 := by
      calc
        _ ≤ ∑ S : Bundle (Fin n),p S := Finset.sum_le_sum (fun S _ =>
          mul_le_of_le_one_right (hp.nonneg S) (by unfold hit; split <;> norm_num))
        _ = _ := hp.mass
    have hhit (A) : r*expect p (hit A) ≤ expect q (hit A) :=
      (mul_le_mul_of_nonneg_right hr (hit_nonneg_exp A)).trans
        ((mul_le_mul_of_nonneg_left (le_min (expect_hit_le_marginal_sum hp A) (hit_le_one A)) hR0).trans (hA A))
    have hrank (k : Fin (n+1)) :
        r*expect p (truncatedRank (k:ℕ)) ≤ expect q (truncatedRank (k:ℕ)) :=
      (mul_le_mul_of_nonneg_right hr (Finset.sum_nonneg (fun S _ =>
        mul_nonneg (hp.nonneg S) (by unfold truncatedRank; positivity)))).trans (hk p k hp)
    rw [expect_coverageRankValue,expect_coverageRankValue,mul_add,Finset.mul_sum,Finset.mul_sum]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro A _
      rw [←mul_assoc,mul_comm r (w A),mul_assoc]
      exact mul_le_mul_of_nonneg_left (hhit A) (hw A)
    · apply Finset.sum_le_sum
      intro k _
      rw [←mul_assoc,mul_comm r (v k),mul_assoc]
      exact mul_le_mul_of_nonneg_left (hrank k) (hv k)

#print axioms truncatedRank_one
#print axioms coverageRank_witness
#print axioms expect_coverageRankValue
#print axioms sharp_global_coverage_rank
end
end MathProofs.CorrelationGapAlmostIndependent

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators NNReal
open MathProofs.CorrelationGapFinite (productLaw expect hit bit total HasMarginals marginal)
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def maskBundle (A : Finset I) (S : Bundle I) : Bundle I :=
  fun i => if i ∈ A then S i else false

def maskMarginal (A : Finset I) (x : I → ℝ) (i : I) : ℝ :=
  if i ∈ A then x i else 0

def maskLaw (A : Finset I) (p : Law I) : Law I :=
  fun T => ∑ S, if maskBundle A S=T then p S else 0

theorem expect_maskLaw (A : Finset I) (p : Law I) (f : Bundle I → ℝ) :
    expect (maskLaw A p) f = expect p (fun S => f (maskBundle A S)) := by
  unfold expect maskLaw
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem moment_maskLaw (A B : Finset I) (p : Law I) :
    moment (maskLaw A p) B = if B ⊆ A then moment p B else 0 := by
  have he (q : Law I) : moment q B=expect q (fun S => if B ⊆ active S then 1 else 0) := by
    simp only [moment,expect,mul_ite,mul_one,mul_zero]
  rw [he (maskLaw A p),expect_maskLaw]
  have hmask (S : Bundle I) : active (maskBundle A S)=A∩active S := by
    ext i
    rw [mem_active,Finset.mem_inter,mem_active]
    by_cases h : i ∈ A <;> simp [maskBundle,h]
  simp_rw [hmask,Finset.subset_inter_iff]
  by_cases h : B ⊆ A
  · simp [h,expect,moment]
  · simp [h,expect]

theorem maskLaw_hasMarginals (A : Finset I) (p : Law I) (x : I → ℝ) (hp : HasMarginals p x) :
    HasMarginals (maskLaw A p) (maskMarginal A x) := by
  refine ⟨?_,?_,?_⟩
  · intro S
    exact Finset.sum_nonneg (fun T _ => by split <;> simp_all [hp.nonneg])
  · rw [←moment_empty,moment_maskLaw,if_pos (Finset.empty_subset _),moment_empty]
    exact hp.mass
  · intro i
    rw [←moment_singleton,moment_maskLaw,moment_singleton,hp.first]
    simp [maskMarginal]

theorem maskLaw_productLaw (A : Finset I) (x : I → ℝ) :
    maskLaw A (productLaw x)=productLaw (maskMarginal A x) := by
  have h (B : Finset I) : moment (maskLaw A (productLaw x)) B = moment (productLaw (maskMarginal A x)) B := by
    rw [moment_maskLaw,moment_productLaw,moment_productLaw]
    by_cases hb : B⊆A
    · rw [if_pos hb]
      exact Finset.prod_congr rfl (fun i hi => by simp [maskMarginal,hb hi])
    · rw [if_neg hb]
      obtain ⟨j,hj,hja⟩ : ∃ j ∈ B,j ∉ A := by
        by_contra! hh
        exact hb hh
      symm
      exact Finset.prod_eq_zero hj (by simp [maskMarginal,hja])
  funext S
  apply sub_eq_zero.mp
  exact zero_of_all_moments_zero (fun T => maskLaw A (productLaw x) T-productLaw (maskMarginal A x) T)
    (fun B => by rw [moment_sub,h,sub_self]) S

theorem mask_marginal_total (A : Finset I) (x : I → ℝ) :
    total (maskMarginal A x)=∑ i ∈ A,x i := by
  unfold total maskMarginal
  rw [←Finset.sum_filter]
  congr 1
  ext i
  simp

/-- A function that measures a masked bundle has the same expectation under
all almost-independent inputs whenever one coordinate lies outside the mask. -/
theorem expect_proper_mask (A : Finset I) (hA : A≠Finset.univ)
    (q : Law I) (x : I → ℝ) (hq : IsAlmostIndependent x q) (f : Bundle I → ℝ) :
    expect q (fun S => f (maskBundle A S)) =
      expect (productLaw (maskMarginal A x)) f := by
  obtain ⟨δ,rfl⟩ := hq.eq_shift
  obtain ⟨j,hj⟩ : ∃ j, j ∉ A := by
    by_contra! H
    exact hA (Finset.eq_univ_of_forall H)
  have hva := parity_annihilates_proper_support A j hj (fun S => f (maskBundle A S)) (by
    intro S T hST
    have e : maskBundle A S=maskBundle A T := by
      funext i
      unfold maskBundle
      split
      · exact hST i (by assumption)
      · rfl
    exact congrArg f e)
  rw [←maskLaw_productLaw,expect_maskLaw]
  unfold expect ParityShift
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum,hva,mul_zero,add_zero]

#print axioms expect_maskLaw
#print axioms maskLaw_hasMarginals
#print axioms maskLaw_productLaw
#print axioms expect_proper_mask
end
end MathProofs.CorrelationGapAlmostIndependent

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (productLaw expect hit total HasMarginals)
noncomputable section

def maskRank {n : ℕ} (A : Finset (Fin n)) (k : ℕ) (S : Bundle (Fin n)) : ℝ :=
  truncatedRank k (maskBundle A S)

theorem maskRank_one {n : ℕ} (A : Finset (Fin n)) : maskRank A 1=hit A := by
  funext S
  unfold maskRank
  rw [truncatedRank_one]
  have H : (∃ i ∈ (Finset.univ : Finset (Fin n)),maskBundle A S i=true) ↔
      (∃ i ∈ A,S i=true) := by
    constructor
    · rintro ⟨i,_,hi⟩
      by_cases h : i ∈ A
      · exact ⟨i,h,by simpa [maskBundle,h] using hi⟩
      · simp [maskBundle,h] at hi
    · rintro ⟨i,hi,hsi⟩
      exact ⟨i,Finset.mem_univ _,by simp [maskBundle,hi,hsi]⟩
  simp only [hit,H]
  by_cases hh : ∃ i ∈ A,S i=true <;> simp [hh]

theorem maskRank_univ {n : ℕ} (k : ℕ) : maskRank (Finset.univ : Finset (Fin n)) k=truncatedRank k := by
  funext S
  unfold maskRank
  congr 1
  funext i
  simp [maskBundle]

theorem sharpAt_one_le_four (n : ℕ) (hn : 4≤n) (R : ℝ) (h : SharpAt n 1 R) : R≤11/16 := by
  rcases eq_or_lt_of_le hn with h4 | h5
  · subst n
    rw [sharpAt_one_four R h]
  · rcases eq_or_lt_of_le (show 5≤n by omega) with e5 | h6
    · subst n
      exact (sharpAt_one_five_upper R h).trans (by norm_num)
    · exact (sharpAt_one_le_two_thirds n (by omega) R h).trans (by norm_num)

theorem proper_mask_rank_retains (n : ℕ) (hn : 4≤n) (R : ℝ) (h : SharpAt n 1 R)
    (x : Fin n → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1)
    (A : Finset (Fin n)) (hA : A≠Finset.univ) (k : ℕ) (hk : 2 ≤ k)
    (q p : Law (Fin n)) (hq : IsAlmostIndependent x q) (hp : HasMarginals p x) :
    R*expect p (maskRank A k) ≤ expect q (maskRank A k) := by
  let y := maskMarginal A x
  let P := maskLaw A p
  have hP : HasMarginals P y := maskLaw_hasMarginals A p x hp
  have hy (i) : 0≤y i ∧ y i≤1 := by by_cases e : i∈A <;> simp [y,maskMarginal,e,hx i]
  have hp' : expect p (maskRank A k)=expect P (truncatedRank k) := (expect_maskLaw A p _).symm
  have hq' : expect q (maskRank A k)=expect (productLaw y) (truncatedRank k) :=
    expect_proper_mask A hA q x hq _
  rw [hp',hq']
  have hR0 := (sharp_at_one_bounds n hn R h).1.le
  have hR := sharpAt_one_le_four n hn R h
  have hs0 : 0≤total y := Finset.sum_nonneg (fun i _ => (hy i).1)
  apply (mul_le_mul_of_nonneg_left (expect_truncatedRank_upper hP k) hR0).trans
  rcases eq_or_lt_of_le hs0 with he | hs
  · rw [←he,min_eq_right (by positivity : (0:ℝ)≤(k:ℝ)),mul_zero]
    exact Finset.sum_nonneg (fun S _ =>
      mul_nonneg (MathProofs.CorrelationGapFinite.productLaw_nonneg y hy S) (by unfold truncatedRank; positivity))
  · have hm : 0 < min (k:ℝ) (total y) := lt_min (by exact_mod_cast (show 0<k by omega)) hs
    have hG := (le_div_iff₀ hm).mp (poissonRankReal_ratio_ge_rank_two k hk (total y) hs)
    have hR' : R≤1-2*Real.exp (-2) := by linarith only [hR,poisson_rank_two_high_margin]
    exact (mul_le_mul_of_nonneg_right hR' hm.le).trans
      (hG.trans (productRank_ge_poissonRank y hy k))

def concaveCoverageValue {n : ℕ} (w : Finset (Fin n) → Fin (n+1) → ℝ) (S : Bundle (Fin n)) : ℝ :=
  ∑ A : Finset (Fin n),∑ k : Fin (n+1),w A k*maskRank A (k:ℕ) S

theorem expect_concaveCoverageValue {n : ℕ} (p : Law (Fin n)) (w : Finset (Fin n) → Fin (n+1) → ℝ) :
    expect p (concaveCoverageValue w)=∑ A : Finset (Fin n),∑ k : Fin (n+1),w A k*expect p (maskRank A (k:ℕ)) := by
  unfold expect concaveCoverageValue
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro S _
  ring

def ConcaveCoverageHolds (n : ℕ) (r : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i,0≤x i ∧ x i≤1) →
    ∃ q, IsAlmostIndependent x q ∧
      ∀ (p : Law (Fin n)) (w : Finset (Fin n) → Fin (n+1) → ℝ),
        HasMarginals p x → (∀ A k,0≤w A k) →
        r*expect p (concaveCoverageValue w) ≤ expect q (concaveCoverageValue w)

theorem sharp_global_concave_coverage (n : ℕ) (hn : 4≤n) (R r : ℝ) (h : SharpAt n 1 R) :
    ConcaveCoverageHolds n r ↔ r≤R := by
  constructor
  · intro hT
    apply (sharp_global_coverage n hn R r h).mp
    intro x hx
    obtain ⟨q,hq,g⟩ := hT x hx
    refine ⟨q,hq,?_⟩
    intro p w hp hw
    let j₀ : Fin (n+1) := ⟨1,by omega⟩
    let v (A : Finset (Fin n)) (j : Fin (n+1)) := if j=j₀ then w A else 0
    have hv (A j) : 0≤v A j := by unfold v; split <;> simp_all [hw]
    have hf : concaveCoverageValue v=coverageValue w := by
      funext S
      unfold concaveCoverageValue coverageValue
      simp only [v,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,j₀,Fin.val_mk,maskRank_one]
    simpa only [hf] using g p v hp hv
  · intro hr x hx
    obtain ⟨q,hq,hA,hfull⟩ := coverageRank_witness n hn R h x hx
    have hR0 := (sharp_at_one_bounds n hn R h).1.le
    refine ⟨q,hq,?_⟩
    intro p w hp hw
    have hit_le_one (A : Finset (Fin n)) : expect p (hit A)≤1 := by
      calc
        _ ≤ ∑ S : Bundle (Fin n),p S := Finset.sum_le_sum (fun S _ =>
          mul_le_of_le_one_right (hp.nonneg S) (by unfold hit; split <;> norm_num))
        _ = _ := hp.mass
    have hterm (A : Finset (Fin n)) (k : Fin (n+1)) :
        R*expect p (maskRank A (k:ℕ))≤expect q (maskRank A (k:ℕ)) := by
      by_cases hAll : A=Finset.univ
      · subst A
        simpa only [maskRank_univ] using hfull p k hp
      · by_cases hk : 2≤(k:ℕ)
        · exact proper_mask_rank_retains n hn R h x hx A hAll k hk q p hq hp
        · have hsmall : (k:ℕ)=0 ∨ (k:ℕ)=1 := by omega
          rcases hsmall with e | e
          · simp [e,maskRank,truncatedRank,expect]
          · rw [e,maskRank_one]
            exact (mul_le_mul_of_nonneg_left (le_min (expect_hit_le_marginal_sum hp A) (hit_le_one A)) hR0).trans (hA A)
    rw [expect_concaveCoverageValue,expect_concaveCoverageValue,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro A _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [←mul_assoc,mul_comm r (w A k),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw A k)
    have hp0 : 0≤expect p (maskRank A (k:ℕ)) := Finset.sum_nonneg (fun S _ =>
      mul_nonneg (hp.nonneg S) (by unfold maskRank truncatedRank; positivity))
    exact (mul_le_mul_of_nonneg_right hr hp0).trans (hterm A k)

#print axioms proper_mask_rank_retains
#print axioms expect_concaveCoverageValue
#print axioms sharp_global_concave_coverage
end
end MathProofs.CorrelationGapAlmostIndependent
