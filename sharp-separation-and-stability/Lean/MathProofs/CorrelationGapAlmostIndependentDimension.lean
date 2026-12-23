import MathProofs.CorrelationGapAlmostIndependentLaws
import MathProofs.CorrelationGapAlmostIndependentUnionOptimal
import MathProofs.CorrelationGapFiniteLowMassEnvelope
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Topology

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (productLaw weight bits total)
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem pair_sum_le_of_subset {x : I → ℝ} {A : Finset I}
    (hx : ∀ i,0≤x i) (hA : (∑ i∈A,x i)≤1)
    {i j : I} (hi : i∈A) (hj : j∈A) (hne : i≠j) :
    x i+x j≤1 := by
  have sub : ({i,j} : Finset I) ⊆ A := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | e
    · exact hi
    · simpa using (Finset.mem_singleton.mp e) ▸ hj
  have h := Finset.sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => hx k)
  have hij : i ∉ ({j} : Finset I) := by simpa only [Finset.mem_singleton] using hne
  simpa only [Finset.sum_insert hij,Finset.sum_singleton] using h.trans hA

/-- On a set of at least two low-total marginals the all-success atom is
no larger than the all-failure atom. One pair handles the possible
coordinate larger than one half; the remaining comparison is pointwise. -/
theorem product_success_le_failure {x : I → ℝ} (hx : ∀ i,0≤x i ∧ x i≤1)
    (A : Finset I) (hA : 2≤A.card) (hs : (∑ i∈A,x i)≤1) :
    (∏ i∈A,x i)≤∏ i∈A,(1-x i) := by
  classical
  by_cases sm : ∀ i∈A, x i≤1/2
  · exact Finset.prod_le_prod (fun i _ => (hx i).1) (fun i hi => by linarith only [sm i hi])
  push_neg at sm
  obtain ⟨i,hi,big⟩ := sm
  let B := A.erase i
  have Bne : B.Nonempty := by
    rw [← Finset.card_pos]
    change 0<(A.erase i).card
    rw [Finset.card_erase_of_mem hi]
    omega
  obtain ⟨j,hj⟩ := Bne
  let C := B.erase j
  have jne : j≠i := (Finset.mem_erase.mp hj).1
  have jA : j∈A := (Finset.mem_erase.mp hj).2
  have p01 : x j*x i ≤ (1-x j)*(1-x i) := by
    have h := pair_sum_le_of_subset (fun l => (hx l).1) hs jA hi jne
    linarith only [h]
  have cc : (∏ k∈C,x k)≤∏ k∈C,(1-x k) := by
    apply Finset.prod_le_prod (fun k _ => (hx k).1)
    intro k hk
    have hkB : k∈B := (Finset.mem_erase.mp hk).2
    have h := pair_sum_le_of_subset (fun l => (hx l).1) hs
      (Finset.mem_of_mem_erase hkB) hi (Finset.ne_of_mem_erase hkB)
    linarith only [h,big]
  have pp : (∏ k∈A,x k)=(∏ k∈C,x k)*(x j*x i) := by
    rw [← Finset.prod_erase_mul A _ hi, ← Finset.prod_erase_mul B _ hj]
    exact mul_assoc _ _ _
  have pf : (∏ k∈A,(1-x k))=(∏ k∈C,(1-x k))*((1-x j)*(1-x i)) := by
    rw [← Finset.prod_erase_mul A _ hi, ← Finset.prod_erase_mul B _ hj]
    exact mul_assoc _ _ _
  rw [pp,pf]
  exact mul_le_mul cc p01 (mul_nonneg (hx j).1 (hx i).1)
    (Finset.prod_nonneg fun k _ => sub_nonneg.mpr (hx k).2)

theorem parity_active_card (S : Bundle I) : parity S=(-1:ℝ)^(active S).card := by
  classical
  unfold parity
  have h₁ : (∏ i∈active S,sign (S i))=(-1:ℝ)^(active S).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    simp [sign,mem_active.mp hi]
  have h₂ : (∏ i∈(active S)ᶜ,sign (S i))=1 := by
    apply Finset.prod_eq_one
    intro i hi
    have x : S i≠true := fun hh => Finset.mem_compl.mp hi (mem_active.mpr hh)
    simp [sign,x]
  rw [← Finset.prod_mul_prod_compl (active S),h₁,h₂,mul_one]

theorem activate_bits (A : Finset I) : active (bits A)=A := by
  ext i
  simp [mem_active,bits]

theorem atom_factorized (x : I → ℝ) (S : Bundle I) :
    productLaw x S=(∏ i∈active S,x i)*(∏ i∈(active S)ᶜ,(1-x i)) := by
  classical
  unfold productLaw
  rw [← Finset.prod_mul_prod_compl (active S)]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp [weight,mem_active.mp hi]
  · apply Finset.prod_congr rfl
    intro i hi
    have x : S i≠true := fun hh => Finset.mem_compl.mp hi (mem_active.mpr hh)
    simp [weight,x]

theorem even_atom_min_allOn (x : I → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1)
    (hs : total x≤1) (hn : Even (Fintype.card I)) :
    parity (allOn : Bundle I)=1 ∧
      ∀ S, parity S=1 → productLaw x (allOn : Bundle I)≤productLaw x S := by
  classical
  have ea : active (allOn : Bundle I)=Finset.univ := by
    ext i; simp [mem_active,allOn]
  refine ⟨?_,?_⟩
  · rw [parity_active_card,ea,Finset.card_univ]
    exact hn.neg_one_pow
  · intro S hS
    let B := active S
    let C := Bᶜ
    have parityB : Even B.card := by
      rw [parity_active_card] at hS
      exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ)≠1)).mp hS
    have he : C.card=Fintype.card I-B.card := Finset.card_compl B
    have evC : Even C.card := by
      rcases hn with ⟨m,hm⟩
      rcases parityB with ⟨p,hp⟩
      have hle := Finset.card_le_univ B
      refine ⟨m-p,?_⟩
      omega
    have ce : (∏ i∈C,x i)≤∏ i∈C,(1-x i) := by
      by_cases hz : C.card=0
      · have h : C=∅ := Finset.card_eq_zero.mp hz
        simp [h]
      · have hA : 2≤C.card := by rcases evC with ⟨a,ha⟩; omega
        have hS : (∑ i∈C,x i)≤total x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) (fun i _ _=>(hx i).1)
        exact product_success_le_failure hx C hA (hS.trans hs)
    rw [atom_factorized x allOn,atom_factorized x S,ea,Finset.compl_univ,Finset.prod_empty,mul_one]
    rw [← Finset.prod_mul_prod_compl B]
    exact mul_le_mul_of_nonneg_left ce (Finset.prod_nonneg fun i _ => (hx i).1)

private theorem indicesExcept (k : I) :
    ((Finset.univ : Finset I).erase k)ᶜ = {k} := by
  ext i
  simp [Finset.mem_erase]

private theorem oneMissing_form (x : I → ℝ) (k : I) :
    productLaw x (bits (Finset.univ.erase k)) =
      (∏ i∈Finset.univ.erase k,x i)*(1-x k) := by
  rw [atom_factorized,activate_bits,indicesExcept,Finset.prod_singleton]

private theorem largest_missing_minimizes (x : I → ℝ) (hx : ∀ i, 0≤x i)
    (k j : I) (hkj : x j≤x k) :
    productLaw x (bits (Finset.univ.erase k)) ≤ productLaw x (bits (Finset.univ.erase j)) := by
  by_cases h : j=k
  · simp [h]
  have jm : j ∈ (Finset.univ : Finset I).erase k := Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
  have km : k ∈ (Finset.univ : Finset I).erase j := Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩
  have commute : ((Finset.univ : Finset I).erase k).erase j =
      ((Finset.univ : Finset I).erase j).erase k := by
    ext i; simp [Finset.mem_erase,and_comm]
  rw [oneMissing_form,oneMissing_form,
    ← Finset.prod_erase_mul _ x jm,← Finset.prod_erase_mul _ x km,commute]
  have e : x j*(1-x k)≤x k*(1-x j) := by linarith only [hkj]
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left e (Finset.prod_nonneg fun i _ => hx i)

theorem odd_atom_min_largest_missing (x : I → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1)
    (hs : total x≤1) (hn : Odd (Fintype.card I))
    (k : I) (hk : ∀ i, x i≤x k) :
    parity (bits (Finset.univ.erase k))=1 ∧
      (∀ S, parity S=1 →
        productLaw x (bits (Finset.univ.erase k))≤productLaw x S) ∧
      productLaw x (bits (Finset.univ.erase k)) =
        (1-x k)*(∏ i∈Finset.univ.erase k,x i) := by
  classical
  have hCand : Even ((Finset.univ : Finset I).erase k).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_univ]
    rcases hn with ⟨n,hn⟩
    exact ⟨n,by omega⟩
  refine ⟨?_,?_,by rw [oneMissing_form,mul_comm]⟩
  · rw [parity_active_card,activate_bits]; exact hCand.neg_one_pow
  · intro S hS
    let B := active S
    let C := Bᶜ
    have ev : Even B.card := by
      rw [parity_active_card] at hS
      exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ)≠1)).mp hS
    have od : Odd C.card := by
      have ec : C.card=Fintype.card I-B.card := Finset.card_compl B
      have cb := Finset.card_le_univ B
      rcases hn with ⟨n,hn⟩
      rcases ev with ⟨b,hb⟩
      exact ⟨n-b,by omega⟩
    have Cne : C.Nonempty := Finset.card_pos.mp (by rcases od with ⟨a,ha⟩; omega)
    obtain ⟨j,hj⟩ := Cne
    let D := C.erase j
    have Cprod : (∏ i∈C,(1-x i))=(∏ i∈D,(1-x i))*(1-x j) :=
      (Finset.prod_erase_mul C _ hj).symm
    have de : Even D.card := by
      change Even (C.erase j).card
      rw [Finset.card_erase_of_mem hj]
      rcases od with ⟨a,ha⟩
      exact ⟨a,by omega⟩
    have dcomp : (∏ i∈D,x i)≤∏ i∈D,(1-x i) := by
      by_cases e : D.card=0
      · have e' : D=∅ := Finset.card_eq_zero.mp e
        simp [e']
      · have hD : 2≤D.card := by rcases de with ⟨d,hd⟩; omega
        have D1 : (∑ i∈D,x i)≤1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
            (fun i _ _ => (hx i).1)).trans hs
        exact product_success_le_failure hx D hD D1
    have BD : B ∪ D = Finset.univ.erase j := by
      ext i
      simp only [Finset.mem_union, D, Finset.mem_erase, Finset.mem_univ, and_true, C, Finset.mem_compl]
      have jB : j∉B := Finset.mem_compl.mp hj
      by_cases hi : i∈B
      · have e : i≠j := fun e => jB (e ▸ hi)
        simp [hi,e]
      · simp [hi]
    have dis : Disjoint B D := by
      rw [Finset.disjoint_left]
      intro i hi hD
      exact Finset.mem_compl.mp (Finset.mem_of_mem_erase hD) hi
    calc
      _ ≤ productLaw x (bits (Finset.univ.erase j)) :=
        largest_missing_minimizes x (fun i => (hx i).1) k j (hk j)
      _ = ((∏ i∈B,x i)*(∏ i∈D,x i))*(1-x j) := by
        rw [oneMissing_form,← BD, Finset.prod_union dis]
      _ ≤ ((∏ i∈B,x i)*(∏ i∈D,(1-x i)))*(1-x j) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left dcomp (Finset.prod_nonneg fun i _ => (hx i).1))
          (sub_nonneg.mpr (hx j).2)
      _ = productLaw x S := by
        rw [atom_factorized]
        change _ = (∏ i∈B,x i)*(∏ i∈C,(1-x i))
        rw [Cprod]
        ring

end

#print axioms product_success_le_failure
#print axioms even_atom_min_allOn
#print axioms odd_atom_min_largest_missing

end MathProofs.CorrelationGapAlmostIndependent


open scoped BigOperators
namespace ParityBalance

theorem product_le_mean_pow (n : ℕ) (hn : 0 < n) (z : Fin n → ℝ)
    (hz : ∀ i, 0 ≤ z i) :
    (∏ i, z i) ≤ ((∑ i, z i) / n) ^ n := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin n => (1 : ℝ)) z
    (by simp) (by simpa using hnR) (by simpa using hz)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul] at h
  have hpro : 0 ≤ ∏ i, z i := Finset.prod_nonneg fun i _ => hz i
  have hmul := pow_le_pow_left₀ (Real.rpow_nonneg hpro _) h n
  rw [← Real.rpow_mul_natCast hpro, inv_mul_cancel₀ hnR.ne', Real.rpow_one] at hmul
  exact hmul

theorem first_step_failure_le_uniform (m : ℕ) (s : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    let a := s / ((m : ℝ) + 1)
    let c := s / ((m : ℝ) + 2)
    (1 - (a - c)) * (1 - c) * (1 - a)^m ≤ (1 - c)^(m+2) := by
  dsimp only
  let a : ℝ := s / ((m : ℝ) + 1)
  let c : ℝ := s / ((m : ℝ) + 2)
  change (1 - (a - c)) * (1 - c) * (1 - a)^m ≤ (1 - c)^(m+2)
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm1 : 0 < (m : ℝ) + 1 := by linarith
  have hm2 : 0 < (m : ℝ) + 2 := by linarith
  have ha : a ≤ 1 := (div_le_one hm1).mpr (by linarith)
  have hc : c ≤ 1 := (div_le_one hm2).mpr (by linarith)
  have hc0 : 0 ≤ c := div_nonneg hs hm2.le
  let z : Fin (m+2) → ℝ := Fin.cons (1 - (a - c)) (Fin.cons (1 - c) (fun _ => 1-a))
  have hz : ∀ i, 0 ≤ z i := by
    intro i
    induction i using Fin.cases with
    | zero => change 0 ≤ 1 - (a - c); linarith
    | succ i =>
      induction i using Fin.cases with
      | zero => change 0 ≤ 1 - c; linarith
      | succ i => change 0 ≤ 1 - a; linarith
  have hh := product_le_mean_pow (m+2) (by omega) z hz
  have hprod : (∏ i, z i) = (1 - (a - c)) * (1 - c) * (1 - a)^m := by
    rw [show z = Fin.cons (1 - (a - c)) (Fin.cons (1-c) (fun _ => 1-a)) by rfl]
    simp [Fin.prod_univ_succ, mul_assoc]
  have hmean : (∑ i, z i) / (↑(m+2) : ℝ) = 1 - c := by
    rw [show z = Fin.cons (1 - (a - c)) (Fin.cons (1-c) (fun _ => 1-a)) by rfl]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
    dsimp [a, c]
    field_simp [hm1.ne', hm2.ne']
    ring
  rwa [hprod, hmean] at hh

#print axioms product_le_mean_pow
#print axioms first_step_failure_le_uniform
end ParityBalance

namespace ParityBalance
theorem parity_correction_lt_first_step_floor (n s : ℝ) (q : ℕ)
    (hn : 2 ≤ n) (hs : 0 < s) (hs1 : s ≤ 1) (hq : 2 ≤ q) :
    (s / n) ^ (q + 2) < s ^ 2 / (n ^ 2 * (n - 1) ^ 2) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hp : 0 < s / n := div_pos hs hn0
  have hp1 : s / n ≤ 1 := (div_le_one hn0).mpr (by linarith)
  have hhalf : s / n < 1 / (n - 1) := by
    have h₁ := div_le_div_of_nonneg_right hs1 hn0.le
    have h₂ : 1 / n < 1 / (n - 1) := by
      apply one_div_lt_one_div_of_lt hn1
      linarith
    exact lt_of_le_of_lt h₁ h₂
  have hpow : (s / n) ^ q < (1 / (n - 1)) ^ 2 := by
    apply lt_of_le_of_lt (pow_le_pow_of_le_one hp.le hp1 hq)
    nlinarith [mul_pos (sub_pos.mpr hhalf) (show 0 < 1 / (n - 1) + s / n by positivity)]
  calc
    (s / n) ^ (q + 2) = (s / n)^q * (s / n)^2 := pow_add _ _ _
    _ < (1 / (n - 1))^2 * (s / n)^2 := mul_lt_mul_of_pos_right hpow (pow_pos hp 2)
    _ = _ := by
      field_simp [ne_of_gt hn0, ne_of_gt hn1]
      ring

#print axioms parity_correction_lt_first_step_floor
end ParityBalance

namespace ParityBalance
theorem capped_pair_balance (a b c : ℝ) (ha : c < a) (hb : b < c) :
    let d := min (a - c) (c - b)
    (a - d = c ∨ b + d = c) ∧
    (a - d) + (b + d) = a + b ∧
    (a - d) * (b + d) - a * b = (a - c) * (c - b) ∧
    a * b < (a - d) * (b + d) := by
  have hp : 0 < (a - c) * (c - b) :=
    mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  dsimp only
  rcases le_total (a - c) (c - b) with h | h
  · rw [min_eq_left h]
    refine ⟨Or.inl (by ring), by ring, by ring, ?_⟩
    nlinarith
  · rw [min_eq_right h]
    refine ⟨Or.inr (by ring), by ring, by ring, ?_⟩
    nlinarith

theorem strict_parity_pair_balance (a b c A B : ℝ) (ha : c < a) (hb : b < c)
    (hcoeff : B < A) :
    let d := min (a - c) (c - b)
    1 - A * (1 - (a - d)) * (1 - (b + d)) + B * (a - d) * (b + d) <
    1 - A * (1 - a) * (1 - b) + B * a * b := by
  dsimp only
  have h := mul_pos (sub_pos.mpr hcoeff)
    (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb))
  rcases le_total (a - c) (c - b) with hmin | hmin
  · rw [min_eq_left hmin]
    nlinarith
  · rw [min_eq_right hmin]
    nlinarith

theorem first_step_failure_gain (n : ℕ) (s : ℝ) (hn : 2 ≤ n) :
    let a := s / ((n : ℝ) - 1)
    let c := s / (n : ℝ)
    (1 - a) ^ (n - 2) * ((1 - (a - c)) * (1 - c) - (1 - a)) =
      (s ^ 2 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) * (1 - a) ^ (n - 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  dsimp only
  field_simp
  ring

theorem failure_product_floor (m : ℕ) (s : ℝ) (hs : s ≤ 1) :
    1 / ((m : ℝ) + 1) ≤ (1 - s / ((m : ℝ) + 1)) ^ m := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hp : 0 < (m : ℝ) + 1 := by linarith
  have hsdiv : s / ((m : ℝ) + 1) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have ha : -2 ≤ -(s / ((m : ℝ) + 1)) := by linarith
  have h := one_add_mul_le_pow ha m
  rw [← sub_eq_add_neg] at h
  calc
    1 / ((m : ℝ) + 1) ≤ (((m : ℝ) + 1) - m * s) / ((m : ℝ) + 1) := by
      apply div_le_div_of_nonneg_right _ hp.le
      have hmul := mul_nonneg (show 0 ≤ 1 - s by linarith) hm
      nlinarith
    _ = 1 + (m : ℝ) * -(s / ((m : ℝ) + 1)) := by
      field_simp [ne_of_gt hp]
      ring
    _ ≤ _ := h

#print axioms failure_product_floor
#print axioms capped_pair_balance
#print axioms strict_parity_pair_balance
#print axioms first_step_failure_gain
end ParityBalance


namespace ParityBalance
theorem parity_correction_lt_uniform_failure_delta (m q : ℕ) (s : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hq : 2 ≤ q) :
    let a := s / ((m : ℝ) + 1)
    let c := s / ((m : ℝ) + 2)
    c^(q+2) < (1 - c)^(m+2) - (1 - a)^(m+1) := by
  dsimp only
  let a : ℝ := s / ((m : ℝ) + 1)
  let c : ℝ := s / ((m : ℝ) + 2)
  let N : ℝ := (m : ℝ) + 2
  change c^(q+2) < (1 - c)^(m+2) - (1 - a)^(m+1)
  have hN : 2 ≤ N := by dsimp [N]; linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hN1 : N - 1 = (m : ℝ) + 1 := by dsimp [N]; ring
  have hf : 1 / (N - 1) ≤ (1 - a)^m := by
    rw [hN1]
    exact failure_product_floor m s hs1
  have hu := first_step_failure_le_uniform m s hs.le hs1
  change (1-(a-c)) * (1-c) * (1-a)^m ≤ (1-c)^(m+2) at hu
  have hg := first_step_failure_gain (m+2) s (by omega)
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.add_sub_cancel] at hg
  have hrewrite : (m : ℝ) + 2 - 1 = (m : ℝ) + 1 := by ring
  rw [hrewrite] at hg
  have hg' : (1-a)^m * ((1-(a-c))*(1-c) - (1-a)) =
    (s^2 / (N^2 * (N-1))) * (1-a)^m := by
    simpa [a, c, N, hrewrite] using hg
  have hg0 : 0 ≤ s^2 / (N^2 * (N-1)) := by
    apply div_nonneg (sq_nonneg s)
    exact mul_nonneg (sq_nonneg N) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hf hg0
  calc
    c^(q+2) < s^2 / (N^2 * (N-1)^2) :=
      parity_correction_lt_first_step_floor N s q hN hs hs1 hq
    _ = (s^2 / (N^2 * (N-1))) * (1 / (N-1)) := by
      field_simp [show N ≠ 0 by linarith, show N - 1 ≠ 0 by linarith]
      ring
    _ ≤ (s^2 / (N^2 * (N-1))) * (1-a)^m := hmul
    _ = (1-(a-c)) * (1-c) * (1-a)^m - (1-a)^(m+1) := by
      rw [← hg', pow_succ]; ring
    _ ≤ (1-c)^(m+2) - (1-a)^(m+1) := sub_le_sub_right hu _

#print axioms parity_correction_lt_uniform_failure_delta
end ParityBalance

namespace ParityBalance
theorem normalize_failure_geom (k : ℕ) (hk : 0 < k) (v : ℝ) (hv : 0 < v) :
    (1 - (1 - v / k)^k)/v =
      (∑ i ∈ Finset.range k, (1 - v / k)^i) / k := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h := geom_sum_mul_neg (1 - v / (k : ℝ)) k
  rw [show 1 - (1 - v / (k : ℝ)) = v / k by ring] at h
  rw [← h]
  field_simp [hk0, hv.ne']
  ring

theorem normalized_uniform_hit_antitone (k : ℕ) (hk : 0 < k)
    (v s : ℝ) (hv : 0 < v) (hvs : v ≤ s) (hs : s ≤ 1) :
    (1 - (1 - s / k)^k)/s ≤ (1 - (1 - v / k)^k)/v := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [normalize_failure_geom k hk s (lt_of_lt_of_le hv hvs),
    normalize_failure_geom k hk v hv]
  apply div_le_div_of_nonneg_right _ hk0.le
  apply Finset.sum_le_sum
  intro i _
  have h0 : 0 ≤ 1 - s / (k : ℝ) :=
    sub_nonneg.mpr ((div_le_one hk0).mpr (le_trans hs hk1))
  have hmon := div_le_div_of_nonneg_right hvs hk0.le
  exact pow_le_pow_left₀ h0 (by linarith) i

theorem padded_hit_ge_uniform (k : ℕ) (hk : 0 < k) (x : Fin k → ℝ) (s : ℝ)
    (hx : ∀ i, x i ≤ 1) (hv : 0 < ∑ i, x i) (hvs : (∑ i, x i) ≤ s) (hs : s ≤ 1) :
    (1 - (1 - s / k)^k)/s ≤ (1 - ∏ i, (1 - x i))/(∑ i, x i) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hmean : (∑ i : Fin k, (1 - x i)) / k =
      1 - (∑ i, x i)/k := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hk0]
  have h := product_le_mean_pow k hk (fun i => 1 - x i) (fun i => sub_nonneg.mpr (hx i))
  rw [hmean] at h
  exact (normalized_uniform_hit_antitone k hk (∑ i, x i) s hv hvs hs).trans
    (div_le_div_of_nonneg_right (by linarith) hv.le)

theorem full_uniform_hit_lt_padded (m q : ℕ) (s : ℝ) (x : Fin (m+1) → ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hq : 2 ≤ q)
    (hx : ∀ i, x i ≤ 1) (hv : 0 < ∑ i, x i) (hvs : (∑ i, x i) ≤ s) :
    (1 - (1 - s / ((m : ℝ) + 2))^(m+2) + (s / ((m : ℝ) + 2))^(q+2))/s <
      (1 - ∏ i, (1 - x i))/(∑ i, x i) := by
  apply lt_of_lt_of_le _ (padded_hit_ge_uniform (m+1) (by omega) x s hx hv hvs hs1)
  apply (div_lt_div_iff_of_pos_right hs).mpr
  have hsep := parity_correction_lt_uniform_failure_delta m q s hs hs1 hq
  dsimp only at hsep
  push_cast
  linarith

#print axioms full_uniform_hit_lt_padded
#print axioms normalized_uniform_hit_antitone
#print axioms padded_hit_ge_uniform
end ParityBalance

namespace ParityBalance
theorem full_uniform_hit_lt_proper (m q : ℕ) (s : ℝ) (x : Fin (m+2) → ℝ)
    (A : Finset (Fin (m+2))) (hA : A ≠ Finset.univ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hq : 2 ≤ q)
    (hx0 : ∀ i, 0 ≤ x i) (hx : ∀ i, x i ≤ 1) (hxt : (∑ i, x i) = s)
    (hv : 0 < ∑ i ∈ A, x i) :
    (1 - (1 - s / ((m : ℝ) + 2))^(m+2) + (s / ((m : ℝ) + 2))^(q+2))/s <
      (1 - ∏ i ∈ A, (1 - x i))/(∑ i ∈ A, x i) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, j ∉ A := by
    by_contra! h
    exact hA (Finset.eq_univ_of_forall h)
  let z (i : Fin (m+2)) := if i ∈ A then x i else 0
  let y (i : Fin (m+1)) := z (j.succAbove i)
  have hAz : (Finset.univ.filter (fun i => i ∈ A)) = A := by ext i; simp
  have hzj : z j = 0 := by simp [z, hj]
  have hsum : (∑ i, y i) = ∑ i ∈ A, x i := by
    have h₁ := Fin.sum_univ_succAbove z j
    change (∑ i, z i) = z j + ∑ i, y i at h₁
    rw [hzj, zero_add] at h₁
    rw [← h₁]
    simp only [z, ← Finset.sum_filter, hAz]
  have hprod : (∏ i, (1 - y i)) = ∏ i ∈ A, (1 - x i) := by
    have h₁ := Fin.prod_univ_succAbove (fun i => 1 - z i) j
    change (∏ i, (1 - z i)) = (1 - z j) * ∏ i, (1 - y i) at h₁
    rw [hzj, sub_zero, one_mul] at h₁
    rw [← h₁]
    have h₂ : ∀ i, 1 - z i = if i ∈ A then 1 - x i else 1 := by
      intro i; by_cases h : i ∈ A <;> simp [z, h]
    simp only [h₂, ← Finset.prod_filter, hAz]
  have hy : ∀ i, y i ≤ 1 := by
    intro i
    dsimp [y, z]
    split
    · exact hx _
    · norm_num
  have hv' : 0 < ∑ i, y i := by rwa [hsum]
  have hys : (∑ i, y i) ≤ s := by
    rw [hsum, ← hxt]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun i _ _ => hx0 i)
  simpa only [hsum, hprod] using full_uniform_hit_lt_padded m q s y hs hs1 hq hy hv' hys

#print axioms full_uniform_hit_lt_proper
end ParityBalance
open scoped BigOperators
namespace ParityBalance
theorem pair_sum_lt_one {I : Type*} [DecidableEq I] {x : I → ℝ} {A : Finset I}
    (hx : ∀ i, 0 ≤ x i) (hA : (∑ i ∈ A, x i) < 1)
    {i j : I} (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) : x i + x j < 1 := by
  have hsub : ({i,j} : Finset I) ⊆ A := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact hi
    · simpa using (Finset.mem_singleton.mp hk') ▸ hj
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hx k)
  have hij : i ∉ ({j} : Finset I) := by simpa only [Finset.mem_singleton] using hne
  simpa only [Finset.sum_insert hij, Finset.sum_singleton] using h.trans_lt hA

theorem strict_success_prod_lt_failure {I : Type*} [DecidableEq I]
    {x : I → ℝ} {A : Finset I} (hx : ∀ i, 0 ≤ x i)
    (hA : 2 ≤ A.card) (hs : (∑ i ∈ A, x i) < 1) :
    (∏ i ∈ A, x i) < ∏ i ∈ A, (1 - x i) := by
  obtain ⟨i, hi, himax⟩ := A.exists_max_image x (Finset.card_pos.mp (by omega))
  let B := A.erase i
  have hB : B.Nonempty := Finset.card_pos.mp (by
    change 0 < (A.erase i).card
    rw [Finset.card_erase_of_mem hi]; omega)
  obtain ⟨j, hj⟩ := hB
  let C := B.erase j
  have hjA : j ∈ A := Finset.mem_of_mem_erase hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have p : x j * x i < (1 - x j) * (1 - x i) := by
    nlinarith only [pair_sum_lt_one hx hs hjA hi hji]
  have hC : ∀ k ∈ C, x k < 1/2 := by
    intro k hk
    have hkB : k ∈ B := Finset.mem_of_mem_erase hk
    have hkA : k ∈ A := Finset.mem_of_mem_erase hkB
    have hki : k ≠ i := Finset.ne_of_mem_erase hkB
    linarith [pair_sum_lt_one hx hs hkA hi hki, himax k hkA]
  have cc : (∏ k ∈ C, x k) ≤ ∏ k ∈ C, (1 - x k) :=
    Finset.prod_le_prod (fun k _ => hx k) (fun k hk => by linarith [hC k hk])
  have cf : 0 < ∏ k ∈ C, (1 - x k) :=
    Finset.prod_pos (fun k hk => by linarith [hC k hk])
  have pp : (∏ k ∈ A, x k) = (∏ k ∈ C, x k) * (x j * x i) := by
    rw [← Finset.prod_erase_mul A _ hi, ← Finset.prod_erase_mul B _ hj, mul_assoc]
  have pf : (∏ k ∈ A, (1-x k)) = (∏ k ∈ C, (1-x k)) * ((1-x j)*(1-x i)) := by
    rw [← Finset.prod_erase_mul A _ hi, ← Finset.prod_erase_mul B _ hj, mul_assoc]
  rw [pp,pf]
  exact (mul_le_mul_of_nonneg_right cc (mul_nonneg (hx j) (hx i))).trans_lt
    (mul_lt_mul_of_pos_left p cf)

#print axioms strict_success_prod_lt_failure
end ParityBalance

namespace ParityBalance
variable {I : Type*} [Fintype I] [DecidableEq I]
open scoped BigOperators
def gapScore (x : I → ℝ) : ℝ := 1 - (∏ i, (1 - x i)) + ∏ i, x i
noncomputable def offMean (x : I → ℝ) (c : ℝ) : Finset I :=
  Finset.univ.filter (fun i => x i ≠ c)

theorem finite_parity_balance_step (x : I → ℝ) (c : ℝ)
    (hn : 4 ≤ Fintype.card I)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hxt : (∑ i, x i) ≤ 1)
    (i j : I) (hi : c < x i) (hj : x j < c) :
    ∃ y : I → ℝ, (∀ k, 0 ≤ y k ∧ y k ≤ 1) ∧
      (∑ k, y k) = (∑ k, x k) ∧
      (offMean y c).card < (offMean x c).card ∧ gapScore y < gapScore x := by
  have hne : i ≠ j := by intro e; rw [e] at hi; linarith
  let d := min (x i - c) (c - x j)
  let y := Function.update (Function.update x i (x i - d)) j (x j + d)
  let B := (Finset.univ : Finset I).erase i
  let A := B.erase j
  have ui : i ∈ (Finset.univ : Finset I) := Finset.mem_univ _
  have uj : j ∈ B := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hA : 2 ≤ A.card := by
    change 2 ≤ (B.erase j).card
    rw [Finset.card_erase_of_mem uj]
    change 2 ≤ ((Finset.univ : Finset I).erase i).card - 1
    rw [Finset.card_erase_of_mem ui, Finset.card_univ]
    omega
  have yy_i : y i = x i - d := by simp [y, hne]
  have yy_j : y j = x j + d := by simp [y]
  have yy_o : ∀ k ∈ A, y k = x k := by
    intro k hk
    have hkj := Finset.ne_of_mem_erase hk
    have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    simp [y, hki, hkj]
  have hsum (z : I → ℝ) : (∑ k, z k) = (∑ k ∈ A, z k) + z j + z i := by
    rw [Finset.sum_erase_add B _ uj, Finset.sum_erase_add _ _ ui]
  have hprod (z : I → ℝ) : (∏ k, z k) = (∏ k ∈ A, z k) * z j * z i := by
    rw [Finset.prod_erase_mul B _ uj, Finset.prod_erase_mul _ _ ui]
  have hxs : (∑ k ∈ A, x k) < 1 := by
    rw [hsum x] at hxt
    linarith [(hx i).1, (hx j).1]
  have hb := strict_success_prod_lt_failure (fun k => (hx k).1) hA hxs
  have dh : 0 ≤ d := le_min (sub_nonneg.mpr hi.le) (sub_nonneg.mpr hj.le)
  have di : d ≤ x i - c := min_le_left _ _
  have dj : d ≤ c - x j := min_le_right _ _
  have hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1 := by
    intro k
    by_cases eki : k = i
    · rw [eki, yy_i]
      constructor <;> linarith [(hx i).2, (hx j).1]
    by_cases ekj : k = j
    · rw [ekj, yy_j]
      constructor <;> linarith [(hx i).2, (hx j).1]
    · rw [yy_o k (by simp [A, B, eki, ekj])]
      exact hx k
  have hy_sum : (∑ k ∈ A, y k) = ∑ k ∈ A, x k := Finset.sum_congr rfl yy_o
  have hy_prod : (∏ k ∈ A, y k) = ∏ k ∈ A, x k := Finset.prod_congr rfl yy_o
  have hy_fail : (∏ k ∈ A, (1 - y k)) = ∏ k ∈ A, (1 - x k) :=
    Finset.prod_congr rfl (fun k hk => by rw [yy_o k hk])
  have hsub : offMean y c ⊆ offMean x c := by
    intro k hk
    simp only [offMean, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_cases eki : k = i
    · simpa [eki] using hi.ne'
    by_cases ekj : k = j
    · simpa [ekj] using hj.ne
    rwa [← yy_o k (by simp [A, B, eki, ekj])]
  have hss : offMean y c ⊂ offMean x c := by
    apply Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro e
    have heq := (capped_pair_balance (x i) (x j) c hi hj).1
    rcases heq with hh | hh
    · have ho : i ∈ offMean x c := by simp [offMean, hi.ne']
      rw [← e] at ho
      have hh' : y i = c := yy_i.trans hh
      simp [offMean, hh'] at ho
    · have ho : j ∈ offMean x c := by simp [offMean, hj.ne]
      rw [← e] at ho
      have hh' : y j = c := yy_j.trans hh
      simp [offMean, hh'] at ho
  refine ⟨y, hy, ?_, Finset.card_lt_card hss, ?_⟩
  · rw [hsum y, hsum x, hy_sum, yy_i, yy_j]
    ring
  · unfold gapScore
    rw [hprod y, hprod x, hprod (fun k => 1 - y k),
      hprod (fun k => 1 - x k), hy_prod, hy_fail, yy_i, yy_j]
    have hstrict := strict_parity_pair_balance (x i) (x j) c
      (∏ k ∈ A, (1 - x k)) (∏ k ∈ A, x k) hi hj hb
    change 1 - _ * (1 - (x i - d)) * (1 - (x j + d)) +
      _ * (x i - d) * (x j + d) < 1 - _ * (1 - x i) * (1 - x j) + _ * x i * x j at hstrict
    convert hstrict using 1 <;> ring
#print axioms finite_parity_balance_step
end ParityBalance

namespace ParityBalance
variable {I : Type*} [Fintype I] [DecidableEq I]
open scoped BigOperators
omit [DecidableEq I] in
theorem straddle_mean (x : I → ℝ) (c : ℝ)
    (hmean : (∑ i, x i) = (Fintype.card I : ℝ) * c)
    (hnon : ¬ ∀ i, x i = c) :
    (∃ i, c < x i) ∧ (∃ j, x j < c) := by
  obtain ⟨k, hk⟩ := not_forall.mp hnon
  constructor
  · by_contra! hn
    have hl : (∑ i, x i) < ∑ _i : I, c := Finset.sum_lt_sum
      (fun j _ => hn j) ⟨k, Finset.mem_univ _, lt_of_le_of_ne (hn k) hk⟩
    simp [hmean] at hl
  · by_contra! hn
    have hl : (∑ _i : I, c) < ∑ i, x i := Finset.sum_lt_sum
      (fun j _ => hn j) ⟨k, Finset.mem_univ _, lt_of_le_of_ne (hn k) (Ne.symm hk)⟩
    simp [hmean] at hl

theorem uniform_unique_parity_score (x : I → ℝ) (c : ℝ)
    (hn : 4 ≤ Fintype.card I) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hs : (∑ i, x i) ≤ 1) (hm : (∑ i, x i) = (Fintype.card I : ℝ) * c) :
    gapScore (fun _ : I => c) ≤ gapScore x ∧
      (gapScore (fun _ : I => c) = gapScore x ↔ ∀ i, x i = c) := by
  classical
  suffices step : ∀ k : ℕ, ∀ z : I → ℝ, (offMean z c).card = k →
      (∀ i, 0 ≤ z i ∧ z i ≤ 1) → (∑ i, z i) ≤ 1 →
      (∑ i, z i) = (Fintype.card I : ℝ) * c →
      gapScore (fun _ : I => c) ≤ gapScore z ∧
        (gapScore (fun _ : I => c) = gapScore z ↔ ∀ i, z i = c) by
    exact step _ x rfl hx hs hm
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z hzcard hz hzs hzm
    by_cases huni : ∀ i, z i = c
    · have heq : z = fun _ => c := funext huni
      simp [heq]
    · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := straddle_mean z c hzm huni
      obtain ⟨y, hy, hsum, hcard, hstrict⟩ := finite_parity_balance_step z c hn hz hzs i j hi hj
      have hymin := ih _ (hcard.trans_le hzcard.le) y rfl hy (hsum ▸ hzs) (hsum ▸ hzm)
      have hlt := hymin.1.trans_lt hstrict
      exact ⟨hlt.le, iff_of_false hlt.ne huni⟩

#print axioms straddle_mean
#print axioms uniform_unique_parity_score
end ParityBalance

namespace ParityBalance
open scoped BigOperators
theorem minimum_parity_score_formula (n : ℕ) (hn : 4 ≤ n)
    (x : Fin n → ℝ) (s : ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hs : s ≤ 1) (ht : (∑ i, x i) = s) :
    1 - (1 - s / n)^n + (s / n)^n ≤ gapScore x ∧
      (1 - (1 - s / n)^n + (s / n)^n = gapScore x ↔ ∀ i, x i = s / n) := by
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hmean : (∑ i, x i) = (Fintype.card (Fin n) : ℝ) * (s / n) := by
    rw [ht, Fintype.card_fin]
    field_simp [hn₀]
  have h := uniform_unique_parity_score x (s / n) (by simpa) hx (ht ▸ hs) hmean
  simpa only [gapScore, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

theorem minimum_missing_one_hit (m : ℕ) (hm : 4 ≤ m)
    (x : Fin (m+1) → ℝ) (k : Fin (m+1)) (s : ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (ht : (∑ i, x i) = s) (hs : s ≤ 1)
    (ht1 : x k < 1) :
    let t := x k
    let u := (s-t) / m
    let F := 1 - (∏ i, (1 - x i)) + (1-t) * ∏ j : Fin m, x (k.succAbove j)
    t + (1-t) * (1 - (1-u)^m + u^m) ≤ F ∧
      (t + (1-t) * (1 - (1-u)^m + u^m) = F ↔
        ∀ j : Fin m, x (k.succAbove j) = u) := by
  dsimp only
  let y (j : Fin m) := x (k.succAbove j)
  have hsum : (∑ j, y j) = s-x k := by
    have h := Fin.sum_univ_succAbove x k
    rw [ht] at h
    change s = x k + ∑ j, y j at h
    linarith
  have h := minimum_parity_score_formula m hm y (s - x k) (fun j => hx _)
    (by linarith [(hx k).1]) hsum
  have hform : 1 - (∏ i, (1 - x i)) + (1-x k) * ∏ j : Fin m, x (k.succAbove j) =
      x k + (1-x k)*gapScore y := by
    have hprod := Fin.prod_univ_succAbove (fun i => 1 - x i) k
    change (∏ i, (1 - x i)) = (1 - x k) * ∏ j, (1 - y j) at hprod
    rw [hprod]
    unfold gapScore
    change 1 - (1 - x k) * (∏ j, (1-y j)) + (1-x k) * (∏ j, y j) = _
    ring
  rw [hform]
  have h0 : 0 < 1-x k := sub_pos.mpr ht1
  refine ⟨add_le_add_left (mul_le_mul_of_nonneg_left h.1 h0.le) _, ?_⟩
  rw [← h.2, add_right_inj]
  exact ⟨mul_left_cancel₀ h0.ne', congrArg _⟩

#print axioms minimum_parity_score_formula
#print axioms minimum_missing_one_hit
end ParityBalance


namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (productLaw weight expect total Admissible HasMarginals)
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
def retentionHolds (x : I → ℝ) (r : ℝ) : Prop :=
    ∀ (f : Bundle I → ℝ) (p : Law I), Admissible f → HasMarginals p x →
      ∃ q, IsAlmostIndependent x q ∧ r*expect p f≤expect q f

theorem even_retention_holds_iff (x : I → ℝ) (hx : ∀ i,0≤x i ∧ x i≤1)
    (hc : 1 < Fintype.card I) (he : Even (Fintype.card I))
    (hs₀ : 0 < total x) (hs₁ : total x≤1) (r : ℝ) :
    retentionHolds x r ↔ r * total x ≤ ParityBalance.gapScore x := by
  obtain ⟨T,hT,hmin,H⟩ := sharp_retention_union_only x hx hc hs₀ hs₁
  obtain ⟨hP,hQ⟩ := even_atom_min_allOn x hx hs₁ he
  have heq := le_antisymm (hmin allOn hP) (hQ T hT)
  have hn : productLaw x (noneOn : Bundle I) = ∏ i, (1-x i) := by
    simp [productLaw,noneOn,weight]
  have hA : productLaw x (allOn : Bundle I) = ∏ i, x i := by
    simp [productLaw,allOn,weight]
  unfold retentionHolds
  simpa only [heq,hn,hA,ParityBalance.gapScore] using H r

theorem sharp_even_fixed_total (n : ℕ) (hn : 4 ≤ n) (he : Even n)
    (s : ℝ) (hs₀ : 0<s) (hs₁ : s≤1) (r : ℝ) :
    (∀ x : Fin n → ℝ, (∀ i,0≤x i ∧ x i≤1) → total x=s → retentionHolds x r) ↔
    r*s ≤ 1-(1-s/n)^n+(s/n)^n := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hcard : 1 < Fintype.card (Fin n) := by simpa using (show 1<n by omega)
  have he' : Even (Fintype.card (Fin n)) := by simpa using he
  constructor
  · intro h
    let x : Fin n → ℝ := fun _ => s/n
    have hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := fun _ =>
      ⟨div_nonneg hs₀.le hn0.le, (div_le_one hn0).mpr (hs₁.trans hn1)⟩
    have ht : total x = s := by
      simp [total,x]
      field_simp [hn0.ne']
    have hxR := h x hx ht
    have hr := (even_retention_holds_iff x hx hcard he' (ht ▸ hs₀) (ht ▸ hs₁) r).mp hxR
    simpa only [ht,ParityBalance.gapScore,x,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hr
  · intro h x hx ht
    apply (even_retention_holds_iff x hx hcard he' (ht ▸ hs₀) (ht ▸ hs₁) r).mpr
    have h' := (ParityBalance.minimum_parity_score_formula n hn x s hx hs₁ ht).1
    rw [ht]
    exact h.trans h'

end
#print axioms even_retention_holds_iff
#print axioms sharp_even_fixed_total
end MathProofs.CorrelationGapAlmostIndependent

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (productLaw weight expect total Admissible HasMarginals)
noncomputable section

theorem product_succAbove (m : ℕ) (k : Fin (m+1)) (x : Fin (m+1) → ℝ) :
    (∏ j : Fin m, x (k.succAbove j)) = ∏ j ∈ Finset.univ.erase k, x j := by
  apply Finset.prod_bij (fun j _ => k.succAbove j)
  · intro j _
    exact Finset.mem_erase.mpr ⟨k.succAbove_ne j,Finset.mem_univ _⟩
  · intro a _ b _ h
    exact Fin.succAbove_right_injective h
  · intro j hj
    obtain ⟨i,h⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
    exact ⟨i,Finset.mem_univ _,h⟩
  · simp

theorem odd_retention_holds_iff (m : ℕ) (x : Fin (m+1) → ℝ)
    (hx : ∀ i,0≤x i ∧ x i≤1) (hm : 0<m) (ho : Odd (m+1))
    (hs₀ : 0 < total x) (hs₁ : total x≤1)
    (k : Fin (m+1)) (hk : ∀ i,x i≤x k) (r : ℝ) :
    retentionHolds x r ↔ r * total x ≤
      1 - (∏ i, (1-x i)) + (1-x k)*(∏ j : Fin m, x (k.succAbove j)) := by
  have hc : 1 < Fintype.card (Fin (m+1)) := by simpa using (show 1<m+1 by omega)
  obtain ⟨T,hT,hmin,H⟩ := sharp_retention_union_only x hx hc hs₀ hs₁
  have hp : Odd (Fintype.card (Fin (m+1))) := by simpa
  obtain ⟨hP,hQ,hZ⟩ := odd_atom_min_largest_missing x hx hs₁ hp k hk
  have heq := le_antisymm (hmin _ hP) (hQ T hT)
  have hn : productLaw x (noneOn : Bundle (Fin (m+1))) = ∏ i, (1-x i) := by
    simp [productLaw,noneOn,weight]
  unfold retentionHolds
  simpa only [heq,hn,hZ,product_succAbove] using H r

end
#print axioms odd_retention_holds_iff
end MathProofs.CorrelationGapAlmostIndependent

namespace ParityBalance
noncomputable def oddHit (m : ℕ) (s t : ℝ) : ℝ :=
  let u := (s-t)/m
  t+(1-t)*(1-(1-u)^m+u^m)

noncomputable def oddSlope (m : ℕ) (s t : ℝ) : ℝ :=
  let u := (s-t)/m
  (t-u)*(1-u)^(m-1)-(1-t+u)*u^(m-1)

theorem hasDerivAt_oddHit (m : ℕ) (hm : 0 < m) (s t : ℝ) :
    HasDerivAt (oddHit m s) (oddSlope m s t) t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let M : ℝ := (k+1 : ℕ)
  have M0 : M ≠ 0 := by dsimp [M]; exact_mod_cast Nat.succ_ne_zero k
  let u (t : ℝ) := (s-t)/M
  have du : HasDerivAt u (-1/M) t := by
    simpa [u] using ((hasDerivAt_const t s).sub (hasDerivAt_id t)).div_const M
  have dv : HasDerivAt (fun t => 1-u t) (1/M) t := by
    convert (hasDerivAt_const t (1:ℝ)).sub du using 1
    ring
  have dz := ((hasDerivAt_const t (1:ℝ)).sub (dv.pow (k+1))).add (du.pow (k+1))
  have dh := (hasDerivAt_id t).add (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul dz)
  change HasDerivAt (fun t => t+(1-t)*(1-(1-u t)^(k+1)+(u t)^(k+1))) _ t at dh
  change HasDerivAt (fun t => t+(1-t)*(1-(1-u t)^(k+1)+(u t)^(k+1)))
    ((t-u t)*(1-u t)^k-(1-t+u t)*(u t)^k) t
  convert dh using 1
  simp only [Nat.add_sub_cancel]
  change _ = 1 + ((0-1)*(1-(1-u t)^(k+1)+(u t)^(k+1)) +
    (1-t)*(0-M*(1-u t)^k*(1/M)+M*(u t)^k*(-1/M)))
  rw [pow_succ (1-u t), pow_succ (u t)]
  field_simp [M0]
  ring

#print axioms hasDerivAt_oddHit
end ParityBalance

namespace ParityBalance
theorem oddSlope_strictMono (m : ℕ) (hm : 2 ≤ m) (s : ℝ)
    (hs : s ≤ 1) :
    StrictMonoOn (oddSlope m s) (Set.Icc (s/(m+1)) s) := by
  intro a ha b hb hab
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hm1 : 0 < (m : ℝ)+1 := by linarith
  let u (t : ℝ) := (s-t)/(m : ℝ)
  change s/((m : ℝ)+1) ≤ a ∧ a ≤ s at ha
  change s/((m : ℝ)+1) ≤ b ∧ b ≤ s at hb
  have a0 : 0 ≤ u a := div_nonneg (sub_nonneg.mpr ha.2) hm0.le
  have b0 : 0 ≤ u b := div_nonneg (sub_nonneg.mpr hb.2) hm0.le
  have huba : u b < u a := div_lt_div_of_pos_right (by linarith) hm0
  have hau : u a ≤ a := by
    apply (div_le_iff₀ hm0).mpr
    have hh := (div_le_iff₀ hm1).mp ha.1
    linarith
  have hus : u a < 1 := by
    have hc : 0 ≤ a := a0.trans hau
    exact (div_lt_one hm0).mpr (by linarith)
  have hpow : (1-u a)^(m-1) ≤ (1-u b)^(m-1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hp1 : (a-u a)*(1-u a)^(m-1) < (b-u b)*(1-u b)^(m-1) :=
    (mul_le_mul_of_nonneg_left hpow (by linarith)).trans_lt
      (mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) _))
  have hpow' : (u b)^(m-1) ≤ (u a)^(m-1) := pow_le_pow_left₀ b0 huba.le _
  have hp2 : (1-b+u b)*(u b)^(m-1) ≤ (1-a+u a)*(u a)^(m-1) := by
    apply mul_le_mul _ hpow' (pow_nonneg b0 _) _
    · linarith
    · linarith
  change (a-u a)*(1-u a)^(m-1)-(1-a+u a)*(u a)^(m-1) <
    (b-u b)*(1-u b)^(m-1)-(1-b+u b)*(u b)^(m-1)
  linarith

#print axioms oddSlope_strictMono
end ParityBalance

namespace ParityBalance
theorem odd_slope_signs (m : ℕ) (hm : 2 ≤ m) (s : ℝ) (hs : 0 < s) :
    oddSlope m s (s/(m+1)) < 0 ∧ 0 < oddSlope m s s := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm1 : (m : ℝ)+1 ≠ 0 := by linarith
  have hz : (s - s/((m : ℝ)+1))/(m : ℝ) = s/((m : ℝ)+1) := by
    field_simp [hm0, hm1]
    ring
  constructor
  · unfold oddSlope
    dsimp only
    rw [hz, sub_self, zero_mul, zero_sub]
    apply neg_neg_of_pos
    exact mul_pos (by linarith) (pow_pos (div_pos hs (by linarith)) _)
  · unfold oddSlope
    dsimp only
    rw [sub_self, zero_div, sub_zero, sub_zero, one_pow, mul_one,
      zero_pow (by omega : m-1 ≠ 0), mul_zero, sub_zero]
    exact hs

theorem oddHit_has_unique_interior_minimum (m : ℕ) (hm : 2 ≤ m) (s : ℝ)
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    ∃ t ∈ Set.Ioo (s/(m+1)) s, oddSlope m s t = 0 ∧
      ∀ r ∈ Set.Icc (s/(m+1)) s, r ≠ t → oddHit m s t < oddHit m s r := by
  let a := s/((m : ℝ)+1)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have has : a < s := by
    dsimp [a]
    apply (div_lt_iff₀ (by linarith)).mpr
    nlinarith [mul_pos hs₀ (show (0:ℝ) < m by linarith)]
  have hc : Continuous (oddSlope m s) := by unfold oddSlope; fun_prop
  have ⟨hneg,hpos⟩ := odd_slope_signs m hm s hs₀
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc has.le hc.continuousOn ⟨hneg.le,hpos.le⟩
  have ht' : t ∈ Set.Ioo a s := by
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · intro e
      change a = t at e
      change oddSlope m s a < 0 at hneg
      rw [e,hz] at hneg
      exact lt_irrefl 0 hneg
    · intro e
      rw [e] at hz
      rw [hz] at hpos
      exact lt_irrefl 0 hpos
  refine ⟨t,ht',hz,?_⟩
  have hmono := oddSlope_strictMono m hm s hs₁
  have hder := hasDerivAt_oddHit m (by omega) s
  have hcont : Continuous (oddHit m s) := continuous_iff_continuousAt.mpr fun z => (hder z).continuousAt
  have hleft : StrictAntiOn (oddHit m s) (Set.Icc a t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a t) hcont.continuousOn
    intro z hzi
    rw [interior_Icc] at hzi
    rw [(hder z).deriv, ← hz]
    exact hmono ⟨hzi.1.le, hzi.2.le.trans ht.2⟩ ht hzi.2
  have hright : StrictMonoOn (oddHit m s) (Set.Icc t s) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc t s) hcont.continuousOn
    intro z hzi
    rw [interior_Icc] at hzi
    rw [(hder z).deriv, ← hz]
    exact hmono ht ⟨ht.1.trans hzi.1.le,hzi.2.le⟩ hzi.1
  intro r hr hrt
  rcases lt_or_gt_of_ne hrt with hl | hh
  · exact hleft ⟨hr.1,hl.le⟩ ⟨ht.1,le_rfl⟩ hl
  · exact hright ⟨le_rfl,ht.2⟩ ⟨hh.le,hr.2⟩ hh

#print axioms odd_slope_signs
#print axioms oddHit_has_unique_interior_minimum
end ParityBalance

namespace ParityBalance
open scoped BigOperators
theorem symmetric_pow_pair_antitone (a b : ℝ) (k : ℕ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    (1-b)^k + b^k ≤ (1-a)^k + a^k := by
  have h1 := geom_sum₂_mul (1-a) (1-b) k
  have h2 := geom_sum₂_mul b a k
  rw [show 1-a-(1-b)=b-a by ring] at h1
  have hsum :
      (∑ i ∈ Finset.range k, b^i*a^(k-1-i)) ≤
        ∑ i ∈ Finset.range k, (1-a)^i*(1-b)^(k-1-i) := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul
    · exact pow_le_pow_left₀ (ha.trans hab) (by linarith) _
    · exact pow_le_pow_left₀ ha (by linarith) _
    · exact pow_nonneg ha _
    · exact pow_nonneg (by linarith) _
  have hh := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hab)
  rw [h1,h2] at hh
  linarith

noncomputable def parityUniform (m : ℕ) (v : ℝ) : ℝ :=
  1-(1-v/m)^m+(v/m)^m

theorem parityUniform_ratio_formula (k : ℕ) (v : ℝ) (hv : 0 < v) :
    parityUniform (k+1) v / v =
      let a := v / ((k : ℝ)+1)
      ((∑ i ∈ Finset.range k, (1-a)^i) + ((1-a)^k+a^k)) / ((k : ℝ)+1) := by
  have hk : (k : ℝ)+1 ≠ 0 := by positivity
  unfold parityUniform
  simp only [Nat.cast_add,Nat.cast_one]
  let a := v / ((k : ℝ)+1)
  have h := geom_sum_mul_neg (1-a) (k+1)
  rw [show 1-(1-a)=a by ring] at h
  rw [Finset.sum_range_succ] at h
  change (1-(1-a)^(k+1)+a^(k+1))/v = _
  rw [← h, pow_succ a]
  have ha : a / v = 1/((k : ℝ)+1) := by
    dsimp [a]
    field_simp [hk, hv.ne']
    ring
  change (((∑ i ∈ Finset.range k, (1-a)^i)+(1-a)^k)*a+a^k*a)/v = _
  rw [← add_mul, mul_div_assoc, ha]
  ring

theorem parityUniform_ratio_antitone (m : ℕ) (hm : 2 ≤ m)
    (v s : ℝ) (hv : 0 < v) (hvs : v ≤ s) (hs : s ≤ 1) :
    parityUniform m s / s ≤ parityUniform m v / v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hmR : (2 : ℝ) ≤ (k : ℝ)+1 := by exact_mod_cast hm
  have hM : 0 < (k : ℝ)+1 := by linarith
  let a := v/((k : ℝ)+1)
  let b := s/((k : ℝ)+1)
  have ha : 0 ≤ a := div_nonneg hv.le hM.le
  have hab : a ≤ b := div_le_div_of_nonneg_right hvs hM.le
  have hb : b ≤ 1/2 := (div_le_iff₀ hM).mpr (by linarith)
  rw [parityUniform_ratio_formula k s (hv.trans_le hvs),parityUniform_ratio_formula k v hv]
  apply div_le_div_of_nonneg_right _ hM.le
  apply add_le_add _ (symmetric_pow_pair_antitone a b k ha hab hb)
  apply Finset.sum_le_sum
  intro i _
  exact pow_le_pow_left₀ (by linarith) (by linarith) i

#print axioms symmetric_pow_pair_antitone
#print axioms parityUniform_ratio_antitone
end ParityBalance

namespace ParityBalance
theorem parityUniform_nonnegative (m : ℕ) (hm : 2 ≤ m) (s : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ parityUniform m s := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hu : 0 ≤ s / (m : ℝ) := div_nonneg hs hm0.le
  have hu1 : s / (m : ℝ) ≤ 1 := (div_le_one hm0).mpr (by linarith)
  have hp : (1 - s/(m : ℝ))^m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  unfold parityUniform
  linarith [pow_nonneg hu m]

theorem oddHit_ratio_along_ray (m : ℕ) (hm : 2 ≤ m) (α v s : ℝ)
    (ha₀ : 0 ≤ α) (ha₁ : α ≤ 1) (hv : 0 < v) (hvs : v ≤ s) (hs : s ≤ 1) :
    oddHit m s (α*s)/s ≤ oddHit m v (α*v)/v := by
  have hs0 := hv.trans_le hvs
  have hf (w : ℝ) (hw : 0 < w) :
      oddHit m w (α*w)/w =
        α+(1-α*w)*(parityUniform m ((1-α)*w)/w) := by
    unfold oddHit parityUniform
    dsimp only
    rw [show w-α*w=(1-α)*w by ring]
    field_simp [hw.ne']
    ring
  rw [hf s hs0, hf v hv]
  apply add_le_add_left
  by_cases ha : α = 1
  · simp [ha,parityUniform,show m ≠ 0 by omega]
  have haLt : α < 1 := lt_of_le_of_ne ha₁ ha
  have hα : 0 < 1-α := sub_pos.mpr haLt
  let a := (1-α)*v
  let b := (1-α)*s
  have ha0 : 0 < a := mul_pos hα hv
  have hb0 : 0 < b := mul_pos hα hs0
  have hab : a ≤ b := mul_le_mul_of_nonneg_left hvs hα.le
  have hb1 : b ≤ 1 := by
    change (1-α)*s ≤ 1
    nlinarith [mul_nonneg ha₀ hs0.le]
  have hscale (w : ℝ) (hw : 0 < w) :
      parityUniform m ((1-α)*w)/w =
        (1-α)*(parityUniform m ((1-α)*w)/((1-α)*w)) := by
    field_simp [hw.ne', hα.ne']
    ring
  rw [hscale s hs0, hscale v hv]
  have hp := parityUniform_ratio_antitone m hm a b ha0 hab hb1
  change (1 - α*s)*((1-α)*(parityUniform m b/b)) ≤
    (1 - α*v)*((1-α)*(parityUniform m a/a))
  apply mul_le_mul
  · nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr hvs)]
  · exact mul_le_mul_of_nonneg_left hp hα.le
  · exact mul_nonneg hα.le (div_nonneg (parityUniform_nonnegative m hm b hb0.le hb1) hb0.le)
  · nlinarith [mul_nonneg ha₀ (show 0 ≤ 1-v by linarith),
      mul_nonneg (show 0 ≤ 1-α by linarith) (show 0 ≤ v by linarith)]

#print axioms parityUniform_nonnegative
#print axioms oddHit_ratio_along_ray
end ParityBalance

namespace ParityBalance
theorem oddHit_global_worst_at_one (m : ℕ) (hm : 2 ≤ m) :
    ∃ t ∈ Set.Ioo ((1:ℝ)/(m+1)) 1, oddSlope m 1 t = 0 ∧
      ∀ (s r : ℝ), 0 < s → s ≤ 1 → r ∈ Set.Icc (s/(m+1)) s →
        oddHit m 1 t ≤ oddHit m s r / s := by
  obtain ⟨t, ht, hzero, hmin⟩ :=
    oddHit_has_unique_interior_minimum m hm 1 (by norm_num) le_rfl
  refine ⟨t, ht, hzero, ?_⟩
  intro s r hs h1 hr
  let a := r/s
  have hM : (0:ℝ) < (m : ℝ)+1 := by positivity
  have hr0 : 0 ≤ r := (div_nonneg hs.le hM.le).trans hr.1
  have ha0 : 0 ≤ a := div_nonneg hr0 hs.le
  have ha1 : a ≤ 1 := (div_le_one hs).mpr hr.2
  have hal : 1/((m : ℝ)+1) ≤ a := by
    have h := div_le_div_of_nonneg_right hr.1 hs.le
    change (s / ((m : ℝ)+1)) / s ≤ a at h
    rwa [show (s/((m : ℝ)+1))/s = 1/((m : ℝ)+1) by
      field_simp [hs.ne',hM.ne']; ring] at h
  have hmin' : oddHit m 1 t ≤ oddHit m 1 a := by
    by_cases e : a=t
    · exact e ▸ le_rfl
    · exact (hmin a ⟨hal,ha1⟩ e).le
  have h := oddHit_ratio_along_ray m hm a s 1 ha0 ha1 hs h1 le_rfl
  rw [mul_one, div_one, show a*s=r by dsimp [a]; exact div_mul_cancel₀ r hs.ne'] at h
  exact hmin'.trans h

#print axioms oddHit_global_worst_at_one
end ParityBalance

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (total)
noncomputable section
theorem sharp_even_low_total (n : ℕ) (hn : 4 ≤ n) (he : Even n) (r : ℝ) :
    (∀ x : Fin n → ℝ, (∀ i,0≤x i ∧ x i≤1) → 0 < total x → total x ≤ 1 →
      retentionHolds x r) ↔ r ≤ ParityBalance.parityUniform n 1 := by
  constructor
  · intro h
    have hr := (sharp_even_fixed_total n hn he 1 (by norm_num) le_rfl r).mp (by
      intro x hx ht
      exact h x hx (ht ▸ (by norm_num : (0:ℝ)<1)) (ht ▸ le_rfl))
    simpa [ParityBalance.parityUniform] using hr
  · intro hr x hx hs₀ hs₁
    apply (sharp_even_fixed_total n hn he (total x) hs₀ hs₁ r).mpr _ x hx rfl
    apply (le_div_iff₀ hs₀).mp
    have h := ParityBalance.parityUniform_ratio_antitone n (by omega)
      (total x) 1 hs₀ hs₁ le_rfl
    simpa only [div_one,ParityBalance.parityUniform] using hr.trans (by simpa only [div_one] using h)
end
#print axioms sharp_even_low_total
end MathProofs.CorrelationGapAlmostIndependent

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (total)
noncomputable section
theorem sharp_odd_fixed_total (m : ℕ) (hm : 4 ≤ m) (ho : Odd (m+1))
    (s : ℝ) (hs₀ : 0<s) (hs₁ : s≤1) :
    ∃ t ∈ Set.Ioo (s/(m+1)) s, ParityBalance.oddSlope m s t = 0 ∧
      ∀ r : ℝ,
        (∀ x : Fin (m+1) → ℝ, (∀ i,0≤x i ∧ x i≤1) → total x=s →
          retentionHolds x r) ↔ r*s≤ParityBalance.oddHit m s t := by
  obtain ⟨t,ht,hzero,hmin⟩ := ParityBalance.oddHit_has_unique_interior_minimum m
    (by omega) s hs₀ hs₁
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0<m by omega)
  have hm1 : 0 < (m : ℝ)+1 := by positivity
  have t0 : 0 ≤ t := (div_nonneg hs₀.le hm1.le).trans ht.1.le
  have t1 : t < 1 := ht.2.trans_le hs₁
  have htI : t ∈ Set.Icc (s/(m+1)) s := ⟨ht.1.le,ht.2.le⟩
  refine ⟨t,ht,hzero,?_⟩
  intro r
  constructor
  · intro h
    let u : ℝ := (s-t)/m
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.2.le) hm0.le
    have hut : u ≤ t := by
      apply (div_le_iff₀ hm0).mpr
      have h₁ := (div_lt_iff₀ hm1).mp ht.1
      linarith
    let x : Fin (m+1) → ℝ := Fin.cons t (fun _ => u)
    have hx : ∀ i, 0≤x i ∧ x i≤1 := by
      intro i
      induction i using Fin.cases with
      | zero => exact ⟨t0,t1.le⟩
      | succ j => exact ⟨hu0,hut.trans t1.le⟩
    have hk : ∀ i, x i ≤ x 0 := by
      intro i
      induction i using Fin.cases with
      | zero => exact le_rfl
      | succ j => exact hut
    have hxt : total x = s := by
      rw [show total x = t + (m : ℝ)*u by
        simp [total,x,Fin.sum_univ_succ,nsmul_eq_mul]]
      dsimp [u]
      field_simp [hm0.ne']
    have hh := (odd_retention_holds_iff m x hx (by omega) ho (hxt ▸ hs₀) (hxt ▸ hs₁) 0 hk r).mp
      (h x hx hxt)
    rw [hxt] at hh
    unfold ParityBalance.oddHit
    dsimp only
    have hp : (∏ i, (1-x i)) = (1-t)*(1-u)^m := by
      simp [x,Fin.prod_univ_succ]
    have hq : (∏ j : Fin m, x ((0 : Fin (m+1)).succAbove j)) = u^m := by
      simp [x]
    rw [hp,hq] at hh
    change r*s ≤ t+(1-t)*(1-(1-u)^m+u^m)
    change r*s ≤ 1-(1-t)*(1-u)^m+(1-t)*u^m at hh
    linarith
  · intro hr x hx hxt
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m+1))) x
      Finset.univ_nonempty
    have hmax (i : Fin (m+1)) := hk i (Finset.mem_univ _)
    have htlo : s/((m : ℝ)+1) ≤ x k := by
      apply (div_le_iff₀ hm1).mpr
      have hh : (∑ i, x i) ≤ ∑ _ : Fin (m+1), x k :=
        Finset.sum_le_sum (fun i _ => hmax i)
      change (∑ i, x i)=s at hxt
      rw [hxt] at hh
      simpa [nsmul_eq_mul,mul_comm] using hh
    have hthi : x k ≤ s := (Finset.single_le_sum (fun i _ => (hx i).1)
      (Finset.mem_univ k)).trans_eq hxt
    have hxt' : total x = s := hxt
    have hslope : ParityBalance.oddHit m s t ≤ ParityBalance.oddHit m s (x k) := by
      by_cases e : x k=t
      · exact e ▸ le_rfl
      · exact (hmin (x k) ⟨htlo,hthi⟩ e).le
    apply (odd_retention_holds_iff m x hx (by omega) ho (hxt' ▸ hs₀) (hxt' ▸ hs₁) k hmax r).mpr
    rw [hxt']
    apply hr.trans (hslope.trans ?_)
    rcases lt_or_eq_of_le (hx k).2 with hlt | heq
    · exact (ParityBalance.minimum_missing_one_hit m hm x k s hx hxt hs₁ hlt).1
    · have hp : (∏ i, (1-x i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [heq])
      simp [hp,heq,ParityBalance.oddHit]
end
#print axioms sharp_odd_fixed_total
end MathProofs.CorrelationGapAlmostIndependent

namespace MathProofs.CorrelationGapAlmostIndependent
open MathProofs.CorrelationGapFinite (total)
noncomputable section
theorem sharp_odd_low_total (m : ℕ) (hm : 4 ≤ m) (ho : Odd (m+1)) :
    ∃ t ∈ Set.Ioo ((1:ℝ)/(m+1)) 1, ParityBalance.oddSlope m 1 t = 0 ∧
      ∀ r : ℝ,
        (∀ x : Fin (m+1) → ℝ, (∀ i,0≤x i ∧ x i≤1) → 0 < total x → total x ≤ 1 →
          retentionHolds x r) ↔ r ≤ ParityBalance.oddHit m 1 t := by
  obtain ⟨t,ht,hz,hall⟩ := ParityBalance.oddHit_global_worst_at_one m (by omega)
  refine ⟨t,ht,hz,?_⟩
  intro r
  constructor
  · intro h
    obtain ⟨t',ht',hz',H⟩ := sharp_odd_fixed_total m hm ho 1 (by norm_num) le_rfl
    have he : t'=t := (ParityBalance.oddSlope_strictMono m (by omega) 1 le_rfl).injOn
      ⟨ht'.1.le,ht'.2.le⟩ ⟨ht.1.le,ht.2.le⟩ (hz'.trans hz.symm)
    have hr := (H r).mp (by
      intro x hx hx1
      exact h x hx (hx1 ▸ (by norm_num : (0:ℝ)<1)) (hx1 ▸ le_rfl))
    simpa [he] using hr
  · intro h x hx hs₀ hs₁
    obtain ⟨t',ht',_,H⟩ := sharp_odd_fixed_total m hm ho (total x) hs₀ hs₁
    apply (H r).mpr _ x hx rfl
    apply (le_div_iff₀ hs₀).mp
    exact h.trans (hall (total x) t' hs₀ hs₁ ⟨ht'.1.le,ht'.2.le⟩)
end
#print axioms sharp_odd_low_total
end MathProofs.CorrelationGapAlmostIndependent

namespace MathProofs.CorrelationGapAlmostIndependent
open scoped BigOperators
open MathProofs.CorrelationGapFinite (total)
noncomputable section
theorem odd_minimizing_vector_iff (m : ℕ) (hm : 4 ≤ m) (s : ℝ)
    (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (t : ℝ) (ht : t ∈ Set.Ioo (s/(m+1)) s)
    (hz : ParityBalance.oddSlope m s t = 0)
    (x : Fin (m+1) → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hxt : total x = s) (k : Fin (m+1)) (hk : ∀ i, x i ≤ x k) :
    (1 - (∏ i, (1-x i)) + (1-x k)*(∏ j : Fin m, x (k.succAbove j)) =
      ParityBalance.oddHit m s t) ↔
      x k = t ∧ ∀ j : Fin m, x (k.succAbove j) = (s-t)/m := by
  obtain ⟨t',ht',hz',hmin⟩ := ParityBalance.oddHit_has_unique_interior_minimum m
    (by omega) s hs₀ hs₁
  have he : t'=t := (ParityBalance.oddSlope_strictMono m (by omega) s hs₁).injOn
    ⟨ht'.1.le,ht'.2.le⟩ ⟨ht.1.le,ht.2.le⟩ (hz'.trans hz.symm)
  subst t'
  have hm1 : 0 < (m : ℝ)+1 := by positivity
  have htlo : s/((m : ℝ)+1) ≤ x k := by
    apply (div_le_iff₀ hm1).mpr
    have hh : (∑ i, x i) ≤ ∑ _ : Fin (m+1), x k :=
      Finset.sum_le_sum (fun i _ => hk i)
    change (∑ i, x i)=s at hxt
    rw [hxt] at hh
    simpa [nsmul_eq_mul,mul_comm] using hh
  have hthi : x k ≤ s := (Finset.single_le_sum (fun i _ => (hx i).1)
    (Finset.mem_univ k)).trans_eq hxt
  let F := 1 - (∏ i, (1-x i)) + (1-x k)*(∏ j : Fin m, x (k.succAbove j))
  change (F = ParityBalance.oddHit m s t) ↔ _
  have hlo : ParityBalance.oddHit m s (x k) ≤ F := by
    rcases lt_or_eq_of_le (hx k).2 with hlt | heq
    · exact (ParityBalance.minimum_missing_one_hit m hm x k s hx hxt hs₁ hlt).1
    · have hp : (∏ i, (1-x i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [heq])
      simp [F,hp,heq,ParityBalance.oddHit]
  constructor
  · intro h
    have key : x k = t := by
      by_contra! hn
      exact ((hmin (x k) ⟨htlo,hthi⟩ hn).trans_le hlo).ne h.symm
    have hlt : x k < 1 := key ▸ (ht.2.trans_le hs₁)
    have e := (ParityBalance.minimum_missing_one_hit m hm x k s hx hxt hs₁ hlt).2
    have hF : ParityBalance.oddHit m s (x k) = F := by rw [key,h]
    exact ⟨key,by simpa [key] using e.mp hF⟩
  · rintro ⟨key, hy⟩
    have hlt : x k < 1 := key ▸ (ht.2.trans_le hs₁)
    have e := (ParityBalance.minimum_missing_one_hit m hm x k s hx hxt hs₁ hlt).2
    have hh : ParityBalance.oddHit m s (x k) = F := e.mpr (by simpa [key] using hy)
    simpa [key] using hh.symm
end
#print axioms odd_minimizing_vector_iff
end MathProofs.CorrelationGapAlmostIndependent
