import Mathlib.Combinatorics.Colex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Competitive equilibrium with disjoint bundle exchanges

Formal verification of "Competitive Equilibrium with Disjoint Bundle Exchanges",
version 2. The definitions model two buyers in the strict demand sense. The main
entry points establish unequal-budget existence with the stated pricing property,
the equal-budget criterion, and both directions of the sharp face-pricing threshold.
-/

open Finset
open scoped BigOperators Topology

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

noncomputable section

namespace MathProofs.DisjointBundleExchange

variable {G J B : Type*} [Fintype G] [DecidableEq G]

abbrev Bundle (G : Type*) := Finset G

def value (w : G → ℝ) (s : Bundle G) : ℝ := ∑ i ∈ s, w i

lemma value_scale (c : ℝ) (w : G → ℝ) (s : Bundle G) :
    value (fun i => c * w i) s = c * value w s := by
  simp [value, Finset.mul_sum]

lemma value_compl (w : G → ℝ) (s : Bundle G) :
    value w sᶜ = value w univ - value w s := by
  classical
  have h : Disjoint s sᶜ := disjoint_compl_right
  have hu : s ∪ sᶜ = univ := Finset.union_compl s
  have he : value w univ = value w s + value w sᶜ := by
    simpa only [value, hu] using Finset.sum_union (f := w) h
  linarith

def CE (b : ℝ) (v₁ v₂ p : G → ℝ) (s : Bundle G) : Prop :=
  (∀ g, 0 ≤ p g) ∧ value p s ≤ b ∧ value p sᶜ ≤ 1 - b ∧
    (∀ t : Bundle G, value v₁ s < value v₁ t → b < value p t) ∧
    (∀ t : Bundle G, value v₂ sᶜ < value v₂ t → 1 - b < value p t)

/-- At the chosen allocation, every strict improvement has strictly higher proxy cost. -/
def BlocksImprovements (v₁ v₂ w : G → ℝ) (s : Bundle G) : Prop :=
  (∀ t : Bundle G, value v₁ s < value v₁ t → value w s < value w t) ∧
    (∀ t : Bundle G, value v₂ sᶜ < value v₂ t → value w sᶜ < value w t)

lemma ce_swap {b : ℝ} {v₁ v₂ p : G → ℝ} {s : Bundle G} (h : CE b v₁ v₂ p s) :
    CE (1 - b) v₂ v₁ p sᶜ := by
  have h' : 1 - (1 - b) = b := by ring
  simpa only [CE, compl_compl, h'] using
    And.intro h.1 (And.intro h.2.2.1 (And.intro h.2.1 (And.intro h.2.2.2.2 h.2.2.2.1)))

theorem scalar_at_level {b : ℝ} {v₁ v₂ w : G → ℝ} {s : Bundle G}
    (hn : ∀ g, 0 ≤ w g) (ht : value w univ = 1) (hs : value w s = b)
    (hc : BlocksImprovements v₁ v₂ w s) : CE b v₁ v₂ w s := by
  have hd : value w sᶜ = 1 - b := by rw [value_compl, ht, hs]
  refine ⟨hn, hs.le, hd.le, ?_, ?_⟩
  · intro t hh
    simpa only [hs] using hc.1 t hh
  · intro t hh
    simpa only [hd] using hc.2 t hh

/-- Lower bracketing allocation in the manuscript's scaling lemma. -/
theorem scalar_below {b : ℝ} {v₁ v₂ w : G → ℝ} {s t : Bundle G}
    (hb : b < 1) (hn : ∀ g, 0 ≤ w g) (ht : value w univ = 1)
    (hs : value w s < b)
    (hbr : ∀ u : Bundle G, value w s < value w u → value w t ≤ value w u)
    (hstrict : b * (1 - value w s) < (1 - b) * value w t)
    (hc : BlocksImprovements v₁ v₂ w s) :
    CE b v₁ v₂ (fun g => ((1 - b) / (1 - value w s)) * w g) s := by
  let q := (1 - b) / (1 - value w s)
  have hsd : 0 < 1 - value w s := by linarith
  have hq : 0 < q := div_pos (by linarith) hsd
  have hqk : q * (1 - value w s) = 1 - b := by
    apply div_mul_cancel₀
    exact ne_of_gt hsd
  refine ⟨fun g => mul_nonneg hq.le (hn g), ?_, ?_, ?_, ?_⟩
  · rw [value_scale]
    change q * value w s ≤ b
    have h : q ≤ 1 := (div_le_one hsd).2 (by linarith)
    linarith
  · rw [value_scale, value_compl, ht]
    exact hqk.le
  · intro u hu
    rw [value_scale]
    change b < q * value w u
    apply lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (hbr u (hc.1 u hu)) hq.le)
    dsimp only [q]
    rw [div_mul_eq_mul_div]
    exact (lt_div_iff₀ hsd).2 hstrict
  · intro u hu
    rw [value_scale]
    change 1 - b < q * value w u
    have h := hc.2 u hu
    rw [value_compl, ht] at h
    rw [← hqk]
    exact mul_lt_mul_of_pos_left h hq

/-- Upper bracketing allocation in the manuscript's scaling lemma. -/
theorem scalar_above {b : ℝ} {v₁ v₂ w : G → ℝ} {s t : Bundle G}
    (hb : 0 < b) (hn : ∀ g, 0 ≤ w g) (ht : value w univ = 1)
    (hbt : b < value w t)
    (hbr : ∀ u : Bundle G, value w u < value w t → value w u ≤ value w s)
    (hstrict : (1 - b) * value w t < b * (1 - value w s))
    (hc : BlocksImprovements v₁ v₂ w t) :
    CE b v₁ v₂ (fun g => (b / value w t) * w g) t := by
  let q := b / value w t
  have htd : 0 < value w t := lt_trans hb hbt
  have hq : 0 < q := div_pos hb htd
  have hqt : q * value w t = b := by
    apply div_mul_cancel₀
    exact ne_of_gt htd
  refine ⟨fun g => mul_nonneg hq.le (hn g), ?_, ?_, ?_, ?_⟩
  · rw [value_scale]
    exact hqt.le
  · rw [value_scale, value_compl, ht]
    change q * (1 - value w t) ≤ 1 - b
    have h : q ≤ 1 := (div_le_one htd).2 hbt.le
    linarith
  · intro u hu
    rw [value_scale]
    change b < q * value w u
    rw [← hqt]
    exact mul_lt_mul_of_pos_left (hc.1 u hu) hq
  · intro u hu
    rw [value_scale]
    change 1 - b < q * value w u
    have h := hc.2 u hu
    rw [value_compl, ht] at h
    have hu' : value w uᶜ < value w t := by
      rw [value_compl, ht]
      linarith
    have hsu := hbr uᶜ hu'
    rw [value_compl, ht] at hsu
    apply lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (show 1 - value w s ≤ value w u by linarith) hq.le)
    dsimp only [q]
    rw [div_mul_eq_mul_div]
    exact (lt_div_iff₀ htd).2 hstrict

/-- At a tying pair of adjacent levels, no nonnegative scalar multiplier of this proxy
can support *any* allocation. This is the price-obstruction argument in Proposition 3. -/
theorem no_scalar_at_bracket_tie
    {b : ℝ} {v₁ v₂ w : G → ℝ} {s t : Bundle G}
    (h₁ : ∀ x y : Bundle G, value w x < value w y → value v₁ x < value v₁ y)
    (h₂ : ∀ x y : Bundle G, value w x < value w y → value v₂ x < value v₂ y)
    (htotal : value w univ = 1) (hst : value w s < value w t)
    (hbr : ∀ u : Bundle G, value w u ≤ value w s ∨ value w t ≤ value w u)
    (htie : b * (1 - value w s) = (1 - b) * value w t)
    (ht : 0 < value w t) (hs : 0 < 1 - value w s) (q : ℝ) (hq : 0 ≤ q) (u : Bundle G) :
    ¬ CE b v₁ v₂ (fun g => q * w g) u := by
  intro heq
  have heq' : b / value w t = (1 - b) / (1 - value w s) := by
    apply (div_eq_div_iff (ne_of_gt ht) (ne_of_gt hs)).2
    exact htie
  rcases hbr u with hleft | hright
  · have h : q * (1 - value w s) ≤ 1 - b := by
      have h1 := heq.2.2.1
      rw [value_scale, value_compl, htotal] at h1
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hq) h1
    have hqt : q ≤ b / value w t := by
      rw [heq']
      exact (le_div_iff₀ hs).2 h
    have hd := heq.2.2.2.1 t (h₁ u t (lt_of_le_of_lt hleft hst))
    rw [value_scale] at hd
    exact (not_lt_of_ge ((le_div_iff₀ ht).1 hqt)) hd
  · have h : q * value w t ≤ b := by
      have h1 := heq.2.1
      rw [value_scale] at h1
      exact le_trans (mul_le_mul_of_nonneg_left hright hq) h1
    have hq' : q ≤ (1 - b) / (1 - value w s) := by
      rw [← heq']
      exact (le_div_iff₀ ht).2 h
    have hlt : value w uᶜ < value w sᶜ := by
      rw [value_compl, value_compl, htotal]
      linarith
    have hd := heq.2.2.2.2 sᶜ (h₂ uᶜ sᶜ hlt)
    rw [value_scale, value_compl, htotal] at hd
    exact (not_lt_of_ge ((le_div_iff₀ hs).1 hq')) hd

/-- Adjacent subset levels exist because the bundle space is finite. -/
theorem exists_brackets {b : ℝ} {w : G → ℝ} (hb : 0 < b) (hb' : b < 1)
    (htotal : value w univ = 1) (hneq : ∀ s : Bundle G, value w s ≠ b) :
    ∃ s t : Bundle G, value w s < b ∧ b < value w t ∧
      ∀ u : Bundle G, value w u ≤ value w s ∨ value w t ≤ value w u := by
  classical
  let low : Finset (Bundle G) := univ.filter (fun u => value w u < b)
  let high : Finset (Bundle G) := univ.filter (fun u => b < value w u)
  have hl : low.Nonempty := ⟨∅, by simpa [low, value] using hb⟩
  have hh : high.Nonempty := ⟨univ, by simpa [high, htotal] using hb'⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image low (value w) hl
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image high (value w) hh
  have hs' : value w s < b := by simpa [low] using hs
  have ht' : b < value w t := by simpa [high] using ht
  refine ⟨s, t, hs', ht', ?_⟩
  intro u
  rcases lt_trichotomy (value w u) b with h | h | h
  · exact Or.inl (hmax u (by simpa [low] using h))
  · exact False.elim (hneq u h)
  · exact Or.inr (hmin u (by simpa [high] using h))

/-- Complete scalar-price criterion for a fixed proxy with canonical representatives. -/
theorem scalar_at_nontying_brackets {b : ℝ} {v₁ v₂ w : G → ℝ} {s t : Bundle G}
    (hb : 0 < b) (hb' : b < 1) (hn : ∀ g, 0 ≤ w g) (htotal : value w univ = 1)
    (hs : value w s < b) (ht : b < value w t)
    (hbr : ∀ u : Bundle G, value w u ≤ value w s ∨ value w t ≤ value w u)
    (h₁ : ∀ x y : Bundle G, value w x < value w y → value v₁ x < value v₁ y)
    (h₂ : ∀ x y : Bundle G, value w x < value w y → value v₂ x < value v₂ y)
    (hc : (∃ u, value w u = value w s ∧ BlocksImprovements v₁ v₂ w u) ∧
          (∃ u, value w u = value w t ∧ BlocksImprovements v₁ v₂ w u)) :
    (∃ q : ℝ, 0 ≤ q ∧ ∃ u, CE b v₁ v₂ (fun g => q * w g) u) ↔
      b * (1 - value w s) ≠ (1 - b) * value w t := by
  constructor
  · rintro ⟨q, hq, u, he⟩ heq
    exact no_scalar_at_bracket_tie h₁ h₂ htotal (lt_trans hs ht) hbr heq
      (lt_trans hb ht) (by linarith) q hq u he
  · intro hne
    rcases lt_or_gt_of_ne hne with hstrict | hstrict
    · obtain ⟨u, hu, hup⟩ := hc.1
      rw [← hu] at hs hstrict
      refine ⟨(1 - b) / (1 - value w u), div_nonneg (by linarith) (by linarith), u, ?_⟩
      refine scalar_below hb' hn htotal hs ?_ hstrict hup
      intro x hx
      rcases hbr x with h | h
      · rw [hu] at hx
        exact (not_lt_of_ge h hx).elim
      · exact h
    · obtain ⟨u, hu, hup⟩ := hc.2
      rw [← hu] at ht hstrict
      refine ⟨b / value w u, div_nonneg hb.le (by linarith), u, ?_⟩
      refine scalar_above hb hn htotal ht ?_ hstrict hup
      intro x hx
      rcases hbr x with h | h
      · exact h
      · rw [hu] at hx
        exact (not_lt_of_ge h hx).elim

lemma value_affine (w d : G → ℝ) (ε : ℝ) (s : Bundle G) :
    value (fun g => w g + ε * d g) s = value w s + ε * value d s := by
  simp [value, Finset.sum_add_distrib, Finset.mul_sum]

lemma value_at_neg (v : G → ℝ) (s : Bundle G) :
    value (fun g => -v g) s = -value v s := by
  simp [value, Finset.sum_neg_distrib]

private lemma cont_value_affine (w d : G → ℝ) (s : Bundle G) :
    Continuous (fun ε : ℝ => value (fun g => w g + ε * d g) s) := by
  simp only [value_affine]
  fun_prop

private def normalize (u : G → ℝ) : G → ℝ := fun g => (1 / value u univ) * u g

private lemma value_normalize (u : G → ℝ) (s : Bundle G) :
    value (normalize u) s = value u s / value u univ := by
  change value (fun g => (1 / value u univ) * u g) s = _
  rw [value_scale, one_div_mul_eq_div]

private lemma total_positive [Nonempty G] {u : G → ℝ} (h : ∀ g, 0 < u g) :
    0 < value u univ := by
  exact Finset.sum_pos (fun g _ => h g) Finset.univ_nonempty

private lemma normalize_pos [Nonempty G] {u : G → ℝ} (h : ∀ g, 0 < u g) :
    ∀ g, 0 < normalize u g := fun g => mul_pos (one_div_pos.mpr (total_positive h)) (h g)

private lemma normalize_total [Nonempty G] {u : G → ℝ} (h : ∀ g, 0 < u g) :
    value (normalize u) univ = 1 := by
  rw [value_normalize, div_self (ne_of_gt (total_positive h))]

private lemma normalize_le_iff [Nonempty G] {u : G → ℝ} (h : ∀ g, 0 < u g)
    (s t : Bundle G) : value (normalize u) s ≤ value (normalize u) t ↔ value u s ≤ value u t := by
  simp only [value_normalize, div_le_div_iff_of_pos_right (total_positive h)]

private lemma normalize_lt_iff [Nonempty G] {u : G → ℝ} (h : ∀ g, 0 < u g)
    (s t : Bundle G) : value (normalize u) s < value (normalize u) t ↔ value u s < value u t := by
  simp only [value_normalize, div_lt_div_iff_of_pos_right (total_positive h)]

private lemma normalize_eq_iff [Nonempty G] {u : G → ℝ} (h : ∀ g, 0 < u g)
    (s t : Bundle G) : value (normalize u) s = value (normalize u) t ↔ value u s = value u t := by
  simp only [le_antisymm_iff, normalize_le_iff h]

/-- Affine perturbations of additive valuations preserve each of the finitely many
strict inequalities for all sufficiently small perturbation parameters. -/
theorem eventually_preserves_comparisons (w d : G → ℝ) :
    ∀ᶠ ε in nhds (0 : ℝ), ∀ s t : Bundle G, value w s < value w t →
      value (fun g => w g + ε * d g) s < value (fun g => w g + ε * d g) t := by
  refine Filter.eventually_all.2 fun s => Filter.eventually_all.2 fun t => ?_
  by_cases h : value w s < value w t
  · have hh := (cont_value_affine w d s).continuousAt.eventually_lt (cont_value_affine w d t).continuousAt
        (x₀ := (0 : ℝ)) (by simpa using h)
    exact hh.mono fun _ hx _ => hx
  · exact Filter.Eventually.of_forall fun _ hx => (h hx).elim

private theorem eventually_affine_positive {w : G → ℝ} (hw : ∀ g, 0 < w g) (d : G → ℝ) :
    ∀ᶠ ε in nhds (0 : ℝ), ∀ g, 0 < w g + ε * d g := by
  refine Filter.eventually_all.2 fun g => ?_
  have hc : Continuous (fun ε : ℝ => w g + ε * d g) := by fun_prop
  exact continuousAt_const.eventually_lt hc.continuousAt (x₀ := (0 : ℝ)) (by simpa using hw g)

private theorem eventually_preserves_budget_sides (w d : G → ℝ) (b : ℝ) :
    ∀ᶠ ε in nhds (0 : ℝ), ∀ s : Bundle G,
      (value w s < b * value w univ →
        value (fun g => w g + ε * d g) s < b * value (fun g => w g + ε * d g) univ) ∧
      (b * value w univ < value w s →
        b * value (fun g => w g + ε * d g) univ < value (fun g => w g + ε * d g) s) := by
  have ht : Continuous (fun ε : ℝ => b * value (fun g => w g + ε * d g) (univ : Bundle G)) :=
    continuous_const.mul (cont_value_affine w d univ)
  refine Filter.eventually_all.2 fun s => Filter.Eventually.and ?_ ?_
  · by_cases h : value w s < b * value w univ
    · have hh := (cont_value_affine w d s).continuousAt.eventually_lt ht.continuousAt
          (x₀ := (0 : ℝ)) (by simpa using h)
      exact hh.mono fun _ hh _ => hh
    · exact Filter.Eventually.of_forall fun _ hh => (h hh).elim
  · by_cases h : b * value w univ < value w s
    · have hh := ht.continuousAt.eventually_lt (cont_value_affine w d s).continuousAt
          (x₀ := (0 : ℝ)) (by simpa using h)
      exact hh.mono fun _ hh _ => hh
    · exact Filter.Eventually.of_forall fun _ hh => (h hh).elim

/-- A local parameter that simultaneously preserves positivity, all old strict
subset comparisons, and each strict side of the chosen budget share. -/
theorem exists_positive_perturbation {w : G → ℝ} (hw : ∀ g, 0 < w g) (d : G → ℝ) (b : ℝ) :
    ∃ ε > (0 : ℝ), (∀ g, 0 < w g + ε * d g) ∧
      (∀ s t : Bundle G, value w s < value w t →
        value (fun g => w g + ε * d g) s < value (fun g => w g + ε * d g) t) ∧
      (∀ s : Bundle G,
        (value w s < b * value w univ →
          value (fun g => w g + ε * d g) s < b * value (fun g => w g + ε * d g) univ) ∧
        (b * value w univ < value w s →
          b * value (fun g => w g + ε * d g) univ < value (fun g => w g + ε * d g) s)) := by
  exact ((eventually_affine_positive hw d).and
    ((eventually_preserves_comparisons w d).and (eventually_preserves_budget_sides w d b))).exists_gt


private theorem exists_perturbation_within {w : G → ℝ} (hw : ∀ g, 0 < w g)
    (d : G → ℝ) (b δ : ℝ) (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), (∀ g, |(w g + ε * d g) - w g| < δ) ∧
      (∀ g, 0 < w g + ε * d g) ∧
      (∀ s t : Bundle G, value w s < value w t →
        value (fun g => w g + ε * d g) s < value (fun g => w g + ε * d g) t) ∧
      (∀ s : Bundle G,
        (value w s < b * value w univ →
          value (fun g => w g + ε * d g) s < b * value (fun g => w g + ε * d g) univ) ∧
        (b * value w univ < value w s →
          b * value (fun g => w g + ε * d g) univ < value (fun g => w g + ε * d g) s)) := by
  have hClose : ∀ᶠ ε in nhds (0 : ℝ), ∀ g, |(w g + ε * d g) - w g| < δ := by
    refine Filter.eventually_all.2 fun g => ?_
    have hC : Continuous (fun ε : ℝ => |(w g + ε * d g) - w g|) := by fun_prop
    exact hC.continuousAt.eventually_lt continuousAt_const (x₀ := (0 : ℝ)) (by simpa using hδ)
  exact (hClose.and ((eventually_affine_positive hw d).and
    ((eventually_preserves_comparisons w d).and (eventually_preserves_budget_sides w d b)))).exists_gt

private theorem sum_card_contrast {X : Type*} [DecidableEq X] (f : X → ℝ)
    (A C : Finset X) (hcard : A.card = C.card)
    (h : ∀ i ∈ A \ C, ∀ j ∈ C \ A, f j ≤ f i) :
    (∑ i ∈ C, f i) ≤ ∑ i ∈ A, f i := by
  classical
  have HA := Finset.sum_sdiff (f := f) (show A ∩ C ⊆ A from Finset.inter_subset_left)
  have HC := Finset.sum_sdiff (f := f) (show A ∩ C ⊆ C from Finset.inter_subset_right)
  have heA : A \ (A ∩ C) = A \ C := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have heC : C \ (A ∩ C) = C \ A := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [heA] at HA
  rw [heC] at HC
  have hca := Finset.card_sdiff (show A ∩ C ⊆ A from Finset.inter_subset_left)
  have hcc := Finset.card_sdiff (show A ∩ C ⊆ C from Finset.inter_subset_right)
  rw [heA, hcard, ← hcc] at hca
  rw [heC] at hca
  by_cases hh : (A \ C).Nonempty
  · obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (A \ C) f hh
    have hsC : (∑ j ∈ C \ A, f j) ≤ ∑ _j ∈ C \ A, f k :=
      Finset.sum_le_sum fun j hj => h k hk j hj
    have hsA : (∑ _j ∈ A \ C, f k) ≤ ∑ j ∈ A \ C, f j :=
      Finset.sum_le_sum fun j hj => hmin j hj
    simp only [Finset.sum_const, nsmul_eq_mul] at hsC hsA
    rw [← hca] at hsC
    linarith
  · have he : A \ C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hh
    rw [he, Finset.card_empty] at hca
    have he' : C \ A = ∅ := Finset.card_eq_zero.mp hca.symm
    simp only [he, he', Finset.sum_empty, zero_add] at HA HC
    linarith

/-- Adding strictly greater-cost elements raises the mean of a nonempty finite set.
Written without division so it can be used with the budget-count identity. -/
lemma mul_sum_lt_of_top_extension {X : Type*} [DecidableEq X] (f : X → ℝ)
    (C A : Finset X) (hc : C.Nonempty) (hca : C ⊆ A) (hd : (A \ C).Nonempty)
    (h : ∀ i ∈ C, ∀ j ∈ A \ C, f i < f j) :
    (A.card : ℝ) * (∑ i ∈ C, f i) < (C.card : ℝ) * (∑ i ∈ A, f i) := by
  obtain ⟨j, hj, hm⟩ := Finset.exists_min_image (A \ C) f hd
  have hu : (∑ i ∈ C, f i) < ∑ _i ∈ C, f j :=
    Finset.sum_lt_sum_of_nonempty hc (fun i hi => h i hi j hj)
  have hl : (∑ _i ∈ A \ C, f j) ≤ ∑ i ∈ A \ C, f i :=
    Finset.sum_le_sum fun i hi => hm i hi
  simp only [Finset.sum_const, nsmul_eq_mul] at hu hl
  have hp : (0 : ℝ) < C.card := by exact_mod_cast hc.card_pos
  have hq : (0 : ℝ) < (A \ C).card := by exact_mod_cast hd.card_pos
  have hu' := mul_lt_mul_of_pos_left hu hq
  have hl' := mul_le_mul_of_nonneg_left hl hp.le
  have hsum := Finset.sum_sdiff (f := f) hca
  have hcard := Finset.card_sdiff_add_card_eq_card hca
  have hcard' : ((A \ C).card : ℝ) + (C.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hcard
  rw [← hcard', ← hsum]
  linarith

lemma value_union {w : G → ℝ} {s t : Bundle G} (h : Disjoint s t) :
    value w (s ∪ t) = value w s + value w t := by
  simpa only [value] using Finset.sum_union (f := w) h

lemma value_sdiff {w : G → ℝ} {s t : Bundle G} (h : s ⊆ t) :
    value w (t \ s) + value w s = value w t := by
  simpa only [value] using Finset.sum_sdiff (f := w) h

private def spike (x : G) (y : G) : ℝ := if y = x then 1 else 0

private lemma value_spike (x : G) (s : Bundle G) :
    value (spike x) s = if x ∈ s then 1 else 0 := by
  simp [value, spike, Finset.sum_ite_eq']

private lemma value_sum {X : Type*} (f : X → G → ℝ) (L : Finset X) (s : Bundle G) :
    value (fun g => ∑ i ∈ L, f i g) s = ∑ i ∈ L, value (f i) s := by
  exact Finset.sum_comm

private def budgetContrast (b : ℝ) (w : G → ℝ) (a v : Bundle G) : ℝ :=
  b * value w a - (1 - b) * value w v

private def budgetCoord (b : ℝ) (a v : Bundle G) (g : G) : ℝ :=
  b * (if g ∈ a then 1 else 0) - (1 - b) * (if g ∈ v then 1 else 0)

private lemma budgetCoord_eq (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 2)
    (a v : Bundle G) (g h : G)
    (he : budgetCoord b a v g = budgetCoord b a v h) :
    (g ∈ a ↔ h ∈ a) ∧ (g ∈ v ↔ h ∈ v) := by
  by_cases hg : g ∈ a <;> by_cases hv : g ∈ v <;>
    by_cases hh : h ∈ a <;> by_cases hv' : h ∈ v <;>
    simp [budgetCoord, hg, hv, hh, hv'] at he ⊢ <;> linarith

private lemma budgetContrast_affine (b : ℝ) (w d : G → ℝ) (ε : ℝ) (a v : Bundle G) :
    budgetContrast b (fun g => w g + ε * d g) a v =
      budgetContrast b w a v + ε * budgetContrast b d a v := by
  simp only [budgetContrast, value_affine]
  ring

private lemma budgetCoord_eq_contrast (b : ℝ) (a v : Bundle G) (g : G) :
    budgetContrast b (spike g) a v = budgetCoord b a v g := by
  simp [budgetContrast, budgetCoord, value_spike]

/-- Count identity forces one of the two fractions appearing in Proposition 3. -/
theorem exceptional_share_of_counts {b : ℝ} {a k m : ℕ}
    (hb : 0 < b) (hb' : b < 1 / 2)
    (hk : 0 < k) (ha : a ≤ m) (h : b * (a : ℝ) = (1 - b) * (k : ℝ)) :
    k < a ∧ a ≤ m ∧ b = (k : ℝ) / ((a : ℝ) + (k : ℝ)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have ha' : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  have hlt : (k : ℝ) < a := by
    by_contra! hna
    have hh : b * (a : ℝ) ≤ b * k := mul_le_mul_of_nonneg_left hna hb.le
    nlinarith
  refine ⟨by exact_mod_cast hlt, ha, ?_⟩
  apply (eq_div_iff (by positivity : (a : ℝ) + (k : ℝ) ≠ 0)).2
  nlinarith

/-- The chosen families are encoded by finite block indices and a family label. -/
structure Families (G J B : Type*) [DecidableEq G] where
  block : B → Bundle G
  family : B → J
  nonempty : ∀ i, (block i).Nonempty
  disjoint : ∀ ⦃i k⦄, i ≠ k → Disjoint (block i) (block k)

namespace Families

variable [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]
variable (F : Families G J B)

def outside : Bundle G := (univ.biUnion F.block)ᶜ

def members (j : J) : Finset B := univ.filter (fun i => F.family i = j)

def full (s : Bundle G) (j : J) : Finset B := (F.members j).filter (fun i => F.block i ⊆ s)

def Wall (w : G → ℝ) : Prop :=
  ∀ ⦃i k⦄, F.family i = F.family k → value w (F.block i) = value w (F.block k)

/-- The exact description of ties in the paper's Assumption 1. -/
def Tie (s t : Bundle G) : Prop :=
  s ∩ F.outside = t ∩ F.outside ∧
    (∀ i, s ∩ F.block i = t ∩ F.block i ∨
      ((s ∩ F.block i = ∅ ∨ s ∩ F.block i = F.block i) ∧
       (t ∩ F.block i = ∅ ∨ t ∩ F.block i = F.block i))) ∧
    (∀ j, (F.full s j).card = (F.full t j).card)

def Hypotheses (v₁ v₂ w : G → ℝ) : Prop :=
  (∀ g, 0 < v₁ g) ∧ (∀ g, 0 < v₂ g) ∧
  Function.Injective (value v₁) ∧ Function.Injective (value v₂) ∧
  (∀ g, 0 < w g) ∧ F.Wall w ∧
  (∀ j, 2 ≤ (F.members j).card) ∧
  (∀ s t : Bundle G, value w s = value w t → F.Tie s t) ∧
  (∀ s t : Bundle G, value w s < value w t →
    value v₁ s < value v₁ t ∧ value v₂ s < value v₂ t) ∧
  (∀ ⦃i k⦄, F.family i = F.family k →
    (value v₁ (F.block i) < value v₁ (F.block k) ↔
      value v₂ (F.block k) < value v₂ (F.block i)))

private lemma mem_full_iff {s : Bundle G} {j : J} {i : B} :
    i ∈ F.full s j ↔ F.family i = j ∧ F.block i ⊆ s := by
  simp [full, members]

private lemma inter_compl_impossible (s t : Bundle G) (ht : t.Nonempty) :
    s ∩ t ≠ sᶜ ∩ t := by
  intro he
  obtain ⟨g, hg⟩ := ht
  by_cases h : g ∈ s
  · have h' : g ∈ sᶜ ∩ t := he ▸ mem_inter.mpr ⟨h, hg⟩
    exact (Finset.mem_compl.mp (mem_inter.mp h').1) h
  · have h' : g ∈ s ∩ t := he.symm ▸ mem_inter.mpr ⟨Finset.mem_compl.mpr h, hg⟩
    exact h (mem_inter.mp h').1

lemma fold_value (w : G → ℝ) (s : Bundle G) :
    value w s = value w (s ∩ F.outside) + ∑ i, value w (s ∩ F.block i) := by
  classical
  let K : Bundle G := univ.biUnion (fun i => s ∩ F.block i)
  have he : (s ∩ F.outside) ∪ K = s := by
    ext g
    simp only [Finset.mem_union, Finset.mem_inter, K, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨i, h⟩) <;> exact h.1
    · intro hs
      by_cases ho : g ∈ F.outside
      · exact Or.inl ⟨hs, ho⟩
      · right
        have hg : ∃ i, g ∈ F.block i := by
          simpa [outside] using ho
        obtain ⟨i, hi⟩ := hg
        exact ⟨i, hs, hi⟩
  have hd : Disjoint (s ∩ F.outside) K := by
    apply Finset.disjoint_left.mpr
    intro g hg hk
    have ho := (Finset.mem_inter.mp hg).2
    have hnot := Finset.mem_compl.mp ho
    obtain ⟨i, hi, hi'⟩ := Finset.mem_biUnion.mp hk
    exact hnot (Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_inter.mp hi').2⟩)
  have hp : Set.PairwiseDisjoint (↑(univ : Finset B) : Set B) (fun i => s ∩ F.block i) := by
    intro i hi k hk hik
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    exact Finset.disjoint_left.mp (F.disjoint hik) (Finset.mem_inter.mp hg).2 (Finset.mem_inter.mp hg').2
  calc
    value w s = value w ((s ∩ F.outside) ∪ K) := congrArg (value w) he.symm
    _ = value w (s ∩ F.outside) + value w K := value_union hd
    _ = _ := by
      rw [show value w K = ∑ i, value w (s ∩ F.block i) by
        simpa only [value, K] using Finset.sum_biUnion (f := w) hp]

private lemma sum_full (w : G → ℝ) (s : Bundle G) :
    (∑ j, ∑ i ∈ F.full s j, value w (F.block i)) =
      ∑ i, if F.block i ⊆ s then value w (F.block i) else 0 := by
  classical
  simpa only [full, members, Finset.sum_filter] using
    (Finset.sum_fiberwise (univ : Finset B) F.family
      (fun i => if F.block i ⊆ s then value w (F.block i) else 0))

private lemma fold_value_full (w : G → ℝ) (s : Bundle G) :
    value w s = value w (s ∩ F.outside) +
      (∑ i, if F.block i ⊆ s then 0 else value w (s ∩ F.block i)) +
      (∑ j, ∑ i ∈ F.full s j, value w (F.block i)) := by
  classical
  rw [F.sum_full, F.fold_value, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : F.block i ⊆ s
  · simp [h, Finset.inter_eq_right.mpr h]
  · simp [h]

private lemma partial_eq_of_tie {s t : Bundle G} (h : F.Tie s t)
    (w : G → ℝ) (i : B) :
    (if F.block i ⊆ s then 0 else value w (s ∩ F.block i)) =
    (if F.block i ⊆ t then 0 else value w (t ∩ F.block i)) := by
  classical
  rcases h.2.1 i with he | h'
  · have hh : F.block i ⊆ s ↔ F.block i ⊆ t := by
      rw [← Finset.inter_eq_right, he, Finset.inter_eq_right]
    simp [hh, he]
  · have hz (r : Bundle G) (hr : r ∩ F.block i = ∅ ∨ r ∩ F.block i = F.block i) :
        (if F.block i ⊆ r then 0 else value w (r ∩ F.block i)) = 0 := by
      rcases hr with hr | hr
      · simp [hr, value]
      · rw [Finset.inter_eq_right] at hr
        simp [hr]
    rw [hz s h'.1, hz t h'.2]

/-- Across exchange classes, only the sums on completely included blocks can change. -/
lemma value_sub_of_tie {s t : Bundle G} (h : F.Tie s t) (w : G → ℝ) :
    value w s - value w t =
      (∑ j, ∑ i ∈ F.full s j, value w (F.block i)) -
      (∑ j, ∑ i ∈ F.full t j, value w (F.block i)) := by
  rw [F.fold_value_full w s, F.fold_value_full w t, h.1]
  have he :
      (∑ i, if F.block i ⊆ s then 0 else value w (s ∩ F.block i)) =
      (∑ i, if F.block i ⊆ t then 0 else value w (t ∩ F.block i)) :=
    Finset.sum_congr rfl (fun i _ => F.partial_eq_of_tie h w i)
  rw [he]
  ring

lemma value_eq_of_tie_on_wall {s t : Bundle G} (h : F.Tie s t) {w : G → ℝ}
    (hw : F.Wall w) : value w s = value w t := by
  have hparts (j : J) :
      (∑ i ∈ F.full s j, value w (F.block i)) =
        ∑ i ∈ F.full t j, value w (F.block i) := by
    by_cases hne : (F.full s j).Nonempty
    · obtain ⟨i, hi⟩ := hne
      have hij := (F.mem_full_iff.mp hi).1
      calc
        (∑ i ∈ F.full s j, value w (F.block i)) =
          ∑ _k ∈ F.full s j, value w (F.block i) := by
            exact Finset.sum_congr rfl fun k hk => hw ((F.mem_full_iff.mp hk).1.trans hij.symm)
        _ = (∑ _k ∈ F.full t j, value w (F.block i)) := by simp [h.2.2 j]
        _ = _ := by
          exact Finset.sum_congr rfl fun k hk => hw (hij.trans (F.mem_full_iff.mp hk).1.symm)
    · have he : F.full s j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have he' : F.full t j = ∅ := Finset.card_eq_zero.mp ((h.2.2 j).symm.trans (by simp [he]))
      simp [he, he']
  have H := F.value_sub_of_tie h w
  rw [Finset.sum_congr rfl (fun j _ => hparts j), sub_self] at H
  exact sub_eq_zero.mp H

/-- A union of entire blocks, with no outside goods. -/
def Whole (s : Bundle G) : Prop :=
  s ∩ F.outside = ∅ ∧ ∀ i : B, F.block i ⊆ s ∨ Disjoint s (F.block i)

private lemma spike_eq_on_blocks {x y : G} {i : B}
    (hx : x ∈ F.block i) (hy : y ∈ F.block i) (k : B) :
    value (spike x) (F.block k) = value (spike y) (F.block k) := by
  rw [value_spike, value_spike]
  by_cases hk : i = k
  · subst k
    simp [hx, hy]
  · have hX : x ∉ F.block k := fun H => Finset.disjoint_left.mp (F.disjoint hk) hx H
    have hY : y ∉ F.block k := fun H => Finset.disjoint_left.mp (F.disjoint hk) hy H
    simp [hX, hY]

private lemma spike_outside_wall {x : G} (hx : x ∈ F.outside) : F.Wall (spike x) := by
  have hX (i : B) : x ∉ F.block i :=
    fun hi => Finset.mem_compl.mp hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
  intro i k hk
  simp [value_spike, hX]

/-- Orthogonality against every direction on the common face forces both sides of the
budget comparison to consist of whole blocks. -/
lemma whole_of_contrast_wall {b : ℝ} (hb : 0 < b) (hb' : b < 1 / 2)
    (a v : Bundle G) (hn : ∀ d : G → ℝ, F.Wall d → budgetContrast b d a v = 0) :
    F.Whole a ∧ F.Whole v := by
  have hout (g : G) (hg : g ∈ F.outside) : g ∉ a ∧ g ∉ v := by
    have hx := hn (spike g) (F.spike_outside_wall hg)
    rw [budgetCoord_eq_contrast] at hx
    by_cases hA : g ∈ a <;> by_cases hV : g ∈ v <;>
      simp [budgetCoord, hA, hV] at hx ⊢ <;> linarith
  have hin {i : B} (g h : G) (hg : g ∈ F.block i) (hh : h ∈ F.block i) :
      (g ∈ a ↔ h ∈ a) ∧ (g ∈ v ↔ h ∈ v) := by
    let d : G → ℝ := fun x => spike g x + (-1) * spike h x
    have hd : F.Wall d := by
      intro i' j' hij
      dsimp only [d]
      rw [value_affine, value_affine, F.spike_eq_on_blocks hg hh i',
        F.spike_eq_on_blocks hg hh j']
      ring
    have hD := hn d hd
    rw [show d = (fun x => spike g x + (-1) * spike h x) by rfl,
      budgetContrast_affine, budgetCoord_eq_contrast, budgetCoord_eq_contrast] at hD
    exact budgetCoord_eq b hb hb' a v g h (by linarith)
  constructor
  · refine ⟨?_, ?_⟩
    · apply Finset.disjoint_iff_inter_eq_empty.mp
      exact Finset.disjoint_left.mpr fun g hA ho => (hout g ho).1 hA
    · intro i
      obtain ⟨g, hg⟩ := F.nonempty i
      by_cases hG : g ∈ a
      · exact Or.inl (fun h hh => (hin g h hg hh).1.mp hG)
      · exact Or.inr (Finset.disjoint_left.mpr fun h ha hh => hG ((hin g h hg hh).1.mpr ha))
  · refine ⟨?_, ?_⟩
    · apply Finset.disjoint_iff_inter_eq_empty.mp
      exact Finset.disjoint_left.mpr fun g hV ho => (hout g ho).2 hV
    · intro i
      obtain ⟨g, hg⟩ := F.nonempty i
      by_cases hG : g ∈ v
      · exact Or.inl (fun h hh => (hin g h hg hh).2.mp hG)
      · exact Or.inr (Finset.disjoint_left.mpr fun h ha hh => hG ((hin g h hg hh).2.mpr ha))

lemma whole_of_tie {s t : Bundle G} (h : F.Whole s) (he : F.Tie s t) :
    F.Whole t := by
  refine ⟨he.1.symm.trans h.1, ?_⟩
  intro i
  have hS : s ∩ F.block i = ∅ ∨ s ∩ F.block i = F.block i := by
    rcases h.2 i with hS | hS
    · exact Or.inr (Finset.inter_eq_right.mpr hS)
    · exact Or.inl (Finset.disjoint_iff_inter_eq_empty.mp hS)
  have hT : t ∩ F.block i = ∅ ∨ t ∩ F.block i = F.block i := by
    rcases he.2.1 i with hh | hh
    · rwa [← hh]
    · exact hh.2
  rcases hT with ht | ht
  · exact Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr ht)
  · exact Or.inl (Finset.inter_eq_right.mp ht)

lemma value_of_whole (w : G → ℝ) {s : Bundle G} (h : F.Whole s) :
    value w s = ∑ j, ∑ i ∈ F.full s j, value w (F.block i) := by
  rw [F.fold_value_full, h.1]
  have hzero :
      (∑ i, if F.block i ⊆ s then 0 else value w (s ∩ F.block i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases h.2 i with h' | h'
    · simp [h']
    · simp [value, Finset.disjoint_iff_inter_eq_empty.mp h']
  rw [hzero, show value w (∅ : Bundle G) = 0 by simp [value], zero_add, zero_add]

private def blockPoint (i : B) : G := (F.nonempty i).choose

private lemma blockPoint_mem (i : B) : F.blockPoint i ∈ F.block i := (F.nonempty i).choose_spec

private lemma blockPoint_mem_iff (i k : B) : F.blockPoint i ∈ F.block k ↔ i = k := by
  constructor
  · intro h
    by_contra h'
    exact Finset.disjoint_left.mp (F.disjoint h') (F.blockPoint_mem i) h
  · rintro rfl
    exact F.blockPoint_mem i

private def familyDirection (j : J) : G → ℝ :=
  fun g => ∑ i ∈ F.members j, spike (F.blockPoint i) g

private lemma familyDirection_wall (j : J) : F.Wall (F.familyDirection j) := by
  intro i k hik
  unfold familyDirection
  rw [value_sum, value_sum]
  simp only [value_spike, F.blockPoint_mem_iff, Finset.sum_ite_eq']
  simp [members, hik]

private lemma value_familyDirection (j : J) {s : Bundle G} (h : F.Whole s) :
    value (F.familyDirection j) s = ((F.full s j).card : ℝ) := by
  classical
  unfold familyDirection
  rw [value_sum]
  simp only [value_spike]
  have hX (i : B) : F.blockPoint i ∈ s ↔ F.block i ⊆ s := by
    constructor
    · intro hh
      exact (h.2 i).resolve_right fun hdis => Finset.disjoint_left.mp hdis hh (F.blockPoint_mem i)
    · intro h'
      exact h' (F.blockPoint_mem i)
  simp only [hX, ← Finset.sum_filter, full, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Counts forced by any bracket price condition that cannot be removed on the wall. -/
lemma counts_of_contrast_wall {b : ℝ} (hb : 0 < b) (hb' : b < 1 / 2)
    (a v : Bundle G) (hn : ∀ d : G → ℝ, F.Wall d → budgetContrast b d a v = 0) :
    F.Whole a ∧ F.Whole v ∧
      ∀ j, b * ((F.full a j).card : ℝ) = (1 - b) * ((F.full v j).card : ℝ) := by
  obtain ⟨ha, hv⟩ := F.whole_of_contrast_wall hb hb' a v hn
  refine ⟨ha, hv, fun j => ?_⟩
  have he := hn (F.familyDirection j) (F.familyDirection_wall j)
  rw [budgetContrast, F.value_familyDirection j ha, F.value_familyDirection j hv] at he
  exact sub_eq_zero.mp he

private lemma absent_of_tie_full {s t : Bundle G} (h : F.Tie s t) {i : B}
    (ht : F.block i ⊆ t) (hs : ¬ F.block i ⊆ s) :
    Disjoint s (F.block i) := by
  have he : s ∩ F.block i = ∅ := by
    rcases h.2.1 i with hh | hh
    · exact (hs (Finset.inter_eq_right.mp (hh.trans (Finset.inter_eq_right.mpr ht)))).elim
    · exact hh.1.resolve_right fun hh' => hs (Finset.inter_eq_right.mp hh')
  exact Finset.disjoint_iff_inter_eq_empty.mpr he

private lemma value_exchange (w : G → ℝ) {s : Bundle G} {i k : B}
    (hi : F.block i ⊆ s) (hk : Disjoint s (F.block k)) :
    value w ((s \ F.block i) ∪ F.block k) =
      value w s + value w (F.block k) - value w (F.block i) := by
  have hh := value_sdiff (w := w) hi
  rw [value_union (hk.mono_left Finset.sdiff_subset)]
  linarith

/-- A simultaneous maximizing/minimizing representative at the same tied level. -/
theorem canonical_at_level {v₁ v₂ w : G → ℝ}
    (hwall : F.Wall w)
    (htie : ∀ x y : Bundle G, value w x = value w y → F.Tie x y)
    (hopp : ∀ ⦃i k⦄, F.family i = F.family k →
      (value v₁ (F.block i) < value v₁ (F.block k) ↔
        value v₂ (F.block k) < value v₂ (F.block i)))
    (s : Bundle G) :
    ∃ t : Bundle G, value w t = value w s ∧
      ∀ u : Bundle G, value w u = value w t →
        value v₁ u ≤ value v₁ t ∧ value v₂ t ≤ value v₂ u := by
  classical
  let L : Finset (Bundle G) := univ.filter (fun u => value w u = value w s)
  have hL : L.Nonempty := ⟨s, by simp [L]⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image L (value v₁) hL
  have ht' : value w t = value w s := by simpa [L] using ht
  refine ⟨t, ht', ?_⟩
  intro u hu
  have hu' := hu.trans ht'
  refine ⟨hmax u (by simpa [L] using hu'), ?_⟩
  have huv := htie u t hu
  have hwSum (j : J) :
      (∑ i ∈ F.full t j, value v₂ (F.block i)) ≤
        ∑ i ∈ F.full u j, value v₂ (F.block i) := by
    apply sum_card_contrast _ _ _ (huv.2.2 j)
    intro i hi k hk
    have hi' := Finset.mem_sdiff.mp hi
    have hk' := Finset.mem_sdiff.mp hk
    have Hi := F.mem_full_iff.mp hi'.1
    have Hk := F.mem_full_iff.mp hk'.1
    have hik := Hk.1.trans Hi.1.symm
    have hdis : Disjoint t (F.block i) :=
      F.absent_of_tie_full (htie t u hu.symm) Hi.2
        (fun hh => hi'.2 (F.mem_full_iff.mpr ⟨Hi.1, hh⟩))
    let ex := (t \ F.block k) ∪ F.block i
    have hEx : value w ex = value w s := by
      have he := F.value_exchange w Hk.2 hdis
      rw [← hwall hik] at he
      change value w ex = value w s
      dsimp only [ex]
      linarith
    have hEx' := hmax ex (by simpa [L] using hEx)
    have hEx_v := F.value_exchange v₁ Hk.2 hdis
    have hlt : value v₁ (F.block i) ≤ value v₁ (F.block k) := by
      dsimp only [ex] at hEx'
      linarith
    exact le_of_not_gt (fun hn => (not_lt_of_ge hlt) ((hopp hik).2 hn))
  have H := F.value_sub_of_tie huv v₂
  have hsSum := Finset.sum_le_sum fun (j : J) (_ : j ∈ (univ : Finset J)) => hwSum j
  linarith

private lemma preferred_full_of_maximum {v w : G → ℝ} {s : Bundle G}
    (hv : Function.Injective (value v)) (hwall : F.Wall w)
    (hmax : ∀ u : Bundle G, value w u = value w s → value v u ≤ value v s)
    {i k : B} (hjk : F.family i = F.family k)
    (hi : F.block i ⊆ s) (hk : Disjoint s (F.block k)) :
    value v (F.block k) < value v (F.block i) := by
  let ex := (s \ F.block i) ∪ F.block k
  have he := F.value_exchange w hi hk
  have hf := F.value_exchange v hi hk
  rw [hwall hjk] at he
  have hE : value w ex = value w s := by dsimp [ex]; linarith
  have hV := hmax ex hE
  dsimp only [ex] at hV
  have hle : value v (F.block k) ≤ value v (F.block i) := by linarith
  refine lt_of_le_of_ne hle ?_
  intro hEq
  have hB := hv hEq
  obtain ⟨g, hg⟩ := F.nonempty i
  exact Finset.disjoint_left.mp hk (hi hg) (hB.symm ▸ hg)

private lemma whole_has_full_block {s : Bundle G} (h : F.Whole s) (hne : s.Nonempty) :
    ∃ j, (F.full s j).Nonempty := by
  obtain ⟨g, hg⟩ := hne
  have hO : g ∉ F.outside := by
    intro hgo
    have hm := Finset.mem_inter.mpr ⟨hg, hgo⟩
    rw [h.1] at hm
    simpa using hm
  obtain ⟨i, hi⟩ : ∃ i, g ∈ F.block i := by simpa [outside] using hO
  refine ⟨F.family i, i, F.mem_full_iff.mpr ⟨rfl, ?_⟩⟩
  exact (h.2 i).resolve_right fun hD => Finset.disjoint_left.mp hD hg hi

private lemma contrast_pos_of_whole {b : ℝ} {v w : G → ℝ}
    (hb : 0 < b) (hbh : b < 1 / 2)
    (hv : Function.Injective (value v)) (hwall : F.Wall w)
    {a t : Bundle G} (ha : F.Whole a) (ht : F.Whole t) (htne : t.Nonempty)
    (haMax : ∀ u : Bundle G, value w u = value w a → value v u ≤ value v a)
    (htMax : ∀ u : Bundle G, value w u = value w t → value v u ≤ value v t)
    (hcounts : ∀ j, b * ((F.full a j).card : ℝ) = (1 - b) * ((F.full t j).card : ℝ)) :
    0 < budgetContrast b (fun g => -v g) a t := by
  classical
  let f : B → ℝ := fun i => value (fun g => -v g) (F.block i)
  have hdiff (j : J) (hpos : (F.full t j).Nonempty) :
      0 < b * (∑ i ∈ F.full a j, f i) - (1 - b) * (∑ i ∈ F.full t j, f i) := by
    let A : Finset B := F.full a j
    let C : Finset B := F.full t j
    have hcard : C.card < A.card := by
      have hc : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hpos.card_pos
      have ha' : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
      by_contra! hna
      have hz : (A.card : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hna
      have hbound := mul_le_mul_of_nonneg_left hz hb.le
      have he := hcounts j
      change b * (A.card : ℝ) = (1 - b) * (C.card : ℝ) at he
      nlinarith
    have hSub : C ⊆ A := by
      intro i hi
      by_contra hia
      obtain ⟨k, hka, hkC⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have Hi := F.mem_full_iff.mp hi
      have Hk := F.mem_full_iff.mp hka
      have hDk : Disjoint t (F.block k) :=
        (ht.2 k).resolve_left (fun h => hkC (F.mem_full_iff.mpr ⟨Hk.1, h⟩))
      have hDi : Disjoint a (F.block i) :=
        (ha.2 i).resolve_left (fun h => hia (F.mem_full_iff.mpr ⟨Hi.1, h⟩))
      have Hupper := F.preferred_full_of_maximum hv hwall htMax (Hi.1.trans Hk.1.symm) Hi.2 hDk
      have Hlower := F.preferred_full_of_maximum hv hwall haMax (Hk.1.trans Hi.1.symm) Hk.2 hDi
      linarith
    have hExtra : (A \ C).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff hSub]
      omega
    have hMean := mul_sum_lt_of_top_extension f C A hpos hSub hExtra (by
      intro i hi k hk
      have Hi := F.mem_full_iff.mp hi
      have Hk := F.mem_full_iff.mp (Finset.mem_sdiff.mp hk).1
      have hD : Disjoint t (F.block k) :=
        (ht.2 k).resolve_left fun H => (Finset.mem_sdiff.mp hk).2 (F.mem_full_iff.mpr ⟨Hk.1, H⟩)
      have H := F.preferred_full_of_maximum hv hwall htMax (Hi.1.trans Hk.1.symm) Hi.2 hD
      dsimp only [f]
      rw [value_at_neg, value_at_neg]
      linarith)
    have hK : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hpos.card_pos
    let x := ∑ i ∈ A, f i
    let y := ∑ i ∈ C, f i
    have hEq := hcounts j
    change b * (A.card : ℝ) = (1 - b) * (C.card : ℝ) at hEq
    change (A.card : ℝ) * y < (C.card : ℝ) * x at hMean
    have H := mul_lt_mul_of_pos_left hMean hb
    have H' := congrArg (fun r : ℝ => r * y) hEq
    have hZ : (C.card : ℝ) * ((1 - b) * y) < (C.card : ℝ) * (b * x) := by linarith
    have hF := (mul_lt_mul_iff_of_pos_left hK).mp hZ
    exact sub_pos.mpr hF
  have hle (j : J) : 0 ≤ b * (∑ i ∈ F.full a j, f i) - (1 - b) * (∑ i ∈ F.full t j, f i) := by
    by_cases hne : (F.full t j).Nonempty
    · exact (hdiff j hne).le
    · have he : F.full t j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hn := hcounts j
      rw [he, Finset.card_empty, Nat.cast_zero, mul_zero] at hn
      have hz : (F.full a j).card = 0 := by
        exact_mod_cast (mul_eq_zero.mp hn).resolve_left hb.ne'
      have he' : F.full a j = ∅ := Finset.card_eq_zero.mp hz
      simp [he, he']
  obtain ⟨j, hj⟩ := F.whole_has_full_block ht htne
  have hn := Finset.sum_pos' (fun j _ => hle j) ⟨j, Finset.mem_univ _, hdiff j hj⟩
  rw [budgetContrast, F.value_of_whole _ ha, F.value_of_whole _ ht,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact hn

/-- The canonical bundle at every level blocks all within-level and below-level upgrades. -/
theorem exists_canonical {v₁ v₂ w : G → ℝ}
    (hwall : F.Wall w)
    (htie : ∀ x y : Bundle G, value w x = value w y → F.Tie x y)
    (hcmp : ∀ x y : Bundle G, value w x < value w y →
      value v₁ x < value v₁ y ∧ value v₂ x < value v₂ y)
    (hopp : ∀ ⦃i k⦄, F.family i = F.family k →
      (value v₁ (F.block i) < value v₁ (F.block k) ↔
        value v₂ (F.block k) < value v₂ (F.block i)))
    (s : Bundle G) :
    ∃ t : Bundle G, value w t = value w s ∧ BlocksImprovements v₁ v₂ w t := by
  obtain ⟨t, ht, hc⟩ := F.canonical_at_level hwall htie hopp s
  refine ⟨t, ht, ?_, ?_⟩
  · intro u hu
    by_contra! hp
    rcases lt_or_eq_of_le hp with hp | hp
    · exact (not_lt_of_ge (hcmp u t hp).1.le) hu
    · exact (not_lt_of_ge (hc u hp).1) hu
  · intro u hu
    by_contra! hp
    rcases lt_or_eq_of_le hp with hp | hp
    · exact (not_lt_of_ge (hcmp u tᶜ hp).2.le) hu
    · rw [value_compl] at hp
      have he : value w uᶜ = value w t := by rw [value_compl]; linarith
      have he' := (hc uᶜ he).2
      rw [value_compl] at he'
      rw [value_compl] at hu
      linarith

/-- Necessity direction of the published exact equal-budget characterization. -/
theorem equal_budget_necessary {v₁ v₂ w p : G → ℝ} {s : Bundle G}
    (htie : ∀ x y : Bundle G, value w x = value w y → F.Tie x y)
    (hcmp : ∀ x y : Bundle G, value w x < value w y →
      value v₁ x < value v₁ y ∧ value v₂ x < value v₂ y)
    (hce : CE (1 / 2) v₁ v₂ p s) :
    F.outside = ∅ ∧ ∀ j, Even (F.members j).card := by
  have hw : value w s = value w sᶜ := by
    rcases lt_trichotomy (value w s) (value w sᶜ) with h | h | h
    · exfalso
      have hp := hce.2.2.2.1 sᶜ (hcmp s sᶜ h).1
      have hp' := hce.2.2.1
      linarith
    · exact h
    · exfalso
      have hp := hce.2.2.2.2 s (hcmp sᶜ s h).2
      have hp' := hce.2.1
      linarith
  have hb := htie s sᶜ hw
  have hout : F.outside = ∅ := by
    by_contra hn
    exact inter_compl_impossible s F.outside (Finset.nonempty_iff_ne_empty.mpr hn) hb.1
  have hpartition (i : B) : F.block i ⊆ s ∨ F.block i ⊆ sᶜ := by
    have h := (hb.2.1 i).resolve_left (inter_compl_impossible s (F.block i) (F.nonempty i))
    rcases h.1 with he | he
    · right
      intro g hg
      apply Finset.mem_compl.mpr
      intro hs
      have hfalse : g ∈ s ∩ F.block i := mem_inter.mpr ⟨hs, hg⟩
      simpa only [he, Finset.notMem_empty] using hfalse
    · left
      intro g hg
      have hmem : g ∈ s ∩ F.block i := he.symm ▸ hg
      exact (mem_inter.mp hmem).1
  refine ⟨hout, ?_⟩
  intro j
  have hd : Disjoint (F.full s j) (F.full sᶜ j) := by
    apply Finset.disjoint_left.mpr
    intro i hi hk
    obtain ⟨g, hg⟩ := F.nonempty i
    exact (Finset.mem_compl.mp ((F.mem_full_iff.mp hk).2 hg)) ((F.mem_full_iff.mp hi).2 hg)
  have hu : F.full s j ∪ F.full sᶜ j = F.members j := by
    ext i
    simp only [Finset.mem_union, F.mem_full_iff, members, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases hpartition i with hh | hh
      · exact Or.inl ⟨h, hh⟩
      · exact Or.inr ⟨h, hh⟩
  have hc := Finset.card_union_of_disjoint hd
  rw [hu, ← hb.2.2 j] at hc
  exact ⟨(F.full s j).card, hc⟩

/-- A whole-block allocation realizing exactly half of every even family. -/
theorem exists_complement_tie (hou : F.outside = ∅) (hev : ∀ j, Even (F.members j).card) :
    ∃ s : Bundle G, F.Tie s sᶜ := by
  classical
  have hsub (j : J) : ∃ K ⊆ F.members j, (F.members j).card = K.card + K.card := by
    obtain ⟨n, hn⟩ := hev j
    obtain ⟨K, hK, hcard⟩ := Finset.exists_subset_card_eq (show n ≤ (F.members j).card by omega)
    exact ⟨K, hK, by omega⟩
  choose K hKs hKc using hsub
  let Q : Finset B := univ.filter (fun i => i ∈ K (F.family i))
  let s : Bundle G := Q.biUnion F.block
  have Hleft (i : B) (hi : i ∈ Q) : F.block i ⊆ s := by
    intro g hg
    exact Finset.mem_biUnion.mpr ⟨i, hi, hg⟩
  have Hright (i : B) (hi : i ∉ Q) : F.block i ⊆ sᶜ := by
    intro g hg
    apply Finset.mem_compl.mpr
    intro hg'
    obtain ⟨k, hk, hgk⟩ := Finset.mem_biUnion.mp hg'
    have hik : i ≠ k := fun h => hi (h.symm ▸ hk)
    exact Finset.disjoint_left.mp (F.disjoint hik) hg hgk
  have Hleft' (i : B) : F.block i ⊆ s ↔ i ∈ Q := by
    refine ⟨?_, Hleft i⟩
    intro h
    by_contra hh
    obtain ⟨g, hg⟩ := F.nonempty i
    exact (Finset.mem_compl.mp (Hright i hh hg)) (h hg)
  have Hright' (i : B) : F.block i ⊆ sᶜ ↔ i ∉ Q := by
    refine ⟨?_, Hright i⟩
    intro h hi
    obtain ⟨g, hg⟩ := F.nonempty i
    exact (Finset.mem_compl.mp (h hg)) (Hleft i hi hg)
  refine ⟨s, by simp [hou], ?_, ?_⟩
  · intro i
    right
    by_cases h : i ∈ Q
    · refine ⟨Or.inr (Finset.inter_eq_right.mpr (Hleft i h)), Or.inl ?_⟩
      apply Finset.disjoint_iff_inter_eq_empty.mp
      exact disjoint_compl_left.mono_right (Hleft i h)
    · refine ⟨Or.inl ?_, Or.inr (Finset.inter_eq_right.mpr (Hright i h))⟩
      apply Finset.disjoint_iff_inter_eq_empty.mp
      exact disjoint_compl_right.mono_right (Hright i h)
  · intro j
    have he : F.full s j = K j := by
      ext i
      rw [F.mem_full_iff, Hleft']
      constructor
      · rintro ⟨hij, hQ⟩
        simpa [Q, hij] using hQ
      · intro h
        have hj := hKs j h
        have hij : F.family i = j := by simpa [members] using hj
        exact ⟨hij, by simpa [Q, hij] using h⟩
    have he' : F.full sᶜ j = F.members j \ K j := by
      ext i
      rw [F.mem_full_iff, Hright']
      simp only [Finset.mem_sdiff, members, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hij, hQ⟩
        exact ⟨hij, by simpa [Q, hij] using hQ⟩
      · rintro ⟨hij, hK⟩
        exact ⟨hij, by simpa [Q, hij] using hK⟩
    rw [he, he', Finset.card_sdiff (hKs j)]
    have hh := hKc j
    omega

/-- Equal-budget main theorem, for a positive unit-total valuation at the face. -/
theorem equal_budget_iff {v₁ v₂ w : G → ℝ}
    (h : F.Hypotheses v₁ v₂ w) (hw : value w univ = 1) :
    (∃ p : G → ℝ, ∃ s : Bundle G, CE (1 / 2) v₁ v₂ p s) ↔
      F.outside = ∅ ∧ ∀ j, Even (F.members j).card := by
  rcases h with ⟨_, _, _, _, hn, hwall, _, ht, hcmp, hopp⟩
  constructor
  · rintro ⟨p, s, hce⟩
    exact F.equal_budget_necessary ht hcmp hce
  · rintro ⟨hout, heven⟩
    obtain ⟨s, hT⟩ := F.exists_complement_tie hout heven
    have hs : value w s = 1 / 2 := by
      have hEq := F.value_eq_of_tie_on_wall hT hwall
      rw [value_compl, hw] at hEq
      linarith
    obtain ⟨t, hwt, hcan⟩ := F.exists_canonical hwall ht hcmp hopp s
    exact ⟨w, t, scalar_at_level (fun g => (hn g).le) hw (hwt.trans hs) hcan⟩

/-- A price system proportional to a valuation with exactly the same wall order. -/
def ScaledOnFace (w p : G → ℝ) : Prop :=
  ∃ u : G → ℝ, (∀ g, 0 < u g) ∧ F.Wall u ∧
    (∀ s t : Bundle G, value u s < value u t ↔ value w s < value w t) ∧
    ∃ q : ℝ, 0 ≤ q ∧ p = fun g => q * u g

private lemma scalar_perturb_on_wall [Nonempty G] {b : ℝ} {v₁ v₂ w : G → ℝ} {s t : Bundle G}
    (h : F.Hypotheses v₁ v₂ w) (hw : value w univ = 1)
    (hb : 0 < b) (hb' : b < 1)
    (hs : value w s < b) (ht : b < value w t)
    (hbr : ∀ u : Bundle G, value w u ≤ value w s ∨ value w t ≤ value w u)
    (hzero : budgetContrast b w sᶜ t = 0)
    (d : G → ℝ) (hd : F.Wall d) (hd' : budgetContrast b d sᶜ t ≠ 0) :
    ∃ p : G → ℝ, F.ScaledOnFace w p ∧ ∃ S : Bundle G, CE b v₁ v₂ p S := by
  rcases h with ⟨_, _, _, _, hp, hwall, _, hTie, hcmp, hopp⟩
  obtain ⟨ε, hε, hpos, hpres, hbPres⟩ := exists_positive_perturbation hp d b
  let u : G → ℝ := fun g => w g + ε * d g
  let v : G → ℝ := normalize u
  have hwall_u : F.Wall u := by
    intro i k hik
    dsimp only [u]
    rw [value_affine, value_affine, hwall hik, hd hik]
  have htie_pres (x y : Bundle G) (hxy : value w x = value w y) :
      value v x = value v y := by
    apply (normalize_eq_iff hpos x y).2
    exact F.value_eq_of_tie_on_wall (hTie x y hxy) hwall_u
  have hlt_pres (x y : Bundle G) (hxy : value w x < value w y) :
      value v x < value v y :=
    (normalize_lt_iff hpos x y).2 (hpres x y hxy)
  have hRank (x y : Bundle G) : value v x < value v y ↔ value w x < value w y := by
    refine ⟨?_, hlt_pres x y⟩
    intro hxy
    rcases lt_trichotomy (value w x) (value w y) with hh | hh | hh
    · exact hh
    · exact (lt_irrefl _ ((htie_pres x y hh) ▸ hxy)).elim
    · exact (asymm hxy (hlt_pres y x hh)).elim
  have hSv : value v s < b := by
    have hh := (hbPres s).1 (by simpa [hw] using hs)
    change value (normalize u) s < b
    rw [value_normalize]
    exact (div_lt_iff₀ (total_positive hpos)).2 hh
  have hTv : b < value v t := by
    have hh := (hbPres t).2 (by simpa [hw] using ht)
    change b < value (normalize u) t
    rw [value_normalize]
    exact (lt_div_iff₀ (total_positive hpos)).2 hh
  have hbrV (x : Bundle G) : value v x ≤ value v s ∨ value v t ≤ value v x := by
    rcases hbr x with hxs | htx
    · exact Or.inl (le_of_not_gt fun H => (not_lt_of_ge hxs) ((hRank s x).1 H))
    · exact Or.inr (le_of_not_gt fun H => (not_lt_of_ge htx) ((hRank x t).1 H))
  have hz : b * (1 - value v s) ≠ (1 - b) * value v t := by
    have hU : budgetContrast b u sᶜ t ≠ 0 := by
      dsimp only [u]
      rw [budgetContrast_affine, hzero, zero_add]
      exact mul_ne_zero hε.ne' hd'
    intro hyp
    have hVc : value v sᶜ = 1 - value v s := by rw [value_compl, normalize_total hpos]
    rw [← hVc] at hyp
    change b * value (normalize u) sᶜ = (1 - b) * value (normalize u) t at hyp
    rw [value_normalize, value_normalize] at hyp
    apply hU
    unfold budgetContrast
    rw [← mul_div_assoc, ← mul_div_assoc] at hyp
    exact sub_eq_zero.mpr ((div_left_inj' (total_positive hpos).ne').mp hyp)
  have hcOld (r : Bundle G) :
      ∃ u, value v u = value v r ∧ BlocksImprovements v₁ v₂ v u := by
    obtain ⟨S, hS, hC⟩ := F.exists_canonical hwall hTie hcmp hopp r
    exact ⟨S, htie_pres S r hS, ⟨fun x hx => hlt_pres _ _ (hC.1 x hx),
      fun x hx => hlt_pres _ _ (hC.2 x hx)⟩⟩
  obtain ⟨q, hq, S, hCE⟩ :=
    (scalar_at_nontying_brackets hb hb' (fun g => (normalize_pos hpos g).le)
      (normalize_total hpos) hSv hTv hbrV
      (fun x y hh => (hcmp x y ((hRank x y).1 hh)).1)
      (fun x y hh => (hcmp x y ((hRank x y).1 hh)).2)
      ⟨hcOld s, hcOld t⟩).2 hz
  exact ⟨_, ⟨v, normalize_pos hpos, (fun i k hik => by
      change value (normalize u) (F.block i) = value (normalize u) (F.block k)
      simp only [value_normalize, hwall_u hik]), hRank, q, hq, rfl⟩, S, hCE⟩

private lemma scalar_perturb_off_wall_near [Nonempty G] {b : ℝ} {v₁ v₂ w : G → ℝ} {s t : Bundle G}
    (h : F.Hypotheses v₁ v₂ w) (hw : value w univ = 1)
    (hb : 0 < b) (hbh : b < 1 / 2)
    (hs : value w s < b) (ht : b < value w t)
    (hbr : ∀ u : Bundle G, value w u ≤ value w s ∨ value w t ≤ value w u)
    (hzero : budgetContrast b w sᶜ t = 0)
    (hnorm : ∀ d, F.Wall d → budgetContrast b d sᶜ t = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ u : G → ℝ, ∃ c : ℝ, ∃ S : Bundle G,
      (∀ g, 0 < u g) ∧ (∀ g, |u g - w g| < δ) ∧ 0 < c ∧
      CE b v₁ v₂ (fun g => c * u g) S := by
  rcases h with ⟨_, _, hInj, _, hp, hwall, _, hTie, hcmp, hopp⟩
  obtain ⟨hSa, hTw, hCounts⟩ := F.counts_of_contrast_wall hb hbh sᶜ t hnorm
  obtain ⟨A, hA, hAu⟩ := F.canonical_at_level hwall hTie hopp sᶜ
  obtain ⟨T, hT, hTu⟩ := F.canonical_at_level hwall hTie hopp t
  have hAuW : F.Whole A := F.whole_of_tie hSa (hTie sᶜ A hA.symm)
  have hTuW : F.Whole T := F.whole_of_tie hTw (hTie t T hT.symm)
  have hTne : T.Nonempty := by
    by_contra hh
    have hT' := Finset.not_nonempty_iff_eq_empty.mp hh
    rw [hT', show value w (∅ : Bundle G) = 0 by simp [value]] at hT
    linarith
  have hc (j : J) :
      b * ((F.full A j).card : ℝ) = (1 - b) * ((F.full T j).card : ℝ) := by
    rw [(hTie A sᶜ hA).2.2 j, (hTie T t hT).2.2 j]
    exact hCounts j
  let d : G → ℝ := fun g => -v₁ g
  have hd : 0 < budgetContrast b d A T :=
    F.contrast_pos_of_whole hb hbh hInj hwall hAuW hTuW hTne
      (fun x hx => (hAu x hx).1) (fun x hx => (hTu x hx).1) hc
  obtain ⟨ε, hε, hNear, hpos, hPres, hbPres⟩ := exists_perturbation_within hp d b δ hδ
  let u : G → ℝ := fun g => w g + ε * d g
  let v : G → ℝ := normalize u
  have hRank (x y : Bundle G) (hxy : value w x < value w y) :
      value v x < value v y :=
    (normalize_lt_iff hpos x y).2 (hPres x y hxy)
  have hTieLe (x y : Bundle G) (hxy : value w x = value w y) (hval : value v₁ y ≤ value v₁ x) :
      value v x ≤ value v y := by
    apply (normalize_le_iff hpos x y).2
    dsimp only [u, d]
    rw [value_affine, value_affine, hxy, value_at_neg, value_at_neg]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (neg_le_neg hval) hε.le) _
  have hAv : value w Aᶜ = value w s := by rw [value_compl, hA, value_compl]; ring
  have hTv : b < value v T := by
    have H := (hbPres T).2 (by simpa [hw, hT] using ht)
    change b < value (normalize u) T
    rw [value_normalize]
    exact (lt_div_iff₀ (total_positive hpos)).2 H
  have hbrV (x : Bundle G) (hx : value v x < value v T) :
      value v x ≤ value v Aᶜ := by
    rcases hbr x with hL | hR
    · rw [← hAv] at hL
      rcases lt_or_eq_of_le hL with hLt | hEq
      · exact (hRank x Aᶜ hLt).le
      · apply hTieLe x Aᶜ hEq
        have he : value w xᶜ = value w A := by
          rw [value_compl, hEq, value_compl]
          ring
        have hv := (hAu xᶜ he).1
        rw [value_compl] at hv ⊢
        linarith
    · rw [← hT] at hR
      rcases lt_or_eq_of_le hR with hLt | hEq
      · exact (asymm hx (hRank T x hLt)).elim
      · exact ((not_lt_of_ge (hTieLe T x hEq (hTu x hEq.symm).1)) hx).elim
  have hBlock : BlocksImprovements v₁ v₂ v T := by
    constructor
    · intro x hx
      apply hRank
      by_contra! hLe
      rcases lt_or_eq_of_le hLe with hLt | hEq
      · exact ((not_lt_of_ge (hcmp x T hLt).1.le) hx).elim
      · exact ((not_lt_of_ge (hTu x hEq).1) hx).elim
    · intro x hx
      apply hRank
      by_contra! hLe
      rcases lt_or_eq_of_le hLe with hLt | hEq
      · exact ((not_lt_of_ge (hcmp x Tᶜ hLt).2.le) hx).elim
      · have he : value w xᶜ = value w T := by
          rw [value_compl, hEq, value_compl]
          ring
        have hV := (hTu xᶜ he).2
        rw [value_compl] at hV hx
        linarith
  have hz : budgetContrast b w A T = 0 := by
    simpa only [budgetContrast, hA, hT] using hzero
  have hPos : 0 < budgetContrast b u A T := by
    dsimp only [u]
    rw [budgetContrast_affine, hz, zero_add]
    exact mul_pos hε hd
  have hStrict : (1 - b) * value v T < b * (1 - value v Aᶜ) := by
    have hVc : value v A = 1 - value v Aᶜ := by
      have hs := value_compl v Aᶜ
      rw [compl_compl, normalize_total hpos] at hs
      exact hs
    rw [← hVc]
    have hA' : value v A = value u A / value u univ := value_normalize u A
    have hT' : value v T = value u T / value u univ := value_normalize u T
    rw [hA', hT', ← mul_div_assoc, ← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right (total_positive hpos)).2 (sub_pos.mp hPos)
  have H := scalar_above hb (fun g => (normalize_pos hpos g).le)
    (normalize_total hpos) hTv hbrV hStrict hBlock
  let c := b / value v T / value u univ
  refine ⟨u, c, T, hpos, hNear, div_pos (div_pos hb (lt_trans hb hTv)) (total_positive hpos), ?_⟩
  have hh : (fun g => (b / value v T) * v g) = fun g => c * u g := by
    funext g
    dsimp only [v, normalize, c]
    ring
  rw [hh] at H
  exact H


private lemma scalar_perturb_off_wall [Nonempty G] {b : ℝ} {v₁ v₂ w : G → ℝ} {s t : Bundle G}
    (h : F.Hypotheses v₁ v₂ w) (hw : value w univ = 1)
    (hb : 0 < b) (hbh : b < 1 / 2)
    (hs : value w s < b) (ht : b < value w t)
    (hbr : ∀ u : Bundle G, value w u ≤ value w s ∨ value w t ≤ value w u)
    (hzero : budgetContrast b w sᶜ t = 0)
    (hnorm : ∀ d, F.Wall d → budgetContrast b d sᶜ t = 0) :
    ∃ p : G → ℝ, ∃ S : Bundle G, CE b v₁ v₂ p S := by
  obtain ⟨u, c, S, _, _, _, hCE⟩ :=
    F.scalar_perturb_off_wall_near h hw hb hbh hs ht hbr hzero hnorm 1 (by norm_num)
  exact ⟨_, S, hCE⟩

private lemma relative_face_normalize_iff [Nonempty G] {w p : G → ℝ} (hw : ∀ g, 0 < w g) :
    F.ScaledOnFace (normalize w) p ↔ F.ScaledOnFace w p := by
  constructor <;> rintro ⟨u, hu, huw, hr, q, hq, he⟩
  · exact ⟨u, hu, huw, (fun s t => (hr s t).trans (normalize_lt_iff hw s t)), q, hq, he⟩
  · exact ⟨u, hu, huw, (fun s t => (hr s t).trans (normalize_lt_iff hw s t).symm), q, hq, he⟩

lemma hypotheses_normalize [Nonempty G] {v₁ v₂ w : G → ℝ} (h : F.Hypotheses v₁ v₂ w) :
    F.Hypotheses v₁ v₂ (normalize w) := by
  rcases h with ⟨h₁, h₂, hi₁, hi₂, hp, hWall, hn, ht, hc, hopp⟩
  refine ⟨h₁, h₂, hi₁, hi₂, normalize_pos hp, ?_, hn, ?_, ?_, hopp⟩
  · intro i k h
    exact (normalize_eq_iff hp _ _).2 (hWall h)
  · intro s t hh
    exact ht s t ((normalize_eq_iff hp s t).1 hh)
  · intro s t hh
    exact hc s t ((normalize_lt_iff hp s t).1 hh)

/-- The equal-budget assertion for the original unnormalized market. -/
theorem equal_budget [Nonempty G] {v₁ v₂ w : G → ℝ} (h : F.Hypotheses v₁ v₂ w) :
    (∃ p : G → ℝ, ∃ s : Bundle G, CE (1 / 2) v₁ v₂ p s) ↔
      F.outside = ∅ ∧ ∀ j, Even (F.members j).card :=
  F.equal_budget_iff (F.hypotheses_normalize h) (normalize_total h.2.2.2.2.1)

private lemma face_prices_or_forced_brackets [Nonempty G] {b : ℝ} {v₁ v₂ w : G → ℝ}
    (h : F.Hypotheses v₁ v₂ w) (hw : value w univ = 1) (hb : 0 < b) (hb' : b < 1) :
    (∃ p : G → ℝ, F.ScaledOnFace w p ∧ ∃ S : Bundle G, CE b v₁ v₂ p S) ∨
      (∃ s t : Bundle G, value w s < b ∧ b < value w t ∧
        (∀ u : Bundle G, value w u ≤ value w s ∨ value w t ≤ value w u) ∧
        budgetContrast b w sᶜ t = 0 ∧
        (∀ d : G → ℝ, F.Wall d → budgetContrast b d sᶜ t = 0)) := by
  have ⟨_, _, _, _, hp, hwall, _, ht, hcmp, hopp⟩ := h
  by_cases he : ∃ s : Bundle G, value w s = b
  · left
    obtain ⟨s, hs⟩ := he
    obtain ⟨S, hS, hcan⟩ := F.exists_canonical hwall ht hcmp hopp s
    refine ⟨w, ⟨w, hp, hwall, (fun _ _ => Iff.rfl), 1, by norm_num, ?_⟩, S, ?_⟩
    · funext g
      simp
    · exact scalar_at_level (fun g => (hp g).le) hw (hS.trans hs) hcan
  · have he' : ∀ s : Bundle G, value w s ≠ b := fun s hs => he ⟨s, hs⟩
    obtain ⟨s, t, hs, ht', hbr⟩ := exists_brackets hb hb' hw he'
    by_cases hz : budgetContrast b w sᶜ t = 0
    · by_cases hAll : ∀ d : G → ℝ, F.Wall d → budgetContrast b d sᶜ t = 0
      · exact Or.inr ⟨s, t, hs, ht', hbr, hz, hAll⟩
      · push_neg at hAll
        obtain ⟨d, hd, hd'⟩ := hAll
        exact Or.inl (F.scalar_perturb_on_wall h hw hb hb' hs ht' hbr hz d hd hd')
    · left
      have hm : b * (1 - value w s) ≠ (1 - b) * value w t := by
        simpa only [budgetContrast, value_compl, hw, sub_ne_zero] using hz
      obtain ⟨q, hq, S, hCE⟩ :=
        (scalar_at_nontying_brackets hb hb' (fun g => (hp g).le) hw hs ht' hbr
          (fun x y hh => (hcmp x y hh).1) (fun x y hh => (hcmp x y hh).2)
          ⟨F.exists_canonical hwall ht hcmp hopp s, F.exists_canonical hwall ht hcmp hopp t⟩).2 hm
      exact ⟨_, ⟨w, hp, hwall, (fun _ _ => Iff.rfl), q, hq, rfl⟩, S, hCE⟩

private lemma below_half_exists [Nonempty G] {b : ℝ} {v₁ v₂ w : G → ℝ}
    (h : F.Hypotheses v₁ v₂ w) (hb : 0 < b) (hb' : b < 1 / 2) :
    ∃ p : G → ℝ, ∃ s : Bundle G, CE b v₁ v₂ p s := by
  have hn := F.hypotheses_normalize h
  have htw := normalize_total h.2.2.2.2.1
  rcases F.face_prices_or_forced_brackets hn htw hb (by linarith) with hFace | hForce
  · obtain ⟨p, _, S, hc⟩ := hFace
    exact ⟨p, S, hc⟩
  · obtain ⟨s, t, hs, ht, hbr, hz, hWall⟩ := hForce
    exact F.scalar_perturb_off_wall hn htw hb hb' hs ht hbr hz hWall

lemma hypotheses_swap {v₁ v₂ w : G → ℝ} (h : F.Hypotheses v₁ v₂ w) :
    F.Hypotheses v₂ v₁ w := by
  rcases h with ⟨h₁, h₂, hi₁, hi₂, hp, hWall, hn, ht, hc, hopp⟩
  exact ⟨h₂, h₁, hi₂, hi₁, hp, hWall, hn, ht, fun s t hst => (hc s t hst).symm,
    fun i k h => (hopp h.symm).symm⟩

/-- Main existence statement for every unequal positive budget with no additional
market hypotheses beyond the disjoint-family assumptions. -/
theorem unequal_budget_exists [Nonempty G] {b : ℝ} {v₁ v₂ w : G → ℝ}
    (h : F.Hypotheses v₁ v₂ w) (hb : 0 < b) (hb' : b < 1) (he : b ≠ 1 / 2) :
    ∃ p : G → ℝ, ∃ s : Bundle G, CE b v₁ v₂ p s := by
  rcases lt_or_gt_of_ne he with hl | hh
  · exact F.below_half_exists h hb hl
  · obtain ⟨p, s, hc⟩ := F.below_half_exists (F.hypotheses_swap h)
      (show 0 < 1 - b by linarith) (show 1 - b < 1 / 2 by linarith)
    exact ⟨p, sᶜ, by simpa using ce_swap hc⟩


/-- Prices proportional to a common-face valuation, or to a positive item-value
vector within the prescribed coordinate distance of the normalized common proxy. -/
def PricingNear (w p : G → ℝ) (δ : ℝ) : Prop :=
  F.ScaledOnFace w p ∨
    ∃ u : G → ℝ, (∀ g, 0 < u g) ∧ (∀ g, |u g - normalize w g| < δ) ∧
      ∃ c : ℝ, 0 < c ∧ p = fun g => c * u g

private theorem below_half_exists_near [Nonempty G] {b : ℝ} {v₁ v₂ w : G → ℝ}
    (h : F.Hypotheses v₁ v₂ w) (hb : 0 < b) (hb' : b < 1 / 2)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ p : G → ℝ, F.PricingNear w p δ ∧ ∃ S : Bundle G, CE b v₁ v₂ p S := by
  have hn := F.hypotheses_normalize h
  have htw := normalize_total h.2.2.2.2.1
  rcases F.face_prices_or_forced_brackets hn htw hb (by linarith) with hFace | hForce
  · obtain ⟨p, hP, S, hc⟩ := hFace
    exact ⟨p, Or.inl ((F.relative_face_normalize_iff h.2.2.2.2.1).1 hP), S, hc⟩
  · obtain ⟨s, t, hs, ht, hbr, hz, hWall⟩ := hForce
    obtain ⟨u, c, S, hPos, hNear, hC, hCE⟩ :=
      F.scalar_perturb_off_wall_near hn htw hb hb' hs ht hbr hz hWall δ hδ
    exact ⟨_, Or.inr ⟨u, hPos, hNear, c, hC, rfl⟩, S, hCE⟩

/-- Strengthening of the existence theorem recording the arbitrary closeness to
the common face stated in the paper. -/
theorem unequal_budget_exists_near [Nonempty G] {b : ℝ} {v₁ v₂ w : G → ℝ}
    (h : F.Hypotheses v₁ v₂ w) (hb : 0 < b) (hb' : b < 1) (he : b ≠ 1 / 2)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ p : G → ℝ, F.PricingNear w p δ ∧ ∃ S : Bundle G, CE b v₁ v₂ p S := by
  rcases lt_or_gt_of_ne he with hl | hh
  · exact F.below_half_exists_near h hb hl δ hδ
  · obtain ⟨p, hp, S, hCE⟩ := F.below_half_exists_near (F.hypotheses_swap h)
      (show 0 < 1 - b by linarith) (show 1 - b < 1 / 2 by linarith) δ hδ
    exact ⟨p, hp, Sᶜ, by simpa using ce_swap hCE⟩

/-- The forbidden shares for a normalized family-size cap. -/
def Exceptional (m : ℕ) (b : ℝ) : Prop :=
  ∃ k a : ℕ, 0 < k ∧ k < a ∧ a ≤ m ∧
    (b = (k : ℝ) / ((a : ℝ) + (k : ℝ)) ∨ b = (a : ℝ) / ((a : ℝ) + (k : ℝ)))

private lemma exceptional_symm {m : ℕ} {b : ℝ} (h : Exceptional m (1 - b)) : Exceptional m b := by
  obtain ⟨k, a, hk, hka, ham, hd⟩ := h
  have hpos : (0 : ℝ) < (a : ℝ) + (k : ℝ) := by positivity
  have hs : (a : ℝ) / ((a : ℝ) + (k : ℝ)) + (k : ℝ) / ((a : ℝ) + (k : ℝ)) = 1 := by
    rw [← add_div, div_self hpos.ne']
  exact ⟨k, a, hk, hka, ham, hd.elim (fun he => Or.inr (by linarith)) (fun he => Or.inl (by linarith))⟩

private lemma face_prices_lower_half [Nonempty G] {m : ℕ} {b : ℝ} {v₁ v₂ w : G → ℝ}
    (h : F.Hypotheses v₁ v₂ w) (hcap : ∀ j, (F.members j).card ≤ m)
    (hb : 0 < b) (hb' : b < 1 / 2) (hex : ¬ Exceptional m b) :
    ∃ p : G → ℝ, F.ScaledOnFace w p ∧ ∃ s : Bundle G, CE b v₁ v₂ p s := by
  have hn := F.hypotheses_normalize h
  have hp := h.2.2.2.2.1
  have htw := normalize_total hp
  rcases F.face_prices_or_forced_brackets hn htw hb (by linarith) with hFace | hForce
  · obtain ⟨p, hp, S, hCE⟩ := hFace
    exact ⟨p, (F.relative_face_normalize_iff h.2.2.2.2.1).1 hp, S, hCE⟩
  · exfalso
    obtain ⟨s, t, hs, ht, hbr, hz, hWall⟩ := hForce
    obtain ⟨_, Ht, hCounts⟩ := F.counts_of_contrast_wall hb hb' sᶜ t hWall
    have hne : t.Nonempty := by
      by_contra hh
      rw [Finset.not_nonempty_iff_eq_empty.mp hh, show value (normalize w) (∅ : Bundle G) = 0 by simp [value]] at ht
      linarith
    obtain ⟨j, hj⟩ := F.whole_has_full_block Ht hne
    have hc : (F.full sᶜ j).card ≤ m :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (hcap j)
    obtain ⟨hle, ha, hfrac⟩ := exceptional_share_of_counts hb hb' hj.card_pos hc (hCounts j)
    exact hex ⟨_, _, hj.card_pos, hle, ha, Or.inl hfrac⟩

/-- Outside the paper's exceptional set, scaled common-face prices suffice. -/
theorem face_prices_outside_exception [Nonempty G] {m : ℕ} {b : ℝ} {v₁ v₂ w : G → ℝ}
    (h : F.Hypotheses v₁ v₂ w) (hcap : ∀ j, (F.members j).card ≤ m)
    (hb : 0 < b) (hb' : b < 1) (he : b ≠ 1 / 2) (hex : ¬ Exceptional m b) :
    ∃ p : G → ℝ, F.ScaledOnFace w p ∧ ∃ s : Bundle G, CE b v₁ v₂ p s := by
  rcases lt_or_gt_of_ne he with hl | hh
  · exact F.face_prices_lower_half h hcap hb hl hex
  · obtain ⟨p, hp, s, hc⟩ := F.face_prices_lower_half (F.hypotheses_swap h) hcap
      (show 0 < 1 - b by linarith) (show 1 - b < 1 / 2 by linarith)
      (fun h => hex (exceptional_symm h))
    exact ⟨p, hp, sᶜ, by simpa using ce_swap hc⟩

end Families

namespace Sharpness

abbrev Goods (a : ℕ) := Fin a ⊕ Unit

def partition (a : ℕ) : Families (Goods a) Unit (Fin a) where
  block i := {Sum.inl i}
  family _ := ()
  nonempty _ := Finset.singleton_nonempty _
  disjoint := by
    intro i j h
    simpa using h.symm

def witness (a k : ℕ) : Goods a → ℝ :=
  Sum.elim (fun _ => 1) (fun _ => (k : ℝ) - 1 / 2)

private def signal (a : ℕ) : Goods a → ℝ :=
  Sum.elim (fun i => (2 : ℝ)^i.val) (fun _ => 0)

private lemma value_sum_items {a : ℕ} (L : Fin a → ℝ) (R : Unit → ℝ) (s : Bundle (Goods a)) :
    value (Sum.elim L R) s = (∑ i ∈ s.toLeft, L i) + ∑ i ∈ s.toRight, R i := by
  simpa only [value, Finset.toLeft_disjSum_toRight] using
    (Finset.sum_sumElim s.toLeft s.toRight L R)

private lemma value_witness {a k : ℕ} (s : Bundle (Goods a)) :
    value (witness a k) s = (s.toLeft.card : ℝ) + (s.toRight.card : ℝ) * ((k : ℝ) - 1 / 2) := by
  change value (Sum.elim (fun _ : Fin a => (1 : ℝ)) (fun _ : Unit => (k : ℝ) - 1 / 2)) s = _
  rw [value_sum_items]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma right_shape {a : ℕ} (s : Bundle (Goods a)) :
    s.toRight = ∅ ∨ s.toRight = {()} := by
  apply Finset.subset_singleton_iff.mp
  intro i _
  cases i
  simp

private lemma matching_cards_of_tie {a k : ℕ} {s t : Bundle (Goods a)}
    (h : value (witness a k) s = value (witness a k) t) :
    s.toLeft.card = t.toLeft.card ∧ s.toRight = t.toRight := by
  rw [value_witness, value_witness] at h
  rcases right_shape s with hs | hs <;> rcases right_shape t with ht | ht
  · simp only [hs, ht, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero] at h
    exact ⟨by exact_mod_cast h, hs.trans ht.symm⟩
  · exfalso
    simp only [hs, ht, Finset.card_empty, Finset.card_singleton, Nat.cast_zero, Nat.cast_one,
      zero_mul, one_mul, add_zero] at h
    have hh : 2 * (s.toLeft.card : ℝ) + 1 = 2 * (t.toLeft.card : ℝ) + 2 * k := by linarith
    have hc : 2 * (s.toLeft.card : ℤ) + 1 = 2 * (t.toLeft.card : ℤ) + 2 * k := by exact_mod_cast hh
    omega
  · exfalso
    simp only [hs, ht, Finset.card_empty, Finset.card_singleton, Nat.cast_zero, Nat.cast_one,
      zero_mul, one_mul, add_zero] at h
    have hh : 2 * (t.toLeft.card : ℝ) + 1 = 2 * (s.toLeft.card : ℝ) + 2 * k := by linarith
    have hc : 2 * (t.toLeft.card : ℤ) + 1 = 2 * (s.toLeft.card : ℤ) + 2 * k := by exact_mod_cast hh
    omega
  · simp only [hs, ht, Finset.card_singleton, Nat.cast_one, one_mul] at h
    exact ⟨by exact_mod_cast (add_right_cancel h), hs.trans ht.symm⟩

private lemma partition_wall (a k : ℕ) : (partition a).Wall (witness a k) := by
  intro i j hi
  simp [partition, witness, value]

private lemma partition_members (a : ℕ) (j : Unit) :
    (partition a).members j = univ := by
  cases j
  simp [Families.members, partition]

private lemma partition_full {a : ℕ} (s : Bundle (Goods a)) (j : Unit) :
    (partition a).full s j = s.toLeft := by
  ext i
  rw [Families.mem_full_iff]
  cases j
  simp [partition, Finset.mem_toLeft]

private lemma partition_outside (a : ℕ) :
    (partition a).outside = ({Sum.inr ()} : Bundle (Goods a)) := by
  ext g
  cases g with
  | inl i =>
    simp [Families.outside, partition]
  | inr u =>
    cases u
    simp [Families.outside, partition]

private lemma tie_witness {a k : ℕ} (s t : Bundle (Goods a))
    (he : value (witness a k) s = value (witness a k) t) :
    (partition a).Tie s t := by
  obtain ⟨hl, hr⟩ := matching_cards_of_tie he
  refine ⟨?_, ?_, fun j => by rw [partition_full, partition_full, hl]⟩
  · rw [partition_outside]
    ext g
    cases g with
    | inl i => simp
    | inr u =>
      cases u
      simpa only [Finset.mem_inter, Finset.mem_singleton_self, and_true, ← Finset.mem_toRight] using
        (show () ∈ s.toRight ↔ () ∈ t.toRight by rw [hr])
  · intro i
    right
    exact ⟨Finset.subset_singleton_iff.mp Finset.inter_subset_right,
      Finset.subset_singleton_iff.mp Finset.inter_subset_right⟩

private lemma value_signal {a : ℕ} (s : Bundle (Goods a)) :
    value (signal a) s = ∑ i ∈ s.toLeft, (2 : ℝ)^i.val := by
  change value (Sum.elim (fun i : Fin a => (2 : ℝ)^i.val) (fun _ : Unit => 0)) s = _
  rw [value_sum_items]
  simp

private lemma value_signal_injective_on_ties {a k : ℕ} {s t : Bundle (Goods a)}
    (he : value (witness a k) s = value (witness a k) t)
    (hs : value (signal a) s = value (signal a) t) : s = t := by
  obtain ⟨_, hr⟩ := matching_cards_of_tie he
  rw [value_signal, value_signal] at hs
  have hN : (∑ i ∈ s.toLeft, (2 : ℕ)^i.val) =
      ∑ i ∈ t.toLeft, (2 : ℕ)^i.val := by exact_mod_cast hs
  have H : Finset.equivBitIndices.symm (s.toLeft.map Fin.valEmbedding) =
      Finset.equivBitIndices.symm (t.toLeft.map Fin.valEmbedding) := by
    simpa using hN
  have he' : s.toLeft = t.toLeft := Finset.map_injective _ (Finset.equivBitIndices.symm.injective H)
  rw [← Finset.toLeft_disjSum_toRight (u := s), ← Finset.toLeft_disjSum_toRight (u := t), he', hr]

/-- Strict, genuinely oppositely ordered valuations realizing the sharpness market. -/
theorem witness_has_hypotheses {a k : ℕ} (ha : 2 ≤ a) (hk : 0 < k) :
    ∃ v₁ v₂ : Goods a → ℝ, (partition a).Hypotheses v₁ v₂ (witness a k) := by
  let w := witness a k
  let d := signal a
  have hw : ∀ g, 0 < w g := by
    intro g
    cases g with
    | inl i => norm_num [w, witness]
    | inr u =>
      change 0 < (k : ℝ) - 1 / 2
      have ha : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
  have hEv := ((eventually_affine_positive hw d).and
    (eventually_affine_positive hw (fun g => -d g))).and
    ((eventually_preserves_comparisons w d).and
      (eventually_preserves_comparisons w (fun g => -d g)))
  obtain ⟨ε, hε, ⟨hp₁, hp₂⟩, ⟨hpres₁, hpres₂⟩⟩ := hEv.exists_gt
  let v₁ : Goods a → ℝ := fun g => w g + ε * d g
  let v₂ : Goods a → ℝ := fun g => w g + ε * (-d g)
  refine ⟨v₁, v₂, hp₁, hp₂, ?_, ?_, hw, partition_wall a k, ?_, tie_witness, ?_, ?_⟩
  · intro s t h
    rcases lt_trichotomy (value w s) (value w t) with hlt | he | hgt
    · exact ((hpres₁ s t hlt).ne h).elim
    · apply value_signal_injective_on_ties he
      dsimp only [v₁] at h
      rw [value_affine, value_affine, he] at h
      exact mul_left_cancel₀ hε.ne' (add_left_cancel h)
    · exact ((hpres₁ t s hgt).ne h.symm).elim
  · intro s t h
    rcases lt_trichotomy (value w s) (value w t) with hlt | he | hgt
    · exact ((hpres₂ s t hlt).ne h).elim
    · apply value_signal_injective_on_ties he
      dsimp only [v₂] at h
      rw [value_affine, value_affine, value_at_neg, value_at_neg, he] at h
      exact neg_injective (mul_left_cancel₀ hε.ne' (add_left_cancel h))
    · exact ((hpres₂ t s hgt).ne h.symm).elim
  · intro j
    simpa [partition_members] using ha
  · exact fun s t h => ⟨hpres₁ s t h, hpres₂ s t h⟩
  · intro i j _
    simp only [partition, value, Finset.sum_singleton]
    change (1 + ε * d (Sum.inl i) < 1 + ε * d (Sum.inl j)) ↔
      (1 + ε * (-d (Sum.inl j)) < 1 + ε * (-d (Sum.inl i)))
    rw [add_lt_add_iff_left, add_lt_add_iff_left, mul_lt_mul_iff_of_pos_left hε,
      mul_lt_mul_iff_of_pos_left hε]
    exact neg_lt_neg_iff.symm

private lemma witness_no_gap_outside_bracket {a k : ℕ} (z : Bundle (Goods a)) :
    value (witness a k) z ≤ (k : ℝ) - 1 / 2 ∨ (k : ℝ) ≤ value (witness a k) z := by
  rw [value_witness]
  rcases right_shape z with h | h
  · simp only [h, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    by_cases H : z.toLeft.card < k
    · left
      have hc : (z.toLeft.card : ℝ) + 1 ≤ k := by exact_mod_cast H
      linarith
    · exact Or.inr (by exact_mod_cast (le_of_not_gt H))
  · simp only [h, Finset.card_singleton, Nat.cast_one, one_mul]
    by_cases H : z.toLeft.card = 0
    · left
      simp [H]
    · right
      have hc : (1 : ℝ) ≤ z.toLeft.card := by exact_mod_cast (show 1 ≤ z.toLeft.card by omega)
      linarith

private lemma value_of_uniform_family {a : ℕ} {v : Goods a → ℝ} {r : ℝ}
    (h : ∀ i : Fin a, v (Sum.inl i) = r) (s : Bundle (Goods a)) :
    value v s = (s.toLeft.card : ℝ) * r + (s.toRight.card : ℝ) * v (Sum.inr ()) := by
  have Hv : v = Sum.elim (fun i => v (Sum.inl i)) (fun j => v (Sum.inr j)) := by
    funext g
    cases g <;> rfl
  rw [Hv, value_sum_items]
  simp only [Sum.elim_inr]
  simp only [h, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rcases right_shape s with hs | hs <;> simp [hs]

/-- At the prescribed exceptional share, this market cannot be cleared by any
scaled proxy on the common face, even allowing it to vary within the face. -/
theorem witness_no_face_prices {a k : ℕ} (hk : 0 < k) (hka : k < a)
    {v₁ v₂ : Goods a → ℝ}
    (h : (partition a).Hypotheses v₁ v₂ (witness a k)) :
    ¬ ∃ p : Goods a → ℝ, (partition a).ScaledOnFace (witness a k) p ∧
      ∃ s : Bundle (Goods a), CE ((k : ℝ) / ((a : ℝ) + k)) v₁ v₂ p s := by
  classical
  rintro ⟨p, ⟨u, hp, hWall, hRank, q, hq, rfl⟩, S, hCE⟩
  let b : ℝ := (k : ℝ) / ((a : ℝ) + k)
  let v := normalize u
  let i₀ : Fin a := ⟨0, by omega⟩
  let r : ℝ := v (Sum.inl i₀)
  have hUb (i : Fin a) : v (Sum.inl i) = r := by
    have H := hWall (i := i) (k := i₀) rfl
    simp only [partition, value, Finset.sum_singleton] at H
    dsimp only [v, r, normalize]
    rw [H]
  let d : ℝ := v (Sum.inr ())
  have hr : 0 < r := normalize_pos hp _
  have htotal : value v (univ : Bundle (Goods a)) = 1 := normalize_total hp
  obtain ⟨K, _, hK⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Fin a))) (show k ≤ (univ : Finset (Fin a)).card by simpa using hka.le)
  let s : Bundle (Goods a) := (∅ : Finset (Fin a)).disjSum ({()} : Finset Unit)
  let t : Bundle (Goods a) := K.disjSum (∅ : Finset Unit)
  have hs : value (witness a k) s = (k : ℝ) - 1 / 2 := by
    rw [value_witness]
    simp only [s, Finset.toLeft_disjSum, Finset.toRight_disjSum, Finset.card_empty,
      Finset.card_singleton, Nat.cast_zero, Nat.cast_one, one_mul, zero_add]
  have ht : value (witness a k) t = (k : ℝ) := by
    rw [value_witness]
    simp only [t, Finset.toLeft_disjSum, Finset.toRight_disjSum, Finset.card_empty,
      hK, Nat.cast_zero, zero_mul, add_zero]
  have hEU : (a : ℝ) * r + d = 1 := by
    have hu := value_of_uniform_family hUb (univ : Bundle (Goods a))
    simpa [Finset.toLeft_univ, Finset.toRight_univ, d, htotal, eq_comm] using hu
  have hs' : value v s = d := by
    rw [value_of_uniform_family hUb]
    simp only [s, d, Finset.toLeft_disjSum, Finset.toRight_disjSum, Finset.card_empty,
      Finset.card_singleton, Nat.cast_zero, Nat.cast_one, one_mul, zero_mul, zero_add]
  have ht' : value v t = (k : ℝ) * r := by
    rw [value_of_uniform_family hUb]
    simp only [t, Finset.toLeft_disjSum, Finset.toRight_disjSum, Finset.card_empty,
      hK, Nat.cast_zero, zero_mul, add_zero]
  have hR (x y : Bundle (Goods a)) :
      value v x < value v y ↔ value (witness a k) x < value (witness a k) y :=
    (normalize_lt_iff hp x y).trans (hRank x y)
  have hL (x y : Bundle (Goods a)) :
      value v x ≤ value v y ↔ value (witness a k) x ≤ value (witness a k) y := by
    simp only [← not_lt, hR]
  have hst : value v s < value v t := (hR s t).2 (by rw [hs, ht]; linarith)
  have hbr (z : Bundle (Goods a)) : value v z ≤ value v s ∨ value v t ≤ value v z := by
    rw [hL, hL, hs, ht]
    exact witness_no_gap_outside_bracket z
  have Htie : b * (1 - value v s) = (1 - b) * value v t := by
    rw [hs', ht']
    have he' : 1 - d = (a : ℝ) * r := by linarith
    rw [he']
    have hD : (a : ℝ) + (k : ℝ) ≠ 0 := by
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    dsimp only [b]
    field_simp [hD]
    ring
  have hv₁ (x y : Bundle (Goods a)) (hxy : value v x < value v y) :
      value v₁ x < value v₁ y := (h.2.2.2.2.2.2.2.2.1 x y ((hR x y).1 hxy)).1
  have hv₂ (x y : Bundle (Goods a)) (hxy : value v x < value v y) :
      value v₂ x < value v₂ y := (h.2.2.2.2.2.2.2.2.1 x y ((hR x y).1 hxy)).2
  have hT0 : 0 < value v t := by
    rw [ht']
    exact mul_pos (by exact_mod_cast hk) hr
  have hS0 : 0 < 1 - value v s := by
    rw [hs', show 1 - d = (a : ℝ) * r by linarith]
    exact mul_pos (by exact_mod_cast (show 0 < a by omega)) hr
  have heP : (fun g => q * u g) = (fun g => (q * value u univ) * v g) := by
    funext g
    dsimp only [v, normalize]
    have hn := (total_positive hp).ne'
    field_simp [hn]
    ring
  rw [heP] at hCE
  exact no_scalar_at_bracket_tie hv₁ hv₂ htotal hst hbr Htie hT0 hS0 _
    (mul_nonneg hq (total_positive hp).le) S hCE

/-- Each listed share, below or above one half, has a market witnessing failure of
the common-face pricing class. Together with face_prices_outside_exception this
is the sharp characterization. -/
theorem every_exception_is_realized {m : ℕ} {b : ℝ} (he : Families.Exceptional m b) :
    ∃ a k : ℕ, a ≤ m ∧ ∃ v₁ v₂ : Goods a → ℝ,
      (partition a).Hypotheses v₁ v₂ (witness a k) ∧
      (∀ j, ((partition a).members j).card ≤ m) ∧
      ¬ ∃ p : Goods a → ℝ, (partition a).ScaledOnFace (witness a k) p ∧
        ∃ s : Bundle (Goods a), CE b v₁ v₂ p s := by
  obtain ⟨k, a, hk, hka, hm, hB⟩ := he
  obtain ⟨v₁, v₂, h⟩ := witness_has_hypotheses (show 2 ≤ a by omega) hk
  have hcap : ∀ j, ((partition a).members j).card ≤ m := by
    intro j
    simpa [partition_members] using hm
  have hzero := witness_no_face_prices hk hka h
  rcases hB with hB | hB
  · exact ⟨a, k, hm, v₁, v₂, h, hcap, hB ▸ hzero⟩
  · refine ⟨a, k, hm, v₂, v₁, (partition a).hypotheses_swap h, hcap, ?_⟩
    rintro ⟨p, hp, s, hCE⟩
    have hb : 1 - b = (k : ℝ) / ((a : ℝ) + k) := by
      rw [hB]
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      field_simp [show (a : ℝ) + (k : ℝ) ≠ 0 by positivity]
    have H := ce_swap hCE
    rw [hb] at H
    exact hzero ⟨p, hp, sᶜ, H⟩

end Sharpness

#print axioms Families.equal_budget
#print axioms Families.unequal_budget_exists
#print axioms Families.face_prices_outside_exception
#print axioms Sharpness.every_exception_is_realized

#print axioms Families.unequal_budget_exists_near

end MathProofs.DisjointBundleExchange

