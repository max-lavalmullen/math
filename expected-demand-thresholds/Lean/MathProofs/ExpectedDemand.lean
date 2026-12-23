import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Forall2
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Expected-demand thresholds

Finite Poisson-binomial optimization, deterministic uniform-order averaging,
and the prophet bound. These are supporting results for the complete
formalization indexed by `MathProofs.ExpectedDemandThresholds`.
-/

namespace ExpectedDemand

noncomputable section

/-- For independent Bernoulli trials with parameters in the list, integrate a
function of their success count. No probability space is needed to define the
finite polynomial. -/
def bernCount : List ℝ → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | p :: ps, f => (1 - p) * bernCount ps f + p * bernCount ps (fun j => f (j + 1))

@[simp] theorem bernCount_nil (f : ℕ → ℝ) : bernCount [] f = f 0 := rfl

theorem bernCount_cons (p : ℝ) (ps : List ℝ) (f : ℕ → ℝ) :
    bernCount (p :: ps) f =
      (1 - p) * bernCount ps f + p * bernCount ps (fun j => f (j + 1)) := rfl

/-- Admission chance for a qualifier with j qualifying rivals. -/
noncomputable def admission (k j : ℕ) : ℝ :=
  min 1 ((k : ℝ) / ((j : ℝ) + 1))

/-- Utilization of k places if j observations qualify. -/
noncomputable def utilization (k j : ℕ) : ℝ :=
  (min j k : ℕ) / (k : ℝ)

theorem bernCount_nonneg (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (ps : List ℝ) (hp : ∀ p ∈ ps, p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernCount ps f := by
  induction ps generalizing f with
  | nil => exact hf 0
  | cons p ps ih =>
      have hpl : 0 ≤ p := (hp p (by simp)).1
      have hpu : p ≤ 1 := (hp p (by simp)).2
      have hps : ∀ q ∈ ps, q ∈ Set.Icc (0 : ℝ) 1 :=
        fun q hq => hp q (List.mem_cons_of_mem _ hq)
      rw [bernCount_cons]
      exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr hpu) (ih f hf hps))
        (mul_nonneg hpl (ih (fun j => f (j + 1)) (fun j => hf _) hps))

/-- Monotonicity in the payoff for fixed valid Bernoulli parameters. -/
theorem bernCount_mono
    (ps : List ℝ) (hp : ∀ p ∈ ps, p ∈ Set.Icc (0 : ℝ) 1)
    (f g : ℕ → ℝ) (hfg : ∀ j, f j ≤ g j) :
    bernCount ps f ≤ bernCount ps g := by
  induction ps generalizing f g with
  | nil => exact hfg 0
  | cons p ps ih =>
      have hpl : 0 ≤ p := (hp p (by simp)).1
      have hpu : p ≤ 1 := (hp p (by simp)).2
      have hps : ∀ q ∈ ps, q ∈ Set.Icc (0 : ℝ) 1 :=
        fun q hq => hp q (List.mem_cons_of_mem _ hq)
      simp only [bernCount_cons]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih hps f g hfg) (sub_nonneg.mpr hpu))
        (mul_le_mul_of_nonneg_left
          (ih hps (fun j => f (j + 1)) (fun j => g (j + 1)) (fun j => hfg _)) hpl)

theorem bernCount_const (ps : List ℝ) (c : ℝ) : bernCount ps (fun _ => c) = c := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [bernCount_cons, ih]
      ring

theorem bernCount_add (ps : List ℝ) (f g : ℕ → ℝ) :
    bernCount ps (fun j => f j + g j) = bernCount ps f + bernCount ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
      simp only [bernCount_cons, ih]
      ring

theorem bernCount_mul (ps : List ℝ) (c : ℝ) (f : ℕ → ℝ) :
    bernCount ps (fun j => c * f j) = c * bernCount ps f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
      simp only [bernCount_cons, ih]
      ring

theorem bernCount_sub (ps : List ℝ) (f g : ℕ → ℝ) :
    bernCount ps (fun j => f j - g j) = bernCount ps f - bernCount ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
      simp only [bernCount_cons, ih]
      ring

/-- Second forward difference of the test payoff. -/
def curvature (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  f (j + 2) - 2 * f (j + 1) + f j

/-- Fixing p + q, the expectation is affine in p*q. -/
theorem bernCount_pair (p q : ℝ) (ps : List ℝ) (f : ℕ → ℝ) :
    bernCount (p :: q :: ps) f =
      (1 - (p + q)) * bernCount ps f
      + (p + q) * bernCount ps (fun j => f (j + 1))
      + p * q * bernCount ps (curvature f) := by
  have hcurv : bernCount ps (curvature f) =
      bernCount ps (fun j => f (j + 2)) - 2 * bernCount ps (fun j => f (j + 1)) + bernCount ps f := by
    change bernCount ps (fun j => f (j + 2) - 2 * f (j + 1) + f j) = _
    rw [bernCount_add, bernCount_sub, bernCount_mul]
  simp only [bernCount_cons, hcurv]
  ring

/-- Reordering the independent trials does not change the count distribution. -/
theorem bernCount_perm {ps qs : List ℝ} (h : ps.Perm qs) (f : ℕ → ℝ) :
    bernCount ps f = bernCount qs f := by
  induction h generalizing f with
  | nil => rfl
  | cons p h ih =>
      simp only [bernCount_cons, ih]
  | swap p q ps =>
      simp only [bernCount_pair, add_comm p q, mul_comm p q]
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

theorem bernCount_pairChange
    (p q x y : ℝ) (r : List ℝ) (f : ℕ → ℝ) (h : x + y = p + q) :
    bernCount (x :: y :: r) f - bernCount (p :: q :: r) f =
      (x * y - p * q) * bernCount r (curvature f) := by
  simp only [bernCount_pair, h]
  ring

/-- Pair averaging cannot increase the expectation of a discretely concave
payoff. This is the local step for the binomial utilization bound. -/
theorem bernCount_average_le (p q : ℝ) (r : List ℝ) (f : ℕ → ℝ)
    (hp : ∀ x ∈ r, x ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ j, curvature f j ≤ 0) :
    bernCount ((p + q) / 2 :: (p + q) / 2 :: r) f ≤ bernCount (p :: q :: r) f := by
  have hcurv : bernCount r (curvature f) ≤ 0 := by
    have h := bernCount_mono r hp (curvature f) (fun _ => 0) hf
    simpa only [bernCount_const] using h
  have hprod : 0 ≤ ((p + q) / 2) * ((p + q) / 2) - p * q := by
    nlinarith [sq_nonneg (p - q)]
  apply sub_nonpos.mp
  rw [bernCount_pairChange _ _ _ _ _ _ (by ring)]
  exact mul_nonpos_of_nonneg_of_nonpos hprod hcurv

/-- The lower endpoint at fixed combined probability. -/
noncomputable def boundaryLow (p q : ℝ) : ℝ := max 0 (p + q - 1)

theorem boundary_parameters (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    boundaryLow p q ∈ Set.Icc (0 : ℝ) 1 ∧
    p + q - boundaryLow p q ∈ Set.Icc (0 : ℝ) 1 ∧
    (boundaryLow p q = 0 ∨ p + q - boundaryLow p q = 1) ∧
    boundaryLow p q * (p + q - boundaryLow p q) < p * q := by
  rcases hp with ⟨hp0, hp1⟩
  rcases hq with ⟨hq0, hq1⟩
  by_cases h : p + q ≤ 1
  · rw [boundaryLow, max_eq_left (by linarith : p + q - 1 ≤ 0)]
    refine ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith, by linarith⟩, Or.inl rfl, ?_⟩
    rw [zero_mul]
    exact mul_pos hp0 hq0
  · rw [boundaryLow, max_eq_right (by linarith : 0 ≤ p + q - 1)]
    have hi : p + q - (p + q - 1) = 1 := by ring
    rw [hi]
    refine ⟨⟨by linarith, by linarith⟩, ⟨zero_le_one, le_rfl⟩, Or.inr rfl, ?_⟩
    rw [mul_one]
    nlinarith [mul_pos (sub_pos.mpr hp1) (sub_pos.mpr hq1)]

/-- The elementary fixed-mean extremality step: unequal interior coordinates in
a minimizing pair force the affine slope to vanish. -/
theorem bernCount_interiorSlope_zero (p q : ℝ) (r : List ℝ) (f : ℕ → ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hne : p ≠ q)
    (hmin : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      x + y = p + q → bernCount (p :: q :: r) f ≤ bernCount (x :: y :: r) f) :
    bernCount r (curvature f) = 0 := by
  have hm : (p + q) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hp.1, hq.1], by linarith [hp.2, hq.2]⟩
  have ha := sub_nonneg.mpr (hmin _ _ hm hm (by ring))
  rw [bernCount_pairChange _ _ _ _ _ _ (by ring)] at ha
  have hgt : 0 < ((p + q) / 2) * ((p + q) / 2) - p * q := by
    have hs : 0 < (p - q) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith
  obtain ⟨hl, hu, -, hlt⟩ := boundary_parameters p q hp hq
  have hb := sub_nonneg.mpr (hmin _ _ hl hu (by ring))
  rw [bernCount_pairChange _ _ _ _ _ _ (by ring)] at hb
  apply le_antisymm
  · by_contra! hc
    have := mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hc
    linarith
  · by_contra! hc
    have := mul_neg_of_pos_of_neg hgt hc
    linarith

theorem bernCount_boundary_eq (p q : ℝ) (r : List ℝ) (f : ℕ → ℝ)
    (hzero : bernCount r (curvature f) = 0) :
    bernCount (boundaryLow p q :: (p + q - boundaryLow p q) :: r) f =
      bernCount (p :: q :: r) f := by
  apply sub_eq_zero.mp
  rw [bernCount_pairChange _ _ _ _ _ _ (by ring), hzero, mul_zero]


/-- A fixed-mean slice of the Bernoulli parameter cube. -/
def Feasible (n : ℕ) (s : ℝ) (p : List ℝ) : Prop :=
  p.length = n ∧ p.sum = s ∧ ∀ x ∈ p, x ∈ Set.Icc (0 : ℝ) 1

/-- Attainment of the minimum as a property of the parameter vector; the
value being minimized is an independently defined expectation polynomial. -/
def Minimizes (n : ℕ) (s : ℝ) (f : ℕ → ℝ) (p : List ℝ) : Prop :=
  Feasible n s p ∧ ∀ q, Feasible n s q → bernCount p f ≤ bernCount q f

private theorem continuous_tail (n : ℕ) :
    Continuous (fun p : Fin (n + 1) → ℝ => fun i : Fin n => p i.succ) :=
  continuous_pi (fun i => continuous_apply i.succ)

private theorem continuous_listBernCount (n : ℕ) (f : ℕ → ℝ) :
    Continuous (fun p : Fin n → ℝ => bernCount (List.ofFn p) f) := by
  induction n generalizing f with
  | zero => simpa using (continuous_const : Continuous (fun _ : Fin 0 → ℝ => f 0))
  | succ n ih =>
      simp only [List.ofFn_succ, bernCount_cons]
      exact ((continuous_const.sub (continuous_apply 0)).mul
        ((ih f).comp (continuous_tail n))).add
        ((continuous_apply 0).mul ((ih (fun j => f (j + 1))).comp (continuous_tail n)))

private theorem continuous_listSum (n : ℕ) :
    Continuous (fun p : Fin n → ℝ => (List.ofFn p).sum) := by
  induction n with
  | zero => simpa using (continuous_const : Continuous (fun _ : Fin 0 → ℝ => (0 : ℝ)))
  | succ n ih =>
      simp only [List.ofFn_succ, List.sum_cons]
      exact (continuous_apply 0).add (ih.comp (continuous_tail n))

private theorem valid_listOfFn {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ x ∈ List.ofFn p, x ∈ Set.Icc (0 : ℝ) 1 := by
  exact List.forall_mem_ofFn_iff.mpr hp

private def listAsFin {n : ℕ} (xs : List ℝ) (hlen : xs.length = n) : Fin n → ℝ :=
  fun i => xs[i.val]'(by rw [hlen]; exact i.isLt)

private theorem listAsFin_id {n : ℕ} (xs : List ℝ) (hlen : xs.length = n) :
    List.ofFn (listAsFin xs hlen) = xs := by
  subst n
  exact List.ofFn_getElem xs

private theorem listAsFin_valid {n : ℕ} (xs : List ℝ) (h : xs.length = n)
    (hp : ∀ x ∈ xs, x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i, listAsFin xs h i ∈ Set.Icc (0 : ℝ) 1 := by
  have hp' : ∀ x ∈ List.ofFn (listAsFin xs h), x ∈ Set.Icc (0 : ℝ) 1 := by
    rwa [listAsFin_id]
  exact List.forall_mem_ofFn_iff.mp hp' 

private def slice (n : ℕ) (s : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) ∩
    {p | (List.ofFn p).sum = s}

private theorem compact_slice (n : ℕ) (s : ℝ) : IsCompact (slice n s) :=
  (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
    (isClosed_eq (continuous_listSum n) continuous_const)

private theorem feasible_mem {n : ℕ} {s : ℝ} (xs : List ℝ) (hx : Feasible n s xs) :
    listAsFin xs hx.1 ∈ slice n s := by
  refine ⟨fun i _ => listAsFin_valid xs hx.1 hx.2.2 i, ?_⟩
  change (List.ofFn (listAsFin xs hx.1)).sum = s
  rw [listAsFin_id]
  exact hx.2.1

private theorem mem_feasible {n : ℕ} {s : ℝ} {x : Fin n → ℝ} (hx : x ∈ slice n s) :
    Feasible n s (List.ofFn x) :=
  ⟨List.length_ofFn, hx.2, valid_listOfFn x (fun i => hx.1 i (Set.mem_univ i))⟩

theorem exists_minimizer (n : ℕ) (s : ℝ) (f : ℕ → ℝ)
    (h : ∃ p, Feasible n s p) :
    ∃ p, Minimizes n s f p := by
  obtain ⟨p, hpf⟩ := h
  obtain ⟨x, hx, hmin⟩ := (compact_slice n s).exists_isMinOn
    ⟨listAsFin p hpf.1, feasible_mem p hpf⟩ (continuous_listBernCount n f).continuousOn
  refine ⟨List.ofFn x, mem_feasible hx, ?_⟩
  intro q hq
  have hle := isMinOn_iff.mp hmin (listAsFin q hq.1) (feasible_mem q hq)
  change bernCount (List.ofFn x) f ≤ bernCount (List.ofFn (listAsFin q hq.1)) f at hle
  rwa [listAsFin_id] at hle

private theorem perm_sum {p q : List ℝ} (h : p.Perm q) : p.sum = q.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [List.sum_cons, ih]
  | swap p q r => simp only [List.sum_cons]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem feasible_perm {n : ℕ} {s : ℝ} {p q : List ℝ}
    (hp : Feasible n s p) (h : p.Perm q) : Feasible n s q :=
  ⟨h.length_eq.symm.trans hp.1, (perm_sum h).symm.trans hp.2.1,
    fun _ hx => hp.2.2 _ (h.mem_iff.mpr hx)⟩

private theorem minimizes_perm {n : ℕ} {s : ℝ} {f : ℕ → ℝ} {p q : List ℝ}
    (hp : Minimizes n s f p) (h : p.Perm q) : Minimizes n s f q :=
  ⟨feasible_perm hp.1 h, fun _ hz => (bernCount_perm h f).symm.le.trans (hp.2 _ hz)⟩

private theorem perm_two {p q : ℝ} {xs : List ℝ}
    (hp : p ∈ xs) (hq : q ∈ xs) (hneq : p ≠ q) :
    ∃ ys, xs.Perm (p :: q :: ys) := by
  classical
  have hq' : q ∈ xs.erase p := (List.mem_erase_of_ne hneq.symm).mpr hq
  exact ⟨(xs.erase p).erase q,
    (List.perm_cons_erase hp).trans ((List.perm_cons_erase hq').cons p)⟩

private def interior (p : ℝ) : Bool := decide (0 < p ∧ p < 1)

private def nInterior (p : List ℝ) : ℕ := (p.filter interior).length

private theorem nInterior_perm {p q : List ℝ} (h : p.Perm q) :
    nInterior p = nInterior q := (h.filter interior).length_eq

private theorem nInterior_cons_of_mem {p : ℝ} {q : List ℝ}
    (h : p ∈ Set.Ioo (0 : ℝ) 1) : nInterior (p :: q) = 1 + nInterior q := by
  simp [nInterior, interior, Set.mem_Ioo.mp h, Nat.add_comm]

private theorem nInterior_cons_le (p : ℝ) (q : List ℝ) :
    nInterior (p :: q) ≤ 1 + nInterior q := by
  classical
  by_cases h : 0 < p ∧ p < 1 <;> simp [nInterior, interior, h, Nat.add_comm]

private theorem boundary_nInterior_lt (p q : ℝ) (r : List ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    nInterior (boundaryLow p q :: (p + q - boundaryLow p q) :: r) <
      nInterior (p :: q :: r) := by
  rcases (boundary_parameters p q hp hq).2.2.1 with hl | hu
  · rw [hl, nInterior_cons_of_mem hp, nInterior_cons_of_mem hq]
    have h := nInterior_cons_le (p + q - 0) r
    have h0 : ∀ ys, nInterior ((0 : ℝ) :: ys) = nInterior ys := by
      intro ys
      simp [nInterior, interior]
    rw [h0]
    omega
  · rw [hu, nInterior_cons_of_mem hp, nInterior_cons_of_mem hq]
    have h := nInterior_cons_le (boundaryLow p q) ((1 : ℝ) :: r)
    have h1 : nInterior ((1 : ℝ) :: r) = nInterior r := by simp [nInterior, interior]
    rw [h1] at h
    omega

private theorem pair_feasible {n : ℕ} {s p q : ℝ} {r : List ℝ}
    (h : Feasible n s (p :: q :: r)) (x y : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hs : x + y = p + q) :
    Feasible n s (x :: y :: r) := by
  refine ⟨h.1, ?_, ?_⟩
  · have hs' := h.2.1
    simp only [List.sum_cons] at hs' ⊢
    linarith
  · intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with hax | hay | har
    · rwa [hax]
    · rwa [hay]
    · exact h.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ har))

/-- Finite Hoeffding reduction before multiplying out the binomial law:
a fixed-mean minimum admits a vector whose strictly interior entries coincide. -/
theorem exists_minimizer_commonInterior (n : ℕ) (s : ℝ) (f : ℕ → ℝ)
    (hf : ∃ ps, Feasible n s ps) :
    ∃ ps, Minimizes n s f ps ∧
      ∀ p ∈ ps, ∀ q ∈ ps, p ∈ Set.Ioo (0 : ℝ) 1 → q ∈ Set.Ioo (0 : ℝ) 1 → p = q := by
  classical
  obtain ⟨p, hp⟩ := exists_minimizer n s f hf
  let P : ℕ → Prop := fun k => ∃ q, Minimizes n s f q ∧ nInterior q = k
  have hP : ∃ k, P k := ⟨nInterior p, p, hp, rfl⟩
  obtain ⟨ps, hps, hn⟩ := Nat.find_spec hP
  refine ⟨ps, hps, ?_⟩
  intro a ha b hb hai hbi
  by_contra hab
  obtain ⟨r, hr⟩ := perm_two ha hb hab
  have hmin := minimizes_perm hps hr
  have hchange := pair_feasible hmin.1
  have hslope := bernCount_interiorSlope_zero a b r f hai hbi hab
    (fun x y hx hy hs => hmin.2 _ (hchange x y hx hy hs))
  let lo := boundaryLow a b
  let hi := a + b - lo
  have hlo : lo ∈ Set.Icc (0 : ℝ) 1 := (boundary_parameters a b hai hbi).1
  have hhi : hi ∈ Set.Icc (0 : ℝ) 1 := (boundary_parameters a b hai hbi).2.1
  have hbetter : Minimizes n s f (lo :: hi :: r) := by
    refine ⟨hchange lo hi hlo hhi (by dsimp [hi]; ring), ?_⟩
    intro z hz
    rw [show bernCount (lo :: hi :: r) f = bernCount (a :: b :: r) f from
      bernCount_boundary_eq a b r f hslope]
    exact hmin.2 z hz
  have hsmall : nInterior (lo :: hi :: r) < Nat.find hP := by
    rw [← hn, nInterior_perm hr]
    exact boundary_nInterior_lt a b r hai hbi
  exact (Nat.find_min hP hsmall) ⟨lo :: hi :: r, hbetter, rfl⟩


private def squareSum (p : List ℝ) : ℝ := (p.map (fun x => x ^ 2)).sum

@[simp] private theorem squareSum_cons (x : ℝ) (p : List ℝ) :
    squareSum (x :: p) = x ^ 2 + squareSum p := rfl

private theorem continuous_squareSum (n : ℕ) :
    Continuous (fun p : Fin n → ℝ => squareSum (List.ofFn p)) := by
  induction n with
  | zero => simpa [squareSum] using (continuous_const : Continuous (fun _ : Fin 0 → ℝ => (0 : ℝ)))
  | succ n ih =>
      simp only [List.ofFn_succ, squareSum_cons]
      exact ((continuous_apply 0).pow 2).add (ih.comp (continuous_tail n))

private theorem exists_minimizer_minSquare (n : ℕ) (s : ℝ) (f : ℕ → ℝ)
    (hf : ∃ ps, Feasible n s ps) :
    ∃ ps, Minimizes n s f ps ∧ ∀ qs, Minimizes n s f qs → squareSum ps ≤ squareSum qs := by
  obtain ⟨p, hp⟩ := exists_minimizer n s f hf
  let sliceMin := slice n s ∩ {x : Fin n → ℝ | bernCount (List.ofFn x) f = bernCount p f}
  have hcmp : IsCompact sliceMin :=
    (compact_slice n s).inter_right (isClosed_eq (continuous_listBernCount n f) continuous_const)
  have hnonempty : sliceMin.Nonempty := by
    use listAsFin p hp.1.1
    refine ⟨feasible_mem p hp.1, ?_⟩
    change bernCount (List.ofFn (listAsFin p hp.1.1)) f = bernCount p f
    rw [listAsFin_id]
  obtain ⟨x, hx, hx'⟩ := hcmp.exists_isMinOn hnonempty (continuous_squareSum n).continuousOn
  have hx₁ : x ∈ slice n s := hx.1
  have hx₂ : bernCount (List.ofFn x) f = bernCount p f := hx.2
  refine ⟨List.ofFn x, ⟨mem_feasible hx₁, ?_⟩, ?_⟩
  · intro qs hq
    rw [hx₂]
    exact hp.2 _ hq
  · intro qs hq
    have hq' : listAsFin qs hq.1.1 ∈ sliceMin := by
      refine ⟨feasible_mem qs hq.1, ?_⟩
      change bernCount (List.ofFn (listAsFin qs hq.1.1)) f = bernCount p f
      rw [listAsFin_id]
      exact le_antisymm (hq.2 _ hp.1) (hp.2 _ hq.1)
    have hy := isMinOn_iff.mp hx' (listAsFin qs hq.1.1) hq'
    change squareSum (List.ofFn x) ≤ squareSum (List.ofFn (listAsFin qs hq.1.1)) at hy
    rwa [listAsFin_id] at hy

/-- Fixed-mean binomial minimization for every discretely concave payoff.
An auxiliary square-sum minimization among the optimal vectors replaces the
limiting sequence of pair averages in the manuscript. -/
theorem bernCount_binomial_le (n : ℕ) (hn : 0 < n) (s : ℝ) (f : ℕ → ℝ)
    (hf : ∀ j, curvature f j ≤ 0) (ps : List ℝ) (h : Feasible n s ps) :
    bernCount (List.replicate n (s / n)) f ≤ bernCount ps f := by
  obtain ⟨opt, hopt, hsq⟩ := exists_minimizer_minSquare n s f ⟨ps, h⟩
  have heq : ∀ a ∈ opt, ∀ b ∈ opt, a = b := by
    intro a ha b hb
    by_contra hne
    obtain ⟨r, hr⟩ := perm_two ha hb hne
    have hp := minimizes_perm hopt hr
    have ha0 := hopt.1.2.2 a ha
    have hb0 := hopt.1.2.2 b hb
    let c := (a + b) / 2
    have hc : c ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp [c]; linarith [ha0.1, hb0.1], by dsimp [c]; linarith [ha0.2, hb0.2]⟩
    have hcf := pair_feasible hp.1 c c hc hc (by dsimp [c]; ring)
    have hrv : ∀ z ∈ r, z ∈ Set.Icc (0 : ℝ) 1 :=
      fun z hz => hp.1.2.2 z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
    have havg := bernCount_average_le a b r f hrv hf
    have hcmin : Minimizes n s f (c :: c :: r) :=
      ⟨hcf, fun _ hz => havg.trans (hp.2 _ hz)⟩
    have hsqperm : squareSum opt = squareSum (a :: b :: r) :=
      perm_sum (hr.map (fun x => x ^ 2))
    have hsx := hsq _ hcmin
    rw [hsqperm] at hsx
    simp only [squareSum_cons] at hsx
    dsimp [c] at hsx
    have hpos : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith
  have hne : opt ≠ [] := by
    intro hnil
    have hlength := hopt.1.1
    rw [hnil] at hlength
    simp at hlength
    omega
  cases opt with
  | nil => contradiction
  | cons a r =>
      have hu : (a :: r) = List.replicate n a :=
        List.eq_replicate_iff.mpr ⟨hopt.1.1, fun b hb => heq b hb a (by simp)⟩
      have hsum := hopt.1.2.1
      rw [hu, List.sum_replicate, nsmul_eq_mul] at hsum
      have hc : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hn)
      have ha : a = s / n := (eq_div_iff hc).2 (by linarith only [hsum, mul_comm a (n : ℝ)])
      have hmin := hopt.2 ps h
      rwa [hu, ha] at hmin

/-- Larger Bernoulli parameters make the expectation of a decreasing
success-count payoff no larger. -/
theorem bernCount_antitone_params
    (p q : List ℝ) (hp : ∀ x ∈ p, x ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ x ∈ q, x ∈ Set.Icc (0 : ℝ) 1)
    (hpq : List.Forall₂ (· ≤ ·) p q) (f : ℕ → ℝ) (hf : ∀ j, f (j + 1) ≤ f j) :
    bernCount q f ≤ bernCount p f := by
  induction hpq generalizing f with
  | nil => rfl
  | @cons a b p q hab hpq ih =>
      have ha := hp a (by simp)
      have hpp : ∀ x ∈ p, x ∈ Set.Icc (0 : ℝ) 1 :=
        fun x hx => hp x (List.mem_cons_of_mem _ hx)
      have hqq : ∀ x ∈ q, x ∈ Set.Icc (0 : ℝ) 1 :=
        fun x hx => hq x (List.mem_cons_of_mem _ hx)
      have hδ := bernCount_mono q hqq _ _ hf
      have hs := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) (sub_nonpos.mpr hδ)
      have hsub :
          (1 - b) * bernCount q f + b * bernCount q (fun j => f (j + 1)) ≤
          (1 - a) * bernCount q f + a * bernCount q (fun j => f (j + 1)) := by
        nlinarith only [hs]
      simp only [bernCount_cons]
      exact hsub.trans (add_le_add
        (mul_le_mul_of_nonneg_left (ih hpp hqq f hf) (sub_nonneg.mpr ha.2))
        (mul_le_mul_of_nonneg_left
          (ih hpp hqq (fun j => f (j + 1)) (fun j => hf (j + 1))) ha.1))

private theorem sum_le_length (p : List ℝ) (h : ∀ x ∈ p, x ∈ Set.Icc (0 : ℝ) 1) :
    p.sum ≤ p.length := by
  induction p with
  | nil => simp
  | cons a p ih =>
      have ha : a ≤ 1 := (h a (by simp)).2
      have hp := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

theorem exists_raise_mean (p : List ℝ) (h : ∀ x ∈ p, x ∈ Set.Icc (0 : ℝ) 1)
    (s : ℝ) (hl : p.sum ≤ s) (hu : s ≤ p.length) :
    ∃ q, Feasible p.length s q ∧ List.Forall₂ (· ≤ ·) p q := by
  induction p generalizing s with
  | nil =>
      have hs : s = 0 := by
        simp at hl hu
        linarith
      subst s
      exact ⟨[], by simp [Feasible], List.Forall₂.nil⟩
  | cons a p ih =>
      have ha := h a (by simp)
      have hpp : ∀ x ∈ p, x ∈ Set.Icc (0 : ℝ) 1 :=
        fun x hx => h x (List.mem_cons_of_mem _ hx)
      let z := max a (s - p.length)
      have hz : z ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨ha.1.trans (le_max_left _ _), max_le ha.2 ?_⟩
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hu
        linarith
      have htail_l : p.sum ≤ s - z := by
        have hpl := sum_le_length p hpp
        have hza : a ≤ s - p.sum := by simp only [List.sum_cons] at hl; linarith
        have hzb : s - (p.length : ℝ) ≤ s - p.sum := by linarith
        have hz' : z ≤ s - p.sum := max_le hza hzb
        linarith
      have htail_u : s - z ≤ p.length := by
        have hz' : s - (p.length : ℝ) ≤ z := le_max_right _ _
        linarith
      obtain ⟨q, hq, hforall⟩ := ih hpp (s - z) htail_l htail_u
      refine ⟨z :: q, ⟨by simpa only [List.length_cons] using congrArg (· + 1) hq.1, ?_, ?_⟩,
        List.Forall₂.cons (le_max_left _ _) hforall⟩
      · rw [List.sum_cons, hq.2.1]
        ring
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hz
        · exact hq.2.2 x hx

/-- Uniform rival-parameter count bound at every less-than-target mean. -/
theorem rival_count_lower (p : List ℝ) (hp : ∀ x ∈ p, x ∈ Set.Icc (0 : ℝ) 1)
    (s : ℝ) (hl : p.sum ≤ s) (hu : s ≤ p.length)
    (f : ℕ → ℝ) (hdec : ∀ j, f (j + 1) ≤ f j) :
    ∃ q, Minimizes p.length s f q ∧ bernCount q f ≤ bernCount p f := by
  obtain ⟨r, hr, hpr⟩ := exists_raise_mean p hp s hl hu
  obtain ⟨q, hq⟩ := exists_minimizer p.length s f ⟨r, hr⟩
  exact ⟨q, hq, (hq.2 r hr).trans (bernCount_antitone_params p r hp hr.2.2 hpr f hdec)⟩


/-- Zero-probability trials do not alter the count. -/
theorem bernCount_append_zeros (c : ℕ) (p : List ℝ) (f : ℕ → ℝ) :
    bernCount (List.replicate c 0 ++ p) f = bernCount p f := by
  induction c with
  | zero => rfl
  | succ c ih =>
      simp [List.replicate_succ, bernCount_cons, ih]

/-- Unit-probability trials add a deterministic shift to the count. -/
theorem bernCount_append_ones (c : ℕ) (p : List ℝ) (f : ℕ → ℝ) :
    bernCount (List.replicate c 1 ++ p) f = bernCount p (fun j => f (j + c)) := by
  induction c generalizing f with
  | zero => simp
  | succ c ih =>
      simp only [List.replicate_succ, List.cons_append, bernCount_cons, sub_self, zero_mul,
        one_mul, zero_add, ih]
      rfl

/-- The full shifted-binomial description of the minimum over fixed mean
Bernoulli parameter vectors: j deterministic successes and b independent
trials of the same parameter r (the remaining deterministic failures vanish). -/
theorem shifted_binomial_minimizer (n : ℕ) (s : ℝ) (f : ℕ → ℝ)
    (hf : ∃ ps, Feasible n s ps) :
    ∃ ps, Minimizes n s f ps ∧
      ∃ j b : ℕ, ∃ r : ℝ, j + b ≤ n ∧ r ∈ Set.Icc 0 1 ∧
        s = (j : ℝ) + (b : ℝ) * r ∧
        bernCount ps f = bernCount (List.replicate b r) (fun d => f (d + j)) := by
  classical
  obtain ⟨p, hp, hinterior⟩ := exists_minimizer_commonInterior n s f hf
  let is0 : ℝ → Bool := fun x => decide (x = 0)
  let is1 : ℝ → Bool := fun x => decide (x = 1)
  let z := p.filter is0
  let a := p.filter (fun x => !(is0 x))
  let o := a.filter is1
  let v := a.filter (fun x => !(is1 x))
  have hz : ∀ x ∈ z, x = 0 := by
    intro x hx
    simpa [z, is0] using (List.mem_filter.mp hx).2
  have ho : ∀ x ∈ o, x = 1 := by
    intro x hx
    simpa [o, is1] using (List.mem_filter.mp hx).2
  have hv : ∀ x ∈ v, x ∈ p ∧ x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    have hxa : x ∈ a := (List.mem_filter.mp hx).1
    have hxp : x ∈ p := (List.mem_filter.mp hxa).1
    have h0 : x ≠ 0 := by simpa [is0] using (List.mem_filter.mp hxa).2
    have h1 : x ≠ 1 := by simpa [is1] using (List.mem_filter.mp hx).2
    have hb := hp.1.2.2 x hxp
    exact ⟨hxp, lt_of_le_of_ne hb.1 h0.symm, lt_of_le_of_ne hb.2 h1⟩
  have hzrep : z = List.replicate z.length 0 := List.eq_replicate_of_mem hz
  have horep : o = List.replicate o.length 1 := List.eq_replicate_of_mem ho
  have hr : ∃ r : ℝ, r ∈ Set.Icc 0 1 ∧ v = List.replicate v.length r := by
    by_cases hnil : v = []
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hnil]⟩
    · obtain ⟨r, rs, hrs⟩ := List.exists_cons_of_ne_nil hnil
      have hrv : r ∈ v := by rw [hrs]; simp
      have h := hv r hrv
      refine ⟨r, ⟨h.2.1.le, h.2.2.le⟩, List.eq_replicate_of_mem ?_⟩
      intro x hx
      have hx' := hv x hx
      exact hinterior x hx'.1 r h.1 hx'.2 h.2
  obtain ⟨r, hr, hvrep⟩ := hr
  have hperm : p.Perm (z ++ (o ++ v)) :=
    (List.filter_append_perm is0 p).symm.trans ((List.filter_append_perm is1 a).symm.append_left z)
  have hlen := hperm.length_eq
  have hsum := perm_sum hperm
  have he := bernCount_perm hperm f
  simp only [List.length_append] at hlen
  have hlen₁ := hp.1.1
  have hsum₁ := hp.1.2.1
  have hsz : z.sum = 0 := (congrArg List.sum hzrep).trans (by simp [List.sum_replicate])
  have hso : o.sum = (o.length : ℝ) := (congrArg List.sum horep).trans
    (by simp [List.sum_replicate, nsmul_eq_mul])
  have hsv : v.sum = v.length * r := (congrArg List.sum hvrep).trans
    (by simp [List.sum_replicate, nsmul_eq_mul])
  simp only [List.sum_append, hsz, hso, hsv, zero_add] at hsum
  rw [hzrep, horep, hvrep, bernCount_append_zeros, bernCount_append_ones] at he
  exact ⟨p, hp, o.length, v.length, r, by omega, hr, by linarith, he⟩

theorem admission_decreasing (k : ℕ) (j : ℕ) : admission k (j + 1) ≤ admission k j := by
  unfold admission
  apply min_le_min_left
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg k)
  · positivity
  · simp only [Nat.cast_add, Nat.cast_one]
    linarith

theorem utilization_concave (k : ℕ) (hk : 0 < k) (j : ℕ) :
    curvature (utilization k) j ≤ 0 := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  unfold curvature utilization
  by_cases h₁ : j + 2 ≤ k
  · rw [min_eq_left h₁, min_eq_left (show j + 1 ≤ k by omega),
      min_eq_left (show j ≤ k by omega)]
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    linarith only [show ((j : ℝ) + 2) / (k : ℝ) - 2 * (((j : ℝ) + 1) / (k : ℝ)) +
      (j : ℝ) / (k : ℝ) = 0 by ring]
  · rw [min_eq_right (show k ≤ j + 2 by omega)]
    by_cases h₂ : k ≤ j
    · rw [min_eq_right (show k ≤ j + 1 by omega), min_eq_right h₂]
      ring_nf
      exact le_rfl
    · have h₃ : k = j + 1 := by omega
      rw [min_eq_right h₃.le, min_eq_left (show j ≤ k by omega)]
      have ht : (j : ℝ) / k ≤ (k : ℝ) / k :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (show j ≤ k by omega)) hk'.le
      linarith

/-- Abstract arithmetic step of the lower-bound proof. This says how the
two independently established coefficients combine; it does not assert the
stochastic decomposition of the paper. -/
theorem two_coefficient_lower_bound (W H t e k l U L : ℝ)
    (ht : 0 ≤ t) (he : 0 ≤ e) (hk : 0 < k) (hl : 0 < l)
    (hU : 0 ≤ U) (hL : 0 ≤ L) (hH : H ≤ t + e / l)
    (hW : t * U + e * L / k ≤ W) :
    min U (l / k * L) * H ≤ W := by
  let c := min U (l / k * L)
  have hc : 0 ≤ c := le_min hU (mul_nonneg (div_nonneg hl.le hk.le) hL)
  have hct : c * t ≤ U * t :=
    mul_le_mul_of_nonneg_right (min_le_left U (l / k * L)) ht
  have hcl : c * (e / l) ≤ (l / k * L) * (e / l) :=
    mul_le_mul_of_nonneg_right (min_le_right U (l / k * L)) (div_nonneg he hl.le)
  have hn : (l / k * L) * (e / l) = e * L / k := by
    field_simp [ne_of_gt hk, ne_of_gt hl]
    ring
  have hch := mul_le_mul_of_nonneg_left hH hc
  change c * H ≤ W
  rw [hn] at hcl
  nlinarith only [hch, hct, hcl, hW]


theorem exists_feasible (n : ℕ) (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ n) :
    ∃ q, Feasible n s q := by
  have hzero : ∀ x ∈ List.replicate n (0 : ℝ), x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rw [List.eq_of_mem_replicate hx]
    exact ⟨le_rfl, zero_le_one⟩
  have hs' : (List.replicate n (0 : ℝ)).sum ≤ s := by
    simpa [List.sum_replicate] using hs₀
  obtain ⟨q, hq, _⟩ := exists_raise_mean (List.replicate n 0) hzero s hs'
    (by simpa only [List.length_replicate] using hs₁)
  exact ⟨q, by simpa only [List.length_replicate] using hq⟩

/-- Utilization coefficient U in the manuscript. -/
def utilizationFloor (n k : ℕ) (s : ℝ) : ℝ :=
  bernCount (List.replicate n (s / n)) (utilization k)

/-- Admission coefficient L, before multiplying by the capacity ratio. -/
def admissionFloor (m k : ℕ) (v : ℝ) : ℝ :=
  sInf { x : ℝ | ∃ ps, Feasible m v ps ∧ x = bernCount ps (admission k) }

theorem admissionFloor_eq_at_min {m k : ℕ} {v : ℝ} {p : List ℝ}
    (h : Minimizes m v (admission k) p) :
    admissionFloor m k v = bernCount p (admission k) := by
  apply IsLeast.csInf_eq
  refine ⟨⟨p, h.1, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨q, hq, rfl⟩ := hx
  exact h.2 q hq

theorem admissionFloor_shifted (m k : ℕ) (v : ℝ) (hv₀ : 0 ≤ v) (hv₁ : v ≤ m) :
    ∃ j b : ℕ, ∃ r : ℝ,
      j + b ≤ m ∧ r ∈ Set.Icc 0 1 ∧ v = (j : ℝ) + (b : ℝ) * r ∧
      admissionFloor m k v = bernCount (List.replicate b r) (fun d => admission k (d + j)) := by
  obtain ⟨p, hp, j, b, r, hjb, hr, hs, hf⟩ :=
    shifted_binomial_minimizer m v (admission k) (exists_feasible m v hv₀ hv₁)
  exact ⟨j, b, r, hjb, hr, hs, (admissionFloor_eq_at_min hp).trans hf⟩

theorem admissionFloor_shifted_le (m k : ℕ) (v : ℝ)
    (j b : ℕ) (r : ℝ) (hjb : j + b ≤ m) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hv : v = (j : ℝ) + (b : ℝ) * r) :
    admissionFloor m k v ≤ bernCount (List.replicate b r) (fun d => admission k (d + j)) := by
  classical
  let ps := List.replicate (m - (j + b)) (0 : ℝ) ++
    (List.replicate j (1 : ℝ) ++ List.replicate b r)
  have hps : Feasible m v ps := by
    refine ⟨?_, ?_, ?_⟩
    · simp [ps, Nat.sub_add_cancel hjb]
    · simp [ps, List.sum_replicate, nsmul_eq_mul, hv]
    · intro x hx
      simp only [ps, List.mem_append, List.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hr
  obtain ⟨q, hq⟩ := exists_minimizer m v (admission k) ⟨ps, hps⟩
  rw [admissionFloor_eq_at_min hq]
  have hle := hq.2 ps hps
  rwa [show bernCount ps (admission k) =
    bernCount (List.replicate b r) (fun d => admission k (d + j)) by
      simp only [ps, bernCount_append_zeros, bernCount_append_ones]] at hle

/-- The finite Bernoulli-count statement underlying the manuscript's count
lemma, expressed for a list of rival parameters and one designated applicant. -/
theorem count_bounds (k : ℕ) (hk : 0 < k) (p : ℝ) (r : List ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hr : ∀ x ∈ r, x ∈ Set.Icc (0 : ℝ) 1) :
    utilizationFloor (r.length + 1) k (p + r.sum) ≤
        bernCount (p :: r) (utilization k) ∧
      admissionFloor r.length k (min (p + r.sum) r.length) ≤ bernCount r (admission k) := by
  constructor
  · apply bernCount_binomial_le (r.length + 1) (Nat.succ_pos _) _ _ (utilization_concave k hk)
    refine ⟨rfl, rfl, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · exact hr x hx
  · have hl : r.sum ≤ min (p + r.sum) r.length :=
      le_min (le_add_of_nonneg_left hp.1) (sum_le_length r hr)
    obtain ⟨q, hmin, hle⟩ := rival_count_lower r hr _ hl (min_le_right _ _)
      (admission k) (admission_decreasing k)
    rwa [admissionFloor_eq_at_min hmin]

open scoped BigOperators

/-- The real-valued sum of the largest k values, described without a
tie-breaking convention by taking a maximum of all k-term sums. -/
def topSum {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (k : ℕ)
    (hk : k ≤ Fintype.card ι) : ℝ :=
  (Finset.univ.powersetCard k).sup' (Finset.powersetCard_nonempty.mpr (by simpa using hk))
    (fun S => ∑ i ∈ S, x i)

theorem topSum_threshold_excess {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (k : ℕ) (hk : k ≤ Fintype.card ι) (t : ℝ) :
    topSum x k hk ≤ (k : ℝ) * t + ∑ i, max (x i - t) 0 := by
  unfold topSum
  apply Finset.sup'_le _ _
  intro S hS
  have hsc := (Finset.mem_powersetCard.mp hS).2
  calc
    (∑ i ∈ S, x i) ≤ ∑ i ∈ S, (t + max (x i - t) 0) := by
      apply Finset.sum_le_sum
      intro i _
      have he := le_max_left (x i - t) 0
      linarith
    _ = (k : ℝ) * t + ∑ i ∈ S, max (x i - t) 0 := by
      rw [Finset.sum_add_distrib]
      simp [hsc, nsmul_eq_mul]
    _ ≤ (k : ℝ) * t + ∑ i, max (x i - t) 0 := by
      apply add_le_add_left
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => le_max_right _ _)

/-- Upper bound for the prophet's pointwise average at positive capacity. -/
theorem topAverage_threshold_excess {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (k : ℕ) (hk : k ≤ Fintype.card ι) (hk₀ : 0 < k) (t : ℝ) :
    topSum x k hk / (k : ℝ) ≤ t + (∑ i, max (x i - t) 0) / (k : ℝ) := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk₀
  have h := topSum_threshold_excess x k hk t
  have h₂ : ((k : ℝ) * t + ∑ i, max (x i - t) 0) / (k : ℝ) =
      t + (∑ i, max (x i - t) 0) / (k : ℝ) := by
    rw [add_div]
    congr 1
    exact mul_div_cancel_left₀ t (ne_of_gt hk')
  rw [← h₂]
  exact div_le_div_of_nonneg_right h hk'.le

private def rankFiberEquiv {n : ℕ} (i a b : Fin n) :
    {σ : Equiv.Perm (Fin n) // σ i = a} ≃ {σ : Equiv.Perm (Fin n) // σ i = b} where
  toFun σ := ⟨σ.1.trans (Equiv.swap a b), by simp [σ.2]⟩
  invFun σ := ⟨σ.1.trans (Equiv.swap a b), by simp [σ.2]⟩
  left_inv σ := by
    apply Subtype.ext
    ext j
    simp
  right_inv σ := by
    apply Subtype.ext
    ext j
    simp

private def rankGoodSigmaEquiv {n : ℕ} (i : Fin n) (A : Finset (Fin n)) :
    (Σ j : ↥A, {σ : Equiv.Perm (Fin n) // σ i = j.1}) ≃
      {σ : Equiv.Perm (Fin n) // σ i ∈ A} where
  toFun z := ⟨z.2.1, by rw [z.2.2]; exact z.1.2⟩
  invFun σ := ⟨⟨σ.1 i, σ.2⟩, ⟨σ.1, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨j, hj⟩, σ, hσ⟩
    dsimp at hσ
    subst j
    rfl
  right_inv _ := rfl

/-- A fixed qualifier's position in a uniform permutation of the qualifiers
is uniform: the probability of being in any target set of ranks is its
cardinality divided by the qualifier count. -/
theorem uniform_rank_probability {n : ℕ} (i : Fin n) (A : Finset (Fin n)) :
    (Fintype.card {σ : Equiv.Perm (Fin n) // σ i ∈ A} : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (A.card : ℝ) / (n : ℝ) := by
  classical
  let c := Fintype.card {σ : Equiv.Perm (Fin n) // σ i = i}
  have hc (j : Fin n) : Fintype.card {σ : Equiv.Perm (Fin n) // σ i = j} = c :=
    Fintype.card_congr (rankFiberEquiv i j i)
  have hp : 0 < c := Fintype.card_pos_iff.mpr ⟨⟨Equiv.refl _, rfl⟩⟩
  have hAll : Fintype.card (Equiv.Perm (Fin n)) = n * c := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (fun σ : Equiv.Perm (Fin n) => σ i)),
      Fintype.card_sigma]
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  have hGood : Fintype.card {σ : Equiv.Perm (Fin n) // σ i ∈ A} = A.card * c := by
    rw [← Fintype.card_congr (rankGoodSigmaEquiv i A), Fintype.card_sigma]
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id]
  rw [hGood, hAll]
  push_cast
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt i.isLt)
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hp)
  field_simp
  ring

open MeasureTheory

/-- The prophet benchmark cap (paper equation (3)) for a genuine measure
space. No independence is required for this half of the argument. -/
theorem integral_topAverage_threshold_excess
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (hXi : ∀ i, Integrable (X i) μ)
    (hXn : ∀ ω i, 0 ≤ X i ω) (k : ℕ) (hk : k ≤ Fintype.card ι) (hk₀ : 0 < k)
    (t : ℝ) :
    (∫ ω, topSum (fun i => X i ω) k hk / (k : ℝ) ∂μ) ≤
      t + (∑ i, ∫ ω, max (X i ω - t) 0 ∂μ) / (k : ℝ) := by
  let top := fun ω => topSum (fun i => X i ω) k hk / (k : ℝ)
  let e := fun i ω => max (X i ω - t) 0
  let cap := fun ω => t + (∑ i, e i ω) / (k : ℝ)
  have hcap : ∀ ω, top ω ≤ cap ω := fun ω =>
    topAverage_threshold_excess (fun i => X i ω) k hk hk₀ t
  have htopm : Measurable top := by
    dsimp only [top]
    apply Measurable.div_const
    unfold topSum
    have hs := Finset.measurable_sup'
      (Finset.powersetCard_nonempty.mpr (by simpa using hk) : (Finset.univ.powersetCard k : Finset (Finset ι)).Nonempty)
      (f := fun S => fun ω => ∑ i ∈ S, X i ω)
      (fun S _ => Finset.measurable_sum _ (fun i _ => hXm i))
    convert hs using 1
    ext ω
    rw [Finset.sup'_apply]
  have he (i : ι) : Integrable (e i) μ := by
    dsimp only [e]
    exact (hXi i |>.sub (integrable_const t)).pos_part
  have he' : Integrable (fun ω => ∑ i, e i ω) μ :=
    integrable_finset_sum Finset.univ (fun i _ => he i)
  have hdiv : Integrable (fun ω => (∑ i, e i ω) / (k : ℝ)) μ :=
    he'.div_const _
  have hcapI : Integrable cap μ := (integrable_const t).add hdiv
  have htopI : Integrable top μ := by
    refine hcapI.mono htopm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have htopn : 0 ≤ top ω := by
      dsimp only [top]
      apply div_nonneg _ (Nat.cast_nonneg k)
      unfold topSum
      obtain ⟨S, hS⟩ := (Finset.powersetCard_nonempty.mpr (by simpa using hk) :
        (Finset.univ.powersetCard k : Finset (Finset ι)).Nonempty)
      calc
        0 ≤ ∑ i ∈ S, X i ω := Finset.sum_nonneg fun i _ => hXn ω i
        _ ≤ _ := Finset.le_sup' (fun T : Finset ι => ∑ i ∈ T, X i ω) hS
    rw [Real.norm_of_nonneg htopn, Real.norm_of_nonneg (htopn.trans (hcap ω))]
    exact hcap ω
  calc
    (∫ ω, top ω ∂μ) ≤ ∫ ω, cap ω ∂μ :=
      integral_mono_ae htopI hcapI (ae_of_all _ hcap)
    _ = t + (∑ i, ∫ ω, e i ω ∂μ) / (k : ℝ) := by
      dsimp only [cap]
      rw [integral_add (integrable_const t) hdiv, integral_const, integral_div,
        integral_finset_sum _ (fun i _ => he i)]
      simp

private def positions {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    Finset (Fin n) := S.map σ.toEmbedding

private theorem positions_card {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    (positions S σ).card = S.card := Finset.card_map _

private def positionAt {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (j : Fin S.card) : Fin n :=
  (positions S σ).orderEmbOfFin (positions_card S σ) j

private theorem positionAt_mem {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (j : Fin S.card) : positionAt S σ j ∈ positions S σ :=
  Finset.orderEmbOfFin_mem _ _ _

private theorem positionAt_congr {n : ℕ} {S : Finset (Fin n)} {σ τ : Equiv.Perm (Fin n)}
    (h : positions S σ = positions S τ) (j : Fin S.card) :
    positionAt S σ j = positionAt S τ j := by
  have aux (U V : Finset (Fin n)) (hcU : U.card = S.card) (hcV : V.card = S.card)
      (h' : U = V) :
      U.orderEmbOfFin hcU j = V.orderEmbOfFin hcV j := by
    subst V
    rfl
  exact aux _ _ _ _ h

/-- Rank starting from 0, among the positions of the qualifying applicants. -/
def qualifierRank {n : ℕ} (S : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (i : ↥S) : Fin S.card :=
  ((positions S σ).orderIsoOfFin (positions_card S σ)).symm
    ⟨σ i, Finset.mem_map.mpr ⟨i, i.property, rfl⟩⟩

private theorem qualifierRank_iff {n : ℕ} (S : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) (i : ↥S) (j : Fin S.card) :
    qualifierRank S σ i = j ↔ positionAt S σ j = σ i := by
  unfold qualifierRank
  rw [OrderIso.symm_apply_eq]
  exact ⟨fun h => (congrArg Subtype.val h).symm, fun h => Subtype.ext h.symm⟩

private theorem map_swap_of_mem {α : Type*} [DecidableEq α] (P : Finset α)
    {a b : α} (ha : a ∈ P) (hb : b ∈ P) : P.map (Equiv.swap a b).toEmbedding = P := by
  have hs (x : α) (hx : x ∈ P) : Equiv.swap a b x ∈ P := by
    by_cases hxa : x = a
    · simpa [hxa] using hb
    · by_cases hxb : x = b
      · simpa [hxb] using ha
      · rwa [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact hs y hy
  · exact fun hx => Finset.mem_map.mpr ⟨Equiv.swap a b x, hs x hx, Equiv.swap_apply_self _ _ _⟩

private def swapPositions {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (a b : Fin S.card) : Equiv.Perm (Fin n) :=
  σ.trans (Equiv.swap (positionAt S σ a) (positionAt S σ b))

private theorem swapPositions_set {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (a b : Fin S.card) : positions S (swapPositions S σ a b) = positions S σ := by
  have h : positions S (swapPositions S σ a b) =
      (positions S σ).map (Equiv.swap (positionAt S σ a) (positionAt S σ b)).toEmbedding := by
    unfold positions
    rw [Finset.map_map]
    rfl
  rw [h, map_swap_of_mem _ (positionAt_mem S σ a) (positionAt_mem S σ b)]

private theorem swapPositions_twice {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (a b : Fin S.card) : swapPositions S (swapPositions S σ a b) a b = σ := by
  change ((swapPositions S σ a b).trans
    (Equiv.swap (positionAt S (swapPositions S σ a b) a)
      (positionAt S (swapPositions S σ a b) b))) = σ
  rw [positionAt_congr (swapPositions_set S σ a b) a,
    positionAt_congr (swapPositions_set S σ a b) b]
  ext j
  simp [swapPositions]

def qualifierRankFiberEquiv {n : ℕ} (S : Finset (Fin n)) (i : ↥S)
    (a b : Fin S.card) :
    {σ : Equiv.Perm (Fin n) // qualifierRank S σ i = a} ≃
    {σ : Equiv.Perm (Fin n) // qualifierRank S σ i = b} where
  toFun σ := ⟨swapPositions S σ.1 a b, by
    apply (qualifierRank_iff S _ i b).mpr
    rw [positionAt_congr (swapPositions_set S σ.1 a b) b]
    have h := (qualifierRank_iff S σ.1 i a).mp σ.2
    simp [swapPositions, ← h]⟩
  invFun σ := ⟨swapPositions S σ.1 a b, by
    apply (qualifierRank_iff S _ i a).mpr
    rw [positionAt_congr (swapPositions_set S σ.1 a b) a]
    have h := (qualifierRank_iff S σ.1 i b).mp σ.2
    simp [swapPositions, ← h]⟩
  left_inv σ := Subtype.ext (swapPositions_twice S σ.1 a b)
  right_inv σ := Subtype.ext (swapPositions_twice S σ.1 a b)

/-- Restriction lemma for a full random arrival order: for a fixed
qualifier set, the relative position of a fixed qualifying applicant has
uniform probability across its possible ranks. -/
theorem relative_rank_count_eq {n : ℕ} (S : Finset (Fin n)) (i : ↥S)
    (a b : Fin S.card) :
    Fintype.card {σ : Equiv.Perm (Fin n) // qualifierRank S σ i = a} =
      Fintype.card {σ : Equiv.Perm (Fin n) // qualifierRank S σ i = b} :=
  Fintype.card_congr (qualifierRankFiberEquiv S i a b)

private def goodSigmaEquiv {α β : Type*} [DecidableEq β] (f : α → β) (A : Finset β) :
    (Σ j : ↥A, {x : α // f x = j.1}) ≃ {x : α // f x ∈ A} where
  toFun z := ⟨z.2.1, by rw [z.2.2]; exact z.1.2⟩
  invFun x := ⟨⟨f x.1, x.2⟩, ⟨x.1, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨j, hj⟩, x, hx⟩
    dsimp at hx
    subst j
    rfl
  right_inv _ := rfl

private theorem uniform_fibers {α : Type*} [Fintype α] [Nonempty α] {m : ℕ}
    (f : α → Fin m) (A : Finset (Fin m))
    (h : ∀ j l : Fin m, Fintype.card {x : α // f x = j} = Fintype.card {x : α // f x = l}) :
    (Fintype.card {x : α // f x ∈ A} : ℝ) / (Fintype.card α : ℝ) = (A.card : ℝ) / m := by
  classical
  let x₀ : α := Classical.choice inferInstance
  let c := Fintype.card {x : α // f x = f x₀}
  have hc (j : Fin m) : Fintype.card {x : α // f x = j} = c := h j (f x₀)
  have hp : 0 < c := Fintype.card_pos_iff.mpr ⟨⟨x₀, rfl⟩⟩
  have hAll : Fintype.card α = m * c := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  have hGood : Fintype.card {x : α // f x ∈ A} = A.card * c := by
    rw [← Fintype.card_congr (goodSigmaEquiv f A), Fintype.card_sigma]
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id]
  rw [hGood, hAll]
  push_cast
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt (f x₀).isLt)
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hp)
  field_simp
  ring

def firstPositions (m k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => i.val < k)

private theorem firstPositions_card (m k : ℕ) : (firstPositions m k).card = min k m := by
  let equ : Fin (min k m) ≃ ↥(firstPositions m k) :=
    { toFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩⟩
      invFun := fun i => ⟨i.1.val, lt_min (Finset.mem_filter.mp i.2).2 i.1.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  simpa using (Fintype.card_congr equ).symm

/-- On any fixed qualifier set, the exact acceptance probability under a
uniform full arrival permutation is the minimum of one and k divided by
the qualifier count. This verifies the random-order component independently
of any assumption about the laws of the values or tie coins. -/
theorem relative_rank_admission {n : ℕ} (S : Finset (Fin n)) (i : ↥S) (k : ℕ) :
    (Fintype.card {σ : Equiv.Perm (Fin n) //
        qualifierRank S σ i ∈ firstPositions S.card k} : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
    min 1 ((k : ℝ) / (S.card : ℝ)) := by
  rw [uniform_fibers (qualifierRank S · i) _ (relative_rank_count_eq S i), firstPositions_card]
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨i.val, i.property⟩
  have hS' : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS
  by_cases h : k ≤ S.card
  · rw [min_eq_left h, min_eq_right]
    exact (div_le_one hS').2 (Nat.cast_le.mpr h)
  · have h' : S.card ≤ k := le_of_lt (not_le.mp h)
    rw [min_eq_right h', div_self (ne_of_gt hS'), min_eq_left]
    exact (one_le_div hS').2 (Nat.cast_le.mpr h')

/-- Total value accepted under a specified full arrival permutation, a fixed
threshold qualifier set, and a capacity k. -/
def acceptedValue {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) (k : ℕ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : ↥S, if qualifierRank S σ i ∈ firstPositions S.card k then x i else 0

/-- Expected accepted value, conditional on realized values and qualifiers,
with the arrival permutation still uniform. -/
def orderAverage {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), acceptedValue S x k σ) /
    Fintype.card (Equiv.Perm (Fin n))

theorem orderAverage_eq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) (k : ℕ) :
    orderAverage S x k = min 1 ((k : ℝ) / (S.card : ℝ)) * ∑ i : ↥S, x i := by
  classical
  unfold orderAverage acceptedValue
  rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [mul_div_right_comm]
  congr 1
  have hfilter : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      qualifierRank S σ i ∈ firstPositions S.card k)).card =
    Fintype.card {σ : Equiv.Perm (Fin n) // qualifierRank S σ i ∈ firstPositions S.card k} :=
      (Fintype.card_subtype _).symm
  rw [hfilter]
  exact relative_rank_admission S i k

/-- Exact threshold/excess accounting before integrating the value and tie uniforms.
All values strictly above the threshold qualify, and all qualifiers lie at or above it. -/
theorem orderAverage_threshold_excess {n : ℕ} (k : ℕ) (hk : 0 < k)
    (S : Finset (Fin n)) (x : Fin n → ℝ) (t : ℝ)
    (hqual : ∀ i ∈ S, t ≤ x i) (hstrict : ∀ i, t < x i → i ∈ S) :
    orderAverage S x k / (k : ℝ) =
      t * utilization k S.card + (∑ i : Fin n,
        max (x i - t) 0 * admission k (S.erase i).card) / k := by
  classical
  let A : ℝ := min 1 ((k : ℝ) / S.card)
  have hAcard : A * (S.card : ℝ) = (min S.card k : ℕ) := by
    by_cases h0 : S.card = 0
    · simp [A,h0]
    have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    by_cases h : S.card ≤ k
    · have h' : (S.card : ℝ) ≤ k := by exact_mod_cast h
      have hq : 1 ≤ (k : ℝ) / S.card := (one_le_div hpos).2 h'
      simp [A, min_eq_left hq, min_eq_left h]
    · have hkS : k ≤ S.card := by omega
      have h' : (k : ℝ) ≤ S.card := by exact_mod_cast hkS
      rw [show A = (k : ℝ) / S.card by exact min_eq_right ((div_le_one hpos).2 h'),
        div_mul_cancel₀ _ hpos.ne', min_eq_right hkS]
  have hE : ∀ i ∈ S, admission k (S.erase i).card = A := by
    intro i hi
    have hs := Finset.card_erase_add_one hi
    have hc : (((S.erase i).card : ℕ) : ℝ) + 1 = S.card := by exact_mod_cast hs
    unfold admission
    rw [hc]
  have hSum : (∑ i ∈ S, x i) = (S.card : ℝ) * t + ∑ i ∈ S, max (x i - t) 0 := by
    calc
      _ = ∑ i ∈ S, (t + max (x i - t) 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [max_eq_left (sub_nonneg.mpr (hqual i hi))]
        ring
      _ = _ := by simp [Finset.sum_add_distrib,nsmul_eq_mul]
  have hxSum : (∑ i : Fin n, max (x i - t) 0 * admission k (S.erase i).card) =
      A * ∑ i ∈ S, max (x i - t) 0 := by
    rw [Finset.mul_sum]
    trans ∑ i ∈ S, max (x i - t) 0 * admission k (S.erase i).card
    · symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      have ht : x i ≤ t := le_of_not_gt (fun h => hi (hstrict i h))
      simp [max_eq_right (sub_nonpos.mpr ht)]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [hE i hi,mul_comm]
  rw [orderAverage_eq, Finset.sum_coe_sort S x, hSum, hxSum]
  change A * _ / _ = _ 
  rw [mul_add, ← mul_assoc, hAcard]
  unfold utilization
  ring

#print axioms orderAverage_threshold_excess
open Filter
open scoped Topology

/-- The two-limit construction can choose a strictly positive spike probability
with certified proximity to the original Bernoulli admission coefficient. -/
theorem choose_small_spike (m k : ℕ) (r : Fin m → ℝ) (s δ : ℝ)
    (hs : 0 < s) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < min 1 s ∧
      bernCount (List.ofFn (fun i => (1-ε/s) * r i)) (admission k) <
        bernCount (List.ofFn r) (admission k) + δ := by
  let F : ℝ → ℝ := fun ε =>
    bernCount (List.ofFn (fun i => (1-ε/s) * r i)) (admission k)
  have hc : Continuous F :=
    (continuous_listBernCount m (admission k)).comp (continuous_pi fun i =>
      (continuous_const.sub (continuous_id.div_const s)).mul continuous_const)
  have h0 : F 0 = bernCount (List.ofFn r) (admission k) := by simp [F]
  have hb : ∀ᶠ ε in 𝓝[Set.Ioi (0:ℝ)] 0, F ε < F 0 + δ :=
    (hc.continuousWithinAt : ContinuousWithinAt F (Set.Ioi 0) 0).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hδ))
  have hI : ∀ᶠ ε : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0, ε < min 1 s :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (gt_mem_nhds (lt_min zero_lt_one hs))
  have hP : ∀ᶠ ε : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hsmall,hF⟩ := (hP.and (hI.and hb)).exists
  refine ⟨ε,hε,hsmall,?_⟩
  exact hF.trans_eq (by rw [h0])

/-- For the spike market it is enough to control the one-sided bounded
remainder, without separately formalizing a quotient limit. -/
theorem spike_ratio_of_remainder (ε A k ell δ : ℝ)
    (hε : 0 < ε) (hA : 0 ≤ A) (hk : 0 < k) (hl : 0 < ell) (hδ : 0 < δ) :
    ∃ M : ℝ, 2 < M ∧ ∀ W H : ℝ, ε*M/ell ≤ H →
      W ≤ 2 + ε*M*A/k → W/H < ell/k*A + δ := by
  obtain ⟨M,hM⟩ := exists_gt (max 2 (2*ell/(ε*δ)))
  have hM₂ := (le_max_left _ _).trans_lt hM
  have hbig := (le_max_right _ _).trans_lt hM
  have hD : 0 < ε*M/ell := div_pos (mul_pos hε (by linarith)) hl
  have hsmall : 2 < δ*(ε*M/ell) := by
    have h := (div_lt_iff₀ (mul_pos hε hδ)).1 hbig
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hl).2
    nlinarith only [h]
  refine ⟨M,hM₂,?_⟩
  intro W H hH hW
  have hh : 0 < H := hD.trans_le hH
  have hC : 0 ≤ ell/k*A + δ := add_nonneg (mul_nonneg (div_nonneg hl.le hk.le) hA) hδ.le
  apply (div_lt_iff₀ hh).2
  calc
    W ≤ 2 + ε*M*A/k := hW
    _ < (ell/k*A + δ)*(ε*M/ell) := by
      have he : (ell/k*A)*(ε*M/ell) = ε*M*A/k := by
        field_simp [hl.ne',hk.ne']
        ring
      rw [add_mul,he]
      linarith
    _ ≤ (ell/k*A + δ)*H := mul_le_mul_of_nonneg_left hH hC

#print axioms choose_small_spike
#print axioms spike_ratio_of_remainder
#print axioms shifted_binomial_minimizer
#print axioms admissionFloor_shifted
#print axioms admissionFloor_shifted_le
#print axioms count_bounds
#print axioms two_coefficient_lower_bound
#print axioms topAverage_threshold_excess
#print axioms uniform_rank_probability
#print axioms relative_rank_count_eq
#print axioms relative_rank_admission
#print axioms orderAverage_eq
#print axioms integral_topAverage_threshold_excess

end

end ExpectedDemand
