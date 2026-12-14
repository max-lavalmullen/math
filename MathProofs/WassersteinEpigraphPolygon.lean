import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A three-leg corridor within a Lipschitz epigraph. For two points
with graph-height margin h, the entire corridor retains that same
margin, so its length and thickness scale with the original data. -/
open Set Metric
open scoped NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem epigraph_margin_to_closedBall {g : X → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {p : X×ℝ} {b : ℝ} (bp : (1+(K:ℝ))*b < p.2-g p.1) :
    closedBall p b ⊆ {q | g q.1 < q.2} := by
  intro q hq
  have d : dist q p ≤ b := hq
  rw [Prod.dist_eq,Real.dist_eq] at d
  have l1 := (le_max_left (dist q.1 p.1) |q.2-p.2|).trans d
  have l2 := (le_max_right (dist q.1 p.1) |q.2-p.2|).trans d
  have l := (hg.dist_le_mul q.1 p.1).trans (mul_le_mul_of_nonneg_left l1 K.coe_nonneg)
  rw [Real.dist_eq] at l
  change g q.1 < q.2
  linarith [(le_abs_self (g q.1-g p.1)).trans l,(neg_le_abs (q.2-p.2)).trans l2]

private theorem scalar_line_lipschitz {A B : ℝ} :
    LipschitzWith ‖B-A‖₊ (fun t : ℝ ↦ A+t*(B-A)) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [Real.dist_eq,Real.dist_eq]
  have eq : A+t*(B-A)-(A+s*(B-A)) = (B-A)*(t-s) := by ring
  rw [eq,abs_mul]
  change |B-A| * |t-s| ≤ ‖B-A‖ * |t-s|
  rw [Real.norm_eq_abs]

private theorem horizontal_line_lipschitz (p q : X) :
    LipschitzWith ‖q-p‖₊ (fun t : ℝ ↦ p+t • (q-p)) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [dist_eq_norm,Real.dist_eq]
  have eq : p+t • (q-p)-(p+s • (q-p)) = (t-s) • (q-p) := by
    rw [sub_smul]
    abel
  rw [eq,norm_smul,Real.norm_eq_abs]
  exact le_of_eq (mul_comm _ _)

set_option maxHeartbeats 1400000 in
theorem epigraph_three_leg_corridor {g : X → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {p q : X×ℝ} {h : ℝ} (hp : h ≤ p.2 - g p.1) (hq : h ≤ q.2 - g q.1) :
    ∃ (a b c : ℝ → X×ℝ) (L : ℝ≥0),
      (L:ℝ) = (1+(K:ℝ))*dist p q ∧
      a 0 = p ∧ a 1 = b 0 ∧ b 1 = c 0 ∧ c 1 = q ∧
      ∀ f ∈ ({a,b,c} : Set (ℝ → X×ℝ)), LipschitzWith L f ∧
        ∀ t ∈ Icc (0:ℝ) 1,
          h ≤ (f t).2 - g (f t).1 ∧ dist (f t) p ≤ 3*(L:ℝ) := by
  let D := dist p q
  let L : ℝ≥0 := (1+K)*⟨D,dist_nonneg⟩
  let T := max p.2 q.2+(K:ℝ)*D
  let a (t : ℝ) : X×ℝ := (p.1,p.2+t*(T-p.2))
  let b (t : ℝ) : X×ℝ := (p.1+t • (q.1-p.1),T)
  let c (t : ℝ) : X×ℝ := (q.1,T+t*(q.2-T))
  have lg : (L:ℝ) = (1+(K:ℝ))*D := rfl
  have D0 : 0 ≤ D := dist_nonneg
  have d₁ : dist p.1 q.1 ≤ D := by dsimp [D]; rw [Prod.dist_eq]; exact le_max_left _ _
  have d₂ : |p.2-q.2| ≤ D := by dsimp [D]; rw [Prod.dist_eq,Real.dist_eq]; exact le_max_right _ _
  have kp : 0 ≤ (K:ℝ)*D := mul_nonneg K.coe_nonneg D0
  have pT : p.2 ≤ T := by dsimp [T]; linarith [le_max_left p.2 q.2]
  have qT : q.2 ≤ T := by dsimp [T]; linarith [le_max_right p.2 q.2]
  have Tp : T-p.2 ≤ (L:ℝ) := by
    rw [lg]
    unfold T
    rcases le_total p.2 q.2 with pp|qq
    · rw [max_eq_right pp]; linarith [(neg_le_abs (p.2-q.2)).trans d₂]
    · rw [max_eq_left qq]; linarith
  have Tq : T-q.2 ≤ (L:ℝ) := by
    rw [lg]
    unfold T
    rcases le_total p.2 q.2 with pp|qq
    · rw [max_eq_right pp]; linarith
    · rw [max_eq_left qq]; linarith [(le_abs_self (p.2-q.2)).trans d₂]
  have l0 : D ≤ (L:ℝ) := by rw [lg]; linarith
  have la : LipschitzWith L a := by
    have sc : LipschitzWith L (fun t : ℝ ↦ p.2+t*(T-p.2)) := scalar_line_lipschitz.weaken (by
      change ‖T-p.2‖ ≤ (L:ℝ)
      rwa [Real.norm_of_nonneg (sub_nonneg.mpr pT)])
    simpa only [a,max_eq_right (zero_le L)] using (LipschitzWith.const p.1).prodMk sc
  have lb : LipschitzWith L b := by
    have hc := (horizontal_line_lipschitz p.1 q.1).weaken (show ‖q.1-p.1‖ ≤ (L:ℝ) by
      rw [← dist_eq_norm,dist_comm]
      exact d₁.trans l0)
    simpa only [b,max_eq_left (zero_le L)] using hc.prodMk (LipschitzWith.const T)
  have lc : LipschitzWith L c := by
    have sc : LipschitzWith L (fun t : ℝ ↦ T+t*(q.2-T)) := scalar_line_lipschitz.weaken (by
      change ‖q.2-T‖ ≤ (L:ℝ)
      rwa [Real.norm_of_nonpos (sub_nonpos.mpr qT),neg_sub])
    simpa only [c,max_eq_right (zero_le L)] using (LipschitzWith.const q.1).prodMk sc
  have za : a 0 = p := by simp [a]
  have ab : a 1 = b 0 := by simp [a,b]
  have bc : b 1 = c 0 := by simp [b,c]
  have zc : c 1 = q := by simp [c]
  have close (f : ℝ → X×ℝ) (hL : LipschitzWith L f) {t : ℝ}
      (ht : t ∈ Icc (0:ℝ) 1) : dist (f t) (f 0) ≤ (L:ℝ) := by
    have v := hL.dist_le_mul t 0
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at v
    simpa only [mul_one] using v.trans (mul_le_mul_of_nonneg_left ht.2 L.coe_nonneg)
  have b0 : dist (b 0) p ≤ (L:ℝ) := by
    rw [← ab,← za]
    exact close a la ⟨zero_le_one,le_rfl⟩
  have c0 : dist (c 0) p ≤ 2*(L:ℝ) := by
    have t := close b lb (t:=1) ⟨zero_le_one,le_rfl⟩
    rw [bc] at t
    linarith [dist_triangle (c 0) (b 0) p]
  refine ⟨a,b,c,L,lg,za,ab,bc,zc,?_⟩
  intro f hf
  simp only [mem_insert_iff,mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl
  · refine ⟨la,fun t ht ↦ ⟨?_,?_⟩⟩
    · change h ≤ p.2+t*(T-p.2) - g p.1
      linarith [mul_nonneg ht.1 (sub_nonneg.mpr pT)]
    · have rr := close a la ht
      rw [za] at rr
      linarith [L.coe_nonneg]
  · refine ⟨lb,fun t ht ↦ ⟨?_,?_⟩⟩
    · have r := (horizontal_line_lipschitz p.1 q.1).dist_le_mul t 0
      have e : dist t 0 = t := by rw [dist_zero_right,Real.norm_of_nonneg ht.1]
      rw [e] at r
      simp only [zero_smul,add_zero] at r
      change dist (p.1+t • (q.1-p.1)) p.1 ≤ ‖q.1-p.1‖*t at r
      rw [← dist_eq_norm q.1 p.1,dist_comm q.1 p.1] at r
      have r' : dist (p.1+t • (q.1-p.1)) p.1 ≤ D :=
        r.trans ((mul_le_mul_of_nonneg_left ht.2 dist_nonneg).trans (by simpa using d₁))
      have bnd := (hg.dist_le_mul (p.1+t • (q.1-p.1)) p.1).trans
        (mul_le_mul_of_nonneg_left r' K.coe_nonneg)
      rw [Real.dist_eq] at bnd
      have gup := (le_abs_self _).trans bnd
      change h ≤ T-g (p.1+t • (q.1-p.1))
      dsimp [T]
      linarith [le_max_left p.2 q.2]
    · linarith [close b lb ht,dist_triangle (b t) (b 0) p,L.coe_nonneg]
  · refine ⟨lc,fun t ht ↦ ⟨?_,?_⟩⟩
    · change h ≤ T+t*(q.2-T)-g q.1
      have m := mul_le_mul_of_nonpos_right ht.2 (sub_nonpos.mpr qT)
      linarith
    · linarith [close c lc ht,dist_triangle (c t) (c 0) p]

#print axioms epigraph_margin_to_closedBall
#print axioms epigraph_three_leg_corridor
end
end WassersteinHarmonicMapUniqueness
