import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

namespace OddTVBranch
open Set
noncomputable section

def middle (a l : ℝ) (j : ℕ) (w : ℝ) : ℝ :=
  a+(l-(w-a))/(j+1:ℕ)

def score (a l y : ℝ) (j r : ℕ) (w : ℝ) : ℝ :=
  1-(1-w)*(1-middle a l j w)^(j+1)*(1-y)^r+
    (1-w)*(middle a l j w)^(j+1)*y^r

theorem score_derivative (a l y w : ℝ) (j r : ℕ) :
    HasDerivAt (score a l y j r)
      ((w-middle a l j w)*(1-middle a l j w)^j*(1-y)^r -
        (1-w+middle a l j w)*(middle a l j w)^j*y^r) w := by
  let s := middle a l j
  have hj : ((j+1:ℕ):ℝ)≠0 := by positivity
  have hs : HasDerivAt s (-1/((j+1:ℕ):ℝ)) w := by
    unfold s middle
    convert (((hasDerivAt_id w).sub_const a).const_sub l |>.div_const ((j+1:ℕ):ℝ)).const_add a using 1
  have het : HasDerivAt (fun z : ℝ => 1-z) (-1) w := (hasDerivAt_id w).const_sub 1
  have ht := (hs.const_sub 1).pow (j+1)
  have hU := (het.mul ht).mul_const ((1-y)^r)
  have hV := (het.mul (hs.pow (j+1))).mul_const (y^r)
  convert (hU.const_sub 1).add hV using 1
  · simp only [Nat.add_sub_cancel]
    push_cast at hj ⊢
    field_simp [hj]
    ring

theorem derivative_sign (s y δ : ℝ) (j r : ℕ)
    (hs : 0≤s) (hs1 : s<1) (hy : 0≤y) (hy1 : y<1) (hδ : δ<1) :
    (0≤δ*(1-s)^j*(1-y)^r-(1-δ)*s^j*y^r) ↔
      (s/(1-s))^j*(y/(1-y))^r≤δ/(1-δ) := by
  have hS := sub_pos.mpr hs1
  have hY := sub_pos.mpr hy1
  have hD := sub_pos.mpr hδ
  rw [sub_nonneg,div_pow,div_pow,div_mul_div_comm,
    div_le_div_iff₀ (mul_pos (pow_pos hS _) (pow_pos hY _)) hD]
  simpa only [mul_assoc,mul_left_comm,mul_comm]

theorem odds_mono {u v : ℝ} (hu : u<1) (hv : v<1) (huv : u≤v) :
    u/(1-u)≤v/(1-v) := by
  rw [div_le_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hv)]
  nlinarith only [huv]

theorem odds_strict {u v : ℝ} (hu : u<1) (hv : v<1) (huv : u<v) :
    u/(1-u)<v/(1-v) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hv)]
  nlinarith only [huv]

theorem branch_sign_strict (a l y : ℝ) (j r : ℕ) (p q : ℝ)
    (hpq : p<q) (hys : 0≤y) (hy : y<1)
    (hsq : 0≤middle a l j q) (hsp : middle a l j p<1)
    (hp : p-middle a l j p<1) (hq : q-middle a l j q<1) :
    (p-middle a l j p)/(1-(p-middle a l j p))-
      (middle a l j p/(1-middle a l j p))^j*(y/(1-y))^r <
    (q-middle a l j q)/(1-(q-middle a l j q))-
      (middle a l j q/(1-middle a l j q))^j*(y/(1-y))^r := by
  let s := middle a l j
  have hj : (0:ℝ)<((j+1:ℕ):ℝ) := by positivity
  have hsq' : s q≤s p := by
    unfold s middle
    exact add_le_add_left (div_le_div_of_nonneg_right (by linarith only [hpq]) hj.le) a
  have hδ : p-s p<q-s q := by linarith only [hpq,hsq']
  have hδO := odds_strict hp hq hδ
  have hO := odds_mono (hsq'.trans_lt hsp) hsp hsq'
  have hpow := pow_le_pow_left₀ (div_nonneg hsq (sub_pos.mpr (hsq'.trans_lt hsp)).le) hO j
  have hw := mul_le_mul_of_nonneg_right hpow
    (pow_nonneg (div_nonneg hys (sub_pos.mpr hy).le) r)
  linarith only [hδO,hw]

theorem least_at_ordered_turn {f d ψ : ℝ→ℝ} {a b z : ℝ}
    (hz : z∈Icc a b) (hf : ∀ x∈Icc a b,HasDerivAt f (d x) x)
    (h_left : ∀ x∈Icc a z,d x≤0) (h_right : ∀ x∈Icc z b,0≤d x) :
    ∀ x∈Icc a b,f z≤f x := by
  have HL (x : ℝ) (hx : x∈Icc a z) : x∈Icc a b :=
    ⟨hx.1,hx.2.trans hz.2⟩
  have HR (x : ℝ) (hx : x∈Icc z b) : x∈Icc a b :=
    ⟨hz.1.trans hx.1,hx.2⟩
  have hL : AntitoneOn f (Icc a z) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hf x (HL x hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (hf x (HL x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx; rw [(hf x (HL x (interior_subset hx))).deriv]; exact h_left x (interior_subset hx)
  have hR : MonotoneOn f (Icc z b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hf x (HR x hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (hf x (HR x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx; rw [(hf x (HR x (interior_subset hx))).deriv]; exact h_right x (interior_subset hx)
  intro x hx
  rcases le_total x z with H|H
  · exact hL (show x∈Icc a z from ⟨hx.1,H⟩) (show z∈Icc a z from ⟨hz.1,le_rfl⟩) H
  · exact hR (show z∈Icc z b from ⟨le_rfl,hz.2⟩) (show x∈Icc z b from ⟨H,hx.2⟩) H

theorem branch_minimizer_from_monotone_sign {f d ψ : ℝ→ℝ} {a b : ℝ}
    (hab : a≤b) (hf : ∀ x∈Icc a b,HasDerivAt f (d x) x)
    (hψ : ContinuousOn ψ (Icc a b)) (hinc : StrictMonoOn ψ (Icc a b))
    (hneg : ∀ x∈Icc a b,ψ x≤0 → d x≤0)
    (hpos : ∀ x∈Icc a b,0≤ψ x → 0≤d x) :
    ∃ z∈Icc a b,
      ((z=a ∧ 0≤ψ a) ∨ (z=b ∧ ψ b≤0) ∨ (ψ z=0 ∧
        ∀ w∈Icc a b,ψ w=0 → w=z)) ∧ ∀ x∈Icc a b,f z≤f x := by
  have ha : a∈Icc a b := ⟨le_rfl,hab⟩
  have hb : b∈Icc a b := ⟨hab,le_rfl⟩
  by_cases hA : 0≤ψ a
  · refine ⟨a,ha,Or.inl ⟨rfl,hA⟩,?_⟩
    intro x hx
    by_cases h : x=a
    · rw [h]
    · have H : MonotoneOn f (Icc a b) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact fun t ht=>(hf t ht).continuousAt.continuousWithinAt
        · exact fun t ht=>(hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have Ht := interior_subset ht
          rw [(hf t Ht).deriv]
          exact hpos t Ht (hA.trans (hinc.monotoneOn ha Ht Ht.1))
      exact H ha hx hx.1
  · by_cases hB : ψ b≤0
    · refine ⟨b,hb,Or.inr (Or.inl ⟨rfl,hB⟩),?_⟩
      have H : AntitoneOn f (Icc a b) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun t ht=>(hf t ht).continuousAt.continuousWithinAt
        · exact fun t ht=>(hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have Ht := interior_subset ht
          rw [(hf t Ht).deriv]
          exact hneg t Ht ((hinc.monotoneOn Ht hb Ht.2).trans hB)
      exact fun x hx => H hx hb hx.2
    · obtain ⟨z,hz,hZ⟩ := intermediate_value_Icc hab hψ
        (show 0∈Icc (ψ a) (ψ b) from ⟨le_of_not_ge hA,le_of_not_ge hB⟩)
      refine ⟨z,hz,Or.inr (Or.inr ⟨hZ,fun w hw hW => hinc.injOn hw hz (hW.trans hZ.symm)⟩),?_⟩
      refine least_at_ordered_turn (ψ:=ψ) hz hf ?_ ?_
      · intro x hx
        have hxF : x∈Icc a b := ⟨hx.1,hx.2.trans hz.2⟩
        exact hneg x hxF ((hinc.monotoneOn hxF hz hx.2).trans_eq hZ)
      · intro x hx
        have hxF : x∈Icc a b := ⟨hz.1.trans hx.1,hx.2⟩
        exact hpos x hxF (hZ.symm.trans_le (hinc.monotoneOn hz hxF hx.1))

def indicator (a l y : ℝ) (j r : ℕ) (w : ℝ) : ℝ :=
  let s := middle a l j w
  let δ := w-s
  δ/(1-δ)-(s/(1-s))^j*(y/(1-y))^r

theorem multiply_indicator (s y δ : ℝ) (j r : ℕ)
    (hs : s<1) (hy : y<1) (hd : δ<1) :
    δ*(1-s)^j*(1-y)^r-(1-δ)*s^j*y^r =
      ((1-δ)*(1-s)^j*(1-y)^r)*(δ/(1-δ)-(s/(1-s))^j*(y/(1-y))^r) := by
  have hS : 1-s≠0 := (sub_pos.mpr hs).ne'
  have hY : 1-y≠0 := (sub_pos.mpr hy).ne'
  have hD : 1-δ≠0 := (sub_pos.mpr hd).ne'
  rw [div_pow,div_pow]
  field_simp [hS,hY,hD,pow_ne_zero j hS,pow_ne_zero r hY]
  <;> ring

theorem score_branch_minimizer (a l y lo hi : ℝ) (j r : ℕ) (hord : lo≤hi)
    (hy : 0≤y) (hy1 : y<1)
    (H : ∀ w∈Icc lo hi,
      0≤middle a l j w ∧ middle a l j w<1 ∧ w-middle a l j w<1) :
    ∃ z∈Icc lo hi,
      ((z=lo ∧ 0 ≤ indicator a l y j r lo) ∨ (z=hi ∧ indicator a l y j r hi≤0) ∨
        (indicator a l y j r z=0 ∧ ∀ w∈Icc lo hi,indicator a l y j r w=0 → w=z)) ∧
      ∀ w∈Icc lo hi,score a l y j r z≤score a l y j r w := by
  let F := score a l y j r
  let s := middle a l j
  let δ := fun z => z-s z
  let ψ := indicator a l y j r
  let W := fun z => (1-δ z)*(1-s z)^j*(1-y)^r
  have hs : Continuous s := by unfold s middle; fun_prop
  have hd : Continuous δ := continuous_id.sub hs
  have HC : ContinuousOn ψ (Icc lo hi) := by
    unfold ψ indicator
    exact
      (hd.continuousOn.div (continuous_const.sub hd).continuousOn
        (fun z hz=>(sub_pos.mpr (H z hz).2.2).ne')).sub
      (((hs.continuousOn.div (continuous_const.sub hs).continuousOn
        (fun z hz=>(sub_pos.mpr (H z hz).2.1).ne')).pow j).mul continuousOn_const)
  have HI : StrictMonoOn ψ (Icc lo hi) := by
    intro p hp q hq hpq
    exact branch_sign_strict a l y j r p q hpq hy hy1 (H q hq).1 (H p hp).2.1 (H p hp).2.2 (H q hq).2.2
  have HW (z : ℝ) (hz : z∈Icc lo hi) : 0≤W z := by
    have ⟨_,hS,hD⟩ := H z hz
    exact mul_nonneg (mul_nonneg (sub_pos.mpr hD).le (pow_nonneg (sub_pos.mpr hS).le _))
      (pow_nonneg (sub_pos.mpr hy1).le _)
  have HD (z : ℝ) (hz : z∈Icc lo hi) : HasDerivAt F (W z*ψ z) z := by
    have h := score_derivative a l y z j r
    have E : 1-z+s z=1-δ z := by unfold δ; ring
    change HasDerivAt F (δ z*(1-s z)^j*(1-y)^r-(1-z+s z)*(s z)^j*y^r) z at h
    rw [E,multiply_indicator (s z) y (δ z) j r (H z hz).2.1 hy1 (H z hz).2.2] at h
    exact h
  exact branch_minimizer_from_monotone_sign hord HD HC HI
    (fun z hz h => mul_nonpos_of_nonneg_of_nonpos (HW z hz) h)
    (fun z hz h => mul_nonneg (HW z hz) h)

#print axioms score_derivative
#print axioms derivative_sign
#print axioms branch_sign_strict
#print axioms branch_minimizer_from_monotone_sign
#print axioms score_branch_minimizer
end
end OddTVBranch
