import MathProofs.ThreeWiseEquality.RaySeparation
import MathProofs.ThreeWiseEquality.EqualitySupport
import MathProofs.CorrelationGapN4ThreeWiseGlobal

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (expect Admissible HasMarginals empty hit pointMix total)
open MathProofs.ThreeWiseFour.Cone (encodedRayValue)
open MathProofs.ThreeWiseFour.Cone.ExactRayOrbits (rays)
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def StructuralEquality (x : RV) (p : Unrestricted) (f : Payoff) : Prop :=
  ZeroPay x f ∨
    uniform4 x ∧ p=pointMix x ∧ ∃ a : ℝ, 0<a ∧ f = fun S => a*hit univ S

theorem uniform4_total {x : RV} (h : uniform4 x) : total x=1 := by
  simp [total,h] <;> norm_num

theorem uniform_best_hit {x : RV} {d : ℝ} (hx : ∀ i,0≤x i ∧ x i≤1)
    (hu : uniform4 x) (hd : Best x d) :
    expect (shift x d) (hit univ)=(11/16:ℝ) := by
  rw [best_full_low_score hx hd (uniform4_total hu).le]
  norm_num [ParityBalance.gapScore,hu]

theorem uniform_pointMix_hit {x : RV} (hu : uniform4 x) :
    expect (pointMix x) (hit univ) = 1 := by
  rw [CorrelationGapFinite.expect_pointMix]
  simp only [show ∀ i : I, hit univ (CorrelationGapFinite.single i) = 1 from
    CorrelationGapFinite.orAll_single, mul_one]
  exact uniform4_total hu

theorem four_best_equality (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : Unrestricted) (hp : HasMarginals p x) (f : Payoff) (hf : Admissible f) :
    (11/16:ℝ)*expect p f = expect (shift x d) f ↔ StructuralEquality x p f := by
  constructor
  · intro he
    by_cases hzero : expect p f=0
    · exact Or.inl ((value_zero_iff hp (fun i => (hx i).1) hf).mp hzero)
    have hpos := lt_of_le_of_ne (expect_nonneg_adm hp hf) (Ne.symm hzero)
    have hnorm := four_best x hx d hd p hp _ (CorrelationGapFinite.normalized_admissible hf)
    rw [CorrelationGapFinite.expect_shift p x hp, CorrelationGapFinite.expect_shift _
      x (best_is_independent hx hd).1] at hnorm
    have f0 : f empty=0 := by linarith only [he,hnorm,hf.1 empty]
    obtain ⟨w,hw,hfexp⟩ := normalized_ray_expansion f hf f0
    have hrepr : f = fun S => ∑ i,w i*rayPay i S := hfexp
    have hmix := he
    rw [hfexp,expect_ray_mix,expect_ray_mix] at hmix
    change (11/16:ℝ)*(∑ i,w i*expect p (rayPay i)) =
      ∑ i,w i*expect (shift x d) (rayPay i) at hmix
    let loss (j : Fin 41) : ℝ :=
      expect (shift x d) (rayPay j)-(11/16:ℝ)*expect p (rayPay j)
    have hn (j : Fin 41) : 0≤loss j := sub_nonneg.mpr (ray_comparison j x hx d hd p hp).1
    have hzsum : ∑ j,w j*loss j=0 := by
      have aux : (∑ j,w j*((11/16:ℝ)*expect p (rayPay j))) =
          (11/16:ℝ)*(∑ j,w j*expect p (rayPay j)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      simp only [loss,mul_sub,Finset.sum_sub_distrib]
      rw [aux,hmix,sub_self]
    have hzero_term (j : Fin 41) : w j*loss j=0 :=
      (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i) (hn i))).mp hzsum j (mem_univ _)
    have hmixPos := hpos
    rw [hfexp,expect_ray_mix] at hmixPos
    change 0 < ∑ j,w j*expect p (rayPay j) at hmixPos
    have hpositive : ∃ j, 0 < w j*expect p (rayPay j) := by
      by_contra! no
      exact not_lt_of_ge (sum_nonpos (fun j _ => no j)) hmixPos
    have hu : uniform4 x := by
      by_contra hnu
      obtain ⟨j,hj⟩ := hpositive
      have hw' : 0<w j := by
        refine lt_of_le_of_ne (hw j) ?_
        intro E
        rw [←E,zero_mul] at hj
        exact (lt_irrefl _ hj)
      have hp' : 0<expect p (rayPay j) := pos_of_mul_pos_right hj (hw j)
      have hl : 0<loss j := sub_pos.mpr ((ray_comparison j x hx d hd p hp).2 hp' (Or.inr hnu))
      exact (mul_pos hw' hl).ne' (hzero_term j)
    have hwzero (j : Fin 41) (hj : j≠16) : w j=0 := by
      by_contra hnz
      have hw' : 0<w j := lt_of_le_of_ne (hw j) (Ne.symm hnz)
      have hl : 0<loss j := sub_pos.mpr
        ((ray_comparison j x hx d hd p hp).2 (ray_uniform_positive j x hu p hp) (Or.inl hj))
      exact (mul_pos hw' hl).ne' (hzero_term j)
    have hpay : f=fun S => w 16*hit univ S := by
      rw [hrepr]
      funext S
      rw [sum_eq_single 16,full_ray_eq_hit]
      · intro j _ hj
        rw [hwzero j hj,zero_mul]
      · simp
    have ha : 0<w 16 := by
      refine lt_of_le_of_ne (hw 16) ?_
      intro h
      rw [hpay,expect_pay_scale,←h,zero_mul] at hpos
      exact lt_irrefl _ hpos
    rw [hpay,expect_pay_scale,expect_pay_scale,uniform_best_hit hx hu hd] at he
    have hmul : w 16*((11/16:ℝ)*expect p (hit univ)) = w 16*(11/16:ℝ) := by
      simpa only [mul_left_comm (w 16) (11/16:ℝ)] using he
    have hp1 : expect p (hit univ)=1 := by
      have h := mul_left_cancel₀ ha.ne' hmul
      linarith only [h]
    exact Or.inr ⟨hu,one_hit_law_unique x p hp (uniform4_total hu) hp1,w 16,ha,hpay⟩
  · rintro (hz | ⟨hu,hp',a,ha,hf'⟩)
    · rw [(value_zero_iff hp (fun i => (hx i).1) hf).mpr hz,
        (value_zero_iff (best_is_independent hx hd).1 (fun i => (hx i).1) hf).mpr hz,mul_zero]
    · rw [hf',expect_pay_scale,expect_pay_scale,hp',uniform_pointMix_hit hu,uniform_best_hit hx hu hd]
      ring

theorem best_maximizes_full_hit (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (q : Law I) (hq : IsAlmostIndependent x q) :
    expect q (hit univ) ≤ expect (shift x d) (hit univ) := by
  obtain ⟨T,hT,rfl,hm⟩ := hd
  obtain ⟨W,z,hW,hmin,rfl,_,hall⟩ := attaining_shift x hx (by decide)
  have he := le_antisymm (hm W hW) (hmin T hT)
  simpa only [shift,he] using hall q hq univ

theorem best_full_unique (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (q : Law I) (hq : IsAlmostIndependent x q)
    (he : expect q (hit univ) = expect (shift x d) (hit univ)) :
    q = shift x d := by
  have hshift := best_is_independent hx hd
  rw [expect_full_hit q hq.1.mass,expect_full_hit (shift x d) hshift.1.mass] at he
  obtain ⟨c,rfl⟩ := hq.eq_shift
  simp only [shift,ParityShift,parity_noneOn,mul_one] at he
  have hc : c = -d := by linarith only [he]
  simp only [shift,hc]

#print axioms best_full_unique
theorem all_threewise_equality (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1)
    (p : Unrestricted) (hp : HasMarginals p x) (f : Payoff) (hf : Admissible f) :
    (∀ q : Law I, IsAlmostIndependent x q → expect q f ≤ (11/16:ℝ)*expect p f) ↔
        StructuralEquality x p f := by
  obtain ⟨T,z,hT,hmin,rfl,hz,_⟩ := attaining_shift x hx (by decide)
  let d := CorrelationGapFinite.productLaw x T
  have hd : Best x d := ⟨T,hT,rfl,hmin⟩
  have hz' : IsAlmostIndependent x (shift x d) := hz
  constructor
  · intro h
    have hq : IsAlmostIndependent x (shift x d) := hz
    exact (four_best_equality x hx d hd p hp f hf).mp
      (le_antisymm (four_best x hx d hd p hp f hf) (h _ hq))
  · intro H q hq
    have eq := (four_best_equality x hx d hd p hp f hf).mpr H
    rw [eq]
    rcases H with H | ⟨hu,hp',a,ha,hf'⟩
    · rw [(value_zero_iff hq.1 (fun i => (hx i).1) hf).mpr H,
        (value_zero_iff hz'.1 (fun i => (hx i).1) hf).mpr H]
    · rw [hf',expect_pay_scale,expect_pay_scale]
      exact mul_le_mul_of_nonneg_left (best_maximizes_full_hit x hx d hd q hq) ha.le

/-- Uniform linear separation in comparator value off the full-coverage generator. -/
theorem ray_mixture_separation (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : Unrestricted) (hp : HasMarginals p x) (w : Fin 41 → ℝ) (hw : ∀ j,0≤w j)
    (f : Payoff) (hf : f=fun S => ∑ j,w j*rayPay j S) :
    (∑ j : Fin 41, if j=16 then w j*(expect (shift x d) (rayPay j)-(11/16:ℝ)*expect p (rayPay j))
      else (1/80:ℝ)*w j*expect p (rayPay j)) ≤
      expect (shift x d) f-(11/16:ℝ)*expect p f := by
  have hsum : (∑ j : Fin 41,w j*(expect (shift x d) (rayPay j)-(11/16:ℝ)*expect p (rayPay j))) =
      expect (shift x d) f-(11/16:ℝ)*expect p f := by
    rw [hf]
    change _ = expect (shift x d) (fun S => ∑ j,w j*encodedRayValue (rays j) S)-
      (11/16:ℝ)*expect p (fun S => ∑ j,w j*encodedRayValue (rays j) S)
    rw [expect_ray_mix,expect_ray_mix]
    simp only [rayPay,mul_sub,Finset.sum_sub_distrib,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  rw [←hsum]
  apply sum_le_sum
  intro j _
  by_cases hj : j=16
  · rw [if_pos hj]
  · rw [if_neg hj]
    have b := nonfull_separation j hj x hx d hd p hp
    have H := mul_le_mul_of_nonneg_left b (hw j)
    nlinarith only [H]

#print axioms ray_mixture_separation
#print axioms all_threewise_equality
#print axioms four_best_equality
end
end MathProofs.ConcaveCoverage.Box
