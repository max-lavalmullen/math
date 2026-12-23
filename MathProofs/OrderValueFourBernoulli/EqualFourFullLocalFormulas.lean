import MathProofs.OrderValueFourBernoulli.EqualFourFullChamberPP
import MathProofs.OrderValueFourBernoulli.EqualFourFullChamberPN
import MathProofs.OrderValueFourBernoulli.EqualFourFullChamberNP
import MathProofs.OrderValueFourBernoulli.EqualFourFullChamberNN
namespace OrderValue
noncomputable section
def eq4FullLocalH (e p q : ℝ) : ℝ :=
 (p*q-6*p-12*q+58-e*(p*q-4*p-8*q+28)+(1-e)*max (-eq4U p q) 0+max (-eq4FV e p q) 0)/24
def eq4FullLocalR (e p q : ℝ) : ℝ :=
 (4*p*q-8*p-16*q+62-e*(p*q-5*p-7*q+29))/24

theorem equal_four_full_patch_formulas (e p q : ℝ)
    (he : 0≤e) (he' : e≤1/32)
    (hp : (53:ℝ)/64≤p) (hp' : p≤55/64)
    (hq : (39:ℝ)/64≤q) (hq' : q≤42/64) :
    eq4FullH e p q=eq4FullLocalH e p q ∧ eq4FullR e p q=eq4FullLocalR e p q := by
  rcases le_total 0 (eq4U p q) with hu|hu <;>
  rcases le_total 0 (eq4FV e p q) with hv|hv
  · obtain ⟨H,R⟩ := eq4_full_chamber_pp e p q he he' hp hp' hq hq' hu hv
    rw [H,R]
    unfold eq4FullLocalH eq4FullLocalR
    rw [max_eq_right (neg_nonpos.2 hu),max_eq_right (neg_nonpos.2 hv)]
    constructor <;> ring
  · obtain ⟨H,R⟩ := eq4_full_chamber_pn e p q he he' hp hp' hq hq' hu hv
    rw [H,R]
    unfold eq4FullLocalH eq4FullLocalR
    rw [max_eq_right (neg_nonpos.2 hu),max_eq_left (neg_nonneg.2 hv)]
    unfold eq4FV
    constructor <;> ring
  · obtain ⟨H,R⟩ := eq4_full_chamber_np e p q he he' hp hp' hq hq' hu hv
    rw [H,R]
    unfold eq4FullLocalH eq4FullLocalR
    rw [max_eq_left (neg_nonneg.2 hu),max_eq_right (neg_nonpos.2 hv)]
    unfold eq4U
    constructor <;> ring
  · obtain ⟨H,R⟩ := eq4_full_chamber_nn e p q he he' hp hp' hq hq' hu hv
    rw [H,R]
    unfold eq4FullLocalH eq4FullLocalR
    rw [max_eq_left (neg_nonneg.2 hu),max_eq_left (neg_nonneg.2 hv)]
    unfold eq4U eq4FV
    constructor <;> ring

#print axioms eq4_patch_trilinear
#print axioms equal_four_full_patch_formulas
end
end OrderValue
