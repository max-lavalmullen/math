import MathProofs.ThreeWiseFour.BoxCap
import MathProofs.ThreeWiseFour.Orbit17
import MathProofs.ThreeWiseFour.Orbit26
import MathProofs.ThreeWiseFour.Orbit28
import MathProofs.ThreeWiseFour.Orbit35

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (productLaw expect HasMarginals Admissible empty total hit)
open MathProofs.ThreeWiseFour.Cone (encodedRayValue)
open MathProofs.ThreeWiseFour.Cone.ExactRayOrbits (rays reps)
noncomputable section

def orbitValue : Fin 11 → Ray :=
  ![capInt 8 1,capInt 12 1,capInt 14 1,capInt 14 2,capInt 15 1,
    ray17,capInt 15 2,ray26,capInt 15 3,ray28,ray35]

theorem orbit_value_match : ∀ r j, orbitValue r j = rays (reps r) j := by
  decide +kernel

theorem orbit_bound (r : Fin 11) (x : RV) (hx : ∀ i, 0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (hs : 1≤total x)
    (p : MathProofs.ThreeWiseFour.Bits.Law) (hp : HasMarginals p x) :
    (11/16:ℝ)* expect p (encodedRayValue (rays (reps r))) ≤
      expect (shift x d) (encodedRayValue (rays (reps r))) := by
  rw [← funext (orbit_value_match r)]
  have hcap (m : M) (k : Fin 5) :
      (11/16:ℝ)* expect p (encodedRayValue (capInt m k)) ≤
          expect (shift x d) (encodedRayValue (capInt m k)) := by
    rw [capInt_value]
    exact high_maskRank_best hx hd hs p hp (maskSet m) k.val (by omega)
  fin_cases r
  · exact hcap 8 1
  · exact hcap 12 1
  · exact hcap 14 1
  · exact hcap 14 2
  · exact hcap 15 1
  · exact encoded_cert_bound tree17_valid x hx d hd p hp
  · exact hcap 15 2
  · exact encoded_cert_bound tree26_valid x hx d hd p hp
  · exact hcap 15 3
  · exact encoded_cert_bound tree28_valid x hx d hd p hp
  · exact encoded_cert_bound tree35_valid x hx d hd p hp

theorem total_relabel (x : RV) (e : Equiv.Perm I) : total (x ∘ e)=total x :=
  Equiv.sum_comp e x

theorem ray_bound (j : Fin 41) (x : RV) (hx : ∀ i, 0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (hs : 1≤total x)
    (p : MathProofs.ThreeWiseFour.Bits.Law) (hp : HasMarginals p x) :
    (11/16:ℝ)* expect p (encodedRayValue (rays j)) ≤
      expect (shift x d) (encodedRayValue (rays j)) := by
  obtain ⟨r,f,hf,he⟩ := MathProofs.ThreeWiseFour.Cone.ExactRayOrbits.eleven_covers j
  let e : Equiv.Perm I := Equiv.ofBijective f hf
  have hf' : MathProofs.ThreeWiseFour.Bits.relabelObjective e (encodedRayValue (rays j)) =
      encodedRayValue (rays (reps r)) := by
    funext S
    obtain ⟨B,rfl⟩ := (MathProofs.ThreeWiseFour.Bits.relabelBundle e).surjective S
    unfold MathProofs.ThreeWiseFour.Bits.relabelObjective
    rw [Equiv.symm_apply_apply]
    have hc := he (MathProofs.ThreeWiseFour.Bits.encBundle B)
    unfold MathProofs.ThreeWiseFour.Bits.moveMask at hc
    rw [MathProofs.ThreeWiseFour.Bits.uncoded_coded] at hc
    change ((rays j (MathProofs.ThreeWiseFour.Bits.encBundle B) : ℤ) : ℝ) =
      ((rays (reps r) (MathProofs.ThreeWiseFour.Bits.encBundle (fun i => B (f i))) : ℤ) : ℝ)
    exact_mod_cast hc.symm
  apply bound_relabel e x hx d hd p hp
  rw [hf']
  exact orbit_bound r (x ∘ e) (fun i => hx (e i)) d (best_relabel e hd)
      (by simpa only [total_relabel] using hs) (MathProofs.ThreeWiseFour.Bits.relabelLaw e p) (marginals_relabel e hp)

theorem normalized_ray_expansion (f : MathProofs.ThreeWiseFour.Bits.Bundle → ℝ)
    (hf : Admissible f) (hz : f empty = 0) :
    ∃ w : Fin 41 → ℝ, (∀ i, 0≤w i) ∧ f = fun S => ∑ i, w i*encodedRayValue (rays i) S := by
  exact MathProofs.ThreeWiseFour.Cone.normalized_generated f hf hz

theorem expect_ray_mix (p : MathProofs.ThreeWiseFour.Bits.Law) (w : Fin 41 → ℝ) :
    expect p (fun S => ∑ i, w i*encodedRayValue (rays i) S) =
      ∑ i, w i*expect p (encodedRayValue (rays i)) := by
  simp only [CorrelationGapFinite.expect,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro S _
  ring

theorem normalized_best (x : RV) (hx : ∀ i, 0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : MathProofs.ThreeWiseFour.Bits.Law) (hp : HasMarginals p x)
    (f : MathProofs.ThreeWiseFour.Bits.Bundle → ℝ) (hf : Admissible f) (hz : f empty=0) :
    (11/16:ℝ)* expect p f ≤ expect (shift x d) f := by
  by_cases hs : total x≤1
  · exact low_submodular_best hx hd hs p hp f hf hz
  · obtain ⟨w,hw,he⟩ := normalized_ray_expansion f hf hz
    rw [he,expect_ray_mix,expect_ray_mix,mul_sum]
    apply sum_le_sum
    intro i _
    have hh := mul_le_mul_of_nonneg_left
      (ray_bound i x hx d hd (le_of_not_ge hs) p hp) (hw i)
    rwa [← mul_assoc,mul_comm (w i),mul_assoc] at hh

theorem four_best (x : RV) (hx : ∀ i, 0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : MathProofs.ThreeWiseFour.Bits.Law) (hp : HasMarginals p x)
    (f : MathProofs.ThreeWiseFour.Bits.Bundle → ℝ) (hf : Admissible f) :
    (11/16:ℝ)* expect p f ≤ expect (shift x d) f := by
  have he := normalized_best x hx d hd p hp _ (CorrelationGapFinite.normalized_admissible hf) (sub_self _)
  rw [CorrelationGapFinite.expect_shift p x hp,CorrelationGapFinite.expect_shift _ x (best_is_independent hx hd).1] at he
  linarith only [he,hf.1 empty]

def FourGlobal (r : ℝ) : Prop :=
  ∀ x : RV, (∀ i,0≤x i ∧ x i≤1) →
    ∃ q, IsAlmostIndependent x q ∧
      ∀ (p : MathProofs.ThreeWiseFour.Bits.Law) (f : MathProofs.ThreeWiseFour.Bits.Bundle → ℝ),
        HasMarginals p x → Admissible f → r*expect p f ≤ expect q f

theorem sharp_global_threewise_four (r : ℝ) : FourGlobal r ↔ r ≤ (11/16:ℝ) := by
  constructor
  · intro H
    apply (fourSharpAt r).mp
    intro x hx hs f p hf hp
    obtain ⟨q,hq,h⟩ := H x hx
    exact ⟨q,hq,h p f hp hf⟩
  · intro hr x hx
    obtain ⟨T,q,hT,hmin,rfl,hq,_⟩ := attaining_shift x hx (by decide)
    refine ⟨_,hq,?_⟩
    intro p f hp hf
    have hp0 : 0≤expect p f := sum_nonneg (fun S _ => mul_nonneg (hp.nonneg S) (hf.1 S))
    exact (mul_le_mul_of_nonneg_right hr hp0).trans
      (four_best x hx (productLaw x T) ⟨T,hT,rfl,hmin⟩ p hp f hf)

def FourPointwise (r : ℝ) : Prop :=
  ∀ x : RV, (∀ i,0≤x i ∧ x i≤1) →
      ∀ (p : MathProofs.ThreeWiseFour.Bits.Law) (f : MathProofs.ThreeWiseFour.Bits.Bundle → ℝ),
        HasMarginals p x → Admissible f →
        ∃ q, IsAlmostIndependent x q ∧ r*expect p f ≤ expect q f

theorem sharp_pointwise_threewise_four (r : ℝ) : FourPointwise r ↔ r ≤ (11/16:ℝ) := by
  constructor
  · intro H
    exact (fourSharpAt r).mp (fun x hx _ f p hf hp => H x hx p f hp hf)
  · intro hr x hx p f hp hf
    obtain ⟨q,hq,h⟩ := (sharp_global_threewise_four r).mpr hr x hx
    exact ⟨q,hq,h p f hp hf⟩

#print axioms sharp_pointwise_threewise_four
#print axioms sharp_global_threewise_four
#print axioms four_best
end
end MathProofs.ConcaveCoverage.Box
