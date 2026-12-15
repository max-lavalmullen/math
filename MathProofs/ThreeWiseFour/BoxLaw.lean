import MathProofs.ThreeWiseFour.BoxRetains
import MathProofs.CorrelationGapAlmostIndependentDimension
import MathProofs.ThreeWiseFour.Polytope

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
noncomputable section

theorem b_inj : Function.Injective b := by
  decide +kernel

def bm : M ≃ MathProofs.ThreeWiseFour.Bits.Bundle :=
  Equiv.ofBijective b ⟨b_inj, by
    intro S
    obtain ⟨j,hj⟩ := corners_exhaust S
    exact ⟨j,funext hj⟩⟩

def fRay (v : Ray) (S : MathProofs.ThreeWiseFour.Bits.Bundle) : ℝ := v (bm.symm S)

def shift (x : RV) (d : ℝ) : MathProofs.ThreeWiseFour.Bits.Law := CorrelationGapAlmostIndependent.ParityShift x (-d)

def Best (x : RV) (d : ℝ) : Prop :=
  ∃ T : MathProofs.ThreeWiseFour.Bits.Bundle, CorrelationGapAlmostIndependent.parity T = 1 ∧ d = CorrelationGapFinite.productLaw x T ∧
    ∀ S : MathProofs.ThreeWiseFour.Bits.Bundle, CorrelationGapAlmostIndependent.parity S = 1 → d ≤ CorrelationGapFinite.productLaw x S

theorem cell_prod (j : M) (x : RV) : productCell (b j) x = CorrelationGapFinite.productLaw x (bm j) := by
  unfold productCell CorrelationGapFinite.productLaw
  apply prod_congr rfl
  intro i _
  change (if b j i then x i else 1-x i) = CorrelationGapFinite.weight x i (b j i)
  cases h : b j i <;> simp [CorrelationGapFinite.weight,h]

theorem parity_index (j : M) : CorrelationGapAlmostIndependent.parity (bm j) = if parityEven j then 1 else -1 := by
  rw [CorrelationGapAlmostIndependent.parity_active_card]
  have H : ∀ j : M, (-1:ℤ)^(CorrelationGapAlmostIndependent.active (b j)).card = if parityEven j then (1:ℤ) else -1 := by
    decide +kernel
  have h := H j
  change (-1:ℝ)^(CorrelationGapAlmostIndependent.active (b j)).card = _
  split <;> rename_i hh <;> simp [hh] at h <;> exact_mod_cast h

theorem expect_ray_index (p : MathProofs.ThreeWiseFour.Bits.Law) (v : Ray) :
    CorrelationGapFinite.expect p (fRay v) = ∑ j : M, p (bm j) * (v j : ℝ) := by
  unfold CorrelationGapFinite.expect
  rw [← bm.sum_comp (fun S : MathProofs.ThreeWiseFour.Bits.Bundle => p S * fRay v S)]
  simp [fRay]

theorem expect_ray_shift (x : RV) (d : ℝ) (v : Ray) :
    CorrelationGapFinite.expect (shift x d) (fRay v) = realProduct v x - d * (signedMass v : ℝ) := by
  rw [expect_ray_index]
  simp only [shift,CorrelationGapAlmostIndependent.ParityShift,parity_index,add_mul,Finset.sum_add_distrib,neg_mul,mul_assoc,
    ←Finset.mul_sum,realProduct,signedMass,Int.cast_sum,sub_eq_add_neg]
  congr 1
  · apply sum_congr rfl
    intro j _
    rw [cell_prod, mul_comm]
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    split <;> simp_all

theorem certified_ray_bound {v : Ray} {T : GridTree}
    (h : treeValid v (fun _ => 0) (fun _ => 64) T)
    (x : RV) (hx : ∀ i, 0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (p : MathProofs.ThreeWiseFour.Bits.Law) (hp : CorrelationGapFinite.HasMarginals p x) :
    (11/16:ℝ)* CorrelationGapFinite.expect p (fRay v) ≤ CorrelationGapFinite.expect (shift x d) (fRay v) := by
  rw [expect_ray_index,expect_ray_shift]
  obtain ⟨W,hW,rfl,hmin⟩ := hd
  refine tree_retains h x (fun j => p (bm j)) hx (fun j => hp.nonneg _) ?_
    ?_ _ (CorrelationGapFinite.productLaw_nonneg x hx W) ?_
  · rw [bm.sum_comp p, hp.mass]
  · intro i
    have hi := bm.sum_comp (fun S : MathProofs.ThreeWiseFour.Bits.Bundle => p S * CorrelationGapFinite.bit (S i))
    exact hi.trans (hp.first i)
  · intro j hj
    rw [cell_prod]
    exact hmin _ (by simp [parity_index,hj])

theorem relabel_product (e : Equiv.Perm MathProofs.ThreeWiseFour.Bits.E) (x : RV) (S : MathProofs.ThreeWiseFour.Bits.Bundle) :
    CorrelationGapFinite.productLaw (x ∘ e) (MathProofs.ThreeWiseFour.Bits.relabelBundle e S) = CorrelationGapFinite.productLaw x S := by
  unfold CorrelationGapFinite.productLaw
  exact Equiv.prod_comp e (fun i => CorrelationGapFinite.weight x i (S i))

theorem relabel_parity (e : Equiv.Perm MathProofs.ThreeWiseFour.Bits.E) (S : MathProofs.ThreeWiseFour.Bits.Bundle) :
    CorrelationGapAlmostIndependent.parity (MathProofs.ThreeWiseFour.Bits.relabelBundle e S) = CorrelationGapAlmostIndependent.parity S := by
  unfold CorrelationGapAlmostIndependent.parity
  exact Equiv.prod_comp e (fun i => CorrelationGapAlmostIndependent.sign (S i))

theorem best_relabel (e : Equiv.Perm MathProofs.ThreeWiseFour.Bits.E) {x : RV} {d : ℝ} (h : Best x d) :
    Best (x ∘ e) d := by
  obtain ⟨T,hp,hv,hm⟩ := h
  refine ⟨MathProofs.ThreeWiseFour.Bits.relabelBundle e T, (relabel_parity _ _).trans hp, ?_, ?_⟩
  · rwa [relabel_product]
  · intro S hS
    obtain ⟨B,rfl⟩ := (MathProofs.ThreeWiseFour.Bits.relabelBundle e).surjective S
    rw [relabel_product]
    exact hm B (by rwa [relabel_parity] at hS)

theorem shift_relabel (e : Equiv.Perm MathProofs.ThreeWiseFour.Bits.E) (x : RV) (d : ℝ) :
    MathProofs.ThreeWiseFour.Bits.relabelLaw e (shift x d) = shift (x ∘ e) d := by
  funext S
  obtain ⟨B,rfl⟩ := (MathProofs.ThreeWiseFour.Bits.relabelBundle e).surjective S
  simp only [MathProofs.ThreeWiseFour.Bits.relabelLaw,Equiv.symm_apply_apply,shift,CorrelationGapAlmostIndependent.ParityShift,
    relabel_product,relabel_parity]

theorem bound_relabel (e : Equiv.Perm MathProofs.ThreeWiseFour.Bits.E) (x : RV)
    (hx : ∀ i, 0≤x i ∧ x i≤1) (d : ℝ) (hd : Best x d)
    (p : MathProofs.ThreeWiseFour.Bits.Law) (hp : CorrelationGapFinite.HasMarginals p x) (f : MathProofs.ThreeWiseFour.Bits.Bundle → ℝ)
    (h : (11/16:ℝ)* CorrelationGapFinite.expect (MathProofs.ThreeWiseFour.Bits.relabelLaw e p) (MathProofs.ThreeWiseFour.Bits.relabelObjective e f) ≤
      CorrelationGapFinite.expect (shift (x ∘ e) d) (MathProofs.ThreeWiseFour.Bits.relabelObjective e f)) :
    (11/16:ℝ)* CorrelationGapFinite.expect p f ≤ CorrelationGapFinite.expect (shift x d) f := by
  rw [← shift_relabel] at h
  exact (show (11/16:ℝ)* CorrelationGapFinite.expect (MathProofs.ThreeWiseFour.Bits.relabelLaw e p) (MathProofs.ThreeWiseFour.Bits.relabelObjective e f) ≤
    CorrelationGapFinite.expect (MathProofs.ThreeWiseFour.Bits.relabelLaw e (shift x d)) (MathProofs.ThreeWiseFour.Bits.relabelObjective e f) from h)
    |> fun h => by rwa [MathProofs.ThreeWiseFour.Bits.relabel_expect, MathProofs.ThreeWiseFour.Bits.relabel_expect] at h

def revE : Equiv.Perm MathProofs.ThreeWiseFour.Bits.E :=
  ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩

theorem b_rev (j : M) : bm j = MathProofs.ThreeWiseFour.Bits.relabelBundle revE (MathProofs.ThreeWiseFour.Bits.decodedBundle j) := by
  funext i
  change (j.val.testBit (3-i.val)) = j.val.testBit (i.rev.val)
  congr 1
  have hi := i.isLt
  simp only [Fin.val_rev]
  omega

theorem relabel_encoded_rev (v : Ray) :
    MathProofs.ThreeWiseFour.Bits.relabelObjective revE (MathProofs.ThreeWiseFour.Cone.encodedRayValue v) = fRay v := by
  funext S
  obtain ⟨j,rfl⟩ := bm.surjective S
  change MathProofs.ThreeWiseFour.Cone.encodedRayValue v ((MathProofs.ThreeWiseFour.Bits.relabelBundle revE).symm (bm j)) = _
  have h1 := b_rev j
  have h2 : (MathProofs.ThreeWiseFour.Bits.relabelBundle revE).symm (bm j) =
      MathProofs.ThreeWiseFour.Bits.decodedBundle j := by rw [h1,Equiv.symm_apply_apply]
  rw [h2]
  simp [fRay,MathProofs.ThreeWiseFour.Cone.encodedRayValue,MathProofs.ThreeWiseFour.Bits.coded_uncoded]

theorem marginals_relabel (e : Equiv.Perm MathProofs.ThreeWiseFour.Bits.E) {p : MathProofs.ThreeWiseFour.Bits.Law} {x : RV}
    (hp : CorrelationGapFinite.HasMarginals p x) :
    CorrelationGapFinite.HasMarginals (MathProofs.ThreeWiseFour.Bits.relabelLaw e p) (x ∘ e) := by
  exact MathProofs.ThreeWiseFour.Bits.relabel_marginals e hp

theorem encoded_cert_bound {v : Ray} {T : GridTree}
    (h : treeValid v (fun _ => 0) (fun _ => 64) T)
    (x : RV) (hx : ∀ i, 0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (p : MathProofs.ThreeWiseFour.Bits.Law) (hp : CorrelationGapFinite.HasMarginals p x) :
    (11/16:ℝ)* CorrelationGapFinite.expect p (MathProofs.ThreeWiseFour.Cone.encodedRayValue v) ≤ CorrelationGapFinite.expect (shift x d) (MathProofs.ThreeWiseFour.Cone.encodedRayValue v) := by
  apply bound_relabel revE x hx d hd p hp
  rw [relabel_encoded_rev]
  exact certified_ray_bound h (x ∘ revE) (fun i => hx (revE i)) d (best_relabel revE hd)
    (MathProofs.ThreeWiseFour.Bits.relabelLaw revE p) (marginals_relabel revE hp)

#print axioms encoded_cert_bound
end
end MathProofs.ConcaveCoverage.Box
