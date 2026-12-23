import MathProofs.SequentialDyadicExpLattice
import MathProofs.SequentialDyadicFactoring

/-! Factor the lattice exponential into a cached fractional residue
and an integer power of one cached base. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 900000

structure ExpLattice64 where
  positiveUnit : DyadicBox
  negativeUnit : DyadicBox
  residue : Fin 64 → DyadicBox

def ExpLattice64.Valid (T : ExpLattice64) : Prop :=
  T.positiveUnit.Holds (Real.exp 1) ∧ T.negativeUnit.Holds (Real.exp (-1)) ∧
    ∀ r, (T.residue r).Holds (Real.exp (((r.val:ℕ):ℝ)/64))

def latticeResidue64 (k : ℤ) : Fin 64 :=
  ⟨(k%64).toNat, by omega⟩

theorem latticeResidue64_cast (k : ℤ) : (((latticeResidue64 k).val:ℕ):ℝ) = ((k%64:ℤ):ℝ) := by
  change (((k%64).toNat:ℕ):ℝ) = ((k%64:ℤ):ℝ)
  exact_mod_cast Int.toNat_of_nonneg (a := k%64) (by omega)

theorem lattice_div64_split (k : ℤ) : (k:ℝ)/64 = ((k/64:ℤ):ℝ) + ((k%64:ℤ):ℝ)/64 := by
  have h := congrArg (fun x : ℤ ↦ (x:ℝ)) (Int.emod_add_ediv k 64)
  push_cast at h
  linarith only [h]

def ExpLattice64.eval (T : ExpLattice64) (k : ℤ) : Option DyadicBox :=
  let q := k/64
  if q.natAbs < 512 then
    let base := if 0 ≤ q then T.positiveUnit else T.negativeUnit
    some ((base.powFuel q.natAbs 9).mul (T.residue (latticeResidue64 k)))
  else none

theorem ExpLattice64.eval_sound {T : ExpLattice64} {k : ℤ} {D : DyadicBox}
    (hT : T.Valid) (he : T.eval k = some D) : D.Holds (Real.exp ((k:ℝ)/64)) := by
  let q := k/64
  have he' : (if q.natAbs < 512 then
    some (((if 0 ≤ q then T.positiveUnit else T.negativeUnit).powFuel q.natAbs 9).mul (T.residue (latticeResidue64 k)))
    else none) = some D := he
  split at he'
  next hq =>
    rw [←Option.some.inj he',lattice_div64_split,Real.exp_add]
    apply holds_mul
    · by_cases hq0 : 0 ≤ q
      · rw [if_pos hq0]
        have h := holds_powFuel hT.1 q.natAbs 9 hq
        have H : ((q.natAbs:ℕ):ℝ) = (q:ℝ) := by
          simpa only [Int.cast_natCast] using congrArg (fun y : ℤ ↦ (y:ℝ)) (Int.natAbs_of_nonneg hq0)
        simpa only [←Real.exp_nat_mul,H,mul_one] using h
      · rw [if_neg hq0]
        have h := holds_powFuel hT.2.1 q.natAbs 9 hq
        have hv : ((q.natAbs:ℕ):ℝ) = -(q:ℝ) := by
          have HI : ((q.natAbs:ℕ):ℤ) = -q := by omega
          simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun y : ℤ ↦ (y:ℝ)) HI
        simpa only [←Real.exp_nat_mul,hv,mul_neg_one,neg_neg] using h
    · simpa only [latticeResidue64_cast] using hT.2.2 (latticeResidue64 k)
  next hq => cases he'

theorem expLattice64_box_sound {T : ExpLattice64} {A D : DyadicBox} {x : ℝ}
    (hT : T.Valid) (hx : A.Holds x) (he : A.expLattice 64 T.eval = some D) :
    D.Holds (Real.exp x) :=
  expLattice_sound (by norm_num) (fun _ _ hr ↦ T.eval_sound hT hr) hx he

#print axioms ExpLattice64.eval_sound
#print axioms expLattice64_box_sound
end MathProofs.SequentialRobustLearning
