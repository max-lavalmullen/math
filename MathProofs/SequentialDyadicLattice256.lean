import MathProofs.SequentialDyadicExpLattice
import MathProofs.SequentialDyadicFactoring

/-! Factor the lattice exponential into a cached fractional residue
and an integer power of one cached base. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 900000

structure ExpLattice256 where
  positiveUnit : DyadicBox
  negativeUnit : DyadicBox
  residue : Fin 256 → DyadicBox

def ExpLattice256.Valid (T : ExpLattice256) : Prop :=
  T.positiveUnit.Holds (Real.exp 1) ∧ T.negativeUnit.Holds (Real.exp (-1)) ∧
    ∀ r, (T.residue r).Holds (Real.exp (((r.val:ℕ):ℝ)/256))

def latticeResidue256 (k : ℤ) : Fin 256 :=
  ⟨(k%256).toNat, by omega⟩

theorem latticeResidue256_cast (k : ℤ) : (((latticeResidue256 k).val:ℕ):ℝ) = ((k%256:ℤ):ℝ) := by
  change (((k%256).toNat:ℕ):ℝ) = ((k%256:ℤ):ℝ)
  exact_mod_cast Int.toNat_of_nonneg (a := k%256) (by omega)

theorem lattice_div256_split (k : ℤ) : (k:ℝ)/256 = ((k/256:ℤ):ℝ) + ((k%256:ℤ):ℝ)/256 := by
  have h := congrArg (fun x : ℤ ↦ (x:ℝ)) (Int.emod_add_ediv k 256)
  push_cast at h
  linarith only [h]

def ExpLattice256.eval (T : ExpLattice256) (k : ℤ) : Option DyadicBox :=
  let q := k/256
  if q.natAbs < 512 then
    let base := if 0 ≤ q then T.positiveUnit else T.negativeUnit
    some ((base.powFuel q.natAbs 9).mul (T.residue (latticeResidue256 k)))
  else none

theorem ExpLattice256.eval_sound {T : ExpLattice256} {k : ℤ} {D : DyadicBox}
    (hT : T.Valid) (he : T.eval k = some D) : D.Holds (Real.exp ((k:ℝ)/256)) := by
  let q := k/256
  have he' : (if q.natAbs < 512 then
    some (((if 0 ≤ q then T.positiveUnit else T.negativeUnit).powFuel q.natAbs 9).mul (T.residue (latticeResidue256 k)))
    else none) = some D := he
  split at he'
  next hq =>
    rw [←Option.some.inj he',lattice_div256_split,Real.exp_add]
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
    · simpa only [latticeResidue256_cast] using hT.2.2 (latticeResidue256 k)
  next hq => cases he'

theorem expLattice256_box_sound {T : ExpLattice256} {A D : DyadicBox} {x : ℝ}
    (hT : T.Valid) (hx : A.Holds x) (he : A.expLattice 256 T.eval = some D) :
    D.Holds (Real.exp x) :=
  expLattice_sound (by norm_num) (fun _ _ hr ↦ T.eval_sound hT hr) hx he

#print axioms ExpLattice256.eval_sound
#print axioms expLattice256_box_sound
end MathProofs.SequentialRobustLearning
