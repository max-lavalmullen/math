import MathProofs.SequentialDyadicBox

/-! Directed enclosure of the real exponential on the complete domain
used by the Gaussian appendix. Nothing here evaluates an analytic expression
with the host machine's floating-point instructions. -/
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.DyadicBox
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def hull (A B : DyadicBox) : DyadicBox := ⟨min A.lo B.lo,max A.hi B.hi⟩

theorem holds_hull_between {A B : DyadicBox} {x y z : ℝ}
    (hx : A.Holds x) (hy : B.Holds y) (hxz : x ≤ z) (hzy : z ≤ y) :
    (A.hull B).Holds z := by
  have hm : ((min A.lo B.lo : ℤ) : ℝ) ≤ (A.lo:ℝ) := by exact_mod_cast min_le_left A.lo B.lo
  have hM : (B.hi:ℝ) ≤ ((max A.hi B.hi : ℤ) : ℝ) := by exact_mod_cast le_max_right A.hi B.hi
  exact ⟨(div_le_div_of_nonneg_right hm scaleR_pos.le).trans (hx.1.trans hxz),
    hzy.trans (hy.2.trans (div_le_div_of_nonneg_right hM scaleR_pos.le))⟩

/-- Simultaneously hold the new term and the sum. The (n+1)-st
term is obtained by one multiplication and one exact outward division. -/
def taylorPair (A : DyadicBox) : ℕ → DyadicBox × DyadicBox
  | 0 => (integer 1, integer 1)
  | n+1 =>
      let p := taylorPair A n
      let t := (p.1.mul A).divInt (((n+1 : ℕ) : ℤ))
      (t,p.2.add t)

theorem holds_taylorPair {A : DyadicBox} {y : ℝ} (hy : A.Holds y) (n : ℕ) :
    (taylorPair A n).1.Holds (y^n/(n.factorial:ℝ)) ∧
    (taylorPair A n).2.Holds (∑ k ∈ Finset.range (n+1), y^k/(k.factorial:ℝ)) := by
  induction n with
  | zero =>
      constructor <;> simpa [taylorPair] using holds_integer 1
  | succ n ih =>
      have hN : 0 < ((n+1 : ℕ) : ℤ) := Int.natCast_pos.mpr (Nat.succ_pos n)
      have h := holds_divInt (holds_mul ih.1 hy) hN
      have h' : ((taylorPair A n).1.mul A |>.divInt (((n+1 : ℕ) : ℤ))).Holds
          (y^(n+1)/((n+1).factorial:ℝ)) := by
        convert h using 1
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, Int.cast_natCast]
        field_simp
        <;> ring <;> simp
      refine ⟨h',?_⟩
      rw [Finset.sum_range_succ]
      exact holds_add ih.2 h'

def expSlack : DyadicBox := (ratio (-2) (10^17)).hull (ratio 2 (10^17))
def expSmall (A : DyadicBox) : DyadicBox := ((taylorPair A 24).2).add expSlack

theorem holds_expSmall {A : DyadicBox} {y : ℝ} (hy : A.Holds y) (hb : |y| ≤ 2) :
    (expSmall A).Holds (Real.exp y) := by
  let P := ∑ n ∈ Finset.range 25, y^n/(n.factorial:ℝ)
  have h := abs_lt.mp (real_exp_degree24_error y hb)
  have hm := holds_ratio (-2) (10^17) (by norm_num)
  have hM := holds_ratio 2 (10^17) (by norm_num)
  have hs : expSlack.Holds (Real.exp y-P) := by
    refine holds_hull_between hm hM ?_ ?_ <;> dsimp [P] <;> norm_num <;> linarith only [h.1,h.2]
  have hc := holds_add (holds_taylorPair hy 24).2 hs
  change (expSmall A).Holds (P + (Real.exp y-P)) at hc
  rwa [add_sub_cancel] at hc

def sqrPow (A : DyadicBox) : ℕ → DyadicBox
  | 0 => A
  | n+1 => let B := sqrPow A n; B.mul B

theorem holds_sqrPow {A : DyadicBox} {x : ℝ} (hx : A.Holds x) (n : ℕ) :
    (sqrPow A n).Holds (x^(2^n : ℕ)) := by
  induction n with
  | zero => simpa [sqrPow] using hx
  | succ n h =>
      unfold sqrPow
      rw [pow_succ,pow_mul,pow_two]
      exact holds_mul h h

def expWide (A : DyadicBox) : DyadicBox := sqrPow (expSmall (A.divInt 128)) 7

theorem holds_expWide {A : DyadicBox} {x : ℝ} (hx : A.Holds x) (hb : |x| ≤ 256) :
    (expWide A).Holds (Real.exp x) := by
  have h := holds_divInt hx (d := 128) (by norm_num)
  norm_num at h
  have hB : |x/128| ≤ 2 := by
    rw [abs_div,abs_of_nonneg (by norm_num : 0 ≤ (128:ℝ))]
    linarith
  have H := holds_sqrPow (holds_expSmall h hB) 7
  have he : Real.exp (x/128)^((2:ℕ)^7) = Real.exp x := by
    rw [← Real.exp_nat_mul]
    norm_num <;> ring <;> simp
  rwa [he] at H

/-- Endpoint evaluation avoids Taylor dependency inflation on non-point inputs. -/
def exp (A : DyadicBox) : DyadicBox :=
  ⟨(expWide (point A.lo)).lo, (expWide (point A.hi)).hi⟩

theorem holds_exp {A : DyadicBox} {x : ℝ} (hx : A.Holds x)
    (hl : |A.lower| ≤ 256) (hh : |A.upper| ≤ 256) :
    A.exp.Holds (Real.exp x) := by
  have hL := holds_expWide (holds_point A.lo) hl
  have hU := holds_expWide (holds_point A.hi) hh
  have a := (hL.1).trans (Real.exp_le_exp.mpr hx.1)
  have b := (Real.exp_le_exp.mpr hx.2).trans (hU.2)
  unfold Holds lower upper exp
  exact ⟨a,b⟩

def expChecked (A : DyadicBox) : Option DyadicBox :=
  if -(256*scale) ≤ A.lo ∧ A.lo ≤ 256*scale ∧ -(256*scale) ≤ A.hi ∧ A.hi ≤ 256*scale
  then some A.exp else none

theorem holds_expChecked {A B : DyadicBox} {x : ℝ} (hx : A.Holds x)
    (hB : expChecked A = some B) : B.Holds (Real.exp x) := by
  unfold expChecked at hB
  split at hB
  next h =>
    rcases Option.some.inj hB with rfl
    have hk (d : ℤ) (h₁ : -(256*scale) ≤ d) (h₂ : d ≤ 256*scale) : |(d:ℝ)/(scale:ℝ)| ≤ 256 := by
      have h₁' : ((-(256*scale) : ℤ):ℝ) ≤ (d:ℝ) := Int.cast_le.mpr h₁
      have h₂' : (d:ℝ) ≤ ((256*scale : ℤ):ℝ) := Int.cast_le.mpr h₂
      push_cast at h₁' h₂'
      exact abs_le.mpr ⟨(le_div_iff₀ scaleR_pos).mpr (by linarith only [h₁']),
        (div_le_iff₀ scaleR_pos).mpr h₂'⟩
    exact holds_exp hx (hk A.lo h.1 h.2.1) (hk A.hi h.2.2.1 h.2.2.2)
  next => simp at hB

#print axioms holds_taylorPair
#print axioms holds_exp
#print axioms holds_expChecked
end MathProofs.SequentialRobustLearning.DyadicBox
