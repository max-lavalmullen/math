import Mathlib.Data.Matrix.Notation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace OrderValue
noncomputable section
open scoped BigOperators

def basis4 (x : ℝ) : Fin 5 → ℝ :=
  ![(1-x)^4,4*x*(1-x)^3,6*x^2*(1-x)^2,4*x^3*(1-x),x^4]
def basis3 (x : ℝ) : Fin 4 → ℝ :=
  ![(1-x)^3,3*x*(1-x)^2,3*x^2*(1-x),x^3]

def row4L (p : Fin 5 → ℤ) : Fin 5 → ℤ :=
  ![16*p 0,8*(p 0+p 1),4*(p 0+2*p 1+p 2),2*(p 0+3*p 1+3*p 2+p 3),
    p 0+4*p 1+6*p 2+4*p 3+p 4]
def row4R (p : Fin 5 → ℤ) : Fin 5 → ℤ :=
  ![p 0+4*p 1+6*p 2+4*p 3+p 4,2*(p 1+3*p 2+3*p 3+p 4),
    4*(p 2+2*p 3+p 4),8*(p 3+p 4),16*p 4]
def row3L (p : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![8*p 0,4*(p 0+p 1),2*(p 0+2*p 1+p 2),p 0+3*p 1+3*p 2+p 3]
def row3R (p : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![p 0+3*p 1+3*p 2+p 3,2*(p 1+2*p 2+p 3),4*(p 2+p 3),8*p 3]

theorem basis4_nonneg (x : ℝ) (h0 : 0≤x) (h1 : x≤1) (i : Fin 5) :
    0≤basis4 x i := by
  have h : 0≤1-x := sub_nonneg.mpr h1
  fin_cases i <;> simp [basis4] <;> positivity

theorem basis3_nonneg (x : ℝ) (h0 : 0≤x) (h1 : x≤1) (i : Fin 4) :
    0≤basis3 x i := by
  have h : 0≤1-x := sub_nonneg.mpr h1
  fin_cases i <;> simp [basis3] <;> positivity

theorem eval_row4L (p : Fin 5 → ℤ) (x : ℝ) :
    (∑ i,(row4L p i : ℝ)*basis4 x i)=16*(∑ i,(p i : ℝ)*basis4 (x/2) i) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  simp [row4L,basis4]
  ring

theorem eval_row4R (p : Fin 5 → ℤ) (x : ℝ) :
    (∑ i,(row4R p i : ℝ)*basis4 x i)=16*(∑ i,(p i : ℝ)*basis4 ((1+x)/2) i) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  simp [row4R,basis4]
  ring

theorem eval_row3L (p : Fin 4 → ℤ) (x : ℝ) :
    (∑ i,(row3L p i : ℝ)*basis3 x i)=8*(∑ i,(p i : ℝ)*basis3 (x/2) i) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  simp [row3L,basis3]
  ring

theorem eval_row3R (p : Fin 4 → ℤ) (x : ℝ) :
    (∑ i,(row3R p i : ℝ)*basis3 x i)=8*(∑ i,(p i : ℝ)*basis3 ((1+x)/2) i) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  simp [row3R,basis3]
  ring

#print axioms eval_row4L
#print axioms eval_row4R
#print axioms eval_row3L
#print axioms eval_row3R
end
end OrderValue
