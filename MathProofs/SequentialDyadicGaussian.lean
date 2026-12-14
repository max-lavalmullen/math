import MathProofs.SequentialDyadicExpr
import MathProofs.SequentialComplexAppendixKernel

/-! Guarded execution of the four actual real-valued appendix kernels. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace DExpr
local infixl:65 " +ₑ " => DExpr.add
local infixl:70 " *ₑ " => DExpr.mul
local infixl:70 " /ₑ " => DExpr.divPos
local prefix:75 "-ₑ " => DExpr.neg

def phiExpr (p : DExpr) : DExpr := .exp (.divInt (-ₑ (.sqr p)) 2) *ₑ .normer
def coshExpr (p : DExpr) : DExpr := .divInt (.exp p +ₑ .exp (-ₑ p)) 2
def sinhExpr (p : DExpr) : DExpr := .divInt (.exp p +ₑ -ₑ (.exp (-ₑ p))) 2

@[simp] theorem denote_phiExpr (ρ : ℕ → ℝ) (p : DExpr) :
    Denote ρ (phiExpr p) = phi (Denote ρ p) := by
  simp [phiExpr,Denote,phi,div_eq_mul_inv]

@[simp] theorem denote_coshExpr (ρ : ℕ → ℝ) (p : DExpr) :
    Denote ρ (coshExpr p) = Real.cosh (Denote ρ p) := by
  simp [coshExpr,Denote,Real.cosh_eq]

@[simp] theorem denote_sinhExpr (ρ : ℕ → ℝ) (p : DExpr) :
    Denote ρ (sinhExpr p) = Real.sinh (Denote ρ p) := by
  simp [sinhExpr,Denote,Real.sinh_eq,sub_eq_add_neg]

def reportExpr : DExpr :=
  let k := DExpr.var 1 *ₑ DExpr.var 3 *ₑ DExpr.var 4
  sinhExpr k /ₑ (DExpr.lit 2 *ₑ (coshExpr k +ₑ
    ((DExpr.lit 1 +ₑ -ₑ (DExpr.var 2)) /ₑ DExpr.var 2) *ₑ .exp (.divInt (.sqr (DExpr.var 1) *ₑ .sqr (DExpr.var 3)) 2)))

@[simp] theorem denote_reportExpr (ρ : ℕ → ℝ) (hu : 0 ≤ ρ 3) :
    Denote ρ reportExpr = saddleForecast (ρ 1) (ρ 2) ((ρ 3)^2) (ρ 4) := by
  simp [reportExpr,Denote,saddleForecast,Real.sqrt_sq hu,sub_eq_add_neg]

/-- Inputs 0..4 are (true strength, candidate strength, mass, time, observation).
Slots 5..12 share computed intermediates rather than repeating exponentials. -/
def appendixExpr (i : Fin 4) : DExpr :=
  .bind 5 reportExpr <|
  .bind 6 (DExpr.var 4 +ₑ -ₑ (DExpr.var 0 *ₑ DExpr.var 3)) <|
  .bind 7 (DExpr.var 4 +ₑ (DExpr.var 0 *ₑ DExpr.var 3)) <|
  .bind 8 (phiExpr (DExpr.var 6)) <|
  .bind 9 (phiExpr (DExpr.var 7)) <|
  if i.val = 3 then
    DExpr.lit 2 *ₑ DExpr.var 3 *ₑ (DExpr.var 8 *ₑ .sqr (.divInt (DExpr.lit 1) 2 +ₑ -ₑ (DExpr.var 5)) +ₑ
      DExpr.var 9 *ₑ .sqr (.divInt (DExpr.lit (-1)) 2 +ₑ -ₑ (DExpr.var 5)))
  else
    .bind 10 (coshExpr (DExpr.var 3 *ₑ DExpr.var 4 *ₑ DExpr.var 0)) <|
    .bind 11 (sinhExpr (DExpr.var 3 *ₑ DExpr.var 4 *ₑ DExpr.var 0) /ₑ DExpr.var 10) <|
    .bind 12 (.divInt (DExpr.var 11) 2 +ₑ -ₑ (DExpr.var 5)) <|
    let D := DExpr.var 12
    let K₀ := DExpr.var 8 +ₑ DExpr.var 9
    let K₁ := DExpr.var 3 *ₑ (DExpr.var 6 *ₑ DExpr.var 8 +ₑ -ₑ (DExpr.var 7 *ₑ DExpr.var 9))
    let K₂ := .sqr (DExpr.var 3) *ₑ ((.sqr (DExpr.var 6) +ₑ DExpr.lit (-1)) *ₑ DExpr.var 8 +ₑ (.sqr (DExpr.var 7) +ₑ DExpr.lit (-1)) *ₑ DExpr.var 9)
    let D₁ := (DExpr.var 3 *ₑ DExpr.var 4) /ₑ (DExpr.lit 2 *ₑ .sqr (DExpr.var 10))
    let D₂ := (-ₑ (.sqr (DExpr.var 3 *ₑ DExpr.var 4)) *ₑ DExpr.var 11) /ₑ .sqr (DExpr.var 10)
    DExpr.lit 2 *ₑ DExpr.var 3 *ₑ
      (if i.val = 0 then K₀ *ₑ .sqr D
       else if i.val = 1 then K₁ *ₑ .sqr D +ₑ DExpr.lit 2 *ₑ K₀ *ₑ D *ₑ D₁
       else K₂ *ₑ .sqr D +ₑ DExpr.lit 4 *ₑ K₁ *ₑ D *ₑ D₁ +ₑ
        DExpr.lit 2 *ₑ K₀ *ₑ (.sqr D₁ +ₑ D *ₑ D₂))

def values {α : Type} (a b w u z : α) : ℕ → α
  | 0 => a | 1 => b | 2 => w | 3 => u | _ => z

theorem denote_appendixExpr (i : Fin 4) (a b w u z : ℝ) (hu : 0 ≤ u) :
    Denote (values a b w u z) (appendixExpr i) = realAppendixKernel i a b w u z := by
  have hR := denote_reportExpr (values a b w u z) hu
  have hR' : Denote (values a b w u z) reportExpr = saddleForecast b w (u^2) z := hR
  unfold appendixExpr realAppendixKernel positiveLossJet appendixStateKernel
  fin_cases i <;>
    norm_num [Denote,replace,values,Fin.val_natCast,hR',lossJet₀,lossJet₁,lossJet₂,observationJet₀,
      observationJet₁,observationJet₂,shiftedPhi,shiftedPhi₁,shiftedPhi₂,oracleJet₀,
      oracleJet₁,oracleJet₂,Real.tanh_eq_sinh_div_cosh,sub_eq_add_neg] <;> ring <;> simp

theorem eval_appendixExpr_sound (i : Fin 4) {a b w u z : ℝ} (hu : 0 ≤ u)
    {A B W U Z result : DyadicBox} (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w)
    (ht : U.Holds u) (hz : Z.Holds z)
    (he : Eval (values A B W U Z) (appendixExpr i) = some result) :
    result.Holds (realAppendixKernel i a b w u z) := by
  rw [← denote_appendixExpr i a b w u z hu]
  apply eval_sound _ _ he
  intro k
  rcases k with _ | _ | _ | _ | k
  · exact ha
  · exact hb
  · exact hw
  · exact ht
  · exact hz

#print axioms denote_appendixExpr
#print axioms eval_appendixExpr_sound
end DExpr
end MathProofs.SequentialRobustLearning
