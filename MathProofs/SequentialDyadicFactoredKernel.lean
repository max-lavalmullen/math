import MathProofs.SequentialDyadicFactoring

/-! Numeric interpreter of the appendix after supplying reusable, separately
verified phase boxes. These are computational inputs, not trusted constants. -/
namespace MathProofs.SequentialRobustLearning.DExpr
open DyadicBox
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
local infixl:65 " +ₑ " => DExpr.add
local infixl:70 " *ₑ " => DExpr.mul
local infixl:70 " /ₑ " => DExpr.divPos
local prefix:75 "-ₑ " => DExpr.neg

/-- Slots 13 and 14 are the ±true phases, slots 15 and 16 the ±candidate
phases, 17 the true time Gaussian, 18 the observation Gaussian density,
and 19 the candidate time exponential. -/
def phaseValues {T : Type} (rho : ℕ → T) (Apos Aneg Bpos Bneg At Z0 Bt : T) : ℕ → T
  | 13 => Apos | 14 => Aneg | 15 => Bpos | 16 => Bneg | 17 => At | 18 => Z0 | 19 => Bt
  | n => rho n

noncomputable def exactPhaseValues (a b w u z : ℝ) : ℕ → ℝ :=
  phaseValues (values a b w u z) (Real.exp (a*u*z)) (Real.exp (-(a*u*z)))
    (Real.exp (b*u*z)) (Real.exp (-(b*u*z))) (Real.exp (-(a*u)^2/2))
    (phi z) (Real.exp (b^2*u^2/2))

def factoredReportExpr : DExpr :=
  .divInt (DExpr.var 15 +ₑ -ₑ (DExpr.var 16)) 2 /ₑ
    (DExpr.lit 2 *ₑ (.divInt (DExpr.var 15 +ₑ DExpr.var 16) 2 +ₑ
      ((DExpr.lit 1 +ₑ -ₑ (DExpr.var 2)) /ₑ DExpr.var 2) *ₑ DExpr.var 19))

theorem denote_factoredReport (a b w u z : ℝ) (hu : 0 ≤ u) :
    Denote (exactPhaseValues a b w u z) factoredReportExpr = saddleForecast b w (u^2) z := by
  simp [factoredReportExpr,Denote,exactPhaseValues,phaseValues,values,saddleForecast,Real.sqrt_sq hu,
    Real.sinh_eq,Real.cosh_eq,sub_eq_add_neg]

def appendixFactoredExpr (i : Fin 4) : DExpr :=
  .bind 5 factoredReportExpr <|
  .bind 6 (DExpr.var 4 +ₑ -ₑ (DExpr.var 0 *ₑ DExpr.var 3)) <|
  .bind 7 (DExpr.var 4 +ₑ (DExpr.var 0 *ₑ DExpr.var 3)) <|
  .bind 8 (DExpr.var 18 *ₑ DExpr.var 17 *ₑ DExpr.var 13) <|
  .bind 9 (DExpr.var 18 *ₑ DExpr.var 17 *ₑ DExpr.var 14) <|
  if i.val = 3 then
    DExpr.lit 2 *ₑ DExpr.var 3 *ₑ (DExpr.var 8 *ₑ .sqr (.divInt (DExpr.lit 1) 2 +ₑ -ₑ (DExpr.var 5)) +ₑ
      DExpr.var 9 *ₑ .sqr (.divInt (DExpr.lit (-1)) 2 +ₑ -ₑ (DExpr.var 5)))
  else
    .bind 10 (.divInt (DExpr.var 13 +ₑ DExpr.var 14) 2) <|
    .bind 11 (.divInt (DExpr.var 13 +ₑ -ₑ (DExpr.var 14)) 2 /ₑ DExpr.var 10) <|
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


theorem denote_appendixFactoredExpr (i : Fin 4) (a b w u z : ℝ) (hu : 0 ≤ u) :
    Denote (exactPhaseValues a b w u z) (appendixFactoredExpr i) = realAppendixKernel i a b w u z := by
  have hR := denote_factoredReport a b w u z hu
  simp only [exactPhaseValues] at hR
  have hP := phi_factor_grid a u z
  have hK : u*z*a = a*u*z := by ring
  have hM : u*a = a*u := mul_comm _ _
  have hp : phi (z + -(a*u)) = phi z * Real.exp (-(a*u)^2/2) * Real.exp (a*u*z) := by
    simpa only [sub_eq_add_neg] using hP.1
  unfold appendixFactoredExpr realAppendixKernel positiveLossJet appendixStateKernel
  fin_cases i <;>
    norm_num [Denote,replace,Fin.val_natCast,hR,exactPhaseValues,phaseValues,values,
      lossJet₀,lossJet₁,lossJet₂,observationJet₀,observationJet₁,observationJet₂,
      shiftedPhi,shiftedPhi₁,shiftedPhi₂,oracleJet₀,oracleJet₁,oracleJet₂,hK,hM,neg_mul,
      Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,hP.1,hP.2,hp,sub_eq_add_neg] <;> ring <;> simp

theorem eval_appendixFactoredExpr_sound (i : Fin 4) {a b w u z : ℝ} (hu : 0 ≤ u)
    {rho : ℕ → DyadicBox} {result : DyadicBox}
    (hρ : ∀ n, (rho n).Holds (exactPhaseValues a b w u z n))
    (he : Eval rho (appendixFactoredExpr i) = some result) :
    result.Holds (realAppendixKernel i a b w u z) := by
  rw [← denote_appendixFactoredExpr i a b w u z hu]
  exact eval_sound _ hρ he

#print axioms eval_appendixFactoredExpr_sound
end MathProofs.SequentialRobustLearning.DExpr
