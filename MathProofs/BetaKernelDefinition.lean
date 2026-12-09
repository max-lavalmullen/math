import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace BetaTails

noncomputable def betaKernel (a b x : ℝ) : ℝ :=
  x ^ (a - 1) * (1 - x) ^ (b - 1)

noncomputable def mean (a b : ℝ) : ℝ := a / (a + b)

end BetaTails
