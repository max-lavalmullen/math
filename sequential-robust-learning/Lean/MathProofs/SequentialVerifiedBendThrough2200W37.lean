import MathProofs.SequentialVerifiedBendThrough2000W37
import MathProofs.SequentialBernBendSegA2000B2200Joined

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem verified_bend_through_2200_w37 {a b w : ℝ}
    (ha : a ∈ Icc (1800/1000:ℝ) (2200/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    integratedSaddleJet 2 a b w < 0 := by
  rcases le_total a (2000/1000) with h | h
  · exact verified_bend_through_2000_w37 ⟨ha.1,h⟩ hb hw
  · exact BernBendSegA2000B2200Joined.jet_certified ⟨h,ha.2⟩ hb hw

#print axioms verified_bend_through_2200_w37
end
end MathProofs.SequentialRobustLearning
