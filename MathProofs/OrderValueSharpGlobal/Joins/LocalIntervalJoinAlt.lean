import MathProofs.OrderValueSharpGlobal.Core.LocalIntervalZeroAlt
import MathProofs.OrderValueSharpGlobal.Core.LocalInterval0
import MathProofs.OrderValueSharpGlobal.Core.LocalInterval1
import MathProofs.OrderValueSharpGlobal.Core.LocalInterval2
import MathProofs.OrderValueSharpGlobal.Core.LocalInterval3
import MathProofs.OrderValueSharpGlobal.Core.LocalInterval4
namespace OrderValue
set_option maxHeartbeats 3000000
theorem local_envelope_nonpos {a b p w y z d : ℝ}
    (pa : InBounds (540498589/1000000000) (545498589/1000000000) a)
    (pb : InBounds (145200141/200000000) (146200141/200000000) b)
    (pp : InBounds 0 (1/400) p) (pw : InBounds 0 (1/400) w)
    (py : InBounds 0 (1/400) y) (pz : InBounds 0 (1/400) z)
    (pd : InBounds 0 (1/400) d) :
    replayExpr a b ((200-16*Real.sqrt 102)/217) p w y z d ≤ 0 := by
  let k := (200-16*Real.sqrt 102)/217
  have pk : InBounds (70798011/400000000) (1769950277/10000000000) k := by
    refine ⟨?_, candidate_k_interval.2⟩
    exact (by norm_num : (70798011 : ℝ)/400000000 ≤ 1769950275/10000000000).trans candidate_k_interval.1
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) pa.1
  have hb : a < b := lt_of_le_of_lt pa.2 (lt_of_lt_of_le (by norm_num) pb.1)
  have hc : b < 1 := lt_of_le_of_lt pb.2 (by norm_num)
  have hk : 0 ≤ k := (by norm_num : (0 : ℝ) ≤ 70798011/400000000).trans pk.1
  change replayExpr a b k p w y z d ≤ 0
  calc
    _ ≤ replayExpr a b k p w y z 0 := intervalReplay4 pa pb pk pp pw py pz pd
    _ ≤ replayExpr a b k p w y 0 0 := intervalReplay3 pa pb pk pp pw py pz
    _ ≤ replayExpr a b k p w 0 0 0 := intervalReplay2 pa pb pk pp pw py
    _ ≤ replayExpr a b k p 0 0 0 0 := intervalReplay1 pa pb pk pp pw
    _ ≤ replayExpr a b k 0 0 0 0 0 := intervalReplay0 pa pb pk pp
    _ ≤ 0 := by
      rw [replayExpr_zero_alt ha hb hc hk]
      exact candidate_zero_deficit a (by linarith)

#print axioms replayExpr_zero_alt
#print axioms local_envelope_nonpos
end OrderValue
