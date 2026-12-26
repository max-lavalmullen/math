import MathProofs.CorrelationGapBlockCountLawData00
import MathProofs.CorrelationGapBlockCountLawData01
import MathProofs.CorrelationGapBlockCountLawData02
import MathProofs.CorrelationGapBlockCountLawData03
import MathProofs.CorrelationGapBlockCountLawData04
import MathProofs.CorrelationGapBlockCountLawData05
import MathProofs.CorrelationGapBlockCountLawData06
import MathProofs.CorrelationGapBlockCountLawData07
import MathProofs.CorrelationGapBlockCountLawData08
import MathProofs.CorrelationGapBlockCountLawData09
import MathProofs.CorrelationGapBlockCountLawData10
import MathProofs.CorrelationGapBlockCountLawData11
import MathProofs.CorrelationGapBlockCountLawData12
import MathProofs.CorrelationGapBlockCountLawData13
import MathProofs.CorrelationGapBlockCountLawData14
import MathProofs.CorrelationGapBlockCountLawData15
import MathProofs.CorrelationGapBlockCountLawData16
import MathProofs.CorrelationGapBlockCountLawData17
import MathProofs.CorrelationGapBlockCountLawData18
import MathProofs.CorrelationGapBlockCountLawData19
import MathProofs.CorrelationGapBlockCountLawData20
import MathProofs.CorrelationGapBlockGridLarge
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
def largeCounts (u:Fin 21)(n:ℕ):Fin 4→Fin 3→ℕ:=![Case00.counts n,Case01.counts n,Case02.counts n,Case03.counts n,Case04.counts n,Case05.counts n,Case06.counts n,Case07.counts n,Case08.counts n,Case09.counts n,Case10.counts n,Case11.counts n,Case12.counts n,Case13.counts n,Case14.counts n,Case15.counts n,Case16.counts n,Case17.counts n,Case18.counts n,Case19.counts n,Case20.counts n] u
def largeWeights (u:Fin 21)(n:ℕ):Fin 4→ℝ:=![Case00.weights n,Case01.weights n,Case02.weights n,Case03.weights n,Case04.weights n,Case05.weights n,Case06.weights n,Case07.weights n,Case08.weights n,Case09.weights n,Case10.weights n,Case11.weights n,Case12.weights n,Case13.weights n,Case14.weights n,Case15.weights n,Case16.weights n,Case17.weights n,Case18.weights n,Case19.weights n,Case20.weights n] u
def largeMass (u:Fin 21)(n:ℕ):ℝ:=![Case00.mass n,Case01.mass n,Case02.mass n,Case03.mass n,Case04.mass n,Case05.mass n,Case06.mass n,Case07.mass n,Case08.mass n,Case09.mass n,Case10.mass n,Case11.mass n,Case12.mass n,Case13.mass n,Case14.mass n,Case15.mass n,Case16.mass n,Case17.mass n,Case18.mass n,Case19.mass n,Case20.mass n] u
theorem base_optimal_count_law (u:Fin 21)(n:ℕ)(q:Law (Ground 3 (base u+21*n)))
    (hq:IsPI q (fun _=>1/3))(E:expect q coverage=threeOpt (base u+21*n)):
    CountLawResult q (largeCounts u n) (largeWeights u n) (largeMass u n):=by
  fin_cases u
  · exact Case00.optimal_count_law n q hq E
  · exact Case01.optimal_count_law n q hq E
  · exact Case02.optimal_count_law n q hq E
  · exact Case03.optimal_count_law n q hq E
  · exact Case04.optimal_count_law n q hq E
  · exact Case05.optimal_count_law n q hq E
  · exact Case06.optimal_count_law n q hq E
  · exact Case07.optimal_count_law n q hq E
  · exact Case08.optimal_count_law n q hq E
  · exact Case09.optimal_count_law n q hq E
  · exact Case10.optimal_count_law n q hq E
  · exact Case11.optimal_count_law n q hq E
  · exact Case12.optimal_count_law n q hq E
  · exact Case13.optimal_count_law n q hq E
  · exact Case14.optimal_count_law n q hq E
  · exact Case15.optimal_count_law n q hq E
  · exact Case16.optimal_count_law n q hq E
  · exact Case17.optimal_count_law n q hq E
  · exact Case18.optimal_count_law n q hq E
  · exact Case19.optimal_count_law n q hq E
  · exact Case20.optimal_count_law n q hq E
theorem transfer_count_law {K L:ℕ}(e:K=L)(counts:Fin 4→Fin 3→ℕ)(w:Fin 4→ℝ)(W:ℝ)
    (H:∀q:Law (Ground 3 K),IsPI q (fun _=>1/3)→expect q coverage=threeOpt K→CountLawResult q counts w W)
    (q:Law (Ground 3 L))(hq:IsPI q (fun _=>1/3))(E:expect q coverage=threeOpt L):
    CountLawResult q counts w W:=by subst K;exact H q hq E
def largeCountPanel (L:ℕ):Fin 4→Fin 3→ℕ:=
  let u:Fin 21:=⟨L%21,Nat.mod_lt _ (by decide)⟩
  largeCounts u ((L-base u)/21)
def largeCountWeights (L:ℕ):Fin 4→ℝ:=
  let u:Fin 21:=⟨L%21,Nat.mod_lt _ (by decide)⟩
  largeWeights u ((L-base u)/21)
def largeCountMass (L:ℕ):ℝ:=
  let u:Fin 21:=⟨L%21,Nat.mod_lt _ (by decide)⟩
  largeMass u ((L-base u)/21)
theorem large_optimal_count_law (L:ℕ)(hL:72≤L)(q:Law (Ground 3 L))
    (hq:IsPI q (fun _=>1/3))(E:expect q coverage=threeOpt L):
    CountLawResult q (largeCountPanel L) (largeCountWeights L) (largeCountMass L):=by
  let u:Fin 21:=⟨L%21,Nat.mod_lt _ (by decide)⟩
  let n:ℕ:=(L-base u)/21
  have A:base u+21*n=L:=large_size_aligned L hL
  exact transfer_count_law A (largeCounts u n) (largeWeights u n) (largeMass u n) (base_optimal_count_law u n) q hq E
#print axioms large_optimal_count_law
end
end MathProofs.CorrelationGapBlockGridReduction
