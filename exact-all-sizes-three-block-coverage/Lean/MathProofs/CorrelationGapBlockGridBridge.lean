import MathProofs.CorrelationGapBlockGridBridge00
import MathProofs.CorrelationGapBlockGridBridge01
import MathProofs.CorrelationGapBlockGridBridge02
import MathProofs.CorrelationGapBlockGridBridge03
import MathProofs.CorrelationGapBlockGridBridge04
import MathProofs.CorrelationGapBlockGridBridge05
import MathProofs.CorrelationGapBlockGridBridge06
import MathProofs.CorrelationGapBlockGridBridge07
import MathProofs.CorrelationGapBlockGridBridge08
import MathProofs.CorrelationGapBlockGridBridge09
import MathProofs.CorrelationGapBlockGridBridge10
import MathProofs.CorrelationGapBlockGridBridge11
import MathProofs.CorrelationGapBlockGridBridge12
import MathProofs.CorrelationGapBlockGridBridge13
import MathProofs.CorrelationGapBlockGridBridge14
import MathProofs.CorrelationGapBlockGridBridge15
import MathProofs.CorrelationGapBlockGridBridge16
import MathProofs.CorrelationGapBlockGridBridge17
import MathProofs.CorrelationGapBlockGridBridge18
import MathProofs.CorrelationGapBlockGridBridge19
import MathProofs.CorrelationGapBlockGridBridge20
import MathProofs.CorrelationGapBlockGridLarge
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapBlockThreeExactDual
noncomputable section
set_option maxHeartbeats 3000000
theorem prior_base (u:Fin 21)(n:ℕ):
    finiteExactValue (base u+21*n)=exactGridValue (base u+21*n) (largeCoeff u n):=by
  fin_cases u
  · have H:((84+21*n)%21)=(0:ℕ):=by omega
    have T:(84+21*n)/21-1=n+3:=by omega
    change finiteExactValue (84+21*n)=exactGridValue (84+21*n) (Case00.coeff n)
    unfold finiteExactValue
    have Q:(⟨(84+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=0:=Fin.ext H
    rw [Q,T]
    exact Case00.prior_value n
  · have H:((85+21*n)%21)=(1:ℕ):=by omega
    have T:(85+21*n)/21-1=n+3:=by omega
    change finiteExactValue (85+21*n)=exactGridValue (85+21*n) (Case01.coeff n)
    unfold finiteExactValue
    have Q:(⟨(85+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=1:=Fin.ext H
    rw [Q,T]
    exact Case01.prior_value n
  · have H:((86+21*n)%21)=(2:ℕ):=by omega
    have T:(86+21*n)/21-1=n+3:=by omega
    change finiteExactValue (86+21*n)=exactGridValue (86+21*n) (Case02.coeff n)
    unfold finiteExactValue
    have Q:(⟨(86+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=2:=Fin.ext H
    rw [Q,T]
    exact Case02.prior_value n
  · have H:((87+21*n)%21)=(3:ℕ):=by omega
    have T:(87+21*n)/21-1=n+3:=by omega
    change finiteExactValue (87+21*n)=exactGridValue (87+21*n) (Case03.coeff n)
    unfold finiteExactValue
    have Q:(⟨(87+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=3:=Fin.ext H
    rw [Q,T]
    exact Case03.prior_value n
  · have H:((88+21*n)%21)=(4:ℕ):=by omega
    have T:(88+21*n)/21-1=n+3:=by omega
    change finiteExactValue (88+21*n)=exactGridValue (88+21*n) (Case04.coeff n)
    unfold finiteExactValue
    have Q:(⟨(88+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=4:=Fin.ext H
    rw [Q,T]
    exact Case04.prior_value n
  · have H:((89+21*n)%21)=(5:ℕ):=by omega
    have T:(89+21*n)/21-1=n+3:=by omega
    change finiteExactValue (89+21*n)=exactGridValue (89+21*n) (Case05.coeff n)
    unfold finiteExactValue
    have Q:(⟨(89+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=5:=Fin.ext H
    rw [Q,T]
    exact Case05.prior_value n
  · have H:((90+21*n)%21)=(6:ℕ):=by omega
    have T:(90+21*n)/21-1=n+3:=by omega
    change finiteExactValue (90+21*n)=exactGridValue (90+21*n) (Case06.coeff n)
    unfold finiteExactValue
    have Q:(⟨(90+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=6:=Fin.ext H
    rw [Q,T]
    exact Case06.prior_value n
  · have H:((91+21*n)%21)=(7:ℕ):=by omega
    have T:(91+21*n)/21-1=n+3:=by omega
    change finiteExactValue (91+21*n)=exactGridValue (91+21*n) (Case07.coeff n)
    unfold finiteExactValue
    have Q:(⟨(91+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=7:=Fin.ext H
    rw [Q,T]
    exact Case07.prior_value n
  · have H:((92+21*n)%21)=(8:ℕ):=by omega
    have T:(92+21*n)/21-1=n+3:=by omega
    change finiteExactValue (92+21*n)=exactGridValue (92+21*n) (Case08.coeff n)
    unfold finiteExactValue
    have Q:(⟨(92+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=8:=Fin.ext H
    rw [Q,T]
    exact Case08.prior_value n
  · have H:((72+21*n)%21)=(9:ℕ):=by omega
    have T:(72+21*n)/21-1=n+2:=by omega
    change finiteExactValue (72+21*n)=exactGridValue (72+21*n) (Case09.coeff n)
    unfold finiteExactValue
    have Q:(⟨(72+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=9:=Fin.ext H
    rw [Q,T]
    exact Case09.prior_value n
  · have H:((73+21*n)%21)=(10:ℕ):=by omega
    have T:(73+21*n)/21-1=n+2:=by omega
    change finiteExactValue (73+21*n)=exactGridValue (73+21*n) (Case10.coeff n)
    unfold finiteExactValue
    have Q:(⟨(73+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=10:=Fin.ext H
    rw [Q,T]
    exact Case10.prior_value n
  · have H:((74+21*n)%21)=(11:ℕ):=by omega
    have T:(74+21*n)/21-1=n+2:=by omega
    change finiteExactValue (74+21*n)=exactGridValue (74+21*n) (Case11.coeff n)
    unfold finiteExactValue
    have Q:(⟨(74+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=11:=Fin.ext H
    rw [Q,T]
    exact Case11.prior_value n
  · have H:((75+21*n)%21)=(12:ℕ):=by omega
    have T:(75+21*n)/21-1=n+2:=by omega
    change finiteExactValue (75+21*n)=exactGridValue (75+21*n) (Case12.coeff n)
    unfold finiteExactValue
    have Q:(⟨(75+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=12:=Fin.ext H
    rw [Q,T]
    exact Case12.prior_value n
  · have H:((76+21*n)%21)=(13:ℕ):=by omega
    have T:(76+21*n)/21-1=n+2:=by omega
    change finiteExactValue (76+21*n)=exactGridValue (76+21*n) (Case13.coeff n)
    unfold finiteExactValue
    have Q:(⟨(76+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=13:=Fin.ext H
    rw [Q,T]
    exact Case13.prior_value n
  · have H:((77+21*n)%21)=(14:ℕ):=by omega
    have T:(77+21*n)/21-1=n+2:=by omega
    change finiteExactValue (77+21*n)=exactGridValue (77+21*n) (Case14.coeff n)
    unfold finiteExactValue
    have Q:(⟨(77+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=14:=Fin.ext H
    rw [Q,T]
    exact Case14.prior_value n
  · have H:((78+21*n)%21)=(15:ℕ):=by omega
    have T:(78+21*n)/21-1=n+2:=by omega
    change finiteExactValue (78+21*n)=exactGridValue (78+21*n) (Case15.coeff n)
    unfold finiteExactValue
    have Q:(⟨(78+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=15:=Fin.ext H
    rw [Q,T]
    exact Case15.prior_value n
  · have H:((79+21*n)%21)=(16:ℕ):=by omega
    have T:(79+21*n)/21-1=n+2:=by omega
    change finiteExactValue (79+21*n)=exactGridValue (79+21*n) (Case16.coeff n)
    unfold finiteExactValue
    have Q:(⟨(79+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=16:=Fin.ext H
    rw [Q,T]
    exact Case16.prior_value n
  · have H:((80+21*n)%21)=(17:ℕ):=by omega
    have T:(80+21*n)/21-1=n+2:=by omega
    change finiteExactValue (80+21*n)=exactGridValue (80+21*n) (Case17.coeff n)
    unfold finiteExactValue
    have Q:(⟨(80+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=17:=Fin.ext H
    rw [Q,T]
    exact Case17.prior_value n
  · have H:((81+21*n)%21)=(18:ℕ):=by omega
    have T:(81+21*n)/21-1=n+2:=by omega
    change finiteExactValue (81+21*n)=exactGridValue (81+21*n) (Case18.coeff n)
    unfold finiteExactValue
    have Q:(⟨(81+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=18:=Fin.ext H
    rw [Q,T]
    exact Case18.prior_value n
  · have H:((82+21*n)%21)=(19:ℕ):=by omega
    have T:(82+21*n)/21-1=n+2:=by omega
    change finiteExactValue (82+21*n)=exactGridValue (82+21*n) (Case19.coeff n)
    unfold finiteExactValue
    have Q:(⟨(82+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=19:=Fin.ext H
    rw [Q,T]
    exact Case19.prior_value n
  · have H:((83+21*n)%21)=(20:ℕ):=by omega
    have T:(83+21*n)/21-1=n+2:=by omega
    change finiteExactValue (83+21*n)=exactGridValue (83+21*n) (Case20.coeff n)
    unfold finiteExactValue
    have Q:(⟨(83+21*n)%21,Nat.mod_lt _ (by decide)⟩:Fin 21)=20:=Fin.ext H
    rw [Q,T]
    exact Case20.prior_value n
theorem prior_formula_threshold (L:ℕ)(hL:72≤L):threeOpt L=finiteExactValue L:=by
  let u:Fin 21:=⟨L%21,Nat.mod_lt _ (by decide)⟩
  have E:base u+21*((L-base u)/21)=L:=large_size_aligned L hL
  have A:=base_optimum u ((L-base u)/21)
  have B:=prior_base u ((L-base u)/21)
  rw [E] at A B
  exact A.trans B.symm
#print axioms prior_formula_threshold
end
end MathProofs.CorrelationGapBlockGridReduction
