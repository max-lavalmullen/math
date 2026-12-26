import MathProofs.CorrelationGapBlockMinimumFiniteBridge
namespace MathProofs.CorrelationGapBlockGridReduction
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0

theorem massN_tv {L n:ℕ}(c:Fin n→SortedGrid L)(inj:Function.Injective c)(w v:Fin n→ℝ):
    tvDistance (massN c w) (massN c v)=(∑i,|w i-v i|)/2:=by
  unfold tvDistance
  let p:=fun x=>|massN c w x-massN c v x|
  have S:∀x,(∀i,x≠c i)→ p x=0:=by
    intro x h
    simp [p,massN_outside c w x h,massN_outside c v x h]
  have E:∑x,p x=∑i,p (c i):=by
    simpa using supported_sum p c inj S (fun _=>1)
  change (∑x,p x)/2=(∑i,|w i-v i|)/2
  rw [E]
  simp [p,massN_eval c inj w,massN_eval c inj v]

#print axioms massN_tv
end
end MathProofs.CorrelationGapBlockGridReduction
