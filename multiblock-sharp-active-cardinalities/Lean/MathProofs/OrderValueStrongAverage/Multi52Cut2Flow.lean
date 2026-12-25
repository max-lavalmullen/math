import MathProofs.OrderValueStrongAverage.Multi52Cut2FlowRows000
import MathProofs.OrderValueStrongAverage.Multi52Cut2FlowRows001
import MathProofs.OrderValueStrongAverage.Multi52Cut2FlowRows002
import MathProofs.OrderValueStrongAverage.Multi52Cut2FlowRows003
import MathProofs.OrderValueStrongAverage.Multi52Cut2FlowRows004
import MathProofs.OrderValueStrongAverage.Multi52Cut2FlowRows005
import MathProofs.OrderValueStrongAverage.Multi52Cut2FlowRows006
import MathProofs.OrderValueStrongAverage.Multi52Cut2FlowRows007
import MathProofs.OrderValueStrongAverage.Multi52Cut2FlowRows008
import MathProofs.OrderValueStrongAverage.Multi52Cut2FlowRows009
import MathProofs.OrderValueStrongAverage.Multi52Cut2FlowRows010
import MathProofs.OrderValueStrongAverage.Multi52Cut2FlowRows011
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi52Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideTuple (i0:Fin 8)(i1:Fin 3)(i2:Fin 2)(i3:Fin 12):insideCheck ![i0.val, i1.val, i2.val, i3.val]:=by
  fin_cases i0
  all_goals fin_cases i1
  all_goals fin_cases i2
  · exact insideRow0 i3
  · exact insideRow1 i3
  · exact insideRow2 i3
  · exact insideRow3 i3
  · exact insideRow4 i3
  · exact insideRow5 i3
  · exact insideRow6 i3
  · exact insideRow7 i3
  · exact insideRow8 i3
  · exact insideRow9 i3
  · exact insideRow10 i3
  · exact insideRow11 i3
  · exact insideRow12 i3
  · exact insideRow13 i3
  · exact insideRow14 i3
  · exact insideRow15 i3
  · exact insideRow16 i3
  · exact insideRow17 i3
  · exact insideRow18 i3
  · exact insideRow19 i3
  · exact insideRow20 i3
  · exact insideRow21 i3
  · exact insideRow22 i3
  · exact insideRow23 i3
  · exact insideRow24 i3
  · exact insideRow25 i3
  · exact insideRow26 i3
  · exact insideRow27 i3
  · exact insideRow28 i3
  · exact insideRow29 i3
  · exact insideRow30 i3
  · exact insideRow31 i3
  · exact insideRow32 i3
  · exact insideRow33 i3
  · exact insideRow34 i3
  · exact insideRow35 i3
  · exact insideRow36 i3
  · exact insideRow37 i3
  · exact insideRow38 i3
  · exact insideRow39 i3
  · exact insideRow40 i3
  · exact insideRow41 i3
  · exact insideRow42 i3
  · exact insideRow43 i3
  · exact insideRow44 i3
  · exact insideRow45 i3
  · exact insideRow46 i3
  · exact insideRow47 i3
theorem inside_flow:∀ k∈compactGrid ext,0<∑ i,k i→β k=fastChoiceWeight 52 sizes choice k+∑ j,fastIncoming sizes β j k:=by
  intro k hk
  let i0:Fin 8:=⟨k 0,(mem_compactGrid ext k).mp hk 0⟩
  let i1:Fin 3:=⟨k 1,(mem_compactGrid ext k).mp hk 1⟩
  let i2:Fin 2:=⟨k 2,(mem_compactGrid ext k).mp hk 2⟩
  let i3:Fin 12:=⟨k 3,(mem_compactGrid ext k).mp hk 3⟩
  have E:k=![i0.val, i1.val, i2.val, i3.val]:=by
    funext j;fin_cases j <;> rfl
  rw [E]
  exact insideTuple i0 i1 i2 i3
#print axioms inside_flow

end
end Multi52Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
