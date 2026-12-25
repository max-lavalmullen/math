import MathProofs.OrderValueStrongAverage.Multi51Cut1FlowRows000
import MathProofs.OrderValueStrongAverage.Multi51Cut1FlowRows001
import MathProofs.OrderValueStrongAverage.Multi51Cut1FlowRows002
import MathProofs.OrderValueStrongAverage.Multi51Cut1FlowRows003
import MathProofs.OrderValueStrongAverage.Multi51Cut1FlowRows004
import MathProofs.OrderValueStrongAverage.Multi51Cut1FlowRows005
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi51Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideTuple (i0:Fin 8)(i1:Fin 3)(i2:Fin 12):insideCheck ![i0.val, i1.val, i2.val]:=by
  fin_cases i0
  all_goals fin_cases i1
  · exact insideRow0 i2
  · exact insideRow1 i2
  · exact insideRow2 i2
  · exact insideRow3 i2
  · exact insideRow4 i2
  · exact insideRow5 i2
  · exact insideRow6 i2
  · exact insideRow7 i2
  · exact insideRow8 i2
  · exact insideRow9 i2
  · exact insideRow10 i2
  · exact insideRow11 i2
  · exact insideRow12 i2
  · exact insideRow13 i2
  · exact insideRow14 i2
  · exact insideRow15 i2
  · exact insideRow16 i2
  · exact insideRow17 i2
  · exact insideRow18 i2
  · exact insideRow19 i2
  · exact insideRow20 i2
  · exact insideRow21 i2
  · exact insideRow22 i2
  · exact insideRow23 i2
theorem inside_flow:∀ k∈compactGrid ext,0<∑ i,k i→β k=fastChoiceWeight 51 sizes choice k+∑ j,fastIncoming sizes β j k:=by
  intro k hk
  let i0:Fin 8:=⟨k 0,(mem_compactGrid ext k).mp hk 0⟩
  let i1:Fin 3:=⟨k 1,(mem_compactGrid ext k).mp hk 1⟩
  let i2:Fin 12:=⟨k 2,(mem_compactGrid ext k).mp hk 2⟩
  have E:k=![i0.val, i1.val, i2.val]:=by
    funext j;fin_cases j <;> rfl
  rw [E]
  exact insideTuple i0 i1 i2
#print axioms inside_flow

end
end Multi51Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
