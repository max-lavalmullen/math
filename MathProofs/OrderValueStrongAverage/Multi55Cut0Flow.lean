import MathProofs.OrderValueStrongAverage.Multi55Cut0FlowRows000
import MathProofs.OrderValueStrongAverage.Multi55Cut0FlowRows001
import MathProofs.OrderValueStrongAverage.Multi55Cut0FlowRows002
import MathProofs.OrderValueStrongAverage.Multi55Cut0FlowRows003
import MathProofs.OrderValueStrongAverage.Multi55Cut0FlowRows004
import MathProofs.OrderValueStrongAverage.Multi55Cut0FlowRows005
import MathProofs.OrderValueStrongAverage.Multi55Cut0FlowRows006
import MathProofs.OrderValueStrongAverage.Multi55Cut0FlowRows007
import MathProofs.OrderValueStrongAverage.Multi55Cut0FlowRows008
import MathProofs.OrderValueStrongAverage.Multi55Cut0FlowRows009
import MathProofs.OrderValueStrongAverage.Multi55Cut0FlowRows010
import MathProofs.OrderValueStrongAverage.Multi55Cut0FlowRows011
import MathProofs.OrderValueStrongAverage.Multi55Cut0FlowRows012
import MathProofs.OrderValueStrongAverage.Multi55Cut0FlowRows013
import MathProofs.OrderValueStrongAverage.Multi55Cut0FlowRows014
import MathProofs.OrderValueStrongAverage.Multi55Cut0FlowRows015
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut0
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideTuple (i0:Fin 8)(i1:Fin 2)(i2:Fin 2)(i3:Fin 2)(i4:Fin 16):insideCheck ![i0.val, i1.val, i2.val, i3.val, i4.val]:=by
  fin_cases i0
  all_goals fin_cases i1
  all_goals fin_cases i2
  all_goals fin_cases i3
  · exact insideRow0 i4
  · exact insideRow1 i4
  · exact insideRow2 i4
  · exact insideRow3 i4
  · exact insideRow4 i4
  · exact insideRow5 i4
  · exact insideRow6 i4
  · exact insideRow7 i4
  · exact insideRow8 i4
  · exact insideRow9 i4
  · exact insideRow10 i4
  · exact insideRow11 i4
  · exact insideRow12 i4
  · exact insideRow13 i4
  · exact insideRow14 i4
  · exact insideRow15 i4
  · exact insideRow16 i4
  · exact insideRow17 i4
  · exact insideRow18 i4
  · exact insideRow19 i4
  · exact insideRow20 i4
  · exact insideRow21 i4
  · exact insideRow22 i4
  · exact insideRow23 i4
  · exact insideRow24 i4
  · exact insideRow25 i4
  · exact insideRow26 i4
  · exact insideRow27 i4
  · exact insideRow28 i4
  · exact insideRow29 i4
  · exact insideRow30 i4
  · exact insideRow31 i4
  · exact insideRow32 i4
  · exact insideRow33 i4
  · exact insideRow34 i4
  · exact insideRow35 i4
  · exact insideRow36 i4
  · exact insideRow37 i4
  · exact insideRow38 i4
  · exact insideRow39 i4
  · exact insideRow40 i4
  · exact insideRow41 i4
  · exact insideRow42 i4
  · exact insideRow43 i4
  · exact insideRow44 i4
  · exact insideRow45 i4
  · exact insideRow46 i4
  · exact insideRow47 i4
  · exact insideRow48 i4
  · exact insideRow49 i4
  · exact insideRow50 i4
  · exact insideRow51 i4
  · exact insideRow52 i4
  · exact insideRow53 i4
  · exact insideRow54 i4
  · exact insideRow55 i4
  · exact insideRow56 i4
  · exact insideRow57 i4
  · exact insideRow58 i4
  · exact insideRow59 i4
  · exact insideRow60 i4
  · exact insideRow61 i4
  · exact insideRow62 i4
  · exact insideRow63 i4
theorem inside_flow:∀ k∈compactGrid ext,0<∑ i,k i→β k=fastChoiceWeight 55 sizes choice k+∑ j,fastIncoming sizes β j k:=by
  intro k hk
  let i0:Fin 8:=⟨k 0,(mem_compactGrid ext k).mp hk 0⟩
  let i1:Fin 2:=⟨k 1,(mem_compactGrid ext k).mp hk 1⟩
  let i2:Fin 2:=⟨k 2,(mem_compactGrid ext k).mp hk 2⟩
  let i3:Fin 2:=⟨k 3,(mem_compactGrid ext k).mp hk 3⟩
  let i4:Fin 16:=⟨k 4,(mem_compactGrid ext k).mp hk 4⟩
  have E:k=![i0.val, i1.val, i2.val, i3.val, i4.val]:=by
    funext j;fin_cases j <;> rfl
  rw [E]
  exact insideTuple i0 i1 i2 i3 i4
#print axioms inside_flow

end
end Multi55Cut0
end StrongAverage
end HeterogeneousSure
end OrderValue
