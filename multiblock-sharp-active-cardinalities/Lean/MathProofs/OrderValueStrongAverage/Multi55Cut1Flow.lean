import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows000
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows001
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows002
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows003
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows004
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows005
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows006
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows007
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows008
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows009
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows010
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows011
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows012
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows013
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows014
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows015
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows016
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows017
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows018
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows019
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows020
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows021
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows022
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows023
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows024
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows025
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows026
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows027
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows028
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows029
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows030
import MathProofs.OrderValueStrongAverage.Multi55Cut1FlowRows031
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideTuple (i0:Fin 8)(i1:Fin 2)(i2:Fin 2)(i3:Fin 2)(i4:Fin 2)(i5:Fin 16):insideCheck ![i0.val, i1.val, i2.val, i3.val, i4.val, i5.val]:=by
  fin_cases i0
  all_goals fin_cases i1
  all_goals fin_cases i2
  all_goals fin_cases i3
  all_goals fin_cases i4
  · exact insideRow0 i5
  · exact insideRow1 i5
  · exact insideRow2 i5
  · exact insideRow3 i5
  · exact insideRow4 i5
  · exact insideRow5 i5
  · exact insideRow6 i5
  · exact insideRow7 i5
  · exact insideRow8 i5
  · exact insideRow9 i5
  · exact insideRow10 i5
  · exact insideRow11 i5
  · exact insideRow12 i5
  · exact insideRow13 i5
  · exact insideRow14 i5
  · exact insideRow15 i5
  · exact insideRow16 i5
  · exact insideRow17 i5
  · exact insideRow18 i5
  · exact insideRow19 i5
  · exact insideRow20 i5
  · exact insideRow21 i5
  · exact insideRow22 i5
  · exact insideRow23 i5
  · exact insideRow24 i5
  · exact insideRow25 i5
  · exact insideRow26 i5
  · exact insideRow27 i5
  · exact insideRow28 i5
  · exact insideRow29 i5
  · exact insideRow30 i5
  · exact insideRow31 i5
  · exact insideRow32 i5
  · exact insideRow33 i5
  · exact insideRow34 i5
  · exact insideRow35 i5
  · exact insideRow36 i5
  · exact insideRow37 i5
  · exact insideRow38 i5
  · exact insideRow39 i5
  · exact insideRow40 i5
  · exact insideRow41 i5
  · exact insideRow42 i5
  · exact insideRow43 i5
  · exact insideRow44 i5
  · exact insideRow45 i5
  · exact insideRow46 i5
  · exact insideRow47 i5
  · exact insideRow48 i5
  · exact insideRow49 i5
  · exact insideRow50 i5
  · exact insideRow51 i5
  · exact insideRow52 i5
  · exact insideRow53 i5
  · exact insideRow54 i5
  · exact insideRow55 i5
  · exact insideRow56 i5
  · exact insideRow57 i5
  · exact insideRow58 i5
  · exact insideRow59 i5
  · exact insideRow60 i5
  · exact insideRow61 i5
  · exact insideRow62 i5
  · exact insideRow63 i5
  · exact insideRow64 i5
  · exact insideRow65 i5
  · exact insideRow66 i5
  · exact insideRow67 i5
  · exact insideRow68 i5
  · exact insideRow69 i5
  · exact insideRow70 i5
  · exact insideRow71 i5
  · exact insideRow72 i5
  · exact insideRow73 i5
  · exact insideRow74 i5
  · exact insideRow75 i5
  · exact insideRow76 i5
  · exact insideRow77 i5
  · exact insideRow78 i5
  · exact insideRow79 i5
  · exact insideRow80 i5
  · exact insideRow81 i5
  · exact insideRow82 i5
  · exact insideRow83 i5
  · exact insideRow84 i5
  · exact insideRow85 i5
  · exact insideRow86 i5
  · exact insideRow87 i5
  · exact insideRow88 i5
  · exact insideRow89 i5
  · exact insideRow90 i5
  · exact insideRow91 i5
  · exact insideRow92 i5
  · exact insideRow93 i5
  · exact insideRow94 i5
  · exact insideRow95 i5
  · exact insideRow96 i5
  · exact insideRow97 i5
  · exact insideRow98 i5
  · exact insideRow99 i5
  · exact insideRow100 i5
  · exact insideRow101 i5
  · exact insideRow102 i5
  · exact insideRow103 i5
  · exact insideRow104 i5
  · exact insideRow105 i5
  · exact insideRow106 i5
  · exact insideRow107 i5
  · exact insideRow108 i5
  · exact insideRow109 i5
  · exact insideRow110 i5
  · exact insideRow111 i5
  · exact insideRow112 i5
  · exact insideRow113 i5
  · exact insideRow114 i5
  · exact insideRow115 i5
  · exact insideRow116 i5
  · exact insideRow117 i5
  · exact insideRow118 i5
  · exact insideRow119 i5
  · exact insideRow120 i5
  · exact insideRow121 i5
  · exact insideRow122 i5
  · exact insideRow123 i5
  · exact insideRow124 i5
  · exact insideRow125 i5
  · exact insideRow126 i5
  · exact insideRow127 i5
theorem inside_flow:∀ k∈compactGrid ext,0<∑ i,k i→β k=fastChoiceWeight 55 sizes choice k+∑ j,fastIncoming sizes β j k:=by
  intro k hk
  let i0:Fin 8:=⟨k 0,(mem_compactGrid ext k).mp hk 0⟩
  let i1:Fin 2:=⟨k 1,(mem_compactGrid ext k).mp hk 1⟩
  let i2:Fin 2:=⟨k 2,(mem_compactGrid ext k).mp hk 2⟩
  let i3:Fin 2:=⟨k 3,(mem_compactGrid ext k).mp hk 3⟩
  let i4:Fin 2:=⟨k 4,(mem_compactGrid ext k).mp hk 4⟩
  let i5:Fin 16:=⟨k 5,(mem_compactGrid ext k).mp hk 5⟩
  have E:k=![i0.val, i1.val, i2.val, i3.val, i4.val, i5.val]:=by
    funext j;fin_cases j <;> rfl
  rw [E]
  exact insideTuple i0 i1 i2 i3 i4 i5
#print axioms inside_flow

end
end Multi55Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
