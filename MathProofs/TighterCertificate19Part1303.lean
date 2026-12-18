import MathProofs.OrderValueTighterPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr111110111110011111100 : tightPacketAt 19 4 ![⟨927712935936,962072674304⟩, ⟨893353197568,927712935936⟩, ⟨274877906944,549755813888⟩, ⟨1030792151040,1099511627776⟩, ⟨824633720832,962072674304⟩, ⟨0,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨549755813888,1099511627776⟩] := ⟨(.branch 2 (.branch 7 (.branch 3 .leaf .leaf) (.branch 0 (.branch 4 .leaf (.branch 1 (.branch 2 .leaf .leaf) (.branch 2 .leaf .leaf))) (.branch 4 .leaf (.branch 1 (.branch 2 .leaf .leaf) (.branch 2 .leaf .leaf))))) (.branch 0 (.branch 1 (.branch 6 .leaf .leaf) (.branch 6 .leaf .leaf)) (.branch 4 .leaf (.branch 1 (.branch 6 .leaf .leaf) (.branch 6 .leaf .leaf))))), by decide +kernel⟩
end OrderValueDyadic
