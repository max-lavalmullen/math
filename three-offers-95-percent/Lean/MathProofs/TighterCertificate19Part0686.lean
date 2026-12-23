import MathProofs.OrderValueTighterPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr11101101111111101100 : tightPacketAt 19 4 ![⟨1030792151040,1099511627776⟩, ⟨755914244096,824633720832⟩, ⟨274877906944,412316860416⟩, ⟨962072674304,1099511627776⟩, ⟨824633720832,962072674304⟩, ⟨0,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨549755813888,824633720832⟩] := ⟨(.branch 6 (.branch 1 (.branch 0 .leaf .leaf) (.branch 0 (.branch 2 .leaf .leaf) (.branch 2 .leaf .leaf))) (.branch 1 (.branch 0 (.branch 3 .leaf (.branch 6 .leaf .leaf)) (.branch 1 (.branch 2 .leaf .leaf) (.branch 2 .leaf .leaf))) (.branch 0 (.branch 3 .leaf (.branch 6 .leaf .leaf)) (.branch 3 (.branch 2 .leaf .leaf) (.branch 6 .leaf .leaf))))), by decide +kernel⟩
end OrderValueDyadic
