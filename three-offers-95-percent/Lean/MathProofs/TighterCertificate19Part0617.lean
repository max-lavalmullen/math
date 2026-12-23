import MathProofs.OrderValueTighterPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr111011010111111100 : tightPacketAt 19 4 ![⟨962072674304,1030792151040⟩, ⟨618475290624,687194767360⟩, ⟨412316860416,549755813888⟩, ⟨824633720832,962072674304⟩, ⟨824633720832,1099511627776⟩, ⟨0,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨549755813888,1099511627776⟩] := ⟨(.branch 1 (.branch 2 (.branch 0 (.branch 5 .leaf .leaf) (.branch 2 .leaf .leaf)) (.branch 0 .leaf .leaf)) (.branch 4 .leaf (.branch 6 (.branch 2 .leaf .leaf) (.branch 2 (.branch 0 (.branch 5 .leaf .leaf) (.branch 0 .leaf .leaf)) (.branch 0 .leaf .leaf))))), by decide +kernel⟩
end OrderValueDyadic
