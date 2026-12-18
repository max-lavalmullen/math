import MathProofs.OrderValueTighterPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr1110110011110100100 : tightPacketAt 19 4 ![⟨962072674304,1099511627776⟩, ⟨549755813888,618475290624⟩, ⟨0,137438953472⟩, ⟨962072674304,1099511627776⟩, ⟨824633720832,962072674304⟩, ⟨0,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨549755813888,824633720832⟩] := ⟨(.branch 6 (.branch 0 .leaf .leaf) (.branch 0 (.branch 1 (.branch 2 .leaf .leaf) (.branch 0 .leaf (.branch 6 .leaf .leaf))) (.branch 1 (.branch 2 (.branch 0 .leaf .leaf) .leaf) (.branch 0 (.branch 6 .leaf .leaf) (.branch 6 .leaf .leaf))))), by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr11101100111101001010 : tightPacketAt 19 4 ![⟨962072674304,1099511627776⟩, ⟨549755813888,618475290624⟩, ⟨0,137438953472⟩, ⟨962072674304,1099511627776⟩, ⟨824633720832,962072674304⟩, ⟨0,1099511627776⟩, ⟨549755813888,824633720832⟩, ⟨824633720832,1099511627776⟩] := ⟨(.branch 0 (.branch 1 (.branch 2 (.branch 0 .leaf .leaf) .leaf) (.branch 2 (.branch 0 (.branch 7 .leaf .leaf) (.branch 2 (.branch 0 .leaf .leaf) .leaf)) (.branch 0 .leaf .leaf))) (.branch 1 (.branch 2 (.branch 0 .leaf .leaf) (.branch 0 .leaf .leaf)) (.branch 4 (.branch 2 .leaf .leaf) (.branch 2 (.branch 0 (.branch 1 .leaf (.branch 0 .leaf .leaf)) (.branch 1 (.branch 2 .leaf .leaf) (.branch 2 (.branch 0 .leaf .leaf) .leaf))) (.branch 0 .leaf (.branch 2 .leaf .leaf)))))), by decide +kernel⟩
end OrderValueDyadic
