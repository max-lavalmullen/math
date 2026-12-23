import MathProofs.OrderValueTighterPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr11111011001010 : tightPacketAt 19 4 ![⟨824633720832,962072674304⟩, ⟨824633720832,962072674304⟩, ⟨274877906944,549755813888⟩, ⟨549755813888,824633720832⟩, ⟨824633720832,1099511627776⟩, ⟨0,1099511627776⟩, ⟨0,549755813888⟩, ⟨549755813888,1099511627776⟩] := ⟨(.branch 2 (.branch 3 (.branch 0 .leaf .leaf) (.branch 1 (.branch 0 .leaf (.branch 2 .leaf .leaf)) (.branch 0 (.branch 2 .leaf .leaf) (.branch 0 (.branch 5 .leaf .leaf) (.branch 6 .leaf .leaf))))) (.branch 1 (.branch 0 (.branch 5 .leaf .leaf) (.branch 2 .leaf .leaf)) (.branch 3 (.branch 5 .leaf .leaf) (.branch 0 (.branch 6 .leaf .leaf) (.branch 2 .leaf .leaf))))), by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr1111101100101100 : tightPacketAt 19 4 ![⟨824633720832,962072674304⟩, ⟨824633720832,962072674304⟩, ⟨274877906944,412316860416⟩, ⟨549755813888,687194767360⟩, ⟨824633720832,1099511627776⟩, ⟨0,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨549755813888,1099511627776⟩] := ⟨(.branch 1 (.branch 0 (.branch 0 .leaf (.branch 5 .leaf .leaf)) (.branch 2 (.branch 0 .leaf .leaf) (.branch 5 .leaf .leaf))) (.branch 0 (.branch 3 .leaf (.branch 2 (.branch 0 .leaf .leaf) (.branch 0 .leaf .leaf))) (.branch 3 (.branch 5 .leaf .leaf) (.branch 0 (.branch 2 .leaf .leaf) (.branch 2 (.branch 5 .leaf .leaf) .leaf))))), by decide +kernel⟩
end OrderValueDyadic
