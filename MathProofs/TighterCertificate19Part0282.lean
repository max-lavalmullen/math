import MathProofs.OrderValueTighterPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr11101100100 : tightPacketAt 19 4 ![⟨824633720832,1099511627776⟩, ⟨549755813888,824633720832⟩, ⟨0,274877906944⟩, ⟨549755813888,824633720832⟩, ⟨549755813888,1099511627776⟩, ⟨0,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨0,549755813888⟩] := ⟨(.branch 1 (.branch 4 .leaf (.branch 0 (.branch 2 .leaf .leaf) (.branch 2 (.branch 0 .leaf .leaf) (.branch 0 .leaf .leaf)))) (.branch 4 (.branch 0 .leaf .leaf) (.branch 0 (.branch 2 (.branch 0 .leaf (.branch 1 .leaf .leaf)) (.branch 0 .leaf (.branch 1 .leaf .leaf))) (.branch 3 (.branch 2 .leaf .leaf) (.branch 2 (.branch 1 (.branch 0 .leaf .leaf) (.branch 0 (.branch 2 .leaf .leaf) (.branch 2 .leaf .leaf))) (.branch 1 (.branch 0 .leaf .leaf) (.branch 0 .leaf (.branch 6 .leaf .leaf)))))))), by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def PTr111011001010 : tightPacketAt 19 4 ![⟨824633720832,1099511627776⟩, ⟨549755813888,824633720832⟩, ⟨0,274877906944⟩, ⟨824633720832,1099511627776⟩, ⟨549755813888,824633720832⟩, ⟨0,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨0,549755813888⟩] := ⟨(.branch 1 (.branch 0 (.branch 2 .leaf .leaf) (.branch 2 .leaf (.branch 0 .leaf .leaf))) (.branch 0 (.branch 2 (.branch 0 .leaf .leaf) (.branch 0 .leaf (.branch 1 .leaf .leaf))) (.branch 2 (.branch 1 (.branch 4 .leaf .leaf) (.branch 0 .leaf (.branch 3 .leaf .leaf))) (.branch 1 (.branch 0 .leaf .leaf) (.branch 0 .leaf (.branch 4 .leaf .leaf)))))), by decide +kernel⟩
end OrderValueDyadic
