import MathProofs.OrderValueDyadicPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def Pr1110010 : packetAt 47 12 ![⟨824633720832,1099511627776⟩, ⟨549755813888,824633720832⟩, ⟨0,549755813888⟩, ⟨549755813888,1099511627776⟩, ⟨0,549755813888⟩, ⟨0,1099511627776⟩, ⟨0,1099511627776⟩, ⟨0,1099511627776⟩] := ⟨(.branch 4 (.branch 0 (.branch 0 .leaf .leaf) (.branch 0 .leaf .leaf)) (.branch 2 (.branch 2 .leaf (.branch 1 .leaf (.branch 0 .leaf .leaf))) (.branch 0 (.branch 1 .leaf (.branch 0 (.branch 4 .leaf .leaf) (.branch 4 .leaf .leaf))) (.branch 1 .leaf (.branch 0 (.branch 1 .leaf .leaf) (.branch 1 .leaf .leaf)))))), by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def Pr1110011000 : packetAt 47 12 ![⟨824633720832,1099511627776⟩, ⟨549755813888,824633720832⟩, ⟨0,274877906944⟩, ⟨549755813888,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨0,1099511627776⟩, ⟨0,549755813888⟩, ⟨0,549755813888⟩] := ⟨(.branch 1 .leaf (.branch 0 .leaf (.branch 2 .leaf .leaf))), by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def Pr11100110010 : packetAt 47 12 ![⟨824633720832,1099511627776⟩, ⟨549755813888,687194767360⟩, ⟨0,274877906944⟩, ⟨549755813888,1099511627776⟩, ⟨549755813888,1099511627776⟩, ⟨0,1099511627776⟩, ⟨0,549755813888⟩, ⟨549755813888,1099511627776⟩] := ⟨(.branch 2 (.branch 0 (.branch 2 .leaf (.branch 1 .leaf .leaf)) (.branch 1 (.branch 0 .leaf .leaf) (.branch 0 (.branch 2 .leaf .leaf) (.branch 2 (.branch 0 .leaf .leaf) (.branch 1 .leaf .leaf))))) (.branch 0 (.branch 1 .leaf (.branch 2 .leaf .leaf)) (.branch 1 (.branch 0 .leaf (.branch 2 .leaf .leaf)) (.branch 0 (.branch 2 .leaf (.branch 1 .leaf .leaf)) (.branch 2 (.branch 1 .leaf .leaf) (.branch 1 .leaf .leaf)))))), by decide +kernel⟩
end OrderValueDyadic
