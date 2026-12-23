import MathProofs.OrderValueDyadicPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def Pr110110100 : packetAt 47 12 ![⟨549755813888,824633720832⟩, ⟨824633720832,1099511627776⟩, ⟨824633720832,962072674304⟩, ⟨0,549755813888⟩, ⟨0,549755813888⟩, ⟨0,1099511627776⟩, ⟨0,1099511627776⟩, ⟨0,1099511627776⟩] := ⟨(.branch 0 (.branch 3 .leaf (.branch 4 .leaf .leaf)) (.branch 3 (.branch 3 .leaf .leaf) (.branch 4 (.branch 1 .leaf (.branch 0 .leaf .leaf)) (.branch 1 (.branch 0 .leaf .leaf) (.branch 0 .leaf (.branch 4 .leaf .leaf)))))), by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def Pr1101101010 : packetAt 47 12 ![⟨549755813888,687194767360⟩, ⟨824633720832,1099511627776⟩, ⟨824633720832,962072674304⟩, ⟨0,549755813888⟩, ⟨549755813888,1099511627776⟩, ⟨0,1099511627776⟩, ⟨0,1099511627776⟩, ⟨0,1099511627776⟩] := ⟨(.branch 3 (.branch 3 (.branch 2 .leaf .leaf) (.branch 2 (.branch 0 .leaf (.branch 1 .leaf .leaf)) (.branch 0 .leaf .leaf))) (.branch 4 (.branch 1 .leaf .leaf) (.branch 1 (.branch 2 .leaf .leaf) (.branch 2 (.branch 3 (.branch 0 .leaf .leaf) .leaf) (.branch 3 .leaf .leaf))))), by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def Pr110110101100 : packetAt 47 12 ![⟨687194767360,755914244096⟩, ⟨824633720832,1099511627776⟩, ⟨824633720832,962072674304⟩, ⟨0,274877906944⟩, ⟨549755813888,1099511627776⟩, ⟨0,1099511627776⟩, ⟨0,1099511627776⟩, ⟨0,1099511627776⟩] := ⟨(.branch 3 (.branch 2 (.branch 1 .leaf (.branch 3 (.branch 2 .leaf .leaf) (.branch 2 (.branch 0 .leaf .leaf) .leaf))) (.branch 3 .leaf (.branch 1 .leaf .leaf))) (.branch 4 (.branch 1 .leaf .leaf) (.branch 1 (.branch 2 .leaf .leaf) (.branch 2 (.branch 1 .leaf (.branch 3 (.branch 0 .leaf .leaf) .leaf)) (.branch 3 .leaf .leaf))))), by decide +kernel⟩
end OrderValueDyadic
