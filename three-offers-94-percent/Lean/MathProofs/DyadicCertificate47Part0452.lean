import MathProofs.OrderValueDyadicPackets
namespace OrderValueDyadic
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def Pr1111110011100 : packetAt 47 12 ![⟨962072674304,1099511627776⟩, ⟨824633720832,962072674304⟩, ⟨549755813888,824633720832⟩, ⟨549755813888,1099511627776⟩, ⟨274877906944,549755813888⟩, ⟨0,549755813888⟩, ⟨549755813888,1099511627776⟩, ⟨0,1099511627776⟩] := ⟨(.branch 4 (.branch 0 (.branch 1 .leaf (.branch 4 .leaf .leaf)) (.branch 1 .leaf (.branch 4 .leaf .leaf))) (.branch 0 (.branch 1 .leaf (.branch 0 .leaf .leaf)) (.branch 1 .leaf (.branch 0 .leaf .leaf)))), by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
def Pr11111100111010 : packetAt 47 12 ![⟨962072674304,1099511627776⟩, ⟨824633720832,962072674304⟩, ⟨824633720832,1099511627776⟩, ⟨549755813888,824633720832⟩, ⟨274877906944,549755813888⟩, ⟨0,549755813888⟩, ⟨549755813888,1099511627776⟩, ⟨0,1099511627776⟩] := ⟨(.branch 0 (.branch 4 (.branch 1 .leaf (.branch 0 .leaf .leaf)) (.branch 1 .leaf (.branch 0 .leaf .leaf))) (.branch 4 (.branch 1 .leaf (.branch 0 .leaf .leaf)) (.branch 1 .leaf (.branch 0 .leaf .leaf)))), by decide +kernel⟩
end OrderValueDyadic
