import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P224
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨11,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨226450848434727514110023372918951005135,226450848434727514110023372918951005136⟩,⟨611417290773764288097063106881167713864,611417290773764288097063106881167713868⟩,⟨500682825889182533697261677523800672353,500909276737617261211371700896719623362⟩,⟨452901696869455028220046745837902010270,452901696869455028220046745837902010272⟩⟩
def K : DyadicBox := ⟨1093587039720257158928823809196359169415,1095185130408030722936285794340561456837⟩
def obs : Array DyadicBox := #[⟨5610613695031776654867451637082697614,5628546077245121365366831145997253384⟩,⟨6046767599500933748637762429812256830,6057986211662599781969925589638777204⟩,⟨2079548464915126391646024731937764036,2081827365232716282104245929458114191⟩,⟨270461524791446006032051460538560811,270715733226082755547620042036252713⟩,⟨341018662381965580828753200666564303,341460911024708380765235655197755432⟩,⟨51244313192764879861165483799849173,51360903103911152903031292896601253⟩,⟨3005306996222654356699450341323611,3016223836888153861391488742862757⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P224


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P225
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨11,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨233931177399483348222777566547558928011,233931177399483348222777566547558928012⟩,⟨631614178978605040201499429678409105629,631614178978605040201499429678409105633⟩,⟨517221833230257682920561199636652789832,517455764407657166268783977203200348763⟩,⟨467862354798966696445555133095117856022,467862354798966696445555133095117856024⟩⟩
def K : DyadicBox := ⟨1176046837926565643733916822038755388400,1177842897143145317519059036295246347344⟩
def obs : Array DyadicBox := #[⟨5137787332951688312817877700793643721,5155521964081994207575418752765329184⟩,⟨6141370174981320143948123386173415491,6153459882679952695086130665676248655⟩,⟨2606203350852537834750393153147741571,2609086756712895409575240166407100229⟩,⟨228609262033066213217809713323271711,228811995571523283869084998082841399⟩,⟨357483159817964926605110191468545953,357922435309146503040831464414452181⟩,⟨57920984721274438182722521972182507,58048843204506054768111522889980724⟩,⟨3430912056754118409460984898460398,3443351811559059834413839525825759⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P225


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P226
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨11,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨225078100193410397861207105519195842235,225078100193410397861207105519195842236⟩,⟨607710870522208074225259184901828774034,607710870522208074225259184901828774038⟩,⟨497647679527630389671128910302942007181,497872757627823800068990117408461203027⟩,⟨450156200386820795722414211038391684470,450156200386820795722414211038391684472⟩⟩
def K : DyadicBox := ⟨1079371597876335483222581444672050429413,1080936118743085682493839761806345255169⟩
def obs : Array DyadicBox := #[⟨5695947174062579478409071086442157710,5713895947059350039537509442590194697⟩,⟨6019585854110153737528731794894482749,6030643151863743502021791797813205921⟩,⟨1986846297522531297413415568014438232,1989025381958277102792157070206067277⟩,⟨280187883368865461019079868220935941,280453650358891958039099539200565419⟩,⟨337560418700182256758704877906042408,338002297692531184064818468013774813⟩,⟨50109751767559958808843193513512759,50224313741864101927851448447500205⟩,⟨2935551762390043599581890916835515,2946213842756201505497874545953388⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P226


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P227
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨11,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨235303925640800464471593833947314090911,235303925640800464471593833947314090912⟩,⟨635320599230161254073303351657748045459,635320599230161254073303351657748045463⟩,⟨520256979591809826946693966857511455004,520492283517450627411165560691458769098⟩,⟨470607851281600928943187667894628181822,470607851281600928943187667894628181824⟩⟩
def K : DyadicBox := ⟨1192147011249270656413020357781108324280,1193982347401752228754868997018001113864⟩
def obs : Array DyadicBox := #[⟨5050193230312595947793565105709131280,5067872112369085990980095081391455970⟩,⟨6149137266465265737829011731307294258,6161384626675672992530313687266052140⟩,⟨2705370926721927523063718036698938646,2708375849976302096723639467316533583⟩,⟨223683107423120463820049830225537494,223879035284445509469336939037971802⟩,⟨359972670531447404676802527554809956,360410425963280253909322099281187719⟩,⟨59238785472305466312257820270725508,59368735677255588776914023160457912⟩,⟨3518065275497059932729781799175109,3530810460826889494673271711550752⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P227
