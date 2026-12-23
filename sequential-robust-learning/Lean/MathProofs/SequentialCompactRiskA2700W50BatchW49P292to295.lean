import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P292
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨281842703865059423327865973678690611568,281842703865059423327865973678690611569⟩,⟨760975300435660442985238128932464651233,760975300435660442985238128932464651237⟩,⟨623154218245646384977911667803584942176,623436060949511444401239533777263632791⟩,⟨563685407730118846655731947357381223136,563685407730118846655731947357381223138⟩⟩
def K : DyadicBox := ⟨1981383134627963711090350551550825184609,1985345891313080484385695479171664663362⟩
def obs : Array DyadicBox := #[⟨2354102598558864423694383943784822278,2367070794248725711727373919630012047⟩,⟨5100905122567141090254201656395267675,5117334853014955894140135383985794049⟩,⟨5265785890369208986575600900072733532,5274140242892891118610052496098589211⟩,⟨1094324180779822250386340863772239248,1095202067329504842721267726586769630⟩,⟨264926005643894471156964050779443951,265139712508337048503154445493999188⟩,⟨118319700719866100786306233091925531,118499966540522803427589089798524774⟩,⟨9004249693978691088168159498722483,9032586651690936595909952050737846⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P292


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P293
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨298638980882423837874361297822561043268,298638980882423837874361297822561043269⟩,⟨806325248382544362260775504120914816823,806325248382544362260775504120914816828⟩,⟨660290786731039105540212829485682466665,660589425711921529378087190783505027712⟩,⟨597277961764847675748722595645122086536,597277961764847675748722595645122086538⟩⟩
def K : DyadicBox := ⟨2434172580815833928232866852069169947434,2439495137207773131499601150872208577670⟩
def obs : Array DyadicBox := #[⟨1641156612263298729612741825609771655,1651656818344880624520346062133975655⟩,⟨4364129107519477035842753316787520653,4381078046153960998534486838641687878⟩,⟨5485236226085134820312149748262112830,5495746469239382571794399988028248641⟩,⟨1863365828706697918807011286890460473,1864991255037810259412123785037484307⟩,⟨169286061043999022194903418255732788,169400487106177512303935519837786046⟩,⟨139835030407051805393005464111049252,140007833159030411920346408565942538⟩,⟨12710737991213033750018983079136332,12746223764912896144966783173922216⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P293


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P294
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨281110922066914271937644864829053327208,281110922066914271937644864829053327209⟩,⟨758999489580668534231641135038443983461,758999489580668534231641135038443983465⟩,⟨621536248689947455254132796137036906456,621817359612014369526070441001865959787⟩,⟨562221844133828543875289729658106654416,562221844133828543875289729658106654418⟩⟩
def K : DyadicBox := ⟨1964227597231418937053736161207462156824,1968140557607847008534817711454905189926⟩
def obs : Array DyadicBox := #[⟨2388909103111106279726265447897935925,2401981074108264974797608417068455087⟩,⟨5130739741579537703248540513399213653,5147131259849214142213061175676353500⟩,⟨5247383446094450915647697137818776825,5255644033176589511430067843723285817⟩,⟨1063743903806885827132159285729994518,1064594713521257429753415364247928152⟩,⟨269234578118128099570099615403195199,269453262662216683223361017333864022⟩,⟨117289655907192446695299184719596453,117469820966289020749766060632381403⟩,⟨8867528253575167604477890110311112,8895553753098981293790829782721161⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P294


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P295
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨299370762680568989264582406672198327628,299370762680568989264582406672198327629⟩,⟨808301059237536271014372498014935484595,808301059237536271014372498014935484600⟩,⟨661908756286738035263991701152230502385,662208127049418604253256283558902700716⟩,⟨598741525361137978529164813344396655256,598741525361137978529164813344396655258⟩⟩
def K : DyadicBox := ⟨2456762635852887955446446308925742478566,2462155166005308857751428635392250473718⟩
def obs : Array DyadicBox := #[⟨1613869158645138081445771756711560312,1624260336554235059907013787397310661⟩,⟨4330416096252393450393622282634666553,4347370884138313242299765963652620092⟩,⟨5486700626923414465493618157854977747,5497304151437736368129868746989127195⟩,⟨1897915444322837236038946763128808212,1899578274410002284890683741003752989⟩,⟨166045630603319860360856362841129154,166156824279782897132375358346492947⟩,⟨140617291739114725680472438202273036,140789329248959556666060836074754178⟩,⟨12897595097147798995146628098538033,12933378387070723526831835380129446⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P295
