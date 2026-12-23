import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P172
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨249966524016398128708497627995193738901,249966524016398128708497627995193738902⟩,⟨565674243849108965267330132153123431132,588171231010584796851094918672690867637⟩,⟨552675984600256262574488255497373356709,552925951124272660703196753125368550452⟩,⟨298232799824462638214953556215207443621,298367685758349776450238474151080445641⟩⟩
def K : DyadicBox := ⟨2770702251569433777117178447220350384540,2775344937034256955735812800431906864622⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-60960519242767188995378940252295749,-58263228259850806483498709469276345⟩
def obs : Array DyadicBox := #[⟨-2923253761220118503967826832753966366,-2620763443883556070767944072038787280⟩,⟨-7031758821135083588935547430259787272,-6876613250927612575322687506858094716⟩,⟨-4408011773465343988638827617734969726,-4227753741682642862978697348269205018⟩,⟨-1557140187503433902772511367714504401,-1487716111120057641352918541473540417⟩,⟨-184349129387211330712818802896589041,-179098399416538770734146240756062267⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P172



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P173
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨275924406679597678462172219853902587893,275924406679597678462172219853902587894⟩,⟨624416932315929546359895733529381556401,649250128917093337421491233316232789315⟩,⟨610068863168590467079862778096978621831,610344787575270064758324950316832524422⟩,⟨401125438330674080284615941217206315172,401306860962212150877236753492745531064⟩⟩
def K : DyadicBox := ⟨3696035316665184700504516534701384218342,3703193890397810419124953512815121772053⟩
def mask : ℕ := 1267650600228205757598638538751
def R : DyadicBox := ⟨-78316705047558257573834580223367948,-72536026946261563340230427445474087⟩
def obs : Array DyadicBox := #[⟨-4078987418319510598916349979154309370,-3608396476761285875722009337431716792⟩,⟨-9512726881452936071990556234352913278,-8923504805145225923976336107959239192⟩,⟨-4915693673849698643051703824337357467,-4583267546669522371241648242595480445⟩,⟨-1895804603860490930277838412081834369,-1777738078587956154870198100117298566⟩,⟨-286447925855939467389134618567178767,-269617497659147165479198429882246976⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P173



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P174
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨248835588510173803832701368863936117618,248835588510173803832701368863936117619⟩,⟨563114936798523318073403197739087434168,585510139764438960418346320936841684758⟩,⟨550175486195994280274102726558162756053,550424321784504454077935427927026692174⟩,⟨294203159650701061684819710004282753295,294336223042673337153695702636577770381⟩⟩
def K : DyadicBox := ⟨2737904703184869420204945167180573943329,2742462884667919181410594270409935694984⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-45384139136567399402284683196208077,-43361511668720466270626254266445671⟩
def obs : Array DyadicBox := #[⟨-2876706179017491649931360295590022861,-2579966737467373343100122448289900476⟩,⟨-6949304573198304312514461535567092995,-6792227860340643161749132834116938829⟩,⟨-4382907817177535011577664282453870990,-4204160483609765408342266716322886596⟩,⟨-1541711707453982406480482140261709227,-1469478082003906758232435684416229117⟩,⟨-180731271791890151622112846185354673,-175518014160043933665624473952861513⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P174



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P175
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨277055342185822003337968478985160209176,277055342185822003337968478985160209177⟩,⟨626976239366515193553822667943417553364,651911220163239173854239831052081972194⟩,⟨612569361572852449380248307036189222487,612846416915038271383586275515174382700⟩,⟨406077978588900451213438213808584910125,406261641175326910033525702824328277349⟩⟩
def K : DyadicBox := ⟨3745151153799390464934829709405321040211,3752449675855841357816835668228440264726⟩
def mask : ℕ := 1267650600228223490522171310079
def R : DyadicBox := ⟨-59584873495064383958380333046051599,-55046476014614201970470828899926153⟩
def obs : Array DyadicBox := #[⟨-4131623682166583579305825094882069597,-3651896396602861378890976544396846793⟩,⟨-9636859398751070907838967856614453535,-9031494333255135811545677750203362169⟩,⟨-4944549998068375268178607846336190686,-4584701223651395449959769599914094490⟩,⟨-1906563780401687187044196151891040975,-1785492525599569725070730647200359942⟩,⟨-296700784229926253753908901368858312,-269582778253795682521595717565121941⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P175
