import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P172
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨249966524016398128708497627995193738901,249966524016398128708497627995193738902⟩,⟨541177524495501948653897364609594444720,565674243849108965267330132153123431136⟩,⟨552675984600256262574488255497373356709,552925951124272660703196753125368550452⟩,⟨298232799824462638214953556215207443621,298367685758349776450238474151080445641⟩⟩
def K : DyadicBox := ⟨2770702251569433777117178447220350384540,2775344937034256955735812800431906864622⟩
def mask : ℕ := 1267650600228229401496702156799
def R : DyadicBox := ⟨-62353614727779366118125963926649962,-58877697605388395642518270497811169⟩
def obs : Array DyadicBox := #[⟨-2979237226698097394477849219515667571,-2653810238270711194004246231770879528⟩,⟨-7115921478316978991393030910125998769,-6827621757433214206735100815590665904⟩,⟨-4586392168795709984295290724534955737,-4371454712657963971383170526961551768⟩,⟨-1611109528642278761669109812807108785,-1528021888246946445992793719934347890⟩,⟨-179880405926474442653164519591655710,-173366496220750237964277388166861047⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P172



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P173
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨275924406679597678462172219853902587893,275924406679597678462172219853902587894⟩,⟨597376340461328973870602855983699102788,624416932315929546359895733529381556405⟩,⟨610068863168590467079862778096978621831,610344787575270064758324950316832524422⟩,⟨401125438330674080284615941217206315172,401306860962212150877236753492745531064⟩⟩
def K : DyadicBox := ⟨3696035316665184700504516534701384218342,3703193890397810419124953512815121772053⟩
def mask : ℕ := 1267650600227846594806486663167
def R : DyadicBox := ⟨-80015601933101707737614081936077803,-73567683798945711016022878086623535⟩
def obs : Array DyadicBox := #[⟨-4263900689583957794594879876624744930,-3760503492842420396357826206847818329⟩,⟨-9481741645086815638014453304086666981,-8811148279061396027221577937092154718⟩,⟨-5095704011170673698500470155522932860,-4721351466418979015664349160987066566⟩,⟨-2008187645316258473617390206334470570,-1881624568395659272084653684317865342⟩,⟨-288940079742585663204892988318008439,-260439091114522092949652903083375222⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P173



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P174
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨248835588510173803832701368863936117618,248835588510173803832701368863936117619⟩,⟨538729049124526285297798463590421694642,563114936798523318073403197739087434172⟩,⟨550175486195994280274102726558162756053,550424321784504454077935427927026692174⟩,⟨294203159650701061684819710004282753295,294336223042673337153695702636577770381⟩⟩
def K : DyadicBox := ⟨2737904703184869420204945167180573943329,2742462884667919181410594270409935694984⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-46222363121985470532549681390922832,-43993880036231348899464156687647358⟩
def obs : Array DyadicBox := #[⟨-2929439665677272959730597715824953697,-2610071476723051856138413378586193406⟩,⟨-6976254202281499484111188131620009608,-6801369424333701415515217270066488900⟩,⟨-4559081677851806151719008948518219926,-4346679987814291293059797609335775850⟩,⟨-1584551951057003077064317983544222518,-1515366916014956312792117612934698607⟩,⟨-176278905249007701596856393190125144,-169845970281708493913047170030637598⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P174



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P175
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨277055342185822003337968478985160209176,277055342185822003337968478985160209177⟩,⟨599824815832304637226701757002871852865,626976239366515193553822667943417553368⟩,⟨612569361572852449380248307036189222487,612846416915038271383586275515174382700⟩,⟨406077978588900451213438213808584910125,406261641175326910033525702824328277349⟩⟩
def K : DyadicBox := ⟨3745151153799390464934829709405321040211,3752449675855841357816835668228440264726⟩
def mask : ℕ := 1267650600227846594806486663167
def R : DyadicBox := ⟨-60825692707045056707116978846996959,-55880952205862747883971073726422329⟩
def obs : Array DyadicBox := #[⟨-4324992191538970053023531257694597871,-3811814394819973126655236094559158464⟩,⟨-9601798284854498581046280863751732804,-8913965274201577699514821139715488505⟩,⟨-5108506145775917005511719532465980240,-4733187319977507455528244435286436041⟩,⟨-2022382296270841981839989751226014427,-1892159287333770908301055266061456460⟩,⟨-294188064128125092215602612428791214,-264970232513743336042378734112163171⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P175
