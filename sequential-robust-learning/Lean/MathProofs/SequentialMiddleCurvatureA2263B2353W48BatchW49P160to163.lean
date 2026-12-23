import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P160
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨261761800541473735795716687513618610829,261761800541473735795716687513618610830⟩,⟨592366954625355064105706863843318916305,615925516674087700327321365719544591284⟩,⟨578755340997198429844329596092610748542,579017102797739903580125312780124367157⟩,⟨342474831408310920557104898238354272079,342629727306731685333476270874373428250⟩⟩
def K : DyadicBox := ⟨3147204267539776128068166681363312450450,3152841272922114556663035426085592033097⟩
def mask : ℕ := 1267650600228229401485270581247
def R : DyadicBox := ⟨-127922721136314344973428759928908235,-116546005810349436499609714486800271⟩
def obs : Array DyadicBox := #[⟨-3431063592699062961009557813705841491,-3061385779749332957705998750297088018⟩,⟨-8396469399696501472297900245673569937,-7421475330445774722715301319565356339⟩,⟨-4634398734192805874411636231681514878,-4446092054055706509764916551900981387⟩,⟨-1727041347152434338016885163885942306,-1645096750117463774622951686877294250⟩,⟨-234840092447431430253019670820356951,-211254660471783573197841181080888462⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P160



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P161
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨264129130154522071374953160335477715966,264129130154522071374953160335477715967⟩,⟨597724221539683447521519001839186071230,621495843253590433945264786269379065671⟩,⟨583989506771648299810021437501741230000,584253635901802821881396390662076707720⟩,⟨351850972687933279560983792160955785791,352010109265358848660740003735881591222⟩⟩
def K : DyadicBox := ⟨3231008709566064344774354151473090902833,3236872781525367491628883817740674650249⟩
def mask : ℕ := 1267650600228229401313608204287
def R : DyadicBox := ⟨-130158897238700357726055103550298817,-119535885388519179215003074953094229⟩
def obs : Array DyadicBox := #[⟨-3537163777292821946232326355715422735,-3152266603176814254512530581154483441⟩,⟨-8535985385657528410343950336435058513,-7685291537515794130225441589546981674⟩,⟨-4672553506935029518051855391726860299,-4484612634903642255345168169693061158⟩,⟨-1759157276568314155277448214693627048,-1671473919247235918949507012629886012⟩,⟨-241013994795396256546621258669175882,-222271285447390268855943570887812802⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P161



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P162
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨259422214958107924492127215894348177105,259422214958107924492127215894348177106⟩,⟨587072472450198233125683889568909924787,610420471796427946329975338999401260731⟩,⟨573582517272376621052093274342403819578,573841939487334728976585401558298167759⟩,⟨333373705032428040925900219773642350512,333524484636694177534188731858569371034⟩⟩
def K : DyadicBox := ⟨3067230731024393062533618100619607955956,3072652936845826354571404857549609491597⟩
def mask : ℕ := 1267650600228229401493835350015
def R : DyadicBox := ⟨-122324153931665511480446001714739530,-111370408138378482830932981353324431⟩
def obs : Array DyadicBox := #[⟨-3327417945748788573427958210736728537,-2972181030975205073969498468039393107⟩,⟨-8199012125334335730717460481364671476,-7225116244511614928110997252593773334⟩,⟨-4594430757958264360295752124408815219,-4406469643027896969425820668384227072⟩,⟨-1697168001775329457299331933090504796,-1614915945554642504570866117489385512⟩,⟨-222311113646879338795587100510208354,-206201003857404192402124553283845957⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P162



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P163
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨266468715737887882678542631954748149689,266468715737887882678542631954748149690⟩,⟨603018703714840278501541976113595062745,627000888131250187942610812989522396221⟩,⟨589162330496470108602257759251948158962,589428799212207996484936301883902907115⟩,⟨361283842316758906375798430392146545851,361447245230515920806542798746010022363⟩⟩
def K : DyadicBox := ⟨3316794186534263593329965861518758641919,3322892734980542804250079959701399737734⟩
def mask : ℕ := 1267650600227869112794200670207
def R : DyadicBox := ⟨-129229919191308172935233705424656828,-119698081450338616993095488713655797⟩
def obs : Array DyadicBox := #[⟨-3643094193614873773570305004353260651,-3242533844533192968214236686289607902⟩,⟨-8648802348184268397187348581537894491,-7979897042614799615542337532728264913⟩,⟨-4726041857076781269510931999534253120,-4504714103852805307174701016531075851⟩,⟨-1789501702122872316177107299319334879,-1696001445048750665963077123305595174⟩,⟨-251360620477136717836495728014197987,-229900902994487601187106271169139804⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P163
