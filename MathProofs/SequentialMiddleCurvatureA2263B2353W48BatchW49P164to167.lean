import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P164
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨257165211147959304498206683393351132084,257165211147959304498206683393351132085⟩,⟨581964872827831906079441724519153611905,605109741831148243484280326024555213797⟩,⟨568592281848138022245534976982699353037,568849447059285981550033183666092704173⟩,⟨324748015272975216683249255121523319748,324894893615477693036339824662509987924⟩⟩
def K : DyadicBox := ⟨2992661832185503603499441246290237161264,2997885458081089257643271567754550288626⟩
def mask : ℕ := 1267650600228229401495982833663
def R : DyadicBox := ⟨-113857845843620121061040931441183237,-104138066588931896572720877908994643⟩
def obs : Array DyadicBox := #[⟨-3228691176099780645626208170341866400,-2886841003448182290547922615707688479⟩,⟨-7966914697024946173084503678906453562,-7084551263735550619697641166970569066⟩,⟨-4553640056419398680731538840479638803,-4366640129989455863717892019891535070⟩,⟨-1667502576949331781766242957737482227,-1584303573115736567465273026375273096⟩,⟨-211268337705974665371137709444899928,-200818111454290119566794182005302953⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P164



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P165
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨268725719548036502672463164455745194711,268725719548036502672463164455745194712⟩,⟨608126303337206605547784141163351375630,632311618096529890788305825964368443158⟩,⟨594152565920708707408816056611652625505,594421291640256743911488519776108370704⟩,⟨370542097802117121331318586517519342986,370709688077016314963761516678766524967⟩⟩
def K : DyadicBox := ⟨3402454502315400899199141042783349123732,3408789193970354640593780020974227485109⟩
def mask : ℕ := 1267650600227851098397838671871
def R : DyadicBox := ⟨-125541559764848839765048593225162178,-116339752950240266165315896716869557⟩
def obs : Array DyadicBox := #[⟨-3746160837933001128911760826259033758,-3329884009798216323988882927642558826⟩,⟨-8834248986907236216623863037347134316,-8205651539031850252665393285724527892⟩,⟨-4778464554046584179256028663471503055,-4520476402414543318986872761824195228⟩,⟨-1817356862829165724344541870903247920,-1718125674663576564984633482627206724⟩,⟨-260714133320988145814831794116128342,-238139959894672988230019886022906175⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P165



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P166
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨255043691138651033931854270139184062148,255043691138651033931854270139184062149⟩,⟨577163873046767289787786213324973532640,600117805249245882841653097637500098237⟩,⟨563901601107557436023329791277735961409,564156644798696087057261645547875145474⟩,⟨316776975496429099176933165239739851841,316920248664903286919663573726958187377⟩⟩
def K : DyadicBox := ⟨2924796338465938827523467961362796140421,2929840700009495499089818222568262116096⟩
def mask : ℕ := 1267650600228229401496519704575
def R : DyadicBox := ⟨-103167726731177696208469833314337668,-94873094823535125944278466780554298⟩
def obs : Array DyadicBox := #[⟨-3137115270903307182125336915396929420,-2807379040863570282336518849205530032⟩,⟨-7747635011052687667383078791039431461,-6961998823006317951705889779939815234⟩,⟨-4513222553098292260362380297461766169,-4327654543440641783775915323430369408⟩,⟨-1635301572105755082006678753910817754,-1557381141487789510298574000105474658⟩,⟨-202001276564671562890236426704721549,-195154877890982908718594229574882502⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P166



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P167
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨270847239557344773238815577709912264647,270847239557344773238815577709912264648⟩,⟨612927303118271221839439652357531454895,637303554678432251430933054351423558717⟩,⟨598843246661289293631021242316616017134,599114093900846638404260057894325929402⟩,⟨379387566289246810754431745817240905850,379559157228319287828495260853793253624⟩⟩
def K : DyadicBox := ⟨3485672241213759956706691262448591652041,3492238216897923670043922489903226311449⟩
def mask : ℕ := 1267650600227846594806801235967
def R : DyadicBox := ⟨-118573105208010262050205926002438540,-109786681313041733018974435559859531⟩
def obs : Array DyadicBox := #[⟨-3843699950009208307655070953905461487,-3412090605752866911108999798962664480⟩,⟨-9018991730007437254076573544143562531,-8418612010887304580356367258709641263⟩,⟨-4834121068212150004445916384973074119,-4527094684489023213275882726295796150⟩,⟨-1842183275847014089188222022272684105,-1737475085504136636820876304253028329⟩,⟨-269913425489054368903884118242997775,-245770677754275651197455828798061362⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P167
