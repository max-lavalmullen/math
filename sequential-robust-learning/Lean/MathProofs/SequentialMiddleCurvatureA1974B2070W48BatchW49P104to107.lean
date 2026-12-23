import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P104
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨164360929260430632644559063184687074414,164360929260430632644559063184687074415⟩,⟨324448474360090068840359590726572284893,340227123569091409574237260792302244040⟩,⟨363402014594812128777120088701343121529,363566375524072559409764647764527808607⟩,⟨84782382487783719629496615844586596946,84820728205779098968994352893815265697⟩⟩
def K : DyadicBox := ⟨1310474631588775194453262692219185416208,1311781588911006726373689708355923011794⟩
def mask : ℕ := 1267650600228228838546749784063
def R : DyadicBox := ⟨-31135274564726578556973060488379065,-29965934623701090511273467401652513⟩
def obs : Array DyadicBox := #[⟨-667703923400135692775069477685102550,-605911060524038231372459692170183155⟩,⟨-2242113099205772499297584140833617852,-2159974052793923878591914507895870774⟩,⟨-1529444981763383100625034163679677539,-1497879111103974285645767853624138174⟩,⟨-351220388563515081632115412885923892,-346529822317868575017379089359253100⟩,⟨-30029890687993818982574119730959186,-29175428418731444098503350615736052⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P104



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P105
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨175921437660507830818815544247081137041,175921437660507830818815544247081137042⟩,⟨347268917941842458036341884343738164518,364157375957251209794948176591457953677⟩,⟨388962298667382813940401168330296393997,389138220105043321771219983874543475138⟩,⟨103959970858711522372000525478201526538,104006990293744860916718752762452183046⟩⟩
def K : DyadicBox := ⟨1423941789620967474168867442014959198932,1425469003742187585339887599250150053052⟩
def mask : ℕ := 1267650600228220394297448464383
def R : DyadicBox := ⟨-39420754657058272535383181827134354,-37824139168074073268396174991986971⟩
def obs : Array DyadicBox := #[⟨-845285952809355007582233675728848568,-762915687383104767785160756606041255⟩,⟨-2811717439156537472814598638137096388,-2701590198722063445939928932931116497⟩,⟨-1951041775107435385374380258133200625,-1903502405343194559206193096805105830⟩,⟨-456581718624536853701618199504596961,-450660356718966308684813142660424622⟩,⟨-38683096647236958862449918652829789,-37445679587753356391814885825218521⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P105



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P106
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨162239409251122362078206649930520004478,162239409251122362078206649930520004479⟩,⟨320260593861715542742379926962846488839,335835577149823289501887765356176409272⟩,⟨358711333854231542554914902996379729900,358873573263482664916993109646310249908⟩,⟨81541542285560294919566608403892120969,81578422223274252538254788688109168519⟩⟩
def K : DyadicBox := ⟨1291446821580226824633251986123600637449,1292717694984646460895728470083622322388⟩
def mask : ℕ := 1267650600228228838546749784063
def R : DyadicBox := ⟨-27546580291152399124723844714865618,-26525821056817941706772440403764101⟩
def obs : Array DyadicBox := #[⟨-637739338208029881146592278261008251,-579338919949481214444903760883747359⟩,⟨-2143438906861217260860813421255499490,-2065961847427925191749308048661975139⟩,⟨-1458118689852085808516968906440640524,-1428729396927278408582375570294686628⟩,⟨-334022142943673444906158785035544190,-329556419441832853288517616697627188⟩,⟨-28632719512255530906209832731379376,-27836431346880710532938710103940836⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P106



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P107
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨178042957669816101385167957501248206977,178042957669816101385167957501248206978⟩,⟨351456798440216984134321548107463960572,368548922376519329867297672027583788445⟩,⟨393652979407963400162606354035259785626,393831022365633216263991521992761033836⟩,⟨107766617873665493616328636659914769842,107815358994368191713848459652524410180⟩⟩
def K : DyadicBox := ⟨1446693510049055800035659097054893135178,1448265897096391599472728062113408752715⟩
def mask : ℕ := 1267650600228193372699684241407
def R : DyadicBox := ⟨-38022259053646681475353888138150863,-36492045135177472762919620890022549⟩
def obs : Array DyadicBox := #[⟨-880662194210430443117067350997060211,-794129213608663644004184066329888969⟩,⟨-2921423157935283622929673494998160594,-2805753473332404375221095420829804670⟩,⟨-2031293597215235951280139781099568305,-1985314893616131583225171246507011763⟩,⟨-478166123715648668936747338443425568,-472030010820794190520956413475951646⟩,⟨-40481259878908304783067940501688029,-39160088138818786055567652926822987⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P107
