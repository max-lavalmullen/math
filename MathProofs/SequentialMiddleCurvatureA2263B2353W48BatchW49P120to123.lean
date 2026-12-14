import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P120
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨199892279283121287893284940707842572382,199892279283121287893284940707842572383⟩,⟨452356228017703474502503820821847741299,470346533153184390412899465485553572818⟩,⟨441961829494981167532053003905039927536,442161721774264288819946288845747770112⟩,⟨152509856644693002138329178282327606300,152578834417938001234728241682726668995⟩⟩
def K : DyadicBox := ⟨1722180589764901948517635972064217475051,1724324323478045813513630675081500207961⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-61883050839298922048131372710067617,-59342631321050305315097719651739727⟩
def obs : Array DyadicBox := #[⟨-1313775939418022053674892317162303764,-1188348740354662013067413824325233751⟩,⟨-3970552505589205625088704867234159349,-3824595587999731666217853903090358755⟩,⟨-2799974330193670335926559617178890783,-2728591100241108522255797705565190035⟩,⟨-758153866756252171775643713978989168,-737233892724692360506419730887830346⟩,⟨-70125553680000534242103604663522466,-67934051913890570231363027684423375⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P120



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P121
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨202259608896169623472521413529701677519,202259608896169623472521413529701677520⟩,⟨457713494932031857918315958817714896224,475916859732687124030842886035388047205⟩,⟨447195995269431037497744845314170408994,447398254878327207121217366727700110675⟩,⟨157992816769765871085081909173344464382,158064274398336547643691172813857057997⟩⟩
def K : DyadicBox := ⟨1757140258613196024088210988376926204860,1759359498883783118048194440170763941669⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-64043032671302732762911390453929501,-61387690755615706718461740758293819⟩
def obs : Array DyadicBox := #[⟨-1369282040010891833307788462041225009,-1238050322222751290446924048652349500⟩,⟨-4098582322673586120201647058189162729,-3948529340899603672429867644118920831⟩,⟨-2890625979898870795730513242086389263,-2814397887364206585146417099117633254⟩,⟨-791526101903475525954126568206037269,-768933274413337493155577476835361646⟩,⟨-73652799344005559868823283500999586,-71328128890153838937793559809308347⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P121



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P122
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨197552693699755476589695469088572138659,197552693699755476589695469088572138660⟩,⟨447061745842546643522480846547438749784,464841488275524636415553438765410242267⟩,⟨436789005770159358739816682154832998574,436986558463859114216406377623921570717⟩,⟨147217256487461178721848837209122112736,147283840502154738730316430532147495879⟩⟩
def K : DyadicBox := ⟨1688706563177064973768509161965451999084,1690778601951473011121248194500029324599⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-58371951229604053804773047388423644,-56000165040833914339207425779039893⟩
def obs : Array DyadicBox := #[⟨-1260668130631666103748830426334119322,-1140804148594827272910657872449374726⟩,⟨-3845064134490068485224378517780256905,-3703354623203992199485260497535689395⟩,⟨-2710176150972246609888439387142045575,-2643395036418916227650505187359808835⟩,⟨-725988568390555064487691220720337921,-706617448802530769188826593032005119⟩,⟨-66785843536305420910542306530017588,-64721053382118753845345993459120194⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P122



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P123
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨204599194479535434776110885148972111243,204599194479535434776110885148972111244⟩,⟨463007977107188688898338933092123887742,481421904610346878028188912755531377758⟩,⟨452368818994252846289981167064377337958,452573418188732381724757277949526310072⟩,⟨163539102943953912936087513597386716800,163613069069211241707202885607154870002⟩⟩
def K : DyadicBox := ⟨1792804106033053763998980359810400034346,1795101023578813546625574319127546755825⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-64642255929173927785262128246153218,-61950423390509992750433525678900358⟩
def obs : Array DyadicBox := #[⟨-1425938927847043633885138940998209467,-1288790883890780637224757242550333530⟩,⟨-4226162410646767083398284908443090318,-4072286530108330493182172832126723958⟩,⟨-2979827019885701624300667492013907910,-2898634442827496863844246102448207766⟩,⟨-824207493642355470208409730632726722,-801894159438798328060115303722567860⟩,⟨-77290166119872378200139213945383641,-74829117327122046663987113816218659⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P123
