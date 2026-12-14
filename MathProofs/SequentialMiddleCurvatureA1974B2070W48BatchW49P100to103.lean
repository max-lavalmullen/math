import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P100
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨168957518653945063942069067304954553159,168957518653945063942069067304954553160⟩,⟨333522141822887556221644338859980287935,349742063613666282360082969321255925042⟩,⟨373565073743872536375914707811254517034,373734031262526481439856776878559471591⟩,⟨92096350524934922278171830068171426960,92138004233901423826013608372137130913⟩⟩
def K : DyadicBox := ⟨1353550508865541885752029107085298539878,1354940074044575978948240149582595334350⟩
def mask : ℕ := 1267650600228227149696889520127
def R : DyadicBox := ⟨-36876764815481314895670338456130436,-35465785537294167987220180542756161⟩
def obs : Array DyadicBox := #[⟨-735352930880248438261763801060921066,-665802865183636061903046000103812968⟩,⟨-2462446131975376758675401364132285830,-2369674908750466550140232879855079119⟩,⟨-1689348957904694181357538085572172588,-1654633306440617479781303272338590996⟩,⟨-390702636863219951522452267099901915,-385518872169244372990073549861162750⟩,⟨-33251381942304113236397276576496785,-32258628366772497818173648219608172⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P100



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P101
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨171324848266993399521305540126813658296,171324848266993399521305540126813658297⟩,⟨338195250479044970655057136210330161476,354642435912676337009102468062504272675⟩,⟨378799239518322406341606549220384998492,378970564366589399741127854760511812154⟩,⟨96022038188187995202074095746554422791,96065467423008523467656218811116410324⟩⟩
def K : DyadicBox := ⟨1376763920848547747138073698279254127563,1378198520939014105994903162457768043068⟩
def mask : ℕ := 1267650600228218142497634779135
def R : DyadicBox := ⟨-38727209081955910182162167218539330,-37172943485145516568419203924039463⟩
def obs : Array DyadicBox := #[⟨-771690861313437671531588636423942317,-697927433217656462788053521318657542⟩,⟨-2579200987252881868835920161664907010,-2480687551712333732558519524408220158⟩,⟨-1779436875269912109208330990429378992,-1734372500123622905506501432581905601⟩,⟨-412259671064943863886479856431297292,-406821873662865268951776645947918725⟩,⟨-35020166235949387028423079606698223,-33949219306585170913831630525514085⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P101



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P102
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨166617933070579252638479595685684119435,166617933070579252638479595685684119436⟩,⟨328903799881323444708358721883540451764,344899121456099052961652763069366127233⟩,⟨368392250019050727583678386061047588070,368558867952121306836316865656733272193⟩,⟨88323257993364194910126989130786400613,88363205192818452800181320650067624680⟩⟩
def K : DyadicBox := ⟨1331303152928204379374487829486715237689,1332649895996283014903706897373535451279⟩
def mask : ℕ := 1267650600228227149696889520127
def R : DyadicBox := ⟨-34295132293503792246590746724469726,-33001935783361525762139726425517684⟩
def obs : Array DyadicBox := #[⟨-700448639188325533380102666729403544,-634916612649172844535769383541532914⟩,⟨-2349214108697091478955347401788739618,-2261942884309393456274788733977760734⟩,⟨-1606377036114265673892737203153489002,-1574312308032649961878981344833323163⟩,⟨-370221381564385316578425777423108476,-365289222574073489305568370044306139⟩,⟨-31577577884627786003963754141347762,-30657372368966272739576291237289445⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P102



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P103
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨5,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨173664433850359210824895011746084092020,173664433850359210824895011746084092021⟩,⟨342813592420609082168342753186769997647,359485378070243566407532674314394070484⟩,⟨383972063243144215133842870970591927456,384145727676994574344667765982338011551⟩,⟨100009788118721676630101851826955168165,100055020949168859658880731000101687923⟩⟩
def K : DyadicBox := ⟨1400421896276941770904257946427358144576,1401902758800973108691130724043767512891⟩
def mask : ℕ := 1267650600228220394297448464383
def R : DyadicBox := ⟨-39586356995870923283052845740328019,-38043082848384530185808793648369790⟩
def obs : Array DyadicBox := #[⟨-808638145663302271374296217474034823,-730564362777038685757992429448065332⟩,⟨-2696626584818411407113941146072087965,-2592274140169277788188143763417335312⟩,⟨-1861670700110545716805335548366995920,-1823334638941369626221805529145958515⟩,⟨-434406251481334849903506075306783281,-428719985853357037499755846768807426⟩,⟨-36845743832132816501121033679374982,-35692558415804638617388141534601735⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P103
