import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P148
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨222172620538531069124839864707908871845,222172620538531069124839864707908871846⟩,⟨459897324514759313088418519945371364718,481003723465919764655278307092622707548⟩,⟨491223664010692193835020940869186515649,491445836631230724904145780733894424524⟩,⟨209402308607597661378146662542676261033,209497017928541848470583635253007638816⟩⟩
def K : DyadicBox := ⟨2100332070074998104910134780790655430048,2103324244241122637763071358238622063806⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-66131180662172741465946806712996679,-62994528679342058923859515378405232⟩
def obs : Array DyadicBox := #[⟨-1914603494252004075073188932276107499,-1715017607113540641116637585652540095⟩,⟨-5342106383960752532560349616602059361,-5137346905955185959937583205014107447⟩,⟨-3833056982447150796877820794036491537,-3696138523143407249996064512727064322⟩,⟨-1116487356287915262967321780616515754,-1078109497585439562699122353874884662⟩,⟨-102995207902725510298166650265131856,-98799868501525526212196710334721094⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P148



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P149
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨241848788899112290143398236335411416503,241848788899112290143398236335411416504⟩,⟨500626993021162440596834349214301632160,523602627966578108160457181666165716732⟩,⟨534727672255937273507053500537594641887,534969521044836385797196898773930053308⟩,⟨270110584916524540586288329257077042227,270232751621597595557155035873656452928⟩⟩
def K : DyadicBox := ⟨2546766452084146088389575004818866924617,2550839391685816970332224448897429829156⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-82460178052960379195158147664164798,-78468347532188037718055393392398010⟩
def obs : Array DyadicBox := #[⟨-2631703958337918634654509552746862873,-2356209055694097173164312803673388450⟩,⟨-6538344345978961095968766148324951811,-6337643368730672149962400360315259277⟩,⟨-4541913522466201225956161306625457391,-4338085322522185196429013492539859100⟩,⟨-1486682308876565992774059145600663532,-1429913476101161408013360307063394514⟩,⟨-149983986627497810632879148942680784,-143762226736379614649006701261890031⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P149



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P150
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨220466905280690927106997534582807347233,220466905280690927106997534582807347234⟩,⟨456366493931030219111484896586411208771,477310849932695857186649662371777906763⟩,⟨487452327575607639833571548962587044732,487672794480888330760678546497169852082⟩,⟨204616226069961608603009451137443332408,204708770722186828688311581147003460563⟩⟩
def K : DyadicBox := ⟨2067122973519469887747944986126171380172,2070037987226836887874578228576369105523⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-55847766442118599416388050047684061,-53212708797974317955272602919540449⟩
def obs : Array DyadicBox := #[⟨-1861358338731198290197578417378125092,-1667443215945668830136950029912244338⟩,⟨-5242332378657212358965857182217397701,-5039239103353419631086127335107543231⟩,⟨-3764682245399491285014448995166542357,-3633278136823620917165513236480820616⟩,⟨-1085870930316092980010753755230264636,-1049584744016636169033039140399227160⟩,⟨-99610884360864760461071292711837923,-95574170410305671753287731721754310⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P150



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P151
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨243554504156952432161240566460512941115,243554504156952432161240566460512941116⟩,⟨504157823604891534573767972573261788107,527295501499802015629085826387010517517⟩,⟨538499008691021827508502892444194112805,538742563195178779940664133010654625749⟩,⟨275866108987024962237646504207694873669,275990878823744557426356430261158326808⟩⟩
def K : DyadicBox := ⟨2591668658103056105278507905948585103939,2595854456178301232809549566653749037065⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-72375239508347803687763491031567791,-68866289642152187978379368854262784⟩
def obs : Array DyadicBox := #[⟨-2703384373454291846953444492518476014,-2420225282449676038141512953165802786⟩,⟨-6647559796436946054011108695150635033,-6449532454072575427563166737725545398⟩,⟨-4594550961940021112668638551801589804,-4385038725807378218557837809378017540⟩,⟨-1520743508390963938617352936105328900,-1460496551363903584599845959829304625⟩,⟨-154809113263670842714381933146930002,-148403554541948589501118640946809015⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P151
