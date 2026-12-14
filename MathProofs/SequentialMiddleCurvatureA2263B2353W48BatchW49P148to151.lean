import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P148
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨222172620538531069124839864707908871845,222172620538531069124839864707908871846⟩,⟨502776640278695809429512613833997776984,522772176127163605650748201657709575454⟩,⟨491223664010692193835020940869186515649,491445836631230724904145780733894424524⟩,⟨209402308607597661378146662542676261033,209497017928541848470583635253007638816⟩⟩
def K : DyadicBox := ⟨2100332070074998104910134780790655430048,2103324244241122637763071358238622063806⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-64266028656443524008887333712559700,-61466676557119541530733921823611808⟩
def obs : Array DyadicBox := #[⟨-1913448974377215826822761238182049315,-1725294611388409585073755664436084501⟩,⟨-5222531862254800888243333593271005314,-5049657906150507161403868648032892864⟩,⟨-3619597405849472484028596947582564071,-3497096871857633214480835763559465542⟩,⟨-1096548330098572713989251967443823052,-1062631718075778622598335945872882511⟩,⟨-109954980414939231242967326759711629,-106346339524109097748965612187049853⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P148



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P149
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨241848788899112290143398236335411416503,241848788899112290143398236335411416504⟩,⟨547303809278691112594510208827036035545,569070200279611218707416050097223063034⟩,⟨534727672255937273507053500537594641887,534969521044836385797196898773930053308⟩,⟨270110584916524540586288329257077042227,270232751621597595557155035873656452928⟩⟩
def K : DyadicBox := ⟨2546766452084146088389575004818866924617,2550839391685816970332224448897429829156⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-79838440669433730190488429858075236,-76265207357405441473403293700974840⟩
def obs : Array DyadicBox := #[⟨-2598722080089245999374739253861044079,-2335154585439069334589933183852682247⟩,⟨-6459894002627150890660830531908250087,-6293038269698292278819444019605017289⟩,⟨-4214133967179170132700813161309262249,-4046931485071508722460301953057564571⟩,⟨-1428384747299407263909932125787757179,-1365806786458921738608665859245544920⟩,⟨-159499325028233001450430675389293168,-154603421488685662789226711641394231⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P149



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P150
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨220466905280690927106997534582807347233,220466905280690927106997534582807347234⟩,⟨498916606650203568043135420760893026787,518758628125465751482765198873345688042⟩,⟨487452327575607639833571548962587044732,487672794480888330760678546497169852082⟩,⟨204616226069961608603009451137443332408,204708770722186828688311581147003460563⟩⟩
def K : DyadicBox := ⟨2067122973519469887747944986126171380172,2070037987226836887874578228576369105523⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-54297141925738509559892588235367710,-51942215771169430434235676916621036⟩
def obs : Array DyadicBox := #[⟨-1861093566171573040957238408670147401,-1678462775249290680550564746591786706⟩,⟨-5122374116918753938194857591772918540,-4950447192939659159833028185425001581⟩,⟨-3560934279563123132610239872181926790,-3442619153513669083564010993025024697⟩,⟨-1068436790036275739460549549191582139,-1036526710183283204014260054444463987⟩,⟨-106338312029112038823229077272696255,-102847765741838660536801621401832059⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P150



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P151
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨243554504156952432161240566460512941115,243554504156952432161240566460512941116⟩,⟨551163842907183353980887401900140785742,573083748281309072875399052881586950446⟩,⟨538499008691021827508502892444194112805,538742563195178779940664133010654625749⟩,⟨275866108987024962237646504207694873669,275990878823744557426356430261158326808⟩⟩
def K : DyadicBox := ⟨2591668658103056105278507905948585103939,2595854456178301232809549566653749037065⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-70056787413121944272198035172879328,-66916805296484225244231581639532833⟩
def obs : Array DyadicBox := #[⟨-2665014416487086224558904294220671873,-2393706665579337339411360509429444802⟩,⟨-6576390470243188677769284410207949142,-6411567748341809878250936612724524075⟩,⟨-4257510150488339225793832362816050878,-4087171884666476810316738995678130583⟩,⟨-1457227482783344317590341706330232088,-1390965968698377607575316472467550747⟩,⟨-164504113712644997598272207685604603,-159519018993625956836103947158487879⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P151
