import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P148
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨222172620538531069124839864707908871845,222172620538531069124839864707908871846⟩,⟨419906252817823720645947344297947767786,438568752943060330452433892933412113025⟩,⟨491223664010692193835020940869186515649,491445836631230724904145780733894424524⟩,⟨209402308607597661378146662542676261033,209497017928541848470583635253007638816⟩⟩
def K : DyadicBox := ⟨2100332070074998104910134780790655430048,2103324244241122637763071358238622063806⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-67422004705708059389168176970142358,-64397613364751103599215889059800224⟩
def obs : Array DyadicBox := #[⟨-1856699055462954434380162899680028260,-1676335463582726425778720547665278048⟩,⟨-5444557047058864448073075677203725691,-5230738299912828829827504500211376378⟩,⟨-4033835872236078274431449981608917744,-3906408958883446942667325269677789991⟩,⟨-1119293514231799096328625512973451827,-1081920767110599885474011552863688521⟩,⟨-95129948903001884248445815879418435,-91170428208947748811248426551543872⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P148



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P149
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨241848788899112290143398236335411416503,241848788899112290143398236335411416504⟩,⟨457094211019322228371022666673927577190,477409509286847660743068118526102136180⟩,⟨534727672255937273507053500537594641887,534969521044836385797196898773930053308⟩,⟨270110584916524540586288329257077042227,270232751621597595557155035873656452928⟩⟩
def K : DyadicBox := ⟨2546766452084146088389575004818866924617,2550839391685816970332224448897429829156⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-84411669765680026151342998249360874,-80310858317745937198346157388620631⟩
def obs : Array DyadicBox := #[⟨-2546411471017145746034146560963419089,-2301674336423954335829217596471779005⟩,⟨-6605574087320044616656906036771466000,-6379393359864827058641296263222974936⟩,⟨-4883475934056799975080696484204272017,-4679836464871129524272183198349999863⟩,⟨-1538194099026189070872580236709817560,-1455636309810271069208573800775611706⟩,⟨-138211142394360118647316809773558133,-132026553819553093782717841303846597⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P149



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P150
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨220466905280690927106997534582807347233,220466905280690927106997534582807347234⟩,⟨416682450980505852232225340361505886269,435201671024083890109213133266461703441⟩,⟨487452327575607639833571548962587044732,487672794480888330760678546497169852082⟩,⟨204616226069961608603009451137443332408,204708770722186828688311581147003460563⟩⟩
def K : DyadicBox := ⟨2067122973519469887747944986126171380172,2070037987226836887874578228576369105523⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-56917376996402962184740374325839858,-54381321219924187692783833802113251⟩
def obs : Array DyadicBox := #[⟨-1806205436157378628187090653898732809,-1630786969614315132776422182019732147⟩,⟨-5344649544302338969517603276006963142,-5133732597171669827926413192902005720⟩,⟨-3954690686290225942713459019694310508,-3833024024092944404438482377906762610⟩,⟨-1087118981658133060576761804705733326,-1051551684395913193949704155429141835⟩,⟨-92048605790133095018614775198943234,-88250555216128579224020945281108562⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P150



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P151
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨243554504156952432161240566460512941115,243554504156952432161240566460512941116⟩,⟨460318012856640096784744670610369458706,480776591205824101086288878193052545764⟩,⟨538499008691021827508502892444194112805,538742563195178779940664133010654625749⟩,⟨275866108987024962237646504207694873669,275990878823744557426356430261158326808⟩⟩
def K : DyadicBox := ⟨2591668658103056105278507905948585103939,2595854456178301232809549566653749037065⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-74024766501263203249389472071160723,-70552245626370864148303233445743562⟩
def obs : Array DyadicBox := #[⟨-2616654466890858765266552067618842189,-2365599311129956549958032914804528613⟩,⟨-6707754901283184634309997223909521628,-6482774113504671061503582867187108599⟩,⟨-4949146488034106852197559805943822194,-4738311536174612421177312166710943044⟩,⟨-1560838670943641321761255252275928547,-1504628412451490873470868487893651376⟩,⟨-142677470288741206425276423751706067,-136270059027443921794351697718498137⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P151
