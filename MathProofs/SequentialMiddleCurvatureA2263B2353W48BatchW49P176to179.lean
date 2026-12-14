import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P176
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨248035344936203936768710315534731019838,248035344936203936768710315534731019839⟩,⟨561303985590629508907591444055096297892,583627166634887863216775372453222089682⟩,⟨548406147653946904195618507647290284861,548654182998883108132387217962825015885⟩,⟨291373847464614657075464357775083419879,291505631203856907033436073902525791402⟩⟩
def K : DyadicBox := ⟨2715020731574892020464444347223168010507,2719520162568992019592000877418485911472⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-29172389319254855649483673446523932,-27872593859717304619043594171385798⟩
def obs : Array DyadicBox := #[⟨-2844021419881117277441543238977120051,-2551284366470208393773686030672489348⟩,⟨-6891536483584840625621199939252174917,-6733149593737420295134568974404890130⟩,⟨-4364772473769675625377363840548312839,-4187160044733027164971412023788659501⟩,⟨-1528610028238213978699243986377900123,-1458232613400168346729224207290293553⟩,⟨-178201564129656154078632586438544320,-173017491546576538578632097989294215⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P176



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P177
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨277855585759791870401959532314365306957,277855585759791870401959532314365306958⟩,⟨628787190574409002719634421627408689642,653794193292790271055810779535701567273⟩,⟨614338700114899825458732525947061693681,614616555700659617329134485479376058992⟩,⟨409606885217554122025628948598925125426,409792143872107516020213131750711161221⟩⟩
def K : DyadicBox := ⟨3780422375292784244071592661611917713895,3787821758495355316877844375929377560064⟩
def mask : ℕ := 1267650600228223490522171310079
def R : DyadicBox := ⟨-38874801383629447678571959062356981,-35893712147626897549144248268670755⟩
def obs : Array DyadicBox := #[⟨-4168893303348413957582326967470506407,-3682599099638485303260160214063835213⟩,⟨-9725844356433267975069044274717937899,-9108794230662856645728094403794513403⟩,⟨-4955458556489433981567440390731719483,-4594372468375097480615186090192285675⟩,⟨-1913903587436138628475344872625475258,-1790703529387974214579251269458916098⟩,⟨-300321686978700404621282624665029108,-272640497133566985501170578561147730⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P177



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P178
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨247584367603107899080977254941240418006,247584367603107899080977254941240418007⟩,⟨560283423885833175620251527932027065946,582566016970112886537539480876738703571⟩,⟨547409036770471564868040710675082564211,547656621138074672767121687930023804632⟩,⟨289787409505435298444352269906489367626,289918475724117087362689833122186558664⟩⟩
def K : DyadicBox := ⟨2702241024353310461693146442435784981199,2706707721786568184878179998907501898506⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-12599845700453135044374915218469998,-12038543004097577851100875473082801⟩
def obs : Array DyadicBox := #[⟨-2825695323395581261187419067399940187,-2535189772935108688500253504412555003⟩,⟨-6859187107578848188502169515591806575,-6700082789624102582439115478187192143⟩,⟨-4354416172791888131423534429512656808,-4177466607690591199039764059480250327⟩,⟨-1521196805354929328924830779726864493,-1451852521694274272228138609576599036⟩,⟨-176787040016690965575302100450555725,-171620340776584546551802240579659293⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P178



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P179
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨278306563092887908089692592907855908788,278306563092887908089692592907855908789⟩,⟨629807752279205336006974337750477921586,654855342957565247735046671112184953381⟩,⟨615335810998375164786310322919269414330,615614117561468052694400015512177270242⟩,⟨411604578375016830653160708311628365136,411790740554290922390226814466450449436⟩⟩
def K : DyadicBox := ⟨3800490891323381739262648562861426126833,3807947795664172071110140857048593944874⟩
def mask : ℕ := 1267650600228223490522171310079
def R : DyadicBox := ⟨-16932018165332982685860235350539999,-15628637162248693996613001405280422⟩
def obs : Array DyadicBox := #[⟨-4189902311821435497540844721200030934,-3699869777057508306624644615042188240⟩,⟨-9776415808529021686228439624132549470,-9152683555853309972934614470710214436⟩,⟨-4961564786168867942934091039056158144,-4599801316859879848363419835486134320⟩,⟨-1917938682532170018549770963202751122,-1793538446837721026822021610399241035⟩,⟨-302370113978368823063434006076174771,-274367957743699145869619285854849139⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P179
