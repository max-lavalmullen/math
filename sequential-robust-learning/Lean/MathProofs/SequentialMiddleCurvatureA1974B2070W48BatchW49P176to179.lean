import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P176
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨248035344936203936768710315534731019838,248035344936203936768710315534731019839⟩,⟨489621770904066571181434162865559033160,513433164017942149111230353156893211067⟩,⟨548406147653946904195618507647290284861,548654182998883108132387217962825015885⟩,⟨291373847464614657075464357775083419879,291505631203856907033436073902525791402⟩⟩
def K : DyadicBox := ⟨2715020731574892020464444347223168010507,2719520162568992019592000877418485911472⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-30586186461496405510772256888424034,-29034034054509268137360590132671387⟩
def obs : Array DyadicBox := #[⟨-2877089006440577309989344249785354036,-2572633685167190893750746273758748166⟩,⟨-6963903224973704547955364066234490222,-6749706616011058955762128712606085328⟩,⟨-4927104876611704948783310455566088688,-4683719658103847056115807542076652287⟩,⟨-1643216247681387264751831910427499189,-1571724002091566013026756530943387008⟩,⟨-161898609022697098076590289166544916,-154389815253200373746474126760653123⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P176



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P177
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨277855585759791870401959532314365306957,277855585759791870401959532314365306958⟩,⟨548486926289829152173468116788557115933,575161062522769171732056231890736185404⟩,⟨614338700114899825458732525947061693681,614616555700659617329134485479376058992⟩,⟨409606885217554122025628948598925125426,409792143872107516020213131750711161221⟩⟩
def K : DyadicBox := ⟨3780422375292784244071592661611917713895,3787821758495355316877844375929377560064⟩
def mask : ℕ := 1267650600228229401128945975295
def R : DyadicBox := ⟨-40780881511333335007872320498388886,-37444896952782010211746420464454574⟩
def obs : Array DyadicBox := #[⟨-4566236751228309868654906262130326230,-3996958715774281239596636076100474732⟩,⟨-9433022908707707079355657911133381494,-8703916643546546503322837599363248289⟩,⟨-5552053968947239618533004726134852865,-5220147207604755781550293210539960505⟩,⟨-2273018406552066409790553049746039257,-2106569662034102896357056112198224245⟩,⟨-272904383583177601222176912313203572,-262031486541912260598068094309666935⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P177



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P178
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨247584367603107899080977254941240418006,247584367603107899080977254941240418007⟩,⟨488731541648534992785849101254008585143,512499640938433351097622917728367665275⟩,⟨547409036770471564868040710675082564211,547656621138074672767121687930023804632⟩,⟨289787409505435298444352269906489367626,289918475724117087362689833122186558664⟩⟩
def K : DyadicBox := ⟨2702241024353310461693146442435784981199,2706707721786568184878179998907501898506⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-13209577865729358369482630888459586,-12539445985407133230006692795290404⟩
def obs : Array DyadicBox := #[⟨-2856656077803457207403025182187315073,-2554311259811709539754905249043626325⟩,⟨-6935349304815090037287569898466549682,-6720162871104115235941141281448818264⟩,⟨-4912871381308885593515939526479231207,-4671294208399313540240718447562013250⟩,⟨-1633405053480718598057705051369563053,-1562963323126167917655820970658899097⟩,⟨-160559743753776749704343509767371210,-153111182266222414012498802152579307⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P178



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P179
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨278306563092887908089692592907855908788,278306563092887908089692592907855908789⟩,⟨549377155545360730569053178400107563947,576094585602277969745663667319261731194⟩,⟨615335810998375164786310322919269414330,615614117561468052694400015512177270242⟩,⟨411604578375016830653160708311628365136,411790740554290922390226814466450449436⟩⟩
def K : DyadicBox := ⟨3800490891323381739262648562861426126833,3807947795664172071110140857048593944874⟩
def mask : ℕ := 1267650600228229401120356040703
def R : DyadicBox := ⟨-17778793242946075226154410661276294,-16287173290103145748997153949186916⟩
def obs : Array DyadicBox := #[⟨-4595980435965180922221103414909048065,-4022476066263330102494840186491438698⟩,⟨-9508116839107214699569392749211594712,-8709618856149047705519371328632432082⟩,⟨-5556552873799047246578355733742129280,-5224086315304292559379000278581773379⟩,⟨-2270238406797453870494355528001138969,-2122562859255026336668392415591399973⟩,⟨-274930271065243107108025419376386516,-264032509823608265294844647382387078⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P179
