import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P176
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨248035344936203936768710315534731019838,248035344936203936768710315534731019839⟩,⟨468786801929425440492862496360641627493,489621770904066571181434162865559033163⟩,⟨548406147653946904195618507647290284861,548654182998883108132387217962825015885⟩,⟨291373847464614657075464357775083419879,291505631203856907033436073902525791402⟩⟩
def K : DyadicBox := ⟨2715020731574892020464444347223168010507,2719520162568992019592000877418485911472⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-30857837022493239122059122076661168,-29400001862058639587775443545045939⟩
def obs : Array DyadicBox := #[⟨-2810058406125310414564072474761944158,-2541735336460642980630391526028441251⟩,⟨-6978442072634286790909056742969768500,-6758688643515295139293972583595494179⟩,⟨-5113594405305595725373563305611513204,-4883709882923379333379582925898955248⟩,⟨-1663277595031659855854316864082698360,-1598318537368968407914215607705218673⟩,⟨-155034113293187731106373116506249978,-148022071818554586325201824780460911⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P176



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P177
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨277855585759791870401959532314365306957,277855585759791870401959532314365306958⟩,⟨525147057086006635059703516074150430148,548486926289829152173468116788557115936⟩,⟨614338700114899825458732525947061693681,614616555700659617329134485479376058992⟩,⟨409606885217554122025628948598925125426,409792143872107516020213131750711161221⟩⟩
def K : DyadicBox := ⟨3780422375292784244071592661611917713895,3787821758495355316877844375929377560064⟩
def mask : ℕ := 1267650600228229401221656829951
def R : DyadicBox := ⟨-40997406313537835250504205087237415,-37925703747061855972453644109015484⟩
def obs : Array DyadicBox := #[⟨-4597239919661651199178281271298067675,-3918625080548158928177235495870604793⟩,⟨-9162195205603292472815999219672612845,-8668916811027411576632223310958093835⟩,⟨-5838247785328632916172541478819123500,-5498408536092409898947310580482369886⟩,⟨-2353547459601366426661509062160859661,-2212051914914684747862796224310403835⟩,⟨-263330627586387427631673015022066141,-252147899353128176188179160405759682⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P177



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P178
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨247584367603107899080977254941240418006,247584367603107899080977254941240418007⟩,⟨467934454769873929263047011838944390030,488731541648534992785849101254008585147⟩,⟨547409036770471564868040710675082564211,547656621138074672767121687930023804632⟩,⟨289787409505435298444352269906489367626,289918475724117087362689833122186558664⟩⟩
def K : DyadicBox := ⟨2702241024353310461693146442435784981199,2706707721786568184878179998907501898506⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-13326793233474032994607294039966416,-12697567087880269224644795790696234⟩
def obs : Array DyadicBox := #[⟨-2789998535157037912859856147370046049,-2523459324438168063379116415185060613⟩,⟨-6951028853450782297279031651684430589,-6730608614825162282119720231845416942⟩,⟨-5097598463120201447855172536093471738,-4869635456021432132532218114544576513⟩,⟨-1652869800748898827039131913915590740,-1588835059546445759856663756160620736⟩,⟨-153748602291896628070568304436306799,-146798590198101566779198188561754381⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P178



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P179
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨278306563092887908089692592907855908788,278306563092887908089692592907855908789⟩,⟨525999404245558146289519000595847667608,549377155545360730569053178400107563951⟩,⟨615335810998375164786310322919269414330,615614117561468052694400015512177270242⟩,⟨411604578375016830653160708311628365136,411790740554290922390226814466450449436⟩⟩
def K : DyadicBox := ⟨3800490891323381739262648562861426126833,3807947795664172071110140857048593944874⟩
def mask : ℕ := 1267650600228229401221119959039
def R : DyadicBox := ⟨-17889803941706418197312110085257026,-16480096601818066980512202743203550⟩
def obs : Array DyadicBox := #[⟨-4628602427496257694741718682207450067,-3944937060260103634962169693078946180⟩,⟨-9243185913738039703299655941489266733,-8661705427332729722738079266236315738⟩,⟨-5843720849998266515169106901262748701,-5502762525979262313251504680583167806⟩,⟨-2363617389382275963730129028260872797,-2220224339908570222988486760663025445⟩,⟨-265345271148396597771769910501697736,-254109620605502718843083369929888062⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P179
