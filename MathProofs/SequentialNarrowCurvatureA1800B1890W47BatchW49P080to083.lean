import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P080
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨168694482030273026655487236991414652588,168694482030273026655487236991414652589⟩,⟨303650067654491447979877026584546374658,318832571037216020378870877913773693394⟩,⟨372983499768933661935282280988017796871,373152194250963934961937768225009211528⟩,⟨91666887202175534511917209963288193011,91708346671737802958100799836632059230⟩⟩
def K : DyadicBox := ⟨1351015254312246234101931799750558218629,1352399922749718074021057014982514892753⟩
def mask : ℕ := 1267650600228229260759214850047
def R : DyadicBox := ⟨-44970052099435724471109758501901959,-43286357509047105678155744817677859⟩
def obs : Array DyadicBox := #[⟨-727341562966273370747248327414546821,-661309464147507187805250785409268386⟩,⟨-2470546370832453736463972583155365592,-2380999287612807743849936180800040711⟩,⟨-1689383491015862130213731103011480963,-1653145341308846357974451866566714670⟩,⟨-380483939703871491102263433196217601,-374835216156986278030494009805385226⟩,⟨-31380405853092531588096320950464675,-30444951389953054729991052762733418⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P080



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P081
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨171587884890665436807887370440353558867,171587884890665436807887370440353558868⟩,⟨308858192803197786254197266792636405960,324301102443357675566907130132268226261⟩,⟨379380813493261280782238976043621718654,379552401378151946219046863414062072217⟩,⟨96464988127033398672459882052334432478,96508617701039293470593061555750232770⟩⟩
def K : DyadicBox := ⟨1379387785473702896465972345335684588031,1380827498393946993762360686239771770741⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-47681480983216121515048353096206463,-45979491679325885897906971887463659⟩
def obs : Array DyadicBox := #[⟨-770867574231855499202561754080576487,-699872119883661526730979573389227024⟩,⟨-2617207964599477195719175783783208406,-2520476222680923896251419169441497852⟩,⟨-1790814373439312925292421594099943797,-1765061094195972900506278894004687734⟩,⟨-406376741256995904433161341711684353,-400326119698719874422510554238278793⟩,⟨-33375746613629187366917190470616552,-32349539876963189581962044819143266⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P081



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P082
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨165834988539492590617766771678973011371,165834988539492590617766771678973011372⟩,⟨298502979371086663111980189022151420467,313428128339640996267579198473258991494⟩,⟨366661159660818117855882332182209328141,366826994649357610446500098953888301156⟩,⟨87083995740441709180384110042305908361,87123382441364568388516350707182573183⟩⟩
def K : DyadicBox := ⟨1324008340399571970887188595606224261826,1325341115379847515128700807906552109576⟩
def mask : ℕ := 1267650600228229260759214850047
def R : DyadicBox := ⟨-41322315278621248775589739225459903,-39803794607432762262619764642616402⟩
def obs : Array DyadicBox := #[⟨-685657002614668302844931549569672613,-624318877206876242925531440997941604⟩,⟨-2329158053489371328909476522225393836,-2246383569875549525455222030510063617⟩,⟨-1585718950601191317804469471482265157,-1552714869015078215231583689363869385⟩,⟨-356128261046306810981854453306669972,-350864748477609805134746158197456937⟩,⟨-29506425410510168539804647835687057,-28653908456251181653701723389582022⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P082



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P083
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨174447378381445872845607835752795200084,174447378381445872845607835752795200085⟩,⟨314005281086602571122094104355031360150,329705545140932699678198809572782928161⟩,⟨385703153601376824861638924849430187385,385877600979758270734484532685182982589⟩,⟨101368540641539044266436595952389581357,101414388014058962423047376864172661228⟩⟩
def K : DyadicBox := ⟨1408502190283305030235779723873051531887,1409998936887604435310445944957972342785⟩
def mask : ℕ := 1267650600228228838546749784063
def R : DyadicBox := ⟨-49371619189741238770957202112156017,-47473603682149812673799025391606204⟩
def obs : Array DyadicBox := #[⟨-815241711349504913476076058709521515,-739129978986981065350898981734609559⟩,⟨-2765484660234458912500828001199636479,-2661335827026237575992300224949036970⟩,⟨-1908021289509832022991590158630478588,-1866838108187003570149824068400637543⟩,⟨-433241640339855055671009358635297714,-426783901456770126704608701909405384⟩,⟨-35450892193858442826805156805252777,-34327807607570733668575452363724302⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P083
