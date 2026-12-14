import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P312
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨205264333305077946401483846398780344324,205264333305077946401483846398780344325⟩,⟨1128953833177928705208161155193291893782,1128953833177928705208161155193291893788⟩,⟨453839440937527339493680784387703341300,454044705270832417440082268234102121648⟩,⟨410528666610155892802967692797560688648,410528666610155892802967692797560688650⟩⟩
def K : DyadicBox := ⟨902009065748305544165150540946706208468,902735206303177670473488218688508770977⟩
def obs : Array DyadicBox := #[⟨229794521082116939360814629420014372,230916984909903932710479965292475162⟩,⟨518240918518676701730065521752727639,520167036646915629703022211944970043⟩,⟨839605926225254276618418085671167149,841769673406131692206618040682462751⟩,⟨770278123296330865166155427971119608,771446215165938013187472246884411370⟩,⟨388106185681946540378976536869559740,388364794039944926421641182395823479⟩,⟨112975414288758089125306604452540132,112990055260348100630581563913295686⟩,⟨20740708368644647773612268644539526,20747029586206705206353294446214489⟩,⟨2532753422214709714719996370436630,2534055264053175085816939902345468⟩,⟨203836775108653769071679606108930,203944823229548696473080196666707⟩,⟨10557514579237555779062497717233,10561832023475315299007744255680⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P312


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P313
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨216685801676885748293100666816612237880,216685801676885748293100666816612237881⟩,⟨1191771909222871615612053667491367308340,1191771909222871615612053667491367308346⟩,⟨479092307507594389476045574331529657952,479308993309271275224338674998346270193⟩,⟨433371603353771496586201333633224475760,433371603353771496586201333633224475762⟩⟩
def K : DyadicBox := ⟨998600886689228702172081013084750316693,999496778674976135244883066369004126438⟩
def obs : Array DyadicBox := #[⟨117961085473822885295442998364921233,118619316435067653699943562179716877⟩,⟨307105147551161394680910944295379990,308453689829835676768365104509861786⟩,⟨574203936978236840452820379690367101,576034429606033609153197202499834634⟩,⟨603258823085381221546894817373118499,604459126173647019221537219179573547⟩,⟨336739227120171913463627901177834641,337066525525037546974845915409359453⟩,⟨103403747794602914527099745593426911,103430548135961335235783533215812157⟩,⟨19344999698009953235355006988786233,19349167371277388123621857146879081⟩,⟨2403906136273836434435900976743964,2405118510498910672252049272394402⟩,⟨199825459772412917966904615977073,199941931283357008217413129726537⟩,⟨10711985757002353852345332250276,10717049285079999132543280990115⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P313


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P314
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨204766721682339243456133492381026990959,204766721682339243456133492381026990960⟩,⟨1126216969252865839008734208095648450274,1126216969252865839008734208095648450280⟩,⟨452739221639652067281511151654450677010,452943988361334406524967285146831704004⟩,⟨409533443364678486912266984762053981918,409533443364678486912266984762053981920⟩⟩
def K : DyadicBox := ⟨898132458096650321811756430079115404431,898851975171112850590475096077079425740⟩
def obs : Array DyadicBox := #[⟨236259767616441493691242496296523313,237406819307965324415020499364466095⟩,⟨529452413487661767609672020506457690,531405269595800984406497909347645904⟩,⟨852490171228375986709659336269363648,854665887323746087370923669693630399⟩,⟨777750976214424590846677814916976680,778915850839171846186997240847238397⟩,⟨390308063076162339206945935947457078,390563525663724355466783202434802489⟩,⟨113388884348680855244619285554129495,113403204058695104302829613349628058⟩,⟨20799539249263451573681821884051206,20805943972278370155060533601619232⟩,⟨2537545607276526745643352366175975,2538849518737475975675633217213479⟩,⟨203924234972882772855345285025500,204031846137931409318997895892678⟩,⟨10547449781021451683766139100897,10551736669139705785188887190341⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P314


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P315
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨217183413299624451238451020834365591245,217183413299624451238451020834365591246⟩,⟨1194508773147934481811480614589010751847,1194508773147934481811480614589010751853⟩,⟨480192526805469661688215207064782322242,480409710218769286139453658085616687837⟩,⟨434366826599248902476902041668731182490,434366826599248902476902041668731182492⟩⟩
def K : DyadicBox := ⟨1003162305014977034217712557479132924391,1004066429441857759226188819072048089311⟩
def obs : Array DyadicBox := #[⟨114435225353516431171266805156327974,115077324464875307705019068267299314⟩,⟨299762540926737201085519809994721559,301087977236014476404129576801785170⟩,⟨564006717133005479371928240635055528,565820635704225520438315293420250675⟩,⟨596237352299183056783431334515397134,597437142353262226492035875702694862⟩,⟨334468380069575775989827951342271214,334798459535337343678139024972675173⟩,⟨102984376394384053696463419563984923,103011861187837035116332878656804495⟩,⟨19283237729768097271664283792305539,19287302547838857904484041528124484⟩,⟨2397591051518965650790174510855597,2398797673330732751807936457120032⟩,⟨199563546768035776987734844247696,199680296024958265744621523051402⟩,⟨10715123162781110724401547664286,10720220791002518119311208658259⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P315
