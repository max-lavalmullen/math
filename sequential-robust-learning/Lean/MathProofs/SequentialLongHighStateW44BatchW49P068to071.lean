import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P068
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨43310774329603516260789603282396989778,43310774329603516260789603282396989779⟩,⟨238209258812819339434342818053183443779,238209258812819339434342818053183443785⟩,⟨95760122042753374452605812857379744399,95803432817082977968866602460662141392⟩,⟨86621548659207032521579206564793979556,86621548659207032521579206564793979558⟩⟩
def K : DyadicBox := ⟨385609253748924934997920899286275371345,385623068885340920831632426804570172430⟩
def obs : Array DyadicBox := #[⟨8080488995841088449270139533318907124,8081233707225068981761145776956989284⟩,⟨5789474060620927898263772743245358297,5790073279664341946482255392377125236⟩,⟨2967503255177742986590559248845900730,2967986046531873183975068415789543134⟩,⟨1085287923102472563561038694354750245,1085520013538020495023367543398350382⟩,⟨282243277390217963080172921706647488,282314944759076769654634286265229633⟩,⟨52005079765216348236612677589119752,52019781438739904764667796661560889⟩,⟨6765463126881363201600218583121843,6767499165299391840823132870367652⟩,⟨619500203332784833610217832789298,619692237574522467385784481238910⟩,⟨39825982332996578505101744557930,39838381534800817975917903920458⟩,⟨1793885399862702144106759827329,1794435269847884014372587989920⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P068


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P069
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨51968288408259253508955286798498109428,51968288408259253508955286798498109429⟩,⟨285825586245425894299254077391739601854,285825586245425894299254077391739601860⟩,⟨114901885670661209508300139111479319945,114953853959069468761809094398277818057⟩,⟨103936576816518507017910573596996218856,103936576816518507017910573596996218858⟩⟩
def K : DyadicBox := ⟨392382444028562516780093328642323267565,392402683802121572035734315049385303817⟩
def obs : Array DyadicBox := #[⟨8895983362369722343830590996380748847,8897212572005432094081775071982920487⟩,⟨6432660771055143885176872421235666180,6433485380476495143721881724117112343⟩,⟨3352531811442644556316711913336875484,3353150170437425785159637463004564900⟩,⟨1252479853263036677574922691395050676,1252777443455826575457667687458813235⟩,⟨333271340427657049034017280028202464,333363223946805357905679328451158972⟩,⟨62773247649918249605100065912991484,62792052733404651209377744637614630⟩,⟨8326011099702812349486188899746877,8328601276529288327924936569927315⟩,⟨774544168407025516162892522272092,774786215190859798122879527446383⟩,⟨50392569258487253304873126179100,50407988315612305835259297758090⟩,⟨2288671878397648725196403946831,2289343597595027946767422795343⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P069


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P070
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨42560259616153853772938978027352318949,42560259616153853772938978027352318950⟩,⟨234081427888846195751164379150437754219,234081427888846195751164379150437754225⟩,⟨94100734011316170691968080418475977196,94143294270932324545741019396503329518⟩,⟨85120519232307707545877956054704637898,85120519232307707545877956054704637900⟩⟩
def K : DyadicBox := ⟨385085018075248474824895580905941763878,385098340421772537451228549789452458772⟩
def obs : Array DyadicBox := #[⟨7993621049642797728317180460619359475,7994330138350225991521068173432299421⟩,⟨5723426174586079432482685579266959628,5724007895089511738548925207007361795⟩,⟨2930051272276190481889508261058321124,2930521567525527073777244020868614156⟩,⟨1069859615373228079344002316333782943,1070085742734334436731398592029318985⟩,⟨277728510192517782334389752787873586,277798359199858167292290713929774063⟩,⟨51080457328261571085125642363755526,51094793293320608585802008896384834⟩,⟨6634036891670308179911149492548336,6636023744311597065999767543953133⟩,⟨606586712735201520151943136905651,606774295331698363269996069892750⟩,⟨38950179164799038994767024429322,38962306568515280706401419483754⟩,⟨1752890015167369468407676556912,1753428688771984823660479854343⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P070


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P071
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨3,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨52718803121708915996805912053542780257,52718803121708915996805912053542780258⟩,⟨289953417169399037982432516294485291413,289953417169399037982432516294485291419⟩,⟨116561273702098413268937871550383087148,116613992505220122184934677462436629931⟩,⟨105437606243417831993611824107085560514,105437606243417831993611824107085560516⟩⟩
def K : DyadicBox := ⟨393033758466462709592348977026327426547,393054621647113316384676757357235483339⟩
def obs : Array DyadicBox := #[⟨8950191472073696675242001895592954881,8951468946738929111733899244954734513⟩,⟨6477948680859380703739940448066167860,6478795290224255828678791408126434311⟩,⟨3381780376749865071933970833655438172,3382409354692881128458860291007164028⟩,⟨1266030758227485756487787760215598879,1266333600631916242414333198079615391⟩,⟨337602747986012795895367821197324577,337696289612474800393626605493848161⟩,⟨63715079280146203782555162176645773,63734226974630828340401938205976139⟩,⟨8464964373923766946255080661651234,8467601297019941213729060202531172⟩,⟨788478380035597194429319592653137,788724649990392646077984472160984⟩,⟨51345358317106071227514635315181,51361029950140036260161886787304⟩,⟨2333249953237181958691002324278,2333931646918716100553291980013⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P071
