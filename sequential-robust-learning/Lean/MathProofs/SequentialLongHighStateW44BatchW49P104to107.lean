import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P104
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨72318808874589478363605987801262312742,72318808874589478363605987801262312743⟩,⟨397753448810242130999832932906942720081,397753448810242130999832932906942720087⟩,⟨159896886421717336661932839028590973472,159969205230591926140296445016392235788⟩,⟨144637617749178956727211975602524625484,144637617749178956727211975602524625486⟩⟩
def K : DyadicBox := ⟨413901592439426808840735915707206916278,413942938046266707905581836664377964019⟩
def obs : Array DyadicBox := #[⟨9442045412701471547446413887086222664,9444875149244429940690418946204186561⟩,⟨7073307175563017319880238401204260107,7074887939116989472105323586156483951⟩,⟨3912732692381353845612817480365694665,3913515464570263476929159405325455927⟩,⟨1565532149596301853884638408135404377,1565929180177064085917601994933775505⟩,⟨444680469730941474284892556175645288,444809071292632409374090656708167458⟩,⟨88489241121094609897903589222297349,88516481701800146603039160985495951⟩,⟨12240198815606695338466839134100506,12244010238271203394102437652789835⟩,⟨1172388207945835717667597592229997,1172742676668580163436957044560959⟩,⟨77657675474345284288258722695521,77679708321803961676847143731210⟩,⟨3558205835628114119215100472519,3559126153376770596063570454013⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P104


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P105
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨77405432570623445560278839468715700298,77405432570623445560278839468715700299⟩,⟨425729879138428950581533617077936351639,425729879138428950581533617077936351645⟩,⟨171143411413648438133776514065330413358,171220816846219061579336792904799129062⟩,⟨154810865141246891120557678937431400596,154810865141246891120557678937431400598⟩⟩
def K : DyadicBox := ⟨420609438130222893742448583010392678134,420657572445748373521288182248432996752⟩
def obs : Array DyadicBox := #[⟨9298455395934624732042744079830578234,9301749235396521013938794818144899687⟩,⟨7053483838328962994007221365254508280,7055313180477044828094895434448597419⟩,⟨3979519460359027286869865100939108028,3980293922199814397797104941899811431⟩,⟨1625605015514874919967771244058270664,1626009262272641418535564626556033237⟩,⟨470079095827741939010747711214916295,470213875320049377358794114264752899⟩,⟨94829781718111083255419800365266916,94858905935920597705936841796681890⟩,⟨13241725669038997069974033892903589,13245842717458068261775623269270806⟩,⟨1275737375660137874705513344528775,1276120820359010867892255958927234⟩,⟨84756240212138556080223026826111,84779934127393322155138029251488⟩,⟨3886915238642055022154822555111,3887893558044083372912039207032⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P105


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P106
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨71385340070493839314410925969428801970,71385340070493839314410925969428801971⟩,⟨392619370387716116229260092831858410835,392619370387716116229260092831858410841⟩,⟨157832986895861878724162557318407081155,157904372235932372563476968244376509960⟩,⟨142770680140987678628821851938857603940,142770680140987678628821851938857603942⟩⟩
def K : DyadicBox := ⟨412731230809017609656723260290837082173,412771401988748513524768663834296113626⟩
def obs : Array DyadicBox := #[⟨9457202998372116411051083035663638452,9459949068432238347006967574975325934⟩,⟨7069648386049756681530858219574246078,7071185710173431930969950847364015069⟩,⟨3897405552480342318575647524364560176,3898187921888350639728409684572084572⟩,⟨1553693353359958374874429650607929562,1554088197916476450199787430579938958⟩,⟨439891388800147942518271792870776965,440018722215738698721817954152916181⟩,⟨87315863795103697966848636814825937,87342751572476294473570753141939025⟩,⟨12056478796230252534274813621657477,12060234712790246815474925150463629⟩,⟨1153500792507285539677303694406099,1153850032969765270544672704141966⟩,⟨76361443619401818694497011203333,76383174564787554043567554365024⟩,⟨3498125927381981791918805343177,3499035509821179458958255229624⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P106


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P107
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨78338901374719084609473901300549211070,78338901374719084609473901300549211071⟩,⟨430863957560954965352106457153020660885,430863957560954965352106457153020660891⟩,⟨173207310939503896071546795775514305675,173285649840878615156156269676814854890⟩,⟨156677802749438169218947802601098422140,156677802749438169218947802601098422142⟩⟩
def K : DyadicBox := ⟨421902222962525871852663261093345512770,421951676831385735061883178860265401440⟩
def obs : Array DyadicBox := #[⟨9261392500326103580088190521545937712,9264772453093347492929012567145972877⟩,⟨7042804157322004623774384099823857492,7044680011066766919020052989830177232⟩,⟨3988755855749230495735844874988073225,3989528425508977529886447274893375543⟩,⟨1635801786770059619807789411911427024,1636206476925841161685957797084504459⟩,⟨474601933026586352658136489298176742,474737712664494097589552370059419419⟩,⟨95980974662041372083653790064697702,96010438450782152410719515023006476⟩,⟨13425228112239247660453918754113655,13429402008444840666472685497960751⟩,⟨1294749762443753294275484316395667,1295138628977201563093304715000818⟩,⟨86063518462110405882040798456924,86087520865806566490345482433248⟩,⟨3947409064336198100311440307469,3948397962801728631312899323127⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P107
