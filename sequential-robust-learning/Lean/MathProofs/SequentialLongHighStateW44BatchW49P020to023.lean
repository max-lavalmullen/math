import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P020
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨19896129500385673980370452425097089557,19896129500385673980370452425097089558⟩,⟨109428712252121206892037488338033992563,109428712252121206892037488338033992569⟩,⟨43990342325352725170599070311889665010,44010238454853110844579440764314762103⟩,⟨39792259000771347960740904850194179114,39792259000771347960740904850194179116⟩⟩
def K : DyadicBox := ⟨373748781859652108420860255340556235150,373751607563745748843539220655502904769⟩
def obs : Array DyadicBox := #[⟨4317235250564101970387522547496204511,4317328228692443696430167645676290892⟩,⟨3052643521593197174773778273300936302,3052792278639553016031016681331104574⟩,⟨1525964751003665870017770750862566256,1526087483033083581924283002704298616⟩,⟨539090456423931639317407868787014886,539150281911588777883123156598314714⟩,⟨134527602915011397687813159423602025,134546432168231471597312092147877038⟩,⟨23698581506796826695996011143984348,23702540464545638589031392382079777⟩,⟨2944963166988735191373607832659128,2945528478569182427999197098700784⟩,⟨257952038735293719227658582432222,258007360465264256065504198855805⟩,⟨15912442105843991080876365971321,15916172488963069626817575067524⟩,⟨690723669735941503445171322965,690897583980525081909563389769⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P020


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P021
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨20937754530126941635234500466715095817,20937754530126941635234500466715095818⟩,⟨115157649915698178993789752566933026993,115157649915698178993789752566933026999⟩,⟨46293375266110667955503480531907076851,46314313020640794897138715032373791950⟩,⟨41875509060253883270469000933430191634,41875509060253883270469000933430191636⟩⟩
def K : DyadicBox := ⟨374084500505360388426399772448406878514,374087632635476461809953097419189628443⟩
def obs : Array DyadicBox := #[⟨4523882074594356177695227871132662383,4523987437741137104151093458049676548⟩,⟨3199771811070587824151659499950707868,3199935814123618349984586376358962531⟩,⟨1600505967911989659713611649767038076,1600641219242027857263125322035559310⟩,⟨565936484624585349983683393187329879,566002369186488587342204732629817747⟩,⟨141390673421650143933636720159439119,141411391468179196638918934814518838⟩,⟨24941844819681447188614677955635488,24946196123577101810072006511314869⟩,⟨3104257507544938136511402536977883,3104878024992755091176207680250314⟩,⟨272359957386156654951127262429980,272420588359546024812827684347755⟩,⟨16830693806511502058576424013400,16834775032492664611379100741626⟩,⟨731888960839852045047233793462,732078857563246302115438084516⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P021


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P022
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨18866711843704717006791084912618098718,18866711843704717006791084912618098719⟩,⟨103766915140375943537350967019399542949,103766915140375943537350967019399542955⟩,⟨41714299886431129302015088741798616265,41733166598274834019021879826711234367⟩,⟨37733423687409434013582169825236197436,37733423687409434013582169825236197438⟩⟩
def K : DyadicBox := ⟨373434099275445078622890065484791301119,373436638002062301028686540451596647700⟩
def obs : Array DyadicBox := #[⟨4110293318840706171379423442675692551,4110375248130524939977037556432993664⟩,⟨2905466498787099485005513826384763845,2905600820741049934999053102418437140⟩,⟨1451555384290876583717059426950017506,1451666253294827057628565033975135545⟩,⟨512370808497433559046467055925163093,512424885510025881986970530589658294⟩,⟨127721280415695543035599269130624157,127738314751340995200847897735158144⟩,⟨22470505419959765202874248645383482,22474090757197710110454296363881325⟩,⟨2788268459585242566745398108084006,2788781067437551707425426124708551⟩,⟨243837737315178165650426949904598,243887975294750116650668672342506⟩,⟨15016439094466933910228645946166,15019832369780098662966013889149⟩,⟨650700674948144810001964670572,650859171345306436445121336870⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P022


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P023
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨21967172186807898608813867979194086655,21967172186807898608813867979194086656⟩,⟨120819447027443442348476273885567476602,120819447027443442348476273885567476608⟩,⟨48569417705032263824087462101998125594,48591384877219071722696275969977319684⟩,⟨43934344373615797217627735958388173310,43934344373615797217627735958388173312⟩⟩
def K : DyadicBox := ⟨374433431508514041925386751520892132541,374436882413346250413182567869174168949⟩
def obs : Array DyadicBox := #[⟨4725265020218860538757713724054866053,4725383605470714758017889376962013933⟩,⟨3343322763760937390166315056679699253,3343502444030090495741221729703431099⟩,⟨1673399938219040132194560837788299410,1673548052316334559862063252500170321⟩,⟨592272308405073455776043317337754852,592344410516186244605390954150894639⟩,⟨148148951538970791455135544339317337,148171604531222511283321114568052028⟩,⟨26171248849279364152196438825627105,26176001234273201092083820739290198⟩,⟨3262454612571195093750209328865166,3263131419396039531412134669645357⟩,⟨286728854424905700837069828944378,286794882289575005724550519869195⟩,⟨17750062711481326938266135052323,17754499302670795898567952613995⟩,⟨773250114798503371059296923031,773456133834177203464813399979⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P023
