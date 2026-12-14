import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P316
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨204414614509792501947977428916176747936,204414614509792501947977428916176747937⟩,⟨1124280379803858760713875859038972113648,1124280379803858760713875859038972113654⟩,⟨451960712681151221806978095333666789686,452165127295661014308926072762582966437⟩,⟨408829229019585003895954857832353495872,408829229019585003895954857832353495874⟩⟩
def K : DyadicBox := ⟨895405117123901446819794138565332122388,896119983411724706333001400277638243503⟩
def obs : Array DyadicBox := #[⟨240928121008479557898585166718433455,242092801187478565634287589317878612⟩,⟨537494374245688710165822223637909460,539466201593246082676963803842766087⟩,⟨861670571539684801201039060546445881,863854606274266432941389241312040887⟩,⟨783045776588897306636319389145416363,784208289781514528013286393928200342⟩,⟨391864128662414894172656616140054028,392117360281429707392697309194649437⟩,⟨113681184307989567633091707343458545,113695277038436874093808525672112590⟩,⟨20841013418134209757640226041735690,20847476647547140439402629790893730⟩,⟨2540889723257354321308877281148653,2542195010070972415840406714005615⟩,⟨203981758410922821222278526303246,204089057777770903450188499722818⟩,⟨10540172528575936954975556234989,10544437906782710769774915835521⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P316


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P317
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨217535520472171192746607084299215834268,217535520472171192746607084299215834269⟩,⟨1196445362596941560106338963645687088474,1196445362596941560106338963645687088480⟩,⟨480971035763970507162748263385566209566,481188571284442678355494870469865425404⟩,⟨435071040944342385493214168598431668536,435071040944342385493214168598431668538⟩⟩
def K : DyadicBox := ⟨1006408877083763500664382456315166361329,1007318872376326085842696244170756233808⟩
def obs : Array DyadicBox := #[⟨111996975044828694227789744104267254,112627849961073049355752242252447594⟩,⟨294652347790397476589729653358487863,295961558339094999213520768405164970⟩,⟨556861467554596989413951872064864147,558663581764856439504480043836010096⟩,⟨591284895881581540207935187176349296,592484222820065321204834364726201130⟩,⟨332860070449031738749009902926622241,333192103945563204623422041109205285⟩,⟨102687539379303886191873567723342271,102715509231857663636719628230333505⟩,⟨19239533935924861504797477801061664,19243525584507749380920023112566481⟩,⟨2393093667803851323052725529366149,2394296126323313370399480309059100⟩,⟨199373884762475494484458524813251,199490825062009676266053050566515⟩,⟨10717149159348017562654771828734,10722270974312295505158558807046⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P317


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P318
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨204216184483230245365374882255040883130,204216184483230245365374882255040883131⟩,⟨1123189014657766349509561852402724857215,1123189014657766349509561852402724857221⟩,⟨451521983892422072502843864665895392600,451726200076905302748209239548150433486⟩,⟨408432368966460490730749764510081766260,408432368966460490730749764510081766262⟩⟩
def K : DyadicBox := ⟨893873835613838997098530162807005827150,894586093989185392605507999382780592053⟩
def obs : Array DyadicBox := #[⟨243593580774610374276957730750512731,244768279763768707351569353549721676⟩,⟨542066341736444961604171749593563206,544048878200465972294958721526241731⟩,⟨866867282591918604247770642419002289,869055949766642895357004953338268167⟩,⟨786032151802406695701054740928522357,787193303442521454804938691113682761⟩,⟨392740325104592893031359852982275071,392992297697865003548925829140756233⟩,⟨113845807597968789373434259001672178,113859772541668643431076497521851124⟩,⟨20864328100808921674434524203384200,20870824087412773719303135556201521⟩,⟨2542757062619689994420337834300317,2544063092129029006439079369203389⟩,⟨204012585455368284092603792855802,204119708182005913820050974424235⟩,⟨10536015061728295270278352511087,10540268358990965084338287066287⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P318


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P319
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨217733950498733449329209630960351699074,217733950498733449329209630960351699075⟩,⟨1197536727743033971310652970281934344907,1197536727743033971310652970281934344913⟩,⟨481409764552699656466882494053337606652,481627498503198389916211703684297958355⟩,⟨435467900997466898658419261920703398148,435467900997466898658419261920703398150⟩⟩
def K : DyadicBox := ⟨1008245434961433589870848411186095591484,1009158755558102503432084133414994200909⟩
def obs : Array DyadicBox := #[⟨110643253867426833556323017829820945,111267872429940384297425100927326182⟩,⟨291803411200186078166339455882277766,293103523452738320273584672731292115⟩,⟨552860424471939464453958190190961749,554655859239213501966415098633115162⟩,⟨588499838335266697624986993820209055,589698867688619447178183299259688303⟩,⟨331953177588312234346319248257052274,332286307123125880938447222167657912⟩,⟨102520222898925430328598743097066227,102548466372633969138080546964827290⟩,⟨19214905459025194794507210395243583,19218855732668196031147830276049551⟩,⟨2390548844304253455699344172540740,2391748922754257836260490654876986⟩,⟨199265422065225082380032265602808,199382467991733439447788943156671⟩,⟨10718219678900053230063825944976,10723355144483609082572964304971⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P319
