import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P140
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨101563897561410905211580358208721460306,101563897561410905211580358208721460307⟩,⟨558601436587759978663691970147968031683,558601436587759978663691970147968031689⟩,⟨224557777508279511422804171999483148736,224659341405840922328015752357691870200⟩,⟨203127795122821810423160716417442920612,203127795122821810423160716417442920614⟩⟩
def K : DyadicBox := ⟨460803767540415009780054156331167430896,460894559120271992566025295123845771972⟩
def obs : Array DyadicBox := #[⟨7511877507379255936862386756874779307,7517234460086013863363967949959763624⟩,⟨6201813089613542455652331612324803052,6204813979583284848829535457756528855⟩,⟨3942766657136905195092882960168546583,3943570990757861624269615132309196601⟩,⟨1800467451277133342002085306745981384,1800792837370647813550916904872114123⟩,⟨568460339384900056978555594045386899,568607856202381806583612317879185625⟩,⟨122194871375327262018634929120363639,122232391270085315188865435276056131⟩,⟨17804478848428860337413145651617135,17810188497888503388646510999049426⟩,⟨1759756239932500370079636705223586,1760294874949797609758013029587079⟩,⟨118386956680109307712219418381447,118419254261581930113239013269612⟩,⟨5446648095026510092653017812732,5447904327858901677659541174789⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P140


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P141
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨102605522591152172866444406250339466566,102605522591152172866444406250339466567⟩,⟨564330374251336950765444234376867066113,564330374251336950765444234376867066119⟩,⟨226860810449037454207708582219500560577,226963415971628606380575026625750900047⟩,⟨205211045182304345732888812500678933132,205211045182304345732888812500678933134⟩⟩
def K : DyadicBox := ⟨462877066402600396454233514862823912700,462970146933936723851506932693741062995⟩
def obs : Array DyadicBox := #[⟨7406440535536229400159033133873379561,7411868381400735665944649988933937364⟩,⟨6143651541744751009690201278451838587,6146697992569242130797990966759938724⟩,⟨3929424734253842639527689746779231009,3930238114647265557139327903494864463⟩,⟨1803596997638781067158844890674363965,1803914829632075539729426149604689206⟩,⟨571631332011162958738605244096209005,571778760529936266570934829924735704⟩,⟨123213446468508044028105568763145964,123251306572139568072613487934003911⟩,⟨17986446874542732801920266434094033,17992231337088180757469423806738575⟩,⟨1779796343308398959902784154215988,1780342481585116406531595552450431⟩,⟨119806046202780605505056931697729,119838753095781582651742348185071⟩,⟨5512959583721911977057468402502,5514228436665603326211987237759⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P141


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P142
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨100534479904729948238000990696242469468,100534479904729948238000990696242469469⟩,⟨552939639476014715309005448829333582074,552939639476014715309005448829333582080⟩,⟨222281735069357915554220190429392099993,222382269549262645502458191420088342466⟩,⟨201068959809459896476001981392484938936,201068959809459896476001981392484938938⟩⟩
def K : DyadicBox := ⟨458784537562661007854148131916716348758,458873108005310341669066750233903864541⟩
def obs : Array DyadicBox := #[⟨7614586902876118249409979008456814989,7619871554217197417708904191506774748⟩,⟨6257988722853754994671376578301103899,6260943937482929848014322480992475483⟩,⟨3955094063383027628529688326548552494,3955890147472691571452351955629639480⟩,⟨1797000261862744554412069264024365290,1797332788373158914197832732068481095⟩,⟨565224692420022872440990659392203884,565372240444864356272194385667102246⟩,⟨121171476099127075978024839952480239,121208656968714013121788957308847506⟩,⟨17622985666234801939011340858047462,17628621842304113924449981998958157⟩,⟨1739850444223650790331489411743704,1740381736603888365307202726727786⟩,⟨116980506286157441475123417860652,117012403225285288602768306345831⟩,⟨5380995780284876159454027289184,5382239630402979277639465805457⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P142


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P143
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨103634940247833129840023773762818457405,103634940247833129840023773762818457406⟩,⟨569992171363082214120130755695501515727,569992171363082214120130755695501515733⟩,⟨229136852887959050076292563789591609322,229240487828206883206132587563354427783⟩,⟨207269880495666259680047547525636914810,207269880495666259680047547525636914812⟩⟩
def K : DyadicBox := ⟨464956156375149145339282694019565839863,465051540698284940823055817143139173234⟩
def obs : Array DyadicBox := #[⟨7300855067838712881049586503820628268,7306350643421768898462663204496953399⟩,⟨6084925938365484739180467324669859363,6088016738924890251490021942092805669⟩,⟨3915394769406781498381299090234760002,3916218692223984614411541554558885013⟩,⟨1806314199348918600977395644813076862,1806624242990343754668754072541130801⟩,⟨574661553114673132539915674439630558,574808837286143325615927135923095568⟩,⟨124202858258578952362477751049807468,124241051517187000362097396396112572⟩,⟨18164564890806354972582897709442811,18170423736821347673627537192841307⟩,⟨1799496806619122440028340771715370,1800050433561824724384395897484768⟩,⟨121204335774214079885110559345236,121237451166739031081754977038677⟩,⟨5578371479777421399274401717814,5579652900102510428717601012197⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P143
