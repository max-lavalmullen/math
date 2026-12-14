import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P136
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨81912962418254655101162570240740191812,81912962418254655101162570240740191813⟩,⟨450521293300400603056394136324071054966,450521293300400603056394136324071054972⟩,⟨181109559906761042428670442802276564096,181191472869179297083771605372517304291⟩,⟨163825924836509310202325140481480383624,163825924836509310202325140481480383626⟩⟩
def K : DyadicBox := ⟨427034067220779503597070325736765737487,427088794476275691057660465215040007846⟩
def obs : Array DyadicBox := #[⟨9090846813250276632141008244296004921,9094556850673219041538042572224880440⟩,⟨6982817905617014850552314954501702108,6984872719208838451284809293507445020⟩,⟨4015681020697345611207559003377347156,4016446219985559722369244922598044207⟩,⟨1672414679297840490665939718763638239,1672818487589995995077988976123160722⟩,⟨491479954758717249459848344945874813,491619185006598372880118078604780008⟩,⟨100342413582642847354023648396451104,100373163623949052329398544826929936⟩,⟨14125510172938778929446043875491810,14129904535384736250640720941593344⟩,⟨1367551869495927577019177449899918,1367961847024484154039640716951286⟩,⟨91075018063478747085083810843046,91100214727828246961371988952018⟩,⟨4179259448650516552896941839702,4180288764693499031196839999944⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P136


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P137
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨95033868380633345899792225623779278144,95033868380633345899792225623779278145⟩,⟨522686276093483402448857240930786029792,522686276093483402448857240930786029798⟩,⟨210119882989580327784440610854175983976,210214916857960961130340403079799763257⟩,⟨190067736761266691799584451247558556288,190067736761266691799584451247558556290⟩⟩
def K : DyadicBox := ⟨448483872305683812283407276846306430618,448561238129742896576800996351822878893⟩
def obs : Array DyadicBox := #[⟨8133778716252663886021630027582543530,8138643345117525399079264070127864965⟩,⟨6533753702577132098920653674332083293,6536455177255817845083701365637473679⟩,⟨4005936486784125187930301146349467672,4006703162466234582739920304391404223⟩,⟨1772237032299652437937469741443119413,1772602144723533197805105852262784809⟩,⟨546297457054494656154536304014101600,546444263431458873680420354492310225⟩,⟨115440425860439384344064203034232905,115475757120654872019913965018312732⟩,⟨16627744190056426310183979166141413,16632996073649518421934940536898658⟩,⟨1631967438193723283991700959613191,1632460690954499954893498523644513⟩,⟨109405483361718206556852374568928,109435300292915428165311636086703⟩,⟨5028396142693388847318796870783,5029575109842641501205769243202⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P137


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P138
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨81714532391692398518560023579604327006,81714532391692398518560023579604327007⟩,⟨449429928154308191852080129687823798533,449429928154308191852080129687823798539⟩,⟨180670831118031893124536212134505167010,180752545650423585523054772158084771340⟩,⟨163429064783384797037120047159208654012,163429064783384797037120047159208654014⟩⟩
def K : DyadicBox := ⟨426741486319125527950980832758024687093,426795911416116345778212659842825928798⟩
def obs : Array DyadicBox := #[⟨9101465053316412683169679978434476183,9105156794249265957224017253224535670⟩,⟨6986920622693149946749844705224930153,6988965480879172364600164731749484220⟩,⟨4014532753547549780741843016160096717,4015298284563776447038524184674586149⟩,⟨1670484045073252611087727599851659105,1670888010257227172859954713854174592⟩,⟨490561990387993752103400460738906722,490701044725576963948884925955593035⟩,⟨100102398560386610005281497706320256,100133077710318185858718544999853183⟩,⟨14086754735150824885329219295089129,14091136730634365791057847864490917⟩,⟨1363511907742798488555866715025795,1363920697693436388550233268487179⟩,⟨90796647255573803914617712202117,90821777024000696347577740056768⟩,⟨4166381982566573223784163880209,4167409056471783620431348243463⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P138


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P139
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨95232298407195602482394772284915142950,95232298407195602482394772284915142951⟩,⟨523777641239575813653171247567033286225,523777641239575813653171247567033286231⟩,⟨210558611778309477088574841521947381062,210653844076716672691057236294232296208⟩,⟨190464596814391204964789544569830285900,190464596814391204964789544569830285902⟩⟩
def K : DyadicBox := ⟨448841439328559136126869267134822840309,448919190536543778514186715061019214853⟩
def obs : Array DyadicBox := #[⟨8116028058252739380945440111863567858,8120908723473513392409098881951497743⟩,⟨6524580313342022902118744332349569131,6527291193067590831463842672540533369⟩,⟨4004556089619921838306782489956358717,4005323529687176767876522699457478923⟩,⟨1773311038093402590752457168955576502,1773675140146447970340391638439636958⟩,⟨547026244996803501423693737879407909,547173103987183968817757549326674894⟩,⟨115654370781380620440328170465432197,115689769690221328434709702855143508⟩,⟨16664330726927634207568175023652685,16669596220825588185546977490666927⟩,⟨1635899320718037929668088504957468,1636393911498711153944510071301910⟩,⟨109680308085201684271549156442951,109710198375419226592435603055384⟩,⟨5041163299038645900716953747244,5042344574524039458546578033930⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P139
