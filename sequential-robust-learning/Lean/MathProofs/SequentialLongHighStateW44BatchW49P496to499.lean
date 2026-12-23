import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P496
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨326916266601330348794792287591613304060,326916266601330348794792287591613304061⟩,⟨1798039466307316918371357581753873172330,1798039466307316918371357581753873172336⟩,⟨722811865455541401185285747865057015276,723138781722142731534080540152648628584⟩,⟨653832533202660697589584575183226608120,653832533202660697589584575183226608122⟩⟩
def K : DyadicBox := ⟨3537731743097087682942830609188625610132,3544960262068548674913004752758113923553⟩
def obs : Array DyadicBox := #[⟨13587739095829999405316090116169,13772837778279934521832260810865⟩,⟨105191729548996373917574708994962,106493546624702337880793287361491⟩,⟨615296165834638934164277532746799,622171893637268115704173467456123⟩,⟨2465295691603230440995166233778085,2489592987521349221152502431751638⟩,⟨6354868635943444698695494119993552,6407136640300684046328386562278152⟩,⟨8982639573847719936607159864470756,9036855965501524286666523157997787⟩,⟨5388454590126356221602733192449798,5407183371466647200761706913505193⟩,⟨1177018838544778147448796823651598,1178656531407795417049384284482199⟩,⟨108980988422870600222833508877709,109015424125606780687972928645052⟩,⟨5882456725606733638525085414244,5883893049148303085781087700428⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P496


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P497
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨340037172563709039593421942974652390393,340037172563709039593421942974652390394⟩,⟨1870204449100399717763820686360588147161,1870204449100399717763820686360588147167⟩,⟨751822188538360686541055915916956435158,752162225710924395580649337859931087552⟩,⟨680074345127418079186843885949304780786,680074345127418079186843885949304780788⟩⟩
def K : DyadicBox := ⟨4255497744982696576828355564919154692375,4264905604607864412340295856550673693139⟩
def obs : Array DyadicBox := #[⟨3463213307304048415450385108252,3514345044846224762735930210560⟩,⟨29891680418142647500685637320574,30294687600287236536017637587781⟩,⟨194200117830676030447920558826338,196580507003299722329660540040417⟩,⟨873391113775156356930865474310094,882956115498607053973714945449853⟩,⟨2604426638878236698371178457499417,2628912017164156718172354157665588⟩,⟨4534859134057461420172567814729141,4567984459922427278857021550982770⟩,⟨3564282663454443002070840196482738,3580675388393436398265826029932742⟩,⟨992984462452601118858153914417786,995023658624963943614625752093876⟩,⟨103725402180835898450149197708859,103785589035375082767397182639634⟩,⟨5616303332830613401899670474919,5616813006497365639184925175515⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P497


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P498
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨326717836574768092212189740930477439254,326717836574768092212189740930477439255⟩,⟨1796948101161224507167043575117625915897,1796948101161224507167043575117625915903⟩,⟨722373136666812251881151517197285618190,722699854503387019973363706938216095633⟩,⟨653435673149536184424379481860954878508,653435673149536184424379481860954878510⟩⟩
def K : DyadicBox := ⟨3528059188063399660403431033682388326414,3535259186119327180406414350162006100402⟩
def obs : Array DyadicBox := #[⟨13865336003268510542899571163555,14053981622028438387710448621152⟩,⟨107163069018970642433207878430941,108487522858815476168011500180935⟩,⟨625819406445182773798007238577599,632802630435337147395648224630904⟩,⟨2502941963633878215320579793961420,2527569081415025504380502319676444⟩,⟨6436921978444519376201144216626653,6489750549754806917297056536807362⟩,⟨9068618347112163389711765284191008,9123184303364525199909353059359713⟩,⟨5418057513378055153470206640522740,5436804839702414067138004671401757⟩,⟨1179532111563597108746108394733831,1181163235703899704266915738288212⟩,⟨109055604524053632370254669926606,109089704980008907258302643410453⟩,⟨5887662608256632517607699155599,5889117837492820525675829674233⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P498


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P499
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨340235602590271296176024489635788255198,340235602590271296176024489635788255199⟩,⟨1871295814246492128968134692996835403589,1871295814246492128968134692996835403595⟩,⟨752260917327089835845190146584727832242,752601152929680107141366171074363620501⟩,⟨680471205180542592352048979271576510396,680471205180542592352048979271576510398⟩⟩
def K : DyadicBox := ⟨4267640810541398095164954294089872178030,4277086542211584152196353122023113054669⟩
def obs : Array DyadicBox := #[⟨3390833466858387333140397382313,3440956304083242164446081855420⟩,⟨29314818937555285496968204691430,29710548693408971604623837430188⟩,⟨190751541538679568084205737604168,193092831756190834122854314117687⟩,⟨859339031730354766598861441929604,868764487823676299595199246067761⟩,⟨2567877804695998932028992734231874,2592065291006634920077155002822476⟩,⟨4484617286769613896488754668547852,4517463478089448534813838376783371⟩,⟨3539230307450889314397162533314570,3555572745749631915359082151035562⟩,⟨989947190988886157875673666681902,991991644094789512013941586158018⟩,⟨103637287092135083039794662763211,103697906514052683766903579991351⟩,⟨5613282144216800464548155218620,5613788122804685820744918436936⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P499
