import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P192
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨123596565244052715170273940615155973575,123596565244052715170273940615155973576⟩,⟨679781108842289933436506673383357854662,679781108842289933436506673383357854668⟩,⟨273272005754600553241475682700109857574,273395602319844605956645956640725013551⟩,⟨247193130488105430340547881230311947150,247193130488105430340547881230311947152⟩⟩
def K : DyadicBox := ⟨511676120246481626059970770034033995071,511825426969004072132403741748267137162⟩
def obs : Array DyadicBox := #[⟨5122094649560406648353983017240884435,5128338753628426566939550434023147932⟩,⟨4779045383523988173744528177787083473,4782829004375263088915125636267564212⟩,⟨3498520388303774488876346404865390839,3499712452899854025298629365161188156⟩,⟨1784952362111559016133208919952613440,1785116950558885070954869881348660353⟩,⟨611059369962966205828773950587374633,611190761357446055247823781187598860⟩,⟨139405528752461381663767373683423829,139449077196976145194981815717965917⟩,⟨21200041724108920091611355561034524,21207396300942340109444478979653534⟩,⟨2155094091420128938784848522788172,2155808021682276616422068869698388⟩,⟨147260962057663971431693569188752,147302957040303834901507503747807⟩,⟨6817033512891147633550322739604,6818586058892036020979077916856⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P192


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P193
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨135018033615860517061890761032987867131,135018033615860517061890761032987867132⟩,⟨742599184887232843840399185681433269220,742599184887232843840399185681433269226⟩,⟨298524872324667603223840472643936174226,298659890358283463740902363404969162097⟩,⟨270036067231721034123781522065975734262,270036067231721034123781522065975734264⟩⟩
def K : DyadicBox := ⟨544595256149144453724296112117844168052,544784901007016177823551488920107889804⟩
def obs : Array DyadicBox := #[⟨3915630910109234033493247577355184859,3921743628371971651811451931203455914⟩,⟨3975252256734950115163734442274487681,3979255598800190234869612136502775907⟩,⟨3164024500571013970425334916831874470,3165499757819628802050600416484866176⟩,⟨1712610668610351839223547736349557503,1712796776565561736975914171813934274⟩,⟨611422556640023353663194893261622115,611530952702003202532895164653216376⟩,⟨144087854999387048988290770225918762,144132698075167994690419190252427212⟩,⟨22482196510140243417441780738432456,22490385142815610295953166845221311⟩,⟨2328519966958157343738347455446311,2329338692554088927757047276515953⟩,⟨160959793436272910644173717513277,161007935274425984815518449432334⟩,⟨7493413684443466574714804270315,7495157234151495721091964469470⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P193


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P194
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨123098953621314012224923586597402620210,123098953621314012224923586597402620211⟩,⟨677044244917227067237079726285714411155,677044244917227067237079726285714411161⟩,⟨272171786456725281029306049966857193284,272294885410346595041530973553454595907⟩,⟨246197907242628024449847173194805240420,246197907242628024449847173194805240422⟩⟩
def K : DyadicBox := ⟨510351922180129771705959332566023059741,510499645608351604931412061948861613782⟩
def obs : Array DyadicBox := #[⟨5176668294480078068403719229793434050,5182908493027940274305032745732466387⟩,⟨4813905791802417584612442936631037200,4817676626961416118668874659545115093⟩,⟨3511787275577644091822654914445091538,3512967867531925456503485557413535473⟩,⟨1787163773565350874650787190980087976,1787329236721742818295805860846361904⟩,⟨610699690863278705875656239711029376,610831827195267265073996416952158789⟩,⟨139130045182808921152438621236378554,139173498820296576625467911424870041⟩,⟨21135731812463785436042118633215651,21143048868417619152203724136937106⟩,⟨2146965859487288279247406080909995,2147675436449610536074837207878726⟩,⟨146640974360407574398211026925198,146682721750308693101333589350593⟩,⟨6786960022649132020903424603781,6788504972593596952150598451053⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P194


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P195
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨135515645238599220007241115050741220496,135515645238599220007241115050741220497⟩,⟨745336048812295710039826132779076712728,745336048812295710039826132779076712734⟩,⟨299625091622542875436010105377188838516,299760607267781474656017346492239579740⟩,⟨271031290477198440014482230101482440992,271031290477198440014482230101482440994⟩⟩
def K : DyadicBox := ⟨546145041402171593932788927258541636456,546336630630391301111902189006426028121⟩
def obs : Array DyadicBox := #[⟨3865748829953931687945607162105232816,3871846387910228411049199953650917548⟩,⟨3940480496693523740784403968747222170,3944490039576548406239938946316351456⟩,⟨3148322209085743332786095198375385418,3149810497699582618292385323438635701⟩,⟨1708573050164309433210425592441989711,1708762358614743338419126089105924781⟩,⟨611099763138777138907077338063578622,611206886521537126892114449605177719⟩,⟨144218408393939034851062393801764928,144263263148389675536422522937163348⟩,⟨22529065596816454384374057628847244,22537288693503650454150259102408585⟩,⟨2335452978389897885661613993232331,2336276471071872134039864301699324⟩,⟨161531273108933986480558148307110,161579704650882545499890695899858⟩,⟨7522228253903452192929505738094,7523980944037630549291154566453⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P195
