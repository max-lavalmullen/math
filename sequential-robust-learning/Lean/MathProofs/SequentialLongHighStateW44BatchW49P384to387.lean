import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P384
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨262876934350315017903095767963052511157,262876934350315017903095767963052511158⟩,⟨1445823138926732598467026723796788811363,1445823138926732598467026723796788811369⟩,⟨581220901848546504583744742966309102167,581483778782896819601647838734272154682⟩,⟨525753868700630035806191535926105022314,525753868700630035806191535926105022316⟩⟩
def K : DyadicBox := ⟨1593922409313251881827158701670824523736,1596027480654580687546773268354524300148⟩
def obs : Array DyadicBox := #[⟨4569907881737252145934734092953238,4609445623799922347767951908734127⟩,⟨19926600283589093278183994912402867,20075663688309083460815937699825933⟩,⟨64714842814768938088901720898319235,65118921512421411334139473835936209⟩,⟨126857782701049996913915959426163389,127461167022283436519223023928622681⟩,⟨130184638476455655347354582301871872,130585173644785272564655371230098088⟩,⟨62121748160262433846501514065097530,62217788412868903414855728007858076⟩,⟨14061074591583243291072093179445231,14068090211838800425598053811461298⟩,⟨1788965144776503791231251467226424,1789202838021034741359535891704867⟩,⟨153964433712463665830093657512925,154051920918384374006805162472411⟩,⟨9444611931759839790943433298788,9451942080408702232801051775746⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P384


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P385
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨267963558046348985099768619630505898713,267963558046348985099768619630505898714⟩,⟨1473799569254919418048727407967782442921,1473799569254919418048727407967782442927⟩,⟨592467426840477606055588418003048542054,592735390398523955040688186622679047956⟩,⟨535927116092697970199537239261011797426,535927116092697970199537239261011797428⟩⟩
def K : DyadicBox := ⟨1687412428872927079006752971025712822328,1689728109143406648731664649932372093255⟩
def obs : Array DyadicBox := #[⟨3036610128274548813840650215544224,3063981767582351077187209114437306⟩,⟨13921189947994970772615926250360774,14030390440644646640107410573748477⟩,⟨47721463779513480748833375327566706,48037215790192128169701168652115054⟩,⟨100063427596762225617167224775773672,100576807270445588545862367376493511⟩,⟨111164556432001165161966473866987435,111543217328512324500425715861303385⟩,⟨57095229963329560793115567233972558,57196420104723209864015163257780749⟩,⟨13509729315015749143147829543669099,13518117494726485776435144085162374⟩,⟨1734942800030346236690851383503066,1735136528588031787893415909700348⟩,⟨148166935310532052265642992268165,148244806604070030470821687361108⟩,⟨9125365823042062901229004656128,9132601521408054941740806744564⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P385


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P386
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨261943465546219378853900706131219000385,261943465546219378853900706131219000386⟩,⟨1440689060504206583696453883721704502117,1440689060504206583696453883721704502123⟩,⟨579157002322691046645974461256125209851,579418945788237266024828361962256428855⟩,⟨523886931092438757707801412262438000770,523886931092438757707801412262438000772⟩⟩
def K : DyadicBox := ⟨1577523966017061023249483647051236046809,1579592600458002214926646366940711725197⟩
def obs : Array DyadicBox := #[⟨4920750917963319469601808534516471,4962999710150193120020626253058179⟩,⟨21257352893270757930264314438217207,21414961676798743131099963117627447⟩,⟨68343747935509145982890642085496088,68765845323145232833413356978483947⟩,⟨132305871763297069542536363317612417,132926232265190526884412493382770747⟩,⟨133827202178662004067084453136114658,134231130910752168211309415635923724⟩,⟨63034864879330400292314598527501993,63129842519411444021654807491447832⟩,⟨14161241153423770691745336095108081,14168007580751594458307482753459540⟩,⟨1799320964779705931331042990732835,1799575522824455972480853455960399⟩,⟨155053609203753186951956804751651,155142777515180244048196559087895⟩,⟨9500478429059774985280151049813,9507814277449694745750187298157⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P386


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P387
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨268897026850444624148963681462339409485,268897026850444624148963681462339409486⟩,⟨1478933647677445432819300248042866752167,1478933647677445432819300248042866752173⟩,⟨594531326366333063993358699713232434371,594800223393183508617507663394694773784⟩,⟨537794053700889248297927362924678818970,537794053700889248297927362924678818972⟩⟩
def K : DyadicBox := ⟨1705357712221650872034006834305390432704,1707714364184550424249217989699308008528⟩
def obs : Array DyadicBox := #[⟨2814241259444700354863221802320244,2839797046234672303990124423386966⟩,⟨13019364805133799850439344538530495,13122365249351949661651528625112589⟩,⟨45067094911236205017156751252695902,45368385628495866085676237290243045⟩,⟨95657204033842918331542460612399279,96154645440260575526188403428363229⟩,⟨107835670142341839612407626563247944,108209738708196211433285615568060605⟩,⟨56165091676955606150966654419480595,56267097286940816886506961521617356⟩,⟨13407174166182773176898931704594364,13415816692352573355397301307648524⟩,⟨1725458270677250539151659005035124,1725649202280709370583866540385817⟩,⟨147133560577518324796695002784990,147209598123718249317745373068027⟩,⟨9064417689237668604974706998513,9071624181248042482832503358040⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P387
