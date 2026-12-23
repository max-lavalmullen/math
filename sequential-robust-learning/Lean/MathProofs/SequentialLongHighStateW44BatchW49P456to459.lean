import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P456
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨299693677247655271717722318997071847144,299693677247655271717722318997071847145⟩,⟨1648315224862103994447472754483895159292,1648315224862103994447472754483895159298⟩,⟨662622720394565805767884047302525854035,662922414071813461039601769621522925886⟩,⟨599387354495310543435444637994143694288,599387354495310543435444637994143694290⟩⟩
def K : DyadicBox := ⟨2468001779953080569939563494893741962016,2472239002057285456596778850430401832535⟩
def obs : Array DyadicBox := #[⟨192062180225153645301631775466581,194250501091185470329481943320627⟩,⟨1178762032307283733313722844269181,1190788785175606470283077972941487⟩,⟨5480066179748993382907948403041663,5529478883432783084980219741429150⟩,⟨16791048420137803627528553853148075,16919019553854068747500514606022210⟩,⟨30324085731843810812569536837449855,30501096105123936115030187086076739⟩,⟨26566379955894901030071160974476451,26664778742933987637349719218002112⟩,⟨9529521792783003542782825767118106,9546207604293855593872715389675335⟩,⟨1456342339216948082657971902877656,1457107530865106473722158031330133⟩,⟨121030181040003972252528252985713,121045641603601659019599607583589⟩,⟨7020080828020746420370394146792,7024589618447059404130551536248⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P456


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P457
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨312814583210033962516351974380110933476,312814583210033962516351974380110933477⟩,⟨1720480207655186793839935859090610134118,1720480207655186793839935859090610134124⟩,⟨691633043477385091123654215354425273915,691945858060595125086170567328805384852⟩,⟨625629166420067925032703948760221866952,625629166420067925032703948760221866954⟩⟩
def K : DyadicBox := ⟨2924299952651305503601278875741305094716,2929770236216968420235694223022358299633⟩
def obs : Array DyadicBox := #[⟨55310830292878444294065209695176,55999174061936091702244439085213⟩,⟨380192559605710784298638386816405,384462358529557545567559017932926⟩,⟨1979456326520714266419483549673615,1999337577841960603555078530911789⟩,⟨6941672284675163039744088866542631,7002010465152813305052530799220313⟩,⟨15019721762498843006981383007830019,15124429563964149286850920089503601⟩,⟨16646421544269674742403924215094113,16725705984685022687863984731583266⟩,⟨7553580066118218140878637693540323,7572312417224982885715981110919917⟩,⟨1336219517099523882964470867045342,1337389535721545413851064240502062⟩,⟨114499500860128135713380782702164,114515165403991742338870523724701⟩,⟨6361318190888046380497113005695,6364248021126387651022338521310⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P457


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P458
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨299495247221093015135119772335935982338,299495247221093015135119772335935982339⟩,⟨1647223859716011583243158747847647902859,1647223859716011583243158747847647902865⟩,⟨662183991605836656463749816634754456949,662483486853057749478884936407090392935⟩,⟨598990494442186030270239544671871964676,598990494442186030270239544671871964678⟩⟩
def K : DyadicBox := ⟨2461815346397551223743635437536186664668,2466036347353947325341502920141479425407⟩
def obs : Array DyadicBox := #[⟨195622743584888963474514300242759,197848585009072428638149670890135⟩,⟨1198529161369409767721488957411994,1210739276698158462758022097499108⟩,⟨5562174107646500762721852353776069,5612241682999780573435553712287960⟩,⟨17006288022673795346528872412237448,17135625997613730792123783186155554⟩,⟨30625199622416395144863353261591465,30803454337188338637547885067643470⟩,⟨26734742391515942010926667799782568,26833365778655265492953639043262194⟩,⟨9558201071038488617102819429160467,9574844851244478004657001182891942⟩,⟨1458028811458878086650587203886411,1458788199562363294714985004723367⟩,⟨121146114773055904439956706385462,121161826853056277419697326908158⟩,⟨7031558283423627018171697094258,7036091121866340455512526569938⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P458


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P459
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨313013013236596219098954521041246798282,313013013236596219098954521041246798283⟩,⟨1721571572801279205044249865726857390551,1721571572801279205044249865726857390557⟩,⟨692071772266114240427788446022196671001,692384785279350836646887400543237917803⟩,⟨626026026473192438197909042082493596564,626026026473192438197909042082493596566⟩⟩
def K : DyadicBox := ⟨2931975722915605253908083093858758360706,2937467331958133621239853671300601831249⟩
def obs : Array DyadicBox := #[⟨54254574251921496553787605352099,54930652942073087578198367179180⟩,⟨373563439542096271198224568892064,377764695952809414276666411325490⟩,⟨1948196118836340594118659132263784,1967793995851217450069808454248889⟩,⟨6845407889017467920238390687239417,6905020805668747468420678150821655⟩,⟨14850045485532625063000525617030108,14953829697404891827303933656323617⟩,⟨16516376618874758966492910709195981,16595323021559460474215660168037288⟩,⟨7522881730382287189589381617979101,7541631653127751114710864836661159⟩,⟨1334230072142643325416649315414311,1335406518403698139052493171184327⟩,⟨114414759566509101528594751020168,114430591792380226788206045184754⟩,⟨6352949438671621168404076016561,6355856316587896132711780216284⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P459
