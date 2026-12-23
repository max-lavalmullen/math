import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P244
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨167597871612452248133350877882157411950,167597871612452248133350877882157411951⟩,⟨921788293868487364733429828351865765725,921788293868487364733429828351865765731⟩,⟨370558894135131920622838790997450037821,370726492006744372870972141875332195236⟩,⟨335195743224904496266701755764314823900,335195743224904496266701755764314823902⟩⟩
def K : DyadicBox := ⟨670591856662905900664701155663815358965,670951705269391036904034455052550908541⟩
def obs : Array DyadicBox := #[⟨1371448377803542004938201472058198620,1375369046301384768837264533071610570⟩,⟨1927877144283687809203963991496541584,1931605554645350094584433040913212207⟩,⟨2038423957537978914424116378272889370,2040692761096708883796474353654628755⟩,⟨1335152811902537701517910364597140375,1335807216800489114655436347829363704⟩,⟨540418043468583314821312201248637816,540470281391688657317168630590894860⟩,⟨139878533577324001266088796345164826,139912813382641314820512041281392550⟩,⟨23714625915808716644765802516990596,23724159196023345192192804543848801⟩,⟨2639467804384932155907177185814787,2640612319535381509082165692744775⟩,⟨192241275756113377349127040811042,192313093488902164880542245956447⟩,⟨9224755581344979470828869876830,9227308509789460303369507072319⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P244


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P245
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨172684495308486215330023729549610799505,172684495308486215330023729549610799506⟩,⟨949764724196674184315130512522859397277,949764724196674184315130512522859397283⟩,⟨381805419127063022094682466034189477705,381978103622371508310012489763739088508⟩,⟨345368990616972430660047459099221599010,345368990616972430660047459099221599012⟩⟩
def K : DyadicBox := ⟨695546656042396534724959253597331252106,695942901858190892098589821711025660805⟩
def obs : Array DyadicBox := #[⟨1118123556318914332693526455646209031,1121593062447193838723021988835837199⟩,⟨1669660936708486135873372351228388529,1673216203648389503182946760342340827⟩,⟨1858832180482010322080478763747409768,1861177536472283722047467410165929814⟩,⟨1262252551785065888573538610252894137,1262994820048543850669812858054849922⟩,⟨522428491850342800737438913358283076,522495603209613679243655600967123308⟩,⟨137167112172153528756517263420789484,137197356229285062653718873228698441⟩,⟨23555600139466066158499907990743704,23565068722810982678057923859784109⟩,⟨2656754661606708651589199138050157,2657945544190566460061829552905254⟩,⟨195682850625383587238587902920198,195759270730350716073904305687021⟩,⟨9458179838675260218519390426073,9460909461685482439367053565747⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P245


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P246
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨166664402808356609084155816050323901178,166664402808356609084155816050323901179⟩,⟨916654215445961349962856988276781456479,916654215445961349962856988276781456485⟩,⟨368494994609276462685068509287266145504,368661659012084819294152665103316469409⟩,⟨333328805616713218168311632100647802356,333328805616713218168311632100647802358⟩⟩
def K : DyadicBox := ⟨666189506447199665321410721881146977523,666543020551920071280316086807605701803⟩
def obs : Array DyadicBox := #[⟨1422069637062705278156245312369039639,1426072926074228123664899462406206666⟩,⟨1977431746932008039077880921512852275,1981188240598662320382194470467158007⟩,⟨2071599279006945312555666811417349059,2073851689513279995135815554616691380⟩,⟨1348275981371295317611313809796063158,1348914157661538169979724232665494330⟩,⟨543577192269090329733184055643956922,543627483465650786141557622814229047⟩,⟨140326756856365279257198846724692352,140361704739757504371306842083387167⟩,⟨23733648413453018207033401941872058,23743182774120147375354242253621865⟩,⟨2635262693661029466414791310785641,2636398322354804946663833867117878⟩,⟨191558467818513717900017595708325,191629466165530453124809488873586⟩,⟨9180581377117027722708911344403,9183103662540025461106116202075⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P246


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P247
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨173617964112581854379218791381444310277,173617964112581854379218791381444310278⟩,⟨954898802619200199085703352597943706523,954898802619200199085703352597943706529⟩,⟨383869318652918480032452747744373370022,384042936617031061886831966535754814336⟩,⟨347235928225163708758437582762888620554,347235928225163708758437582762888620556⟩⟩
def K : DyadicBox := ⟨700309132646479495896838117079527553554,700712417749854026421445855482615432824⟩
def obs : Array DyadicBox := #[⟨1075663087013971178230872687905459742,1079050252363673313166515049414238895⟩,⟨1624493820619014063570266562940385282,1628013758886956390200061094052784334⟩,⟨1826162261162447139188198202564124528,1828519125400219620096646488549169374⟩,⟨1248647444001544122395647370623343297,1249405644948337361173372043822488481⟩,⟨518997527352652977217526694254912767,519067991228875267987272263083305669⟩,⟨136623376212837424654888191347663407,136652808190545762670146368610150850⟩,⟨23516458165005440807300415649273462,23525903554641922519998003247940317⟩,⟨2658874969717887957339305392490025,2660073909342352274677443662204235⟩,⟨196260995624318919828385634058695,196338284253291084668841136879405⟩,⟨9499608372361528167304670317523,9502372272601061205216207319614⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P247
