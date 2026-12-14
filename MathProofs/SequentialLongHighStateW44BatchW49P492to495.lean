import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P492
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨327765985396615793248298705074216900448,327765985396615793248298705074216900449⟩,⟨1802712919681386862865642877908192952464,1802712919681386862865642877908192952470⟩,⟨724690593711917518871988436919093566890,725018359697314134665236735624167783794⟩,⟨655531970793231586496597410148433800896,655531970793231586496597410148433800898⟩⟩
def K : DyadicBox := ⟨3579519755814381544121070453560360941633,3586871767702432631198785887897922372006⟩
def obs : Array DyadicBox := #[⟨12458618728530404734745456680139,12629240197516244176972323242278⟩,⟨97136850643371059187542243721325,98345824320498143577573652187832⟩,⟨572104319792300982613293333841014,578536965352218604733309233150630⟩,⟨2309958747593136332724658383766070,2332888021560214685980144943173240⟩,⟨6013792724983174675312336687254425,6063712878364802981773808316763850⟩,⟨8621220278364184256886024852246203,8673946563940602400688802136336863⟩,⟨5262194374307258915693034945074518,5280837714479856298329253791418176⟩,⟨1166163630606775879584881786843260,1167829372473147130385180172933444⟩,⟨108660996134442093731442546237212,108696898639869274734995432975484⟩,⟨5860612485555559109811654063899,5861968538085871658376919758683⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P492


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P493
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨339187453768423595139915525492048794005,339187453768423595139915525492048794006⟩,⟨1865530995726329773269535390206268367027,1865530995726329773269535390206268367033⟩,⟨749943460281984568854353226862919883544,750282647735752992449493142388411932342⟩,⟨678374907536847190279831050984097588010,678374907536847190279831050984097588012⟩⟩
def K : DyadicBox := ⟨4203967195293197007062256032652332753803,4213214691348424272866190484726929626362⟩
def obs : Array DyadicBox := #[⟨3790473886507601764733131252442,3846151890564024856490923783876⟩,⟨32488094103861161648968722980586,32923737643835695692114783041144⟩,⟨209653441201508072771162612395099,212208339208493246562848408485048⟩,⟨936047586928588852356100760072216,946231898873543913487792314040570⟩,⟨2766328213435447520015545284017210,2792124784151302887202497395666782⟩,⟨4755174208341005484881171208123486,4789510391072486878936184532223146⟩,⟨3672557256971276328949956988800071,3689161012137890519140138819623434⟩,⟨1005912945213880248956942807108785,1007929250025698634323581398588659⟩,⟨104098692852486805980564290904302,104157041408651718566957246234409⟩,⟨5629524860992012954408437729276,5630050642019497675189375529804⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P493


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P494
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨327268373773877090302948351056463547084,327268373773877090302948351056463547085⟩,⟨1799976055756323996666215930810549508962,1799976055756323996666215930810549508968⟩,⟨723590374414042246659818804185840902602,723917642787816123750121752536897366153⟩,⟨654536747547754180605896702112927094168,654536747547754180605896702112927094170⟩⟩
def K : DyadicBox := ⟨3554975225603383545634124394740193996118,3562254648938525095526988147819719529522⟩
def obs : Array DyadicBox := #[⟨13108330807172533549687702041531,13287292687353257803258698138711⟩,⟨101779041295692794003685286126247,103041592306468969402194999424964⟩,⟨597035385406931587909481201022351,603724158608380851156194161669832⟩,⟨2399785436315860988347808677656787,2423507208989860255771385357543571⟩,⟨6211525353437253551635948013173705,6262810145591519220517800678257805⟩,⟨8831547792929898404266309790271101,8885145338103265151724468469342444⟩,⟨5336033668052916437324552884716965,5354728228509913537833948758780594⟩,⟨1172538923304510838087588376165533,1174188255478048415523114996860919⟩,⟨108848495324644828035791762410370,108883527709072823373767702804949⟩,⟨5873317074686218350883932273539,5874720000596911941332185453598⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P494


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P495
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨339685065391162298085265879509802147369,339685065391162298085265879509802147370⟩,⟨1868267859651392639468962337303911810529,1868267859651392639468962337303911810535⟩,⟨751043679579859841066522859596172547832,751383364645251003364608125475682349983⟩,⟨679370130782324596170531759019604294738,679370130782324596170531759019604294740⟩⟩
def K : DyadicBox := ⟨4234052613196213796388929596399374318417,4243393666166699779327150785433427829387⟩
def obs : Array DyadicBox := #[⟨3595354907167023139554920222845,3648325320445971626169000340626⟩,⟨30942348211766731506090999619491,31358585075199818174482043380483⟩,⟨200466732199375914858263916968380,202918023084227555200699950532360⟩,⟨898859979990595664529686284090625,908677286280140314600657534126260⟩,⟨2670443961822245218607813196749845,2695465628698881734693122199859316⟩,⟨4625131267866327788387581213401217,4658755303957844228979760139758014⟩,⟨3608954851004692088705963568338326,3625435878139178655396746286206770⟩,⟨998357170303669609595561813489052,1000386954524485101977934310643920⟩,⟨103880871135777421115257664525295,103940293484057392607222408128930⟩,⟨5621725669947370853961661136623,5622241962224606462212871742952⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P495
