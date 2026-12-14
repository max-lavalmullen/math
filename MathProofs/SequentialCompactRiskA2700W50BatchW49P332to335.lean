import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P332
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨321875923502816889617674751023604518798,321875923502816889617674751023604518799⟩,⟨869064993457605601967721827763732200754,869064993457605601967721827763732200759⟩,⟨711667666864728142944678874513189591062,711989542788230959834296549264213195584⟩,⟨643751847005633779235349502047209037596,643751847005633779235349502047209037598⟩⟩
def K : DyadicBox := ⟨3300174894188004012234976739611752796100,3308301978485065998324532549897627786914⟩
def obs : Array DyadicBox := #[⟨922658224713464693445483773658153095,929817336870747458164215550823764001⟩,⟨3278844127093672329447738710627495522,3295230376068927815358811895473210314⟩,⟨5275140897877551359784934215296347914,5288506658056554724867807318612056134⟩,⟨2846163443655902277598378283599304592,2849116730573866061849582701252245430⟩,⟨175076109733658506651989495867029404,175164384984922077194524338011554085⟩,⟨151563885460656603647027848365391180,151696262317006485077991277600310988⟩,⟨19608699290548761812062943455864553,19651563413542660939614520655543244⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P332


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P333
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨338672200520181304164170075167474950498,338672200520181304164170075167474950499⟩,⟨914414941404489521243259202952182366344,914414941404489521243259202952182366349⟩,⟨748804235350120863506980036195287115550,749142907550641044811144206270454590505⟩,⟨677344401040362608328340150334949900996,677344401040362608328340150334949900998⟩⟩
def K : DyadicBox := ⟨4171080164172742479092523867972275346659,4182238070531628337869146999184488242303⟩
def obs : Array DyadicBox := #[⟨575084442808483164862757410929526790,580160254984410185845306439234826711⟩,⟨2529032524077232577577941813074466590,2544064556929400591000706905302579777⟩,⟨4874263531453154481360541804080823554,4889423765771403773895078763565393264⟩,⟨3295794688758908194322122671074060239,3299842862856636906896416928504486848⟩,⟨360214567177678925317630277944826696,360397292844358979845635632482751028⟩,⟨134816374022349435679278170286872579,134906237756249847699744743040117475⟩,⟨25459710785964806174723397682928803,25503457757311355115695994793315964⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P333


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P334
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨321144141704671738227453642173967234438,321144141704671738227453642173967234439⟩,⟨867089182602613693214124833869711532982,867089182602613693214124833869711532987⟩,⟨710049697309029213220900002846641555342,710370841450733884959127456488815522580⟩,⟨642288283409343476454907284347934468876,642288283409343476454907284347934468878⟩⟩
def K : DyadicBox := ⟨3267556950858806932629222407511127161379,3275574271800830908754445699462179616481⟩
def obs : Array DyadicBox := #[⟨940840881076687252985423172686298033,948098737602129570595137894826229141⟩,⟨3312716666769309913145412621116838272,3329144458124905068828707010758444091⟩,⟨5288657427638980670445724774002621767,5301938254814632927753409329937930351⟩,⟨2820819182306121792696040178050913306,2823727000987591368047133925177537253⟩,⟨170603982123598675050488412586933936,170690345229844220018973027251510728⟩,⟨151732984437409365496474078641843652,151867059894846440820354754283106847⟩,⟨19364845647061627200155635286516197,19407569199869896827372724722817003⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P334


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P335
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨16,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨339403982318326455554391184017112234858,339403982318326455554391184017112234859⟩,⟨916390752259481429996856196846203034116,916390752259481429996856196846203034121⟩,⟨750422204905819793230758907861835151270,750761608888138119686313299045852263509⟩,⟨678807964636652911108782368034224469716,678807964636652911108782368034224469718⟩⟩
def K : DyadicBox := ⟨4214999291214437372960763035317462356243,4226314736391514519538477821603008212157⟩
def obs : Array DyadicBox := #[⟨562751937396215199588120036611371506,567745846911469449954265385163493584⟩,⟨2497942573538740446002759545600345976,2512899354352170403124292031294631167⟩,⟨4853376813890669979973336535878455155,4868606938188041664507720518375116137⟩,⟨3309657329267516308252041043586617419,3313755375540540236277132498567394932⟩,⟨371509998061642016237007890357618838,371698906740179804556193207127713318⟩,⟨133511785514731783625674059280429906,133599744780770956547458401179934547⟩,⟨25719197827084313358879424212104656,25762873745962102988785093161604027⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P335
