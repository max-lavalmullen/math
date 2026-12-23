import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P388
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨261091489159004132877349352038728645110,261091489159004132877349352038728645111⟩,⟨1436003190374522730825421436213007548105,1436003190374522730825421436213007548111⟩,⟨577273282530558137791819417357629034338,577534374019717141924696766709667762986⟩,⟨522182978318008265754698704077457290220,522182978318008265754698704077457290222⟩⟩
def K : DyadicBox := ⟨1562754600154309585120093119591363111506,1564790549718914216938972585076745331371⟩
def obs : Array DyadicBox := #[⟨5262928013333645067269425666818313,5307798811319542467982363010265108⟩,⟨22542153811309275371795749029731132,22707926874984243882054113875717704⟩,⟨71806896053306853771396165769395751,72245942459817484463553540700405390⟩,⟨137426923114742481472748324017460845,138062866942430339648341378098881927⟩,⟨137190207411589352859650563990048472,137597055625664186814343152458145506⟩,⟨63865379082399985682446942746808851,63959358299404398440892965933475687⟩,⟨14252486142457150099225800313343898,14259025899715858165224433886176914⟩,⟨1808895128312766752865348042297548,1809166749444757744018495791110019⟩,⟨156053008444516089580997772252803,156143684664110405866386752025610⟩,⟨9550642250516388254617083113662,9557980246766878563433798980072⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P388


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P389
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨269749003237659870125515035554829764760,269749003237659870125515035554829764761⟩,⟨1483619517807129285690332695551563706180,1483619517807129285690332695551563706186⟩,⟨596415046158465972847513743611728609884,596684795161703632717639258647283439652⟩,⟨539498006475319740251030071109659529520,539498006475319740251030071109659529522⟩⟩
def K : DyadicBox := ⟨1721958181460351240789027238564046861848,1724352887228081499229283118878567703346⟩
def obs : Array DyadicBox := #[⟨2624796910504675131352672980932345,2648793277300647529139594002199290⟩,⟨12243557135570570448752798525358434,12341171487993311613535240963383692⟩,⟨42758297303425346878158638831902282,43046843394409843035183214875265741⟩,⟨91768164447824926516160730835044059,92251244568871757354730136737742995⟩,⟨104843442800497982217745275705496777,105213176348407540796411596822563486⟩,⟨55314574222010528729884313708848818,55417285839352273266506728541167021⟩,⟨13313104413272613195311142794518557,13321979661288630780499697324148936⟩,⟨1716911421966441673410047057183855,1717103951308534407187246567459383⟩,⟨146199969630075888877029022755168,146274318684166063407805315512728⟩,⟨9008252627502012067768051363087,9015429217198020575333052418341⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P389


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P390
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨260340974445554470389498726783683974281,260340974445554470389498726783683974282⟩,⟨1431875359450549587142242997310261858545,1431875359450549587142242997310261858551⟩,⟨575613894499120934031181684918725267135,575874235473566488501571183645508951113⟩,⟨520681948891108940778997453567367948562,520681948891108940778997453567367948564⟩⟩
def K : DyadicBox := ⟨1549898061146336540455131621482786518716,1551905661957472359508587157596984117414⟩
def obs : Array DyadicBox := #[⟨5582756597423007024132456686189975,5630059663209980530450377940339810⟩,⟨23732115292954085815301347424997164,23905378550051714691809833215210435⟩,⟨74980948339112645871259588397273465,75435326317053072675618740090386702⟩,⟨142056850858218306629251683298991694,142706581673653419888563958324916738⟩,⟨140182257781630245658385894157075204,140591534815221625684894569290092851⟩,⟨64594619150636563922671832712937848,64687697189032629136784499130705145⟩,⟨14332753108494016335991688679075898,14339093803365952191394925416065391⟩,⟨1817425818440404388943424590367819,1817714518128748458129061091330130⟩,⟨156937114351765471286918030546924,157029096916318600984419989656586⟩,⟨9594155339289057659443619335516,9601492848395691929381751805824⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P390


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P391
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨270499517951109532613365660809874435589,270499517951109532613365660809874435590⟩,⟨1487747348731102429373511134454309395739,1487747348731102429373511134454309395745⟩,⟨598074434189903176608151476050632377087,598344933707854286140764841711442251526⟩,⟨540999035902219065226731321619748871178,540999035902219065226731321619748871180⟩⟩
def K : DyadicBox := ⟨1736759618397269690780089498213448509359,1739188376422053861129864828116654470321⟩
def obs : Array DyadicBox := #[⟨2467963565977063935988593263713480,2490659698501554043072980532065754⟩,⟨11595692897739322242462284915772484,11688770084541239958848906180668714⟩,⟨40811187276849217093530561774340073,41088859464620387833780588997808854⟩,⟨88445250098561747568727593215801583,88915833398908630232126470226157625⟩,⟨102244568106773617769481511194045917,102610373504873314168381239719568967⟩,⟨54564261004897640297182448662123604,54667563387424411159147559238567984⟩,⟨13229840429668360307072624473878362,13238921110055843891008132615100725⟩,⟨1709468808332648115662783047382043,1709662919309020710752589470259823⟩,⟨145385469399729710659114792493761,145458320431976113663467044046605⟩,⟨8958382203457321510775064733035,8965529886208972711704524923178⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P391
