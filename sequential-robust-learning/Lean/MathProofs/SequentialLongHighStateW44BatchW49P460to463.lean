import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P460
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨319344612390811521828140106965053115638,319344612390811521828140106965053115639⟩,⟨1756395368149463370054770588307792136009,1756395368149463370054770588307792136015⟩,⟨706070937996084274762017776499732438675,706390282608475086283845916606697491794⟩,⟨638689224781623043656280213930106231276,638689224781623043656280213930106231278⟩⟩
def K : DyadicBox := ⟨3190551034541969287311844671419760589330,3196771400675075470593327437192384081019⟩
def obs : Array DyadicBox := #[⟨29118142887831154294315386975080,29496212188193933633049240079149⟩,⟨211545734812718251529934837495156,214032536041090964066245582428486⟩,⟨1163066331574897779816992643410000,1175352526411037490276311144531069⟩,⟨4344174018409234958426496327625872,4384268116013998047495870973558721⟩,⟨10218828359844062255920391690476964,10295971717001759584024870127407896⟩,⟨12700279557295078232308593773732748,12768066523988406749894824583529788⟩,⟨6541696043157901148530008818386304,6560752548213355979356507348281315⟩,⟨1267212797099214134860594156855265,1268597800781679550683510989880954⟩,⟨111850279955738263195817417530513,111873137277170887566956708913654⟩,⟨6111012289029836836875471080578,6113213702686757969835338125510⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P460


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P461
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨320386237420552789483004155006671121898,320386237420552789483004155006671121899⟩,⟨1762124305813040342156522852536691170439,1762124305813040342156522852536691170445⟩,⟨708373970936842217546922186719749850516,708694357174262770336405190874756521641⟩,⟨640772474841105578966008310013342243796,640772474841105578966008310013342243798⟩⟩
def K : DyadicBox := ⟨3235747140410446276004681328838579558560,3242096882854443493879046815340615742836⟩
def obs : Array DyadicBox := #[⟨26250039403708336890852935879217,26593152219686290139377142452826⟩,⟨192390580512842591764954961893087,194668475222913051099141115266142⟩,⟨1066881501493653045844864784384914,1078240734048452193512535004203974⟩,⟨4024288856017795962393144560821427,4061776458637082909624779886305981⟩,⟨9589558726434354628276940543421281,9662840321030909014804304790024464⟩,⟨12134672778491688677494804514775429,12200583548728509109134373516264927⟩,⟨6380902858813426841484880081616065,6399960314339147642381185457785118⟩,⟨1255484168701330450407662144618731,1256903941830896169028510253034961⟩,⟨111448184352855336563444371200695,111472462491754386327287125409249⟩,⟨6075776556446406308567937713916,6077867419148991357145878138985⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P461


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P462
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨318315194734130564854560739452574124800,318315194734130564854560739452574124801⟩,⟨1750733571037718106700084066989157686400,1750733571037718106700084066989157686406⟩,⟨703794895557162678893433794929641389932,704113210751896809458288355669093964061⟩,⟨636630389468261129709121478905148249600,636630389468261129709121478905148249602⟩⟩
def K : DyadicBox := ⟨3146646482024134517091742170446702224006,3152741725184779875382057279554006881819⟩
def obs : Array DyadicBox := #[⟨32248640177734430537543361534173,32664592786912477846421977584482⟩,⟨232261721742773008312996636203590,234972690788547168705346158260215⟩,⟨1266131374192992235737267647108788,1279402019111709498142888051132021⟩,⟨4683125126275211525526126765450941,4725950096406761647463576627344108⟩,⟨10875091210651784535698794627303385,10956194061320875692451463008782293⟩,⟨13276505947765522095464132779087587,13346141504974832454493330109757488⟩,⟨6700963594560866007272565152430561,6720005042984279900942708720803945⟩,⟨1278600495422211673548513900428802,1279951223701683588013463429654536⟩,⟨112251942322874349221048966666833,112273487102654155120464152191067⟩,⟨6147079088889369907534999347855,6149391365691816503398170372144⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P462


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P463
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨23,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨321415655077233746456583522519150112737,321415655077233746456583522519150112738⟩,⟨1767786102924785605511209373855325620053,1767786102924785605511209373855325620059⟩,⟨710650013375763813415506168289840899261,710971429030841047161962751812360049377⟩,⟨642831310154467492913167045038300225474,642831310154467492913167045038300225476⟩⟩
def K : DyadicBox := ⟨3281190216077648647227841617872159861926,3287670619315483290974420445614360956934⟩
def obs : Array DyadicBox := #[⟨23684592432025631298121841544962,23996214514663253988979033669126⟩,⟨175098595811055874885489495892115,177186429613336846586115308063265⟩,⟨979249010392016724785063917977588,989756192809557697625004114772054⟩,⟨3729591478607808546216726208396895,3764650898232913245852836551118780⟩,⟨9000646217770977857776117133425841,9070252749000450999501607448791562⟩,⟨11592879594621685674355567290994575,11656933711806921392109816715868136⟩,⟨6222464713411679655825695803564288,6241508831828201914261688452622196⟩,⟨1243685529267645524718254499306610,1245139722180145830674452999707410⟩,⟨111054379414106127279348222268305,111080127666673281644920174795752⟩,⟨6042180156056472106669495952938,6044163400606658967935085323288⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P463
