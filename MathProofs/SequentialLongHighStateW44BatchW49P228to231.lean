import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P228
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨152201131744303824569069477660562817444,152201131744303824569069477660562817445⟩,⟨837106224593671035129882127133095495942,837106224593671035129882127133095495948⟩,⟨336516702286655756122212615107504389368,336668903418400059946781684585164952189⟩,⟨304402263488607649138138955321125634888,304402263488607649138138955321125634890⟩⟩
def K : DyadicBox := ⟨604391798951485168183352932376440604545,604659258714766896031951241004603888501⟩
def obs : Array DyadicBox := #[⟨2377405790063040906087501427343902426,2382603615584386535764068024075945745⟩,⟨2823327069584673197650056972312938221,2827364522867236245222487689495222305⟩,⟨2585979444549978460071835665922690814,2587909586182759152841611915879913504⟩,⟨1537801755147999560402342608651334656,1538193909043024626844251922686540165⟩,⟨585325813095370593316610323479325275,585379455872991312255064206401770272⟩,⟨144985811121923064184493363247566898,145028219898245921875400886904055319⟩,⟨23613891049604426395368320984772595,23623083762447290870440693728312363⟩,⟨2531945422233509596922173816436932,2532935760850772933639058889986758⟩,⟨179191624774769238064657165716408,179251002457597738845751340407766⟩,⟨8450384215029517571167602261844,8452494330182589142664962192059⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P228


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P229
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨160858645822959561817235161176663937094,160858645822959561817235161176663937095⟩,⟨884722552026277589994793386471651654017,884722552026277589994793386471651654023⟩,⟨355658465914563591177906941361603964914,355819324560386550739724176522780628855⟩,⟨321717291645919123634470322353327874188,321717291645919123634470322353327874190⟩⟩
def K : DyadicBox := ⟨639978715048703795575398764676371326586,640295066417258550803694371124445674519⟩
def obs : Array DyadicBox := #[⟨1766640418895260685742800472266719553,1771148504335727613389558814207535400⟩,⟨2300016485728867776861497183456838267,2303920839224867346918866430874110375⟩,⟨2278617192432601759311666476338247863,2280753776416514279305320606773103471⟩,⟨1427761810866909187225579023663707894,1428299319998348159871491500417358848⟩,⟨562079718371272906944020125691714151,562123466054763881889924113936045711⟩,⟨142735212923157357855561012358837045,142773804755140297615810525078072834⟩,⟨23779546005991528284960144528888934,23789018761490798535452586792055240⟩,⟨2602181725435357256544776655618804,2603260259483435579838714958345125⟩,⟨186980304110212771997697352544586,187046392210056224155551039877238⟩,⟨8897299521497826742029115911338,8899642817369727522167180241863⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P229


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P230
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨151450617030854162081218852405518146615,151450617030854162081218852405518146616⟩,⟨832978393669697891446703688230349806382,832978393669697891446703688230349806388⟩,⟨334857314255218552361574882668600622165,335008764872249406523656101521006140315⟩,⟨302901234061708324162437704811036293230,302901234061708324162437704811036293232⟩⟩
def K : DyadicBox := ⟨601491264959362783271226885711216321474,601754821988366134626422674445277862470⟩
def obs : Array DyadicBox := #[⟨2435810529177317479025185361382528742,2441062713236250842271474373472560976⟩,⟨2870834908841841073909558012529756918,2874878992082575251083779239378569559⟩,⟨2612348036796452544790292194031676711,2614258974326120690267554860231677877⟩,⟨1546763341872462975785833371759498869,1547143370027756540905840749107356080⟩,⟨587058415128288986649372236393571046,587113959129373250341278982641647260⟩,⟨145099344115369129421313884993631655,145141995546528504207685442729007077⟩,⟨23586383474682533555738890909142620,23595543024227476811590062237085395⟩,⟨2524753009529471919817887474329443,2525735661233570653134593053710872⟩,⟨178467393031959917917259070995017,178526223476072453190419375954900⟩,⟨8410403158934304639189966352619,8412494776900954125278497612394⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P230


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P231
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨161609160536409224305085786431708607923,161609160536409224305085786431708607924⟩,⟨888850382950250733677971825374397343576,888850382950250733677971825374397343582⟩,⟨357317853946000794938544673800507732117,357479463106537204162849759586939440729⟩,⟨323218321072818448610171572863417215846,323218321072818448610171572863417215848⟩⟩
def K : DyadicBox := ⟨643256568445381935528567408519136370327,643577514878165908505334828124230901601⟩
def obs : Array DyadicBox := #[⟨1719180738614562975416743117502187561,1723624845841406941659885789121831314⟩,⟨2256961591516255590133186065438820534,2260849464168212854882417104606686102⟩,⟨2251830797478110737856445847294522288,2253983574691287808778604054697714165⟩,⟨1417712253384936686349926361180943951,1418262702600569152914381398335006871⟩,⟨559806900242746707540589981130907292,559850972995870479159489623378390946⟩,⟨142462275199273873592422810249501988,142500445559468282993429706938921477⟩,⟨23780686265275428806036237562156738,23790173257497818086465048350647387⟩,⟨2607115689901827891056860646676496,2608201745739687832009304598976918⟩,⟨187603060609478900450862641943393,187669765104142867682543953993412⟩,⟨8934712072358384016049238122608,8937077422082994171708850555527⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P231
