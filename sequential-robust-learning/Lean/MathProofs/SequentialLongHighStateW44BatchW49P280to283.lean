import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P280
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨196842960299273674981325248289616559514,196842960299273674981325248289616559515⟩,⟨1082636281646005212397288865592891077327,1082636281646005212397288865592891077333⟩,⟨435219785221694095383710123968342213085,435416628181993369058691449216631829648⟩,⟨393685920598547349962650496579233119028,393685920598547349962650496579233119030⟩⟩
def K : DyadicBox := ⟨839782646512353922296364764011557109661,840404338728751967331109458723549353025⟩
def obs : Array DyadicBox := #[⟨362081783795749951246775570851336214,363672231954368769908315874374561829⟩,⟨733074697120684887435910129618242942,735460374681369602158563138966729941⟩,⟨1071252237745045645584265542527255176,1073582733170922462999408050896013604⟩,⟨897955400978853393725188931457695929,899051241420452560033839158479185887⟩,⟨424905201689672049535391399244422748,425109770752921696713023280006428323⟩,⟨119890686473688645369472178536771595,119901966036211308583105247519157000⟩,⟨21694026961614425174557832955779856,21701624624694609251556215791062752⟩,⟨2602824897864416094787977035989169,2604142658913689249268199805878324⟩,⟨204358371066430271112326588440350,204458555246605095761155306128574⟩,⟨10354206847440290832428087740032,10358033008387278153525482473328⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P280


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P281
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨197884585329014942636189296331234565774,197884585329014942636189296331234565775⟩,⟨1088365219309582184499041129821790111757,1088365219309582184499041129821790111763⟩,⟨437522818162452038168614534188359624926,437720702747781053111250723484690859495⟩,⟨395769170658029885272378592662469131548,395769170658029885272378592662469131550⟩⟩
def K : DyadicBox := ⟨847102971374154931880041089011024978584,847736739800637847440545004288829550566⟩
def obs : Array DyadicBox := #[⟨342869948922574409143244574417825834,344396520928529467998938338255874369⟩,⟨703530535647384965810830038119293733,705859039058325226363469363791628667⟩,⟨1041099461089249922334080301699586145,1043413661764472858637987586196750351⟩,⟨882060817698198116974625926483237214,883167521120638556674668305072278975⟩,⟨420410112861966851068733055048136083,420621425960610747218208715994944252⟩,⟨119047317268707349172905600252784582,119058714837572435379341874104883405⟩,⟨21581819049317952289209542805430916,21589275261276982576640461396609077⟩,⟨2595484736306556700800577390723056,2596802639676179950657070904216101⟩,⟨204402515892416930487312354076979,204503715481756365758276933581511⟩,⟨10382977678599317301863144671578,10386861549433779078854205419091⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P281


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P282
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨195813542642592718007745880777137568675,195813542642592718007745880777137568676⟩,⟨1076974484534259949042602344274256627712,1076974484534259949042602344274256627718⟩,⟨432943742782772499515126142398251164340,433139556325415092233133888279028301912⟩,⟨391627085285185436015491761554275137350,391627085285185436015491761554275137352⟩⟩
def K : DyadicBox := ⟨832647737723529599216961048972473490562,833257715254694659727926508644185927752⟩
def obs : Array DyadicBox := #[⟨381942913387052876314604095841353693,383598136494180829402679164062387280⟩,⟨763123934240700226262585689223828514,765566018897570137805048477415044407⟩,⟨1101440616252290102834466015564279052,1103785952539175547196119003497592323⟩,⟨913678560802780138311696113309169259,914763181126404584204956372664579301⟩,⟨429330565414009036541890819716994781,429528464469390559815282197272764037⟩,⟨120719736124376821105323104059227259,120731052356438469724930892546331189⟩,⟨21803020678243588490233703317598824,21810753357008929650102765623443692⟩,⟨2609692482283852393336337636131934,2611009555592709874204014045303091⟩,⟨204285391777014882395975133389693,204384564604118667725392400744448⟩,⟨10324832784319248438659451588268,10328602778747128205769784280714⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P282


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P283
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨14,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨198914002985695899609768663843713556612,198914002985695899609768663843713556613⟩,⟨1094027016421327447853727651140424561366,1094027016421327447853727651140424561372⟩,⟨439798860601373634037198515758450673669,439997774604359329936808284422294387229⟩,⟨397828005971391799219537327687427113224,397828005971391799219537327687427113226⟩⟩
def K : DyadicBox := ⟨854438648722498018485993614200066057695,855084576196587206814797344110577758573⟩
def obs : Array DyadicBox := #[⟨324729606100036415443023862883891666,326194707778493215176333500563433333⟩,⟨675175938950437812790884345284581757,677447904381975397378508387674424421⟩,⟨1011698483552717857802546982770803210,1013995334045200397634084001717072082⟩,⟨866371689746672690862868195439341127,867488627588277255688050345787606971⟩,⟨415951169307591929081470649344151817,416169138726691769408163239151331073⟩,⟨118209812358262630338953530674017183,118221418849929125787745798038737208⟩,⟨21469130308656434530590628783369222,21476442013019316384346879945567716⟩,⟨2587849453890760372542681576341489,2589166937275120463209548188013146⟩,⟨204416509368783602927578784375609,204518703379219868618888802917065⟩,⟨10410450122205944469107653022544,10414391889645585861630846132780⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P283
