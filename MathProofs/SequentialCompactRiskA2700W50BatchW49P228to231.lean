import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P228
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨11,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨223825193741623271425102173030239437418,223825193741623271425102173030239437419⟩,⟨604328023102382832847775867181646481028,604328023102382832847775867181646481032⟩,⟨494877503362729053120900904569859396131,495101328556470676392326006742889635572⟩,⟨447650387483246542850204346060478874836,447650387483246542850204346060478874838⟩⟩
def K : DyadicBox := ⟨1066632592934687369482470048847835592353,1068167174783379073510393239425807249663⟩
def obs : Array DyadicBox := #[⟨5773266842660947487803096249774522672,5791225090739802626724972262863754444⟩,⟨5992083525868298027368959444363678401,6002993400310654956059411406551638500⟩,⟨1903667384938574602490947723274436868,1905758498362389077773520250388255117⟩,⟨289438104352519125400921736109072366,289714855115166329172115831068867501⟩,⟨334309924012323989161162829976379253,334751235619299644246122087162331458⟩,⟨49098176617349429298571216757011459,49210902331789179180520833809282160⟩,⟨2873970147193542412113892448170331,2884406058209915805253597593438947⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P228


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P229
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨11,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨236556832092587590907698766436270495727,236556832092587590907698766436270495728⟩,⟨638703446649986495450786669377930338462,638703446649986495450786669377930338467⟩,⟨523027155756711163496921972590594066052,523263712588803751087829671357030336551⟩,⟨473113664185175181815397532872540991454,473113664185175181815397532872540991456⟩⟩
def K : DyadicBox := ⟨1207117764485377719701948528501775118097,1208989799319831170933879900314884090831⟩
def obs : Array DyadicBox := #[⟨4970176255183732902918805392621650178,4987799124735124148529971664909879249⟩,⟨6153712241817997164722840895850984990,6166102694631203601768346143481329926⟩,⟨2796167590527846309553063929976304847,2799286123044580280990321973276011862⟩,⟨220127308307541842580661654757325213,220317882823208365424364390945240685⟩,⟨362074203868289497523438734393953564,362510294638567038383036866915364877⟩,⟨60466933765191537302871548616183745,60598794628818681555932747592784983⟩,⟨3600257309379605343921595183226610,3613288603226448909227334500988854⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P229


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P230
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨11,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨222721495633609061884145371184585509729,222721495633609061884145371184585509730⟩,⟨601348038210744467087192502198380876268,601348038210744467087192502198380876272⟩,⟨492437226845909635825845415689118562010,492659948341543244887729561060303147523⟩,⟨445442991267218123768290742369171019458,445442991267218123768290742369171019460⟩⟩
def K : DyadicBox := ⟨1055593244117445810794555271788665002495,1057101992990510609701011923956903493065⟩
def obs : Array DyadicBox := #[⟨5840878228008155430903313142345497039,5858840463352830293877363562308080384⟩,⟨5965724726424478444867671437119109398,5976504642147878012747157381296388995⟩,⟨1831623271735895037547390124645277436,1833639394053539762017150012262197168⟩,⟨297832199332730318701131906897502692,298118930699188613770567300268261523⟩,⟨331378665669925225599607588875013541,331819301228574166966639338754919939⟩,⟨48225787364003566678514905762441238,48336908033852375084824542216522550⟩,⟨2821321578755971130446246671549456,2831563174966012856621154331247556⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P230


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P231
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨11,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨237660530200601800448655568281924423417,237660530200601800448655568281924423418⟩,⟨641683431541624861211370034361195943225,641683431541624861211370034361195943230⟩,⟨525467432273530580791977461471334900174,525705092803731182592426117039616824601⟩,⟨475321060401203600897311136563848846834,475321060401203600897311136563848846836⟩⟩
def K : DyadicBox := ⟨1220528336758003768145612137511306982412,1222433388766529202502064021495353182789⟩
def obs : Array DyadicBox := #[⟨4899674784390828192802042674222148087,4917244300928848507379922637938469280⟩,⟨6155784240606369004613006418748309638,6168300057143960747614655940181982886⟩,⟨2876260578910266581438331597233814352,2879481273301346797841880289542153735⟩,⟨217795602534079544896549765162345264,217982181568601877606392160220854826⟩,⟨363782516366589833906864222368577578,364216918286160411813377633640622929⟩,⟨61568950927328681892190897232874433,61702494546863291170495006947066540⟩,⟨3674815124893803423315295555113513,3688104346619242235290286712575247⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P231
