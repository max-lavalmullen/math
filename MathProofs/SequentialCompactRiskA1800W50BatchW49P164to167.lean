import MathProofs.SequentialCompactRiskA1800W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P164
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨8,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨166401018978091314675310206901580144289,166401018978091314675310206901580144290⟩,⟨299521834160564366415558372422844259719,299521834160564366415558372422844259723⟩,⟨367912652960559896747110867459393699022,368079053979537988061786177666295279170⟩,⟨332802037956182629350620413803160288578,332802037956182629350620413803160288580⟩⟩
def K : DyadicBox := ⟨664637335356003514725099531894093406185,665308763001086490491929387870170970614⟩
def obs : Array DyadicBox := #[⟨3398299787174969692305286385310540419,3405425788529913850744401114728198221⟩,⟨1348924673636853937432783150228914362,1352699690176075049525060037778129473⟩,⟨736041331392707523675620542193534360,738007812393295712728269976733338314⟩,⟨371698248299069191225218042561034015,372631051420081788292915625483377979⟩,⟨82970197816146557716978990855875524,83214257963335012017920726495557412⟩,⟨9191514454041085506126483246030757,9224738877009081723834073824449882⟩,⟨581778075420289654114124978163055,584308601607640852996319660330828⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P164


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P165
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨8,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨173881347942847148788064400530188067166,173881347942847148788064400530188067167⟩,⟨312986426297124867818515920954338520898,312986426297124867818515920954338520901⟩,⟨384451660301635045970410389572245816503,384625541649577893119198453972776004574⟩,⟨347762695885694297576128801060376134332,347762695885694297576128801060376134334⟩⟩
def K : DyadicBox := ⟨701326122796364206635327620436824175118,702068744140036745586752021833643135849⟩
def obs : Array DyadicBox := #[⟨3971158288524228349268206022745566824,3979621221209574701518191566187768430⟩,⟨1405032323165079792333634466693066619,1409096397866957815827321232475282277⟩,⟨730306745891994038876372975652128014,732271858724348357282919896398249690⟩,⟨398763806823115594948083967431060144,399742894654614853966840134495259024⟩,⟨89415880620742983076333716417759968,89678298253328880970353467725987554⟩,⟨9594918282476739525395397946604727,9630159459014768836190042881471142⟩,⟨578547551362860627607336702701123,581132477412345933993577104746741⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P165


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P166
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨8,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨165028270736774198426493939501824981389,165028270736774198426493939501824981390⟩,⟨297050887326193557167689091103284966499,297050887326193557167689091103284966503⟩,⟨364877506599007752720978100238535033850,365042534869744526919404594178036858835⟩,⟨330056541473548396852987879003649962778,330056541473548396852987879003649962780⟩⟩
def K : DyadicBox := ⟨658284738274147251827645437470700621976,658944022566759928938997861703112832341⟩
def obs : Array DyadicBox := #[⟨3297548208193195986610497492374722091,3304443808237075032453010146047131950⟩,⟨1338568472914331710204447072305037140,1342290133350536552114679184237827667⟩,⟨736307528607068273138114070949271267,738271488256907176856231964203059619⟩,⟨367091281756573644403956676637376176,368015812911021160908736913848249418⟩,⟨81902211043322521022650019108298704,82143202428213856480856994934957422⟩,⟨9127849623062135171041367531833483,9160746539553196592495759914149757⟩,⟨582968054623864747723806991478566,585491247288058392925600080017258⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P166


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P167
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨8,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨175254096184164265036880667929943230066,175254096184164265036880667929943230067⟩,⟨315457373131495677066385202273897814118,315457373131495677066385202273897814121⟩,⟨387486806663187189996543156793104481675,387662060759371354261580037461034424909⟩,⟨350508192368328530073761335859886460132,350508192368328530073761335859886460134⟩⟩
def K : DyadicBox := ⟨708457480009456235980212385618821094690,709214144463466757839438524615891842652⟩
def obs : Array DyadicBox := #[⟨4080302221086704116510482795352457746,4089025295569210271027206633883892556⟩,⟨1415604892513516261411855925432961102,1419721916996376961819132254464603634⟩,⟨728471475182277407692605308662869542,730433566333361467207980708419801908⟩,⟨404103974105865234034924591664814006,405091791072292569514955113951141895⟩,⟨90719861488618797534107511394805439,90985965251360303992600638703976308⟩,⟨9679722281679907858796854468247157,9715378442964751929266235859255588⟩,⟨578543873528195666137016334294450,581141485353071362828084837759226⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P167
