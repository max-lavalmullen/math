import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P284
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨286500677891363713544736538936321865980,286500677891363713544736538936321865981⟩,⟨773551830306682026570788655128069038145,773551830306682026570788655128069038150⟩,⟨633452998817805170647412487588207645681,633739499495696534360957224127143967551⟩,⟨573001355782727427089473077872643731960,573001355782727427089473077872643731962⟩⟩
def K : DyadicBox := ⟨2095260179434396321066835548323626892425,2099556842733795446441454924758008714135⟩
def obs : Array DyadicBox := #[⟨2139796266342268369018832535738705608,2152093595938948913586651632135086652⟩,⟨4905678509027542917704245144248524088,4922322627034047872511189203602008516⟩,⟨5364748108743691586443421529914460627,5373700677974186608506657760452434139⟩,⟨1297065371416676718606465250618403819,1298127166467475195632486866815805867⟩,⟨236843431158678097457563422486067596,237026150341472712830153605299175641⟩,⟨124769319002273298230004229066947115,124949423962076430653637606042818180⟩,⟨9921758060941130012630541489185674,9952093956779727228198201354319615⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P284


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P285
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨293981006856119547657490732564929788856,293981006856119547657490732564929788857⟩,⟨793748718511522778675224977925310429911,793748718511522778675224977925310429915⟩,⟨649992006158880319870712009701059763160,650285987165736439418369500433624692952⟩,⟨587962013712239095314981465129859577712,587962013712239095314981465129859577714⟩⟩
def K : DyadicBox := ⟨2296387662906753697267080971354402377804,2301287610341367693020298889632891807022⟩
def obs : Array DyadicBox := #[⟨1822229424060606583019528089326867571,1833423550887904298605892431510971626⟩,⟨4576374288967699128211373788035981850,4593251782272251613083380315476811236⟩,⟨5461118791149700513428013076505533206,5471032951855149388013273542657218845⟩,⟨1642989503878790995754276781467195840,1644385419852697564695811716260006202⟩,⟨192818355760482857247693516563140302,192956057295193795407331832339937660⟩,⟨134464186254696092992190072919194001,134640993538179578131444537779985394⟩,⟨11571335496729503476221244092594607,11604880419281800950456475385093795⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P285


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P286
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨285127929650046597295920271536566703080,285127929650046597295920271536566703081⟩,⟨769845410055125812698984733148730098315,769845410055125812698984733148730098320⟩,⟨630417852456253026621279720367348980509,630702980385903073218575640638885547216⟩,⟨570255859300093194591840543073133406160,570255859300093194591840543073133406162⟩⟩
def K : DyadicBox := ⟨2060839496728832707420430387273490633939,2065034626181929098782567081600020018019⟩
def obs : Array DyadicBox := #[⟨2201644757336098650491742640231044798,2214141471175759932252279067235359439⟩,⟨4964114167291168582446757654227526145,4980700391200322306861742180745433608⟩,⟨5338804545676226379801066507805924137,5347580632011893846301695215808650929⟩,⟨1235994359481471146355850353403593105,1236999922459580465839472083118489171⟩,⟨245189015631424799412436156836355777,245380707894129215104244232890159374⟩,⟨122891753511109351681527168404362560,123072052601832672876410432526056135⟩,⟨9642777162295772021220541541954541,9672521863372306515117812474014627⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P286


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P287
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨295353755097436663906306999964684951756,295353755097436663906306999964684951757⟩,⟨797455138763078992547028899904649369741,797455138763078992547028899904649369745⟩,⟨653027152520432463896844776921918428332,653322506275529900560751083921883113287⟩,⟨590707510194873327812613999929369903512,590707510194873327812613999929369903514⟩⟩
def K : DyadicBox := ⟨2335940746324027947287923511027338987250,2340961260952345849826276859059590164577⟩
def obs : Array DyadicBox := #[⟨1767536692427326977060211804762141970,1778526493249028417415821047888026655⟩,⟨4514291177100508281585568166674268563,4531195800095811059082933658666858533⟩,⟨5470949923702843802588411512525338674,5481040108516383282749082597550842299⟩,⟨1707870299845433174960011651179027451,1709332260975563706435276654918745359⟩,⟨185428702863128417747834320923901569,185559091618021449245056712557282074⟩,⟨136111731696211177927057287753122497,136287515029519274090700335398397166⟩,⟨11898135105274660641631246959985302,11932259203710304086698079433800050⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P287
