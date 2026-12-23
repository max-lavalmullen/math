import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P244
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨12,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨246467458253606247254927761591407958750,246467458253606247254927761591407958751⟩,⟨665462137284736867588304956296801488624,665462137284736867588304956296801488629⟩,⟨544939550198723412680645280878602996796,545186017656977018927900208640194404758⟩,⟨492934916507212494509855523182815917500,492934916507212494509855523182815917502⟩⟩
def K : DyadicBox := ⟨1335473688039495981899228911422397352442,1337667075457404602035472705422163055629⟩
def obs : Array DyadicBox := #[⟨4340489815618663628527585789540066260,4357504119067917501991617239695018660⟩,⟨6110020457400066687638603617436811444,6123507675012333171011993561371789907⟩,⟨3507391677785955428868957104042465642,3511491757028245001696839240718918363⟩,⟨231624697295371231115978509463708573,231807653445267457877664116356631799⟩,⟨371800162311917064429895741427162276,372213409360604472377249885072783905⟩,⟨71036569656493485466614341120146486,71183351834829252372847525466865142⟩,⟨4348494506489198744096573439462646,4364047339462529303817809258885601⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P244


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P245
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨12,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨253947787218362081367681955220015881626,253947787218362081367681955220015881627⟩,⟨685659025489577619692741279094042880390,685659025489577619692741279094042880394⟩,⟨561478557539798561903944802991455114274,561732505327016923985312484946675130160⟩,⟨507895574436724162735363910440031763252,507895574436724162735363910440031763254⟩⟩
def K : DyadicBox := ⟨1445279780629149740393504584205326151971,1447757013802613715478916006304090931627⟩
def obs : Array DyadicBox := #[⟨3877566941568342453554081072833873695,3893941788637493630444147940756818348⟩,⟨5992579702488336642239764761361957939,6006838751051344654289854962255522040⟩,⟨4008551500979375093198329000857595903,4013474980073259428353186515192647485⟩,⟨299436597509012801456595227076364782,299664078746839172681445006601446263⟩,⟨369054955084866166944104743574427477,369439450534873599671554090460684880⟩,⟨79990181480295575829426174304027221,80147506363708742359414068225685165⟩,⟨5045735669385303024166564290462283,5063510468734526953930547491990029⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P245


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P246
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨12,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨245094710012289131006111494191652795850,245094710012289131006111494191652795851⟩,⟨661755717033180653716501034317462548794,661755717033180653716501034317462548799⟩,⟨541904403837171268654512513657744331624,542149498547183557785518625151935984423⟩,⟨490189420024578262012222988383305591700,490189420024578262012222988383305591702⟩⟩
def K : DyadicBox := ⟨1316585779713973162769932309197567682289,1318731149955850496814261022225736331527⟩
def obs : Array DyadicBox := #[⟨4426935163184380165482647929616684183,4444050652068016472027168349073469153⟩,⟨6124107436944562453930463390776957588,6137447149178225580478728530449206970⟩,⟨3410965487414309349981474195003809966,3414921520574137042023989577372392641⟩,⟨225200269296016573424323474869846373,225380132990076036554956542981844583⟩,⟨371279583913683069543532602031341133,371697037284047381077416682978691832⟩,⟨69482658016324388274503444815170939,69627415779897649162644943112599399⟩,⟨4233678095503274666170858802828602,4248853457917129123268461493231238⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P246


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P247
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨12,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨255320535459679197616498222619771044526,255320535459679197616498222619771044527⟩,⟨689365445741133833564545201073381820220,689365445741133833564545201073381820224⟩,⟨564513703901350705930077570212313779446,564769024436810385127694068434933550494⟩,⟨510641070919358395232996445239542089052,510641070919358395232996445239542089054⟩⟩
def K : DyadicBox := ⟨1466766322692318469289203536094727867983,1469300002080725207327552677306701091346⟩
def obs : Array DyadicBox := #[⟨3794455141081667383345592791702013256,3810697363106711696956179469896177442⟩,⟨5964096844530640572978181355855900982,5978490898912482375227304974281297539⟩,⟨4094883764789995862457453113627083041,4099964623703400086081933276062438282⟩,⟨318359899163464828726610023424016520,318601016827106068917022285248052436⟩,⟨367441103602066808854999257161532774,367819287103362750402520165006476242⟩,⟨81718246858474601094383535091438481,81877387221596650297706068264417576⟩,⟨5187792021402321592414147382029369,5206005113316821811467789957263450⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P247
