import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P276
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨13,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨260576507582525624810158029884757780911,260576507582525624810158029884757780912⟩,⟨703556570472819186987426680688846008459,703556570472819186987426680688846008464⟩,⟨576134658264964156455259404075199453594,576395234772546682080069562105084211378⟩,⟨521153015165051249620316059769515561822,521153015165051249620316059769515561824⟩⟩
def K : DyadicBox := ⟨1553170349878910224148146610665278048387,1555933858522069016937507881754320048395⟩
def obs : Array DyadicBox := #[⟨3482724661436114987437470309620695918,3498419090056857907353012245097634486⟩,⟨5837295377169925014432322049976990099,5852184202608176087574193218776438417⟩,⟨4405298168400586902040208609744168216,4410996561864487849887476736560115086⟩,⟨410624423011065309696354025571250969,410934655780903277717987827199526061⟩,⟨357816119176312757751300751662766587,358167404587192222982214059233260301⟩,⟨88553978733503653022250941244922574,88719604674805665058858303331033175⟩,⟨5776082858077163890993125581109430,5796060923453670658251828885411489⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P276


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P277
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨13,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨279871957527200170102260464271579966694,279871957527200170102260464271579966695⟩,⟨755654285323440459276103253533265910073,755654285323440459276103253533265910078⟩,⟨618796898092639576096097886504463306360,619076770050166776266200146968734886330⟩,⟨559743915054400340204520928543159933388,559743915054400340204520928543159933390⟩⟩
def K : DyadicBox := ⟨1935619637044031560018969922417217911030,1939449861872901971929301700181276845707⟩
def obs : Array DyadicBox := #[⟨2448535722919450115105549570267477988,2461782231535239375017099190636576127⟩,⟨5180684020729256211096139635398767073,5197008134957795606771479080086826676⟩,⟨5214424645679003911719235087159273696,5222526672807949708330433109269537958⟩,⟨1012869374085788571209983264076481400,1013675501420968156454001651409952842⟩,⟨276424724934261436869519640153564638,276651874718421549398467464563647558⟩,⟨115538737473660126677272090207699001,115718656475662368049190950161483882⟩,⟨8640550110237114233080212194052125,8668050613090810576378552013531849⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P277


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P278
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨13,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨260284698719934071012213108324263862079,260284698719934071012213108324263862080⟩,⟨702768686543821991732975392475512427613,702768686543821991732975392475512427617⟩,⟨575489468869774231008003182504947399056,575749753568494165079015395613271662922⟩,⟨520569397439868142024426216648527724158,520569397439868142024426216648527724160⟩⟩
def K : DyadicBox := ⟨1548195136964549400673722624249255609231,1550945291154058240171358539161482130354⟩
def obs : Array DyadicBox := #[⟨3499742162887971814103884733084040336,3515468592670091415847172399538351227⟩,⟨5845033967934069863661921905171892224,5859896303483672837511967616913108188⟩,⟨4388962592452593524149772790825571037,4394626133124365806158969000939357376⟩,⟨404665862812397611353828365361461622,404971537874729749022355656374748255⟩,⟨358497008422169566831007718458167148,358849894528274631687615231734879553⟩,⟨88165930647156223243734536684213226,88331218257166667705131954203644137⟩,⟨5741500110044485434333230303942393,5761376618512674533821541132965768⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P278


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P279
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨13,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨280163766389791723900205385832073885526,280163766389791723900205385832073885527⟩,⟨756442169252437654530554541746599490920,756442169252437654530554541746599490924⟩,⟨619442087487829501543354108074715360897,619722251254219293267254313460547434786⟩,⟨560327532779583447800410771664147771052,560327532779583447800410771664147771054⟩⟩
def K : DyadicBox := ⟨1942308497541496308219522448127680054779,1946158032707284359849653693540148369039⟩
def obs : Array DyadicBox := #[⟨2434413520336642234767817144182355755,2447619056861208207975834871558955499⟩,⟨5168986613168165770640929245304569903,5185326906486392978931028949238022948⟩,⟨5222392127876464037099343289324624630,5230531476568424716342692463674066757⟩,⟨1024746669976833351817582829082908085,1025563188816728226975822881840068012⟩,⟨274744161697900552852113841343208897,274969314280622884592320903379232609⟩,⟨115951821062527281584320252043407299,116131806478191415371484335632828496⟩,⟨8693502705170188843696649379723941,8721126575762017827950208374547351⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P279
