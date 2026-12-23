import MathProofs.SequentialCompactRiskA1800W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P300
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨309491551435457666940970930274834247018,309491551435457666940970930274834247019⟩,⟨557084792583823800493747674494701644631,557084792583823800493747674494701644635⟩,⟨684285820223796901606486726837658520156,684595311775232359273427697767933354407⟩,⟨618983102870915333881941860549668494036,618983102870915333881941860549668494038⟩⟩
def K : DyadicBox := ⟨2798047753995629286869402207098502094373,2804519442064243725780108647133875763064⟩
def obs : Array DyadicBox := #[⟨10665082886377193076872358416600195176,10707061889503092525692868664562363674⟩,⟨9727144903338355410227230822657425033,9745632546519366454371097808758477824⟩,⟨1678708920934496209252104748191124783,1680478754621677823211076834042788105⟩,⟨801469955063080334628485102668507697,802298246560568849819647048168868752⟩,⟨545874335704662612078966709966082928,546879026857249895461866469893395003⟩,⟨62870496236678665966100282794260188,63102908721094799932399895573377758⟩,⟨2412106282358884780734756440220977,2426944458632415225523620290230202⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P300


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P301
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨311023352949783060551065118571331315048,311023352949783060551065118571331315049⟩,⟨559842035309609508991917213428396367085,559842035309609508991917213428396367089⟩,⟨687672633371970346878404977161213537570,687983656724920129938956042279784868889⟩,⟨622046705899566121102130237142662630096,622046705899566121102130237142662630098⟩⟩
def K : DyadicBox := ⟨2854755530483029819733902353478611855561,2861410324085943228784341745836982842595⟩
def obs : Array DyadicBox := #[⟨10630355120146555000162743402220694975,10672607348910986742395304540157366779⟩,⟨9881052128376501786804977866447567082,9899876346116812993751530781735307489⟩,⟨1770813549155790905200215081568201617,1772659738157710024598622956824469993⟩,⟨789742205410996442741056620776157028,790546069072187038560755845995973274⟩,⟨554790574172944938854405088184731347,555797606862893782353441416146043926⟩,⟨64618709064917845841705257633388674,64856027867215378436880614220647948⟩,⟨2487595742956171695965761820302448,2502899176788267082231313087050372⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P301


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P302
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨307977701940338612568060095697659260491,307977701940338612568060095697659260492⟩,⟨554359863492609502622508172255786668883,554359863492609502622508172255786668886⟩,⟨680938698990088672387980871587524624945,681246676692029011000548931683222284209⟩,⟨615955403880677225136120191395318520982,615955403880677225136120191395318520984⟩⟩
def K : DyadicBox := ⟨2743378380215577452041619949949621642068,2749674532060146095579693246016513383453⟩
def obs : Array DyadicBox := #[⟨10697227277081254126467494282132551243,10738930416031757513291464470812856959⟩,⟨9573635717353557180899381602130253006,9591794572437156987612927268238739017⟩,⟨1591161279400736509235604218846282096,1592858662701216119811535449002694204⟩,⟨812562545717908813490283258351963747,813414891541118809317017109516459645⟩,⟨537050099862679973999122945872277379,538051943029691751504408748129780757⟩,⟨61186992414862986656523780560903343,61414595298240747845757869107342608⟩,⟨2340304878420356914158774208529637,2354698706485296471089391640404506⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P302


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P303
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨312537202444902114923975953148506301575,312537202444902114923975953148506301576⟩,⟨562566964400823806863156715667311342834,562566964400823806863156715667311342837⟩,⟨691019754605678576096910832411347432782,691332291808123478211834808364495939087⟩,⟨625074404889804229847951906297012603150,625074404889804229847951906297012603152⟩⟩
def K : DyadicBox := ⟨2912211216803777313700852300542934058938,2919052573677870333684808434776348148800⟩
def obs : Array DyadicBox := #[⟨10593909447153341907395769514323380451,10636425790610618821081228711687175936⟩,⟨10031646053179565772747811070673773500,10050806712376659819123590004537786611⟩,⟨1865313632052077720163663398223277914,1867238280111713990509131848250350932⟩,⟨777678860445476804726452569250492547,778458539543614702665940404647709747⟩,⟨563581016956555288588628714049350320,564589818996403794286138839987235912⟩,⟨66391232039402559350239684585938864,66633434451436620617188927707415055⟩,⟨2565112473008299957452391834357007,2580891621108730205311701787163885⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P303
