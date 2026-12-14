import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P300
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨309491551435457666940970930274834247018,309491551435457666940970930274834247019⟩,⟨835627188875735700740621511742052466948,835627188875735700740621511742052466953⟩,⟨684285820223796901606486726837658520156,684595311775232359273427697767933354407⟩,⟨618983102870915333881941860549668494036,618983102870915333881941860549668494038⟩⟩
def K : DyadicBox := ⟨2798047753995629286869402207098502094373,2804519442064243725780108647133875763064⟩
def obs : Array DyadicBox := #[⟨1268265975300875941331247750236950110,1277163942500981699075744133376608099⟩,⟨3858023158873204771150376977467195222,3874903689280518166169262219414161664⟩,⟨5448395450385755459656632862396435129,5460272547201099573126748183814045771⟩,⟨2360438104988852645269592642557105323,2362650919553988007993029219045635557⟩,⟨140111538290547965059696562715628369,140192547272233619862227868466274365⟩,⟨149160940313992353944565085571399292,149318749735094206777693432808724305⟩,⟨15695500239709785250053042452008765,15735066828266097966534658126026256⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P300


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P301
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨311023352949783060551065118571331315048,311023352949783060551065118571331315049⟩,⟨839763052964414263487875820142594550629,839763052964414263487875820142594550634⟩,⟨687672633371970346878404977161213537570,687983656724920129938956042279784868889⟩,⟨622046705899566121102130237142662630096,622046705899566121102130237142662630098⟩⟩
def K : DyadicBox := ⟨2854755530483029819733902353478611855561,2861410324085943228784341745836982842595⟩
def obs : Array DyadicBox := #[⟨1221026971520357026572264765674597104,1229703156203340790704825883125639994⟩,⟨3786038025101712789813570602425589166,3802881612618722697254259228417690577⟩,⟨5433865128232033709766205768923029199,5445931401230398961023354412542660667⟩,⟨2426389098293353754404755055481354110,2428689888288082312853251809111493063⟩,⟨139983817230464977754656305939806078,140062912819772056502948889992772817⟩,⟨150007238300589397937385875595075505,150162335216914812727497365356093045⟩,⟨16152360995986803667273811023628248,16192429463038545528943108943512822⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P301


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P302
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨307977701940338612568060095697659260491,307977701940338612568060095697659260492⟩,⟨831539795238914253933762258383680003325,831539795238914253933762258383680003330⟩,⟨680938698990088672387980871587524624945,681246676692029011000548931683222284209⟩,⟨615955403880677225136120191395318520982,615955403880677225136120191395318520984⟩⟩
def K : DyadicBox := ⟨2743378380215577452041619949949621642068,2749674532060146095579693246016513383453⟩
def obs : Array DyadicBox := #[⟨1316240151454545711525049940319932384,1325358707692178588926714649028391959⟩,⟨3929127451774555767879414876125434197,3946037787881263087914453763301874764⟩,⟨5460637284898657292291203544038535733,5472326329395883522758963032329658640⟩,⟨2293952545209999753895798193224951057,2296079541350090144239389021894383622⟩,⟨141338913033946124029559011304213476,141422545556573895753268133099301344⟩,⟨148195029420734326611684854044206594,148355382495339038753922881734009954⟩,⟨15252312703346843794819343943424792,15291361973726648050140265158832614⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P302


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P303
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨312537202444902114923975953148506301575,312537202444902114923975953148506301576⟩,⟨843850446601235710294735073500967014252,843850446601235710294735073500967014256⟩,⟨691019754605678576096910832411347432782,691332291808123478211834808364495939087⟩,⟨625074404889804229847951906297012603150,625074404889804229847951906297012603152⟩⟩
def K : DyadicBox := ⟨2912211216803777313700852300542934058938,2919052573677870333684808434776348148800⟩
def obs : Array DyadicBox := #[⟨1175617481259296883814464938831161909,1184076045552832364946110082116919673⟩,⟨3714904436588854924910869848775926908,3731704794013672480530296342815895637⟩,⟨5417456704933823038155139813173792598,5429708748441116754519755547504534914⟩,⟨2490139498296120130157071339607192971,2492528313136524057152188936529494847⟩,⟨141012086677484570661446471995239068,141090043431581468968932229252629168⟩,⟨150706506772832228636933545844150508,150858790806216457448647222275825408⟩,⟨16611969595243635695569139217732081,16652511133237462230889542536727874⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P303
