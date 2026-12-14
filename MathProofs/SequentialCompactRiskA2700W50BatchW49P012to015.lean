import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P012
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨0,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨1610166400757159299204532264293260957,1610166400757159299204532264293260958⟩,⟨4347449282044330107852237113591804583,4347449282044330107852237113591804587⟩,⟨3560077912074079210541220836352399975,3561688078474836369840425368616693240⟩,⟨3220332801514318598409064528586521914,3220332801514318598409064528586521916⟩⟩
def K : DyadicBox := ⟨370480784594590570105497574635725636507,370658999570074437830818251941300979360⟩
def obs : Array DyadicBox := #[⟨2189484320145863214326780139147,2191470424009025251168627093465⟩,⟨11033728738552892254259249137683,11043737910169995825218052031034⟩,⟨15845575855799693367448045087253,15859951072263183810899131507778⟩,⟨11889432953896960681863871776719,11900220267093976549563609257575⟩,⟨5495087339915768571149641305398,5500073748308884363184503961729⟩,⟨1671281532749884399099009205868,1672798371233585630063537043925⟩,⟨345672863009902643867507699979,345986658668586215654831940095⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P012


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P013
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨0,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨18406443418121573845699856408163692657,18406443418121573845699856408163692658⟩,⟨49697397228928249383389612302041970173,49697397228928249383389612302041970177⟩,⟨40696646397466799772842382518449924464,40715052840884921346688082374858088160⟩,⟨36812886836243147691399712816327385314,36812886836243147691399712816327385316⟩⟩
def K : DyadicBox := ⟨373119422734260269968659676518640962129,373301304001690738376590147694029426456⟩
def obs : Array DyadicBox := #[⟨3929762974208110767176385467653574,3933334369695882096248955463026536⟩,⟨16704801514392296980991785239317995,16720057033650428781584568278904207⟩,⟨22937120019644145257116991870153074,22958257615123318834711868789523506⟩,⟨16456276917647957039121547949360818,16471645859120751927086352021017003⟩,⟨7204121777360308415762973527199923,7210968332353495107096196697716022⟩,⟨2052883548711548987964222598095701,2054876529466237816560788751435482⟩,⟨393531206088304885562949552933024,393922857220048075831502979661355⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P013


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P014
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨0,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨878384602612007908983423414655976597,878384602612007908983423414655976598⟩,⟨2371638427052421354255243219571136811,2371638427052421354255243219571136815⟩,⟨1942108356375149486762349169804364255,1942986740977761494671332593219020235⟩,⟨1756769205224015817966846829311953194,1756769205224015817966846829311953196⟩⟩
def K : DyadicBox := ⟨370466543148542799303278559043066759262,370644738382142910820621595811121195383⟩
def obs : Array DyadicBox := #[⟨355062620198001564581942820090,355384698896262644653848099184⟩,⟨1791128540585484237913091261125,1792753297772140917895217179180⟩,⟨2572880765391763343683924190090,2575214709524401377216122682823⟩,⟨1930992588123037802224516590302,1932744309488928634445755990615⟩,⟨892743332729452843602107432562,893553228671188215928450141624⟩,⟨271621241408042192068673747189,271867668871061475728114922805⟩,⟨56204695558466210002924129562,56255690294377841144622634172⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P014


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P015
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨0,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨19138225216266725235920965257800977017,19138225216266725235920965257800977018⟩,⟨51673208083920158136986606196062637945,51673208083920158136986606196062637949⟩,⟨42314615953165729496621254184997960184,42333754178381996221857175150255761164⟩,⟨38276450432533450471841930515601954034,38276450432533450471841930515601954036⟩⟩
def K : DyadicBox := ⟨373335880054650063936430487404777135490,373518062833642017652622492528754995192⟩
def obs : Array DyadicBox := #[⟨4477250299179362089492711043733970,4481320048901554044855178946554274⟩,⟨18794066747660544801203388269797190,18811240669781001835535385062378854⟩,⟨25712975691974933610430592939958348,25736702817352975494293740356908511⟩,⟨18382110260217462820782395868927055,18399318504340020377895564542371832⟩,⟨8013060669195776030352481449152034,8020704257010881617676886336685933⟩,⟨2271993592772971137905596038462823,2274210976129667347158562655613622⟩,⟨433053037908376224963551841251246,433487079148112701804897549438782⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P015
