import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P128
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨6,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨123742144647229605700580229667954669343,123742144647229605700580229667954669344⟩,⟨334103790547519935391566620103477607226,334103790547519935391566620103477607230⟩,⟨273593881815024658203982887795847773917,273717623959671887809683468025515728590⟩,⟨247484289294459211401160459335909338686,247484289294459211401160459335909338688⟩⟩
def K : DyadicBox := ⟨511819005518234730751409186231653599511,512214956557781624714062080157664630263⟩
def obs : Array DyadicBox := #[⟨4517777646723551665741181536157080228,4523449756179209174739467026559487490⟩,⟨1776998702284055130029572774489616788,1780064128397361216066068270872985588⟩,⟨852840319009069180238369175362438113,854384019456315485311223598546407452⟩,⟨468931910815123281590849685471387230,469673802334821078380431184140236452⟩,⟨120851119689602649592262362346652542,121068286452441081001587130918978262⟩,⟨16353752711764482393741995316490270,16390146704603217284129850937871064⟩,⟨1338077149938798239044958573241281,1341758027002149390737389919612205⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P128


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P129
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨6,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨136473782998193925183176823073985727652,136473782998193925183176823073985727653⟩,⟨368479214095123597994577422299761464660,368479214095123597994577422299761464664⟩,⟨301743534209006768580003955816582443838,301880007992004962505187132639656429569⟩,⟨272947565996387850366353646147971455304,272947565996387850366353646147971455306⟩⟩
def K : DyadicBox := ⟨548893701129394936402212825670133132529,549353092465185841560169067006828499089⟩
def obs : Array DyadicBox := #[⟨5670867388456865286699545740090014671,5678641261249994710040963126871404553⟩,⟨1941043849776039180026699971620659268,1944621568473317096696480303192119905⟩,⟨725507204404937742251670796848038585,726959529454356058336350219485858282⟩,⟨492333160042304381991826125878202467,493086109160805368229887599479708054⟩,⟨132261916907062766543936177126688827,132496949539771859581931054683167624⟩,⟨17188564531867198781932783163506207,17227867275858113384843218861785714⟩,⟨1310859360276745130941233220871789,1314664212326749215861658988996212⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P129


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P130
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨6,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨122638446539215396159623427822300741653,122638446539215396159623427822300741654⟩,⟨331123805655881569630983255120212002463,331123805655881569630983255120212002467⟩,⟨271153605298205240908927398915106939794,271276243744744456305087022342929240539⟩,⟨245276893078430792319246855644601483306,245276893078430792319246855644601483308⟩⟩
def K : DyadicBox := ⟨508889489132317860850215032572834141130,509280528869045498506664832884321401802⟩
def obs : Array DyadicBox := #[⟨4413503324997306167937346721742285511,4419005103143125426122792424721424861⟩,⟨1765921616799898888415225642191086049,1768943219420271057057396354287947112⟩,⟨861873241735331019681397927212640154,863420019731406608966344167518948650⟩,⟨467054908219023980481220308826280537,467795054224620081484067421232505108⟩,⟨120063672258412539005886747861699649,120279503658675627512678038090806355⟩,⟨16310231904876185007640591458773507,16346433824839648908913588511560942⟩,⟨1342952858162214248812696009352905,1346629245350706215829691585824318⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P130


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P131
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨6,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨137577481106208134724133624919639655341,137577481106208134724133624919639655342⟩,⟨371459198986761963755160787283027069420,371459198986761963755160787283027069424⟩,⟨304183810725826185875059444697323277958,304321388206932394009783578322242917617⟩,⟨275154962212416269448267249839279310682,275154962212416269448267249839279310684⟩⟩
def K : DyadicBox := ⟨552409517180714891212862892963816704067,552875044905282077455476577924746918248⟩
def obs : Array DyadicBox := #[⟨5763639384443280589111872915956640827,5771604660832666465749488284990156227⟩,⟨1960324356395209972325910502263529472,1963948236266146859358154707721351714⟩,⟨712876752455127185184762457563473526,714316786253891011142802838951935319⟩,⟨494488635837402264280882554443437666,495241813771167094235594911882642999⟩,⟨133465756271822609217852502454163872,133702588076373097054795507784730633⟩,⟨17290882463497082356827505335858910,17330503818604426596866220101143637⟩,⟨1310926341147619349111586701930681,1314748486886864804233370186490258⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P131
