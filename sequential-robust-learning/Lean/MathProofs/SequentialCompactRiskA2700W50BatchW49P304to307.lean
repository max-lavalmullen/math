import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P304
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨306517287710242446689640927608778819595,306517287710242446689640927608778819596⟩,⟨827596676817654606062030504543702812906,827596676817654606062030504543702812910⟩,⟨677709723127346049630796090943009970124,678016240415056292077485731870618748947⟩,⟨613034575420484893379281855217557639190,613034575420484893379281855217557639192⟩⟩
def K : DyadicBox := ⟨2691898011098723657865815379833891289953,2698029769912284938329212386806149282258⟩
def obs : Array DyadicBox := #[⟨1363746292617920586999051968292828609,1373078824988113684235618369549635737⟩,⟨3997644082804835431992902355590906146,4014576879393311142354080306154955020⟩,⟨5470385046496215874121382476309370414,5481891732571077226826930669331022862⟩,⟨2228702056795695058698105407579432467,2230747369501689321624325488674977413⟩,⟨143505779109609987821725610725785616,143592612201156670807166734991318450⟩,⟨147148225589663428726423980341173346,147310899269688749417058291791619584⟩,⟨14832784072968990650018291886276016,14871315703916543939591797150358788⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P304


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P305
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨313997616674998280802395121237386742471,313997616674998280802395121237386742472⟩,⟨847793565022495358166466827340944204671,847793565022495358166466827340944204676⟩,⟨694248730468421198854095613055862087603,694562728085096197134898008177099474349⟩,⟨627995233349996561604790242474773484942,627995233349996561604790242474773484944⟩⟩
def K : DyadicBox := ⟨2969006679275498647282562005374731268395,2976033467044334686808975541219828946963⟩
def obs : Array DyadicBox := #[⟨1133000047030215051264857685073309985,1141250286488348720430739414267395735⟩,⟨3646330375441870515187871560028271290,3663082691097094047275366747275803720⟩,⟨5399761154606925141286533058445421489,5412191199780761638943681909822587377⟩,⟨2550191338253690393676967835083850343,2552666049161341096260359142420825704⟩,⟨143136023332759110731805113505467381,143213605865050438687342258613624255⟩,⟨151244885541934648722138449942174754,151394336430798897335088445760865748⟩,⟨17062761597899316693853607698724371,17103736435807667662245784399934744⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P305


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P306
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨305144539468925330440824660209023656695,305144539468925330440824660209023656696⟩,⟨823890256566098392190226582564363873076,823890256566098392190226582564363873080⟩,⟨674674576765793905604663323722151304952,674979721305262830935104148382360328612⟩,⟨610289078937850660881649320418047313390,610289078937850660881649320418047313392⟩⟩
def K : DyadicBox := ⟨2644606154830904405060798855568379342663,2650587682994591857514457275947839761123⟩
def obs : Array DyadicBox := #[⟨1409506793244913846456161710560602982,1419041373680175693231459748572087917⟩,⟨4061940439057143355747263169187686034,4078888739451070460039558824316060056⟩,⟨5477642939014015462036943286779739561,5488977440131067001303107810863485771⟩,⟨2166483177784306040822523402334638536,2168452741477152054083200730937436916⟩,⟨146371701655317875542898120181070197,146462123171884588298999389179538890⟩,⟨146067346643327376539506351962007283,146232079092597741009152513139907523⟩,⟨14445750115770584863486415517493843,14483779847169562660334454640598233⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P306


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P307
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨315370364916315397051211388637141905371,315370364916315397051211388637141905372⟩,⟨851499985274051572038270749320283144501,851499985274051572038270749320283144506⟩,⟨697283876829973342880228380276720752775,697599247194889658277279591665357894684⟩,⟨630740729832630794102422777274283810742,630740729832630794102422777274283810744⟩⟩
def K : DyadicBox := ⟨3023650561403843180821911157813514526615,3030856686563955584923257567194465123858⟩
def obs : Array DyadicBox := #[⟨1093993965866653168146631929897302511,1102049949271047644151891381112273972⟩,⟨3581951235044255823195219144332768924,3598652719615323164964755890973606162⟩,⟨5381510250572621640292472425714698752,5394106445596378714673474508250161982⟩,⟨2605259866607420922845552810785292437,2607816161587616274300660461056786147⟩,⟨146179468375491758850687051669196202,146257359412023516558757134541977199⟩,⟨151622964241433063873853789735328193,151769649632616759603097280743936322⟩,⟨17492908531438244674586324729080916,17534268748829408707798044707727463⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P307
