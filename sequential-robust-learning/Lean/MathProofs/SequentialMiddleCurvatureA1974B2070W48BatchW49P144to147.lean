import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P144
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨226230450518783080546990809990463112861,226230450518783080546990809990463112862⟩,⟨446578909324077800999759858921174184787,468297032573880976732270976680258643625⟩,⟨500195526097029391089396680888913942535,500421756547548174169943671698904405651⟩,⟨221086911960997121927942423628556151810,221186906041486039667394229338021803628⟩⟩
def K : DyadicBox := ⟨2182572629049308379381349929404633719159,2185757921233556397986319964724757174327⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-84502073679233034496018368029749699,-80332713820902238845290286384194825⟩
def obs : Array DyadicBox := #[⟨-2026190606699916047467537061314511857,-1810076594864744496304728965995314350⟩,⟨-5639611030700205620521490808420362478,-5412916696392906552323226925366612000⟩,⟨-4113819031777970699352880506277220097,-3957865175537526985220559303888136992⟩,⟨-1196121235606176105849404386104438932,-1154173190687698278964801734377824387⟩,⟨-107273737661855094464642407647359795,-102463728826216500590979818787239485⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P144



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P145
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨237790958918860278721247291052857175487,237790958918860278721247291052857175488⟩,⟨469399352905830190195742152538340064411,492227284962040776952981892479414353261⟩,⟨525755810169600076252677760517867215001,525993601128518936531399007808920072180⟩,⟨256741377667962225850082070543645091750,256857497694044524459693143393280390309⟩⟩
def K : DyadicBox := ⟨2444254170787760808296471961924267676083,2448072165015292122237607506683180063645⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-96290517900095496608643266087550140,-91434366814800633674211866564248108⟩
def obs : Array DyadicBox := #[⟨-2443537077748171727165577322630502897,-2183812578092030470288875598318685206⟩,⟨-6329809595773910750139990220737214310,-6101235702064107223959945867279254300⟩,⟨-4574123773827457618691756195922280412,-4372453980273687182649857193904053467⟩,⟨-1426930287227603135515898352741389810,-1371219171668249102828719288420887275⟩,⟨-133758285143873021985974401139820336,-127585025375015953060180413734104023⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P145



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P146
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨224108930509474809980638396736296042924,224108930509474809980638396736296042925⟩,⟨442391028825703274901780195157448388731,463905486154612856659921481244132808855⟩,⟨495504845356448804867191495183950550904,495728954286958279677172133580686846951⟩,⟨214925201115094245138878150049971331482,215022408352143134440162129312770956697⟩⟩
def K : DyadicBox := ⟨2138996126611257028780292040718310520661,2142078735140694887318612056795017660532⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-76357811128470394235443911901421691,-72593554622470209405176217857395156⟩
def obs : Array DyadicBox := #[⟨-1957147849054867861426169380896185470,-1748375774715497409666777329060398125⟩,⟨-5514768663669325156292469420965054610,-5290170722634395737309645450846676977⟩,⟨-4024013756397424455572031882248094665,-3875975588220609016264139397310447060⟩,⟨-1157500339912365834426875969972524075,-1114630542535860903332679510534241920⟩,⟨-102961017527419134342151905347983521,-98379560714213889629571717684566486⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P146



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P147
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨239912478928168549287599704307024245424,239912478928168549287599704307024245425⟩,⟨473587233404204716293721816302065860466,496618831381308897025331387915540188030⟩,⟨530446490910180662474882946222830606632,530686403389108831024170545927137630881⟩,⟨263674643258497666095143758314528231159,263793899089912635641093619806303232628⟩⟩
def K : DyadicBox := ⟨2497107725534721532709099115767888852029,2501056688266441805221317503575870507331⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-91283933708683593278004548517027621,-86663379063045080046144887880503283⟩
def obs : Array DyadicBox := #[⟨-2528176165572191190552943635607738477,-2259707438055112485535162878235866747⟩,⟨-6458938516698578968947228566302564761,-6232000055502189696280063011006380140⟩,⟨-4652033720961971555706082239974850420,-4441694528703124558809963642202389794⟩,⟨-1471606330820643307000942192503243175,-1411881821884587141600989928906642591⟩,⟨-139205818664254981870373988444293572,-132763478994521514370400191327716393⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P147
