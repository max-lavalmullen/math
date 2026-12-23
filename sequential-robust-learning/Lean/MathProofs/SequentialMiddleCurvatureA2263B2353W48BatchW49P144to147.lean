import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P144
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨226230450518783080546990809990463112861,226230450518783080546990809990463112862⟩,⟨511959509524006111277840203008418024403,532320250070696588527069375907559704565⟩,⟨500195526097029391089396680888913942535,500421756547548174169943671698904405651⟩,⟨221086911960997121927942423628556151810,221186906041486039667394229338021803628⟩⟩
def K : DyadicBox := ⟨2182572629049308379381349929404633719159,2185757921233556397986319964724757174327⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-81018905630103466079075760905006021,-77477744284975223372048559033125002⟩
def obs : Array DyadicBox := #[⟨-2042522801860293984930335351453304495,-1840652461463241717991287054778956661⟩,⟨-5464547139339905217664278948261409029,-5290317627125625452206102836190031981⟩,⟨-3755153926155571638442100209194884541,-3622724131162870109981640563574205708⟩,⟨-1162534900235053582545634160031972030,-1126695934106014151694166139773887905⟩,⟨-118976120101112368757421586141116085,-115085179321926774074892134843090281⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P144



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P145
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨237790958918860278721247291052857175487,237790958918860278721247291052857175488⟩,⟨538120940033380810746182619652615788126,559522126336078235831094875847372933924⟩,⟨525755810169600076252677760517867215001,525993601128518936531399007808920072180⟩,⟨256741377667962225850082070543645091750,256857497694044524459693143393280390309⟩⟩
def K : DyadicBox := ⟨2444254170787760808296471961924267676083,2448072165015292122237607506683180063645⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-92045397354091090678410734152394076,-87905993647609290386062192155953527⟩
def obs : Array DyadicBox := #[⟨-2445287015403586262616121093236511316,-2199273058837586860825461360023051265⟩,⟨-6189692722428284556863956831544450328,-6018960594084734825623662910440758887⟩,⟨-4105381049174506595608036813819099675,-3946311914085845723145771767112399031⟩,⟨-1362491013964014513604115791879097596,-1302084938166685396283181733363351572⟩,⟨-148057330206242277622249212882614747,-143396324723889373919537452319047877⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P145



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P146
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨224108930509474809980638396736296042924,224108930509474809980638396736296042925⟩,⟨507158509742941494986184691814237945136,527328313488794227884442147520504589003⟩,⟨495504845356448804867191495183950550904,495728954286958279677172133580686846951⟩,⟨214925201115094245138878150049971331482,215022408352143134440162129312770956697⟩⟩
def K : DyadicBox := ⟨2138996126611257028780292040718310520661,2142078735140694887318612056795017660532⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-73263792101136166107075784331448510,-70057896632302355426039531677412864⟩
def obs : Array DyadicBox := #[⟨-1974243262539584540054643810408786704,-1779647768177207570191363100842570104⟩,⟨-5337330219465959221540801075212646517,-5163648918754032930001509545430306899⟩,⟨-3685012240844239796699666700018690242,-3557762537894058306073220553845511143⟩,⟨-1128731294876977204732526926713993073,-1092421842347228050744419133262473401⟩,⟨-114185533186532027052819755018895431,-110442248167123197764607422762618446⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P146



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P147
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨239912478928168549287599704307024245424,239912478928168549287599704307024245425⟩,⟨542921939814445427037838130846795867393,564514062917980596473722104234428049486⟩,⟨530446490910180662474882946222830606632,530686403389108831024170545927137630881⟩,⟨263674643258497666095143758314528231159,263793899089912635641093619806303232628⟩⟩
def K : DyadicBox := ⟨2497107725534721532709099115767888852029,2501056688266441805221317503575870507331⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-87170857255435110937951878636924756,-83324442060574702222215664115406059⟩
def obs : Array DyadicBox := #[⟨-2524746660686621617958250911327239179,-2269702517983861878142178957034805670⟩,⟨-6329786329619639911016235663762261816,-6160910637872998595725150246332145180⟩,⟨-4163208790407376402338245204368258796,-3999777663800655715783024460545493559⟩,⟨-1391127174219298026134587623875414599,-1340680603328635675433348345413279022⟩,⟨-153958045208799357674970637905247504,-149170648922861799543488811061103869⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P147
