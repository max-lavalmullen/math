import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P144
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨226230450518783080546990809990463112861,226230450518783080546990809990463112862⟩,⟨489788925373165369384235103629352639343,511959509524006111277840203008418024407⟩,⟨500195526097029391089396680888913942535,500421756547548174169943671698904405651⟩,⟨221086911960997121927942423628556151810,221186906041486039667394229338021803628⟩⟩
def K : DyadicBox := ⟨2182572629049308379381349929404633719159,2185757921233556397986319964724757174327⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-82362571935954772985651856955841101,-78423688710589465669443029346435905⟩
def obs : Array DyadicBox := #[⟨-2057118396489778473055631174540849501,-1838152527758435121865869586363840852⟩,⟨-5526892466342053326199704235397955823,-5328845431430855896508619194331234435⟩,⟨-3873953136626560386816267949157253374,-3725185140579098245382757243565026008⟩,⟨-1178282323845295125569279715705507920,-1138706143970877463871405937968940441⟩,⟨-115521415326446712539265968060932825,-111041734590304230211043394042147949⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P144



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P145
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨237790958918860278721247291052857175487,237790958918860278721247291052857175488⟩,⟨514817426059332503431500385129435784929,538120940033380810746182619652615788130⟩,⟨525755810169600076252677760517867215001,525993601128518936531399007808920072180⟩,⟨256741377667962225850082070543645091750,256857497694044524459693143393280390309⟩⟩
def K : DyadicBox := ⟨2444254170787760808296471961924267676083,2448072165015292122237607506683180063645⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-93654004156726131653372140141726893,-89114713665661157843342178772510426⟩
def obs : Array DyadicBox := #[⟨-2473815095908022941820853936463542011,-2207980122627160080933075848738875031⟩,⟨-6240284432434770421051248396253617192,-6046708178619598838631186497567349999⟩,⟨-4255709997095429461406780594083899512,-4072291669541190872506534003815817042⟩,⟨-1386174532779747471336186316462572790,-1331729439292941396285614584621199151⟩,⟨-143977280142445057288648082242282724,-138457240356913916179953443926919234⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P145



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P146
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨224108930509474809980638396736296042924,224108930509474809980638396736296042925⟩,⟨485195834553012963608082128934080932930,507158509742941494986184691814237945140⟩,⟨495504845356448804867191495183950550904,495728954286958279677172133580686846951⟩,⟨214925201115094245138878150049971331482,215022408352143134440162129312770956697⟩⟩
def K : DyadicBox := ⟨2138996126611257028780292040718310520661,2142078735140694887318612056795017660532⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-74460250446477399552518349360991769,-70895088424251721550089596938731695⟩
def obs : Array DyadicBox := #[⟨-1987203447771117560810043076452952066,-1776000064946577620939112981896572390⟩,⟨-5400559305248742763321557816457743212,-5203234959041206416801667459255437971⟩,⟨-3797929623309619716420244068628598621,-3655596511497294472169294276599179229⟩,⟨-1142835398500220994268891337770074038,-1102389852157840971556786135412345998⟩,⟨-110855980016501827856431424067120137,-106563799151907830720201175523198954⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P146



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P147
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨239912478928168549287599704307024245424,239912478928168549287599704307024245425⟩,⟨519410516879484909207653359824707491342,542921939814445427037838130846795867397⟩,⟨530446490910180662474882946222830606632,530686403389108831024170545927137630881⟩,⟨263674643258497666095143758314528231159,263793899089912635641093619806303232628⟩⟩
def K : DyadicBox := ⟨2497107725534721532709099115767888852029,2501056688266441805221317503575870507331⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-88806282801090640652151791713973125,-84404589469208953373826135348461163⟩
def obs : Array DyadicBox := #[⟨-2556966573152474336110845153927466255,-2281583365330247854995764168024744732⟩,⟨-6376826521687731321815209786020061859,-6185716026612433017393582935299673411⟩,⟨-4318982936826355969775311876760463688,-4129528057408569387277802446274467538⟩,⟨-1433483647213226829874890843950974829,-1359789303292302769516191826351006488⟩,⟨-149782705885331669457378117562745121,-144075533268733316313469089344582683⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P147
