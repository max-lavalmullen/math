import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P144
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨226230450518783080546990809990463112861,226230450518783080546990809990463112862⟩,⟨468297032573880976732270976680258643621,489788925373165369384235103629352639347⟩,⟨500195526097029391089396680888913942535,500421756547548174169943671698904405651⟩,⟨221086911960997121927942423628556151810,221186906041486039667394229338021803628⟩⟩
def K : DyadicBox := ⟨2182572629049308379381349929404633719159,2185757921233556397986319964724757174327⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-83453045302990549180252334782141355,-79474373741794756522679318549486730⟩
def obs : Array DyadicBox := #[⟨-2046691243911857549107118495762924706,-1833097362260085900952623223162577243⟩,⟨-5581427010147931097430838025291227838,-5373848615616490754420080090019188204⟩,⟨-3992167959138242035471219352561190498,-3841797379590521024081504976894279944⟩,⟨-1188854011897647698920024690370492738,-1148986294443985555002066737227495267⟩,⟨-111459821398944035207234007320650643,-106873413623384558052445679620005366⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P144



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P145
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨237790958918860278721247291052857175487,237790958918860278721247291052857175488⟩,⟨492227284962040776952981892479414353257,514817426059332503431500385129435784933⟩,⟨525755810169600076252677760517867215001,525993601128518936531399007808920072180⟩,⟨256741377667962225850082070543645091750,256857497694044524459693143393280390309⟩⟩
def K : DyadicBox := ⟨2444254170787760808296471961924267676083,2448072165015292122237607506683180063645⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-95000736649997581758213976205314565,-90394299684531286975007805860222152⟩
def obs : Array DyadicBox := #[⟨-2467493048829659091957648033146458502,-2209450781269689347658304322312485281⟩,⟨-6282878683851144860673591462145747771,-6077419113956395789451159198195555202⟩,⟨-4410302481679971222376060305643725703,-4220268749870266462810146976098151408⟩,⟨-1408782007171503631962593034448235350,-1354911611381904237202496263458949532⟩,⟨-139012689583607517872546819316226715,-133228028051286800088829649570009457⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P145



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P146
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨224108930509474809980638396736296042924,224108930509474809980638396736296042925⟩,⟨463905486154612856659921481244132808852,485195834553012963608082128934080932934⟩,⟨495504845356448804867191495183950550904,495728954286958279677172133580686846951⟩,⟨214925201115094245138878150049971331482,215022408352143134440162129312770956697⟩⟩
def K : DyadicBox := ⟨2138996126611257028780292040718310520661,2142078735140694887318612056795017660532⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-75427421974915946946470402833868247,-71829790325209636108844098904629465⟩
def obs : Array DyadicBox := #[⟨-1976667266945752181588672117364849258,-1770490273491696498005117746081272133⟩,⟨-5455943533570264271259675227903652223,-5249630888839322141584713313440990167⟩,⟨-3909643556632687613624786960824913430,-3766359559374575642799751040109577777⟩,⟨-1151745251645535530664703809900563778,-1110875535913534232388468184410639098⟩,⟨-106960527099139931165627035192923998,-102580910570891752521736068248506477⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P146



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P147
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨7,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨239912478928168549287599704307024245424,239912478928168549287599704307024245425⟩,⟨496618831381308897025331387915540188027,519410516879484909207653359824707491346⟩,⟨530446490910180662474882946222830606632,530686403389108831024170545927137630881⟩,⟨263674643258497666095143758314528231159,263793899089912635641093619806303232628⟩⟩
def K : DyadicBox := ⟨2497107725534721532709099115767888852029,2501056688266441805221317503575870507331⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-90106990637575921827179820013770468,-85620338679132176340279110056011571⟩
def obs : Array DyadicBox := #[⟨-2552243453209504692516974557195461352,-2285209690682083133787571927488906177⟩,⟨-6415715403639993919237105987852801701,-6212466152854037563154887106058153632⟩,⟨-4480207651460091164054642083826544320,-4282923022784840884097333445011851625⟩,⟨-1460512555945514819183322219809408147,-1384549743198406452238679790401398954⟩,⟨-144660520478560749543634171014095504,-138647626234675792938002125550878745⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P147
