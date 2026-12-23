import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P216
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨309904866194556384671142062340507058284,309904866194556384671142062340507058285⟩,⟨585720197107711567028458497823558340155,611752205868054303340834431060160933056⟩,⟨685199659156164166507895099834861105865,685509564022358722892566241897201612927⟩,⟨568322747918766970624610278443133012612,568579791224021953424530952472279612809⟩⟩
def K : DyadicBox := ⟨5626418867884379349313910256438883624094,5639459953465467245599023489014478571235⟩
def mask : ℕ := 1267650600228205757598658813951
def R : DyadicBox := ⟨-53220192930321448312500895501740682,-48455350045523378920221119139473014⟩
def obs : Array DyadicBox := #[⟨-7242547117770777282969915381793631874,-6083733839619468570677981803868647615⟩,⟨-12316668831209956993651244836941194473,-11704133886717852716590193667488938042⟩,⟨-5951813966262613595956245666553939001,-5421524359616723806225200319396503488⟩,⟨-2872692168516604865013386252624901129,-2641517354392274907813090432528943602⟩,⟨-453790541372116807309069239950706927,-404759540832144131056257576681497395⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P216



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P217
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨339725107018144318304391279120141345403,339725107018144318304391279120141345404⟩,⟨642080452264292761595299517537067142810,670617361253816884332868384983159015829⟩,⟨751132211617117087771009118134632514685,751471936724135232089313509413752656034⟩,⟨748674058238224063872254192293205632251,749012671561714893390061634261678362084⟩⟩
def K : DyadicBox := ⟨8468896126480697243982643195372004223211,8491666809145400161375638783368905550213⟩
def mask : ℕ := 1267650600228229379145692708863
def R : DyadicBox := ⟨-67628090425371639113527955812437893,-59886647349227862738555241957592834⟩
def obs : Array DyadicBox := #[⟨-10189316101040697079475919344726350695,-8587011375939815819250609033640875645⟩,⟨-17232790208916662546994189128745106022,-15591529984805110376022163284517346231⟩,⟨-5664405741321080555210401079651244738,-5119065921903518332627247447391179717⟩,⟨-2916071039003261078983465437013046064,-2563082441375959979745632764150784695⟩,⟨-641889694861367750735088145098863723,-589060153268262432836876253406204192⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P217



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P218
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨309453888861460346983409001747016456453,309453888861460346983409001747016456454⟩,⟨584867849948160055798643013301861102695,610861976612522724945249369448610485041⟩,⟨684202548272688827180317302862653385217,684512002161550287527300711864400401677⟩,⟨565845266141313116651878253799690083717,566101188921114705578450790323344398557⟩⟩
def K : DyadicBox := ⟨5593342488824260793366174233986966346856,5606277001418545038299960764104337040946⟩
def mask : ℕ := 1267650600228205757598658813951
def R : DyadicBox := ⟨-23005087898096108537514083163463556,-20952701275772506452259256820967781⟩
def obs : Array DyadicBox := #[⟨-7199695777257795677457041419046154746,-6049694102979023082965528483899714687⟩,⟨-12259611197764755864043216091092137159,-11654143716292475952844469967161508877⟩,⟨-5955287904519452011209369393557589060,-5425004905197439605974580741718123735⟩,⟨-2868092968226012335663036626753198983,-2638992209011676899666468059466050334⟩,⟨-450804182738620408712239748049904500,-402213961434516597264509037310385420⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P218



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P219
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨340176084351240355992124339713631947235,340176084351240355992124339713631947236⟩,⟨642932799423844272825115002058764380273,671507590509348462728453446594709463845⟩,⟨752129322500592427098586915106840235336,752469498584943667454579039446553867287⟩,⟨751659561142969114899386988038195204484,751999524761758336570530989389637174286⟩⟩
def K : DyadicBox := ⟨8523888460912999635916050142993661897265,8546857054928519181494179861985041108904⟩
def mask : ℕ := 1267650600228229379145692708863
def R : DyadicBox := ⟨-29454412383591828489079439083366294,-26056669569210986180487136569676008⟩
def obs : Array DyadicBox := #[⟨-10238685986134209689050545848339193183,-8624131827972696133479847345710874885⟩,⟨-17320503463305133619714113709044842991,-15665226457402062296464577120073872131⟩,⟨-5660935051166244985200831915590736760,-5114457528228434585158430562261149811⟩,⟨-2912669311794664833461320336866077759,-2558307925195163044198313232480542259⟩,⟨-655942976439990468201448837921865373,-582812004326132706458543861743859811⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P219
