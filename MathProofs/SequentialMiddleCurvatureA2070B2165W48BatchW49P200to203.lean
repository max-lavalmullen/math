import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P200
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨323631321799826183698148434319394649275,323631321799826183698148434319394649276⟩,⟨669916836125640200255167259041146923998,700661811696623687706491360301489415684⟩,⟨715548852499415692156606188280181569546,715872483821215518340304336714500964199⟩,⟨647234253973026048201202190973080590457,647526987692597747001835932352987004122⟩⟩
def K : DyadicBox := ⟨6760127674597254292201572955913560927673,6776921976099372253831853040099789436400⟩
def mask : ℕ := 1267650600228229395997735780351
def R : DyadicBox := ⟨-223713208866691480029064556662559725,-196606999021633539456835149488705508⟩
def obs : Array DyadicBox := #[⟨-7532552394873309560467289776251746790,-6459784875977138854812307211611241900⟩,⟨-16163331692089674426091457054127303962,-14164632287786631548328699378522395477⟩,⟨-5592664161131882236226987595350889648,-5086716728952264201062887856366388308⟩,⟨-2406177136191448734431477748578867855,-2122107919669379958890736911249076671⟩,⟨-525120522339937429150581854385345094,-482686624437488976455833323877617417⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P200



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P201
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨325998651412874519277384907141253754412,325998651412874519277384907141253754413⟩,⟨674817208424650254904186757782395271631,705787080308873334235538323960814378305⟩,⟨720783018273865562122298029689312051004,721109016925278436641575414596453304762⟩,⟨661541758048411094610774224735689334634,661840962823647825092280680739640347462⟩⟩
def K : DyadicBox := ⟨6983185097905978085312037071131207970841,7000739167171699560807027555098074945914⟩
def mask : ℕ := 1267650600228229400396856033279
def R : DyadicBox := ⟨-226505896154236126834333229086510506,-201359855165467905977675825810291121⟩
def obs : Array DyadicBox := #[⟨-7692485405896186284295467289309759540,-6576770178676393300942493277352536892⟩,⟨-16425594951138401067986375662748834775,-14692830520954794726529188805724082823⟩,⟨-5565951340486348937091048623427350121,-5142153282069518970972977507857754512⟩,⟨-2392176662548577043376797770262253075,-2102660930017524462708119148891859021⟩,⟨-545848728122243920920840921987522064,-486034092068411677977399470785223680⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P201



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P202
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨321291736216460372394558962700124215552,321291736216460372394558962700124215553⟩,⟨665073893968072970856737052789257126191,695596608908636706234220154245768926673⟩,⟨710376028774593883364369866529974640585,710697320510810343736764425492674764804⟩,⟨633298586755386960198135392290374916142,633585017595167777457383757461017329052⟩⟩
def K : DyadicBox := ⟨6548207423115180878127002359579961629419,6564286079063131851954730530630382656683⟩
def mask : ℕ := 1267650600228229395997735780351
def R : DyadicBox := ⟨-214236201894335375151899234019260152,-188810925829564983754391147929985619⟩
def obs : Array DyadicBox := #[⟨-7373334907218682007029410694372875421,-6341627427869887303361562370893959725⟩,⟨-15719186472983541632383604473471714588,-13813813079451590863067776944420462737⟩,⟨-5573288281182856180873443323443394300,-5078360228398016829273258563919440382⟩,⟨-2417336334943599626668444709398059957,-2139147005853309852754917089666910965⟩,⟨-512363037345971956473146251808577071,-472847039865723817877474159384055282⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P202



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P203
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2070 1000).hull (ratio 2165 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨328338236996240330580974378760524188136,328338236996240330580974378760524188137⟩,⟨679660150582217484302616964034285069440,710852283096860315707809530016534867318⟩,⟨725955841998687370914534351439518979968,726284180235683611245115325818279504160⟩,⟨675887225754979458546535679600515927099,676192918756225491770663465977540131511⟩⟩
def K : DyadicBox := ⟨7212535011740447631597820964243619802817,7230877025881908548658505081559857707225⟩
def mask : ℕ := 1267650600228229398197832777727
def R : DyadicBox := ⟨-225824265504589856642330209239546069,-199688168461428572088642950913622854⟩
def obs : Array DyadicBox := #[⟨-7849138884649464857968088273704621494,-6689592049320557052461174121318364201⟩,⟨-16887564132355751599250437040208424415,-15069654942618361525322294736870762175⟩,⟨-5633428659470821727586017897468990424,-5114613381394291288829906520674702471⟩,⟨-2375725484071460052184570947184382860,-2081354338342482442230622073996104093⟩,⟨-558657005047730020509479303288792964,-494753476487164989206029249350074026⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2070B2165W48.P203
