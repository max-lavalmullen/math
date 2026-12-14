import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P200
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨323631321799826183698148434319394649275,323631321799826183698148434319394649276⟩,⟨638848229232856886620145009346485037668,669916836125640200255167259041146924002⟩,⟨715548852499415692156606188280181569546,715872483821215518340304336714500964199⟩,⟨647234253973026048201202190973080590457,647526987692597747001835932352987004122⟩⟩
def K : DyadicBox := ⟨6760127674597254292201572955913560927673,6776921976099372253831853040099789436400⟩
def mask : ℕ := 1267650600228229379415202594815
def R : DyadicBox := ⟨-225101529534955618685140288218129660,-198709078523366638009304850026082060⟩
def obs : Array DyadicBox := #[⟨-8048349836127823273236425140835052077,-7010752040129059879939897891577172001⟩,⟨-15467859323250604177373985127445665587,-13620420869133329534584556845278765430⟩,⟨-5662017880723838781996070348933918714,-5125265953223228068338062620109894069⟩,⟨-2693363397421204007362192894197257998,-2380572457544137973290227968019254125⟩,⟨-548205566940366617090318165627330757,-481664898081632422526898330106891416⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P200



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P201
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨325998651412874519277384907141253754412,325998651412874519277384907141253754413⟩,⟨643521337889014301053557806696834911209,674817208424650254904186757782395271635⟩,⟨720783018273865562122298029689312051004,721109016925278436641575414596453304762⟩,⟨661541758048411094610774224735689334634,661840962823647825092280680739640347462⟩⟩
def K : DyadicBox := ⟨6983185097905978085312037071131207970841,7000739167171699560807027555098074945914⟩
def mask : ℕ := 1267650600228229379415202594815
def R : DyadicBox := ⟨-229445346288579630502186270886335244,-202171116444288118565736257152326092⟩
def obs : Array DyadicBox := #[⟨-8251160824769627165240810172700103005,-7170849970877010227580648453742611913⟩,⟨-15898668718440991579800359389735860937,-13961460424141429107719914125976045028⟩,⟨-5658859904610381941773693153462616361,-5114554749422168238102187927549338168⟩,⟨-2687459142689744779727899019474016836,-2366242844007901207125901979433737583⟩,⟨-549256903698447591510028285782013782,-504181292789858766333660758845471426⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P201



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P202
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨321291736216460372394558962700124215552,321291736216460372394558962700124215553⟩,⟨634229887291292775106859392370045201499,665073893968072970856737052789257126195⟩,⟨710376028774593883364369866529974640585,710697320510810343736764425492674764804⟩,⟨633298586755386960198135392290374916142,633585017595167777457383757461017329052⟩⟩
def K : DyadicBox := ⟨6548207423115180878127002359579961629419,6564286079063131851954730530630382656683⟩
def mask : ℕ := 1267650600228229313444504928255
def R : DyadicBox := ⟨-215626694970485576626823495389365628,-190823598209617560055526065216553083⟩
def obs : Array DyadicBox := #[⟨-7848801410297280625776219771449693834,-6851782109709661593166337594763417010⟩,⟨-15055161536794149179668434751396864691,-13293481362404611851205456316230173753⟩,⟨-5667814082859049364474253260747406840,-5135089187195111797774239951785055307⟩,⟨-2696128720924445277542864177256500119,-2392086537631356417687032480395945316⟩,⟨-532672902968004351743881371451498823,-470184074750535731248537642109062061⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P202



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P203
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨328338236996240330580974378760524188136,328338236996240330580974378760524188137⟩,⟨648139679830578412566843423673274747380,679660150582217484302616964034285069444⟩,⟨725955841998687370914534351439518979968,726284180235683611245115325818279504160⟩,⟨675887225754979458546535679600515927099,676192918756225491770663465977540131511⟩⟩
def K : DyadicBox := ⟨7212535011740447631597820964243619802817,7230877025881908548658505081559857707225⟩
def mask : ℕ := 1267650600228229379483922071551
def R : DyadicBox := ⟨-227942606860185994275072368716488803,-201157580847380328204406391487499869⟩
def obs : Array DyadicBox := #[⟨-8452264453860114921491920454401648787,-7328069558868757058094035882457181674⟩,⟨-16255050186361004018461514985638084573,-14376250435112859408512005529813076675⟩,⟨-5656878680780642861589428543946669961,-5105106281642279674496078351556878545⟩,⟨-2678575727422358263583852175912109837,-2349497168129077043202046228355540173⟩,⟨-574157645237467986314114040998235893,-507753367434439828841350793671420104⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1974B2070W48.P203
