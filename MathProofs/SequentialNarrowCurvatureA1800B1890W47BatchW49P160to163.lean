import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P160
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨8,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨319931089550690121528098173627756079902,319931089550690121528098173627756079903⟩,⟨575875961191242218750576712529960943822,604669759250804329688105548156458991017⟩,⟨707367638996575858698625061890968692663,707687570086126548820153160064596448746⟩,⟨625286694930674671140612646852194151080,625569502119698042769351051486681801091⟩⟩
def K : DyadicBox := ⟨6428711727259111668345372928638508727222,6444389584023029323671606880734514394669⟩
def mask : ℕ := 1267650600228205757598659507711
def R : DyadicBox := ⟨-266099816796600653523980305692069484,-237744168861654049380115948113685950⟩
def obs : Array DyadicBox := #[⟨-8358091493263268718298434370878478364,-6878166133494849784595063025486787569⟩,⟨-13050473282290267146430735006904025094,-12197456082665612180392679379062064155⟩,⟨-6215709492821524964721767078565160281,-5569630695020507069803299208291666983⟩,⟨-3216131857935351658117082246731384013,-2917117898297085620790490657978159839⟩,⟨-515996453749690280049711235887338855,-452687448100748266567132646284986352⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P160



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P161
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨8,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨322824492411082531680498307076694986181,322824492411082531680498307076694986182⟩,⟨581084086339948557024896952738050975125,610138290656945984876141800374953523885⟩,⟨713764952720903477545581756946572614445,714087777213314560077262255253649309435⟩,⟨642405548213496838265664509418699795461,642696097986546814221460829866198076702⟩⟩
def K : DyadicBox := ⟨6686106589888178250467436297136535828054,6702650230158137441381393130387635208634⟩
def mask : ℕ := 1267650600228223771997168981503
def R : DyadicBox := ⟨-273041922961193850332513067636498955,-241770164635219601831915109325932753⟩
def obs : Array DyadicBox := #[⟨-8816352437608395807049325834925031246,-7021479141390577357006495534301680002⟩,⟨-13434176699944605534157912626043670657,-12519528602057968708443255018250811572⟩,⟨-6143524066625931348282428638209957162,-5551653184104700575229493756884425737⟩,⟨-3242050076111521209041491680593530552,-2926650683368720569816938500179100365⟩,⟨-538336223924652841214420142836400127,-470157887450875395360774187006778167⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P161



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P162
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨8,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨317071596059909685490377708315314438684,317071596059909685490377708315314438685⟩,⟨570728872907837433882679874967565989630,599265316553229305576813868715944289115⟩,⟨701045298888460314619225113085160223930,701362370484520224304715490793475538372⟩,⟨608669960765653940291321251740353866301,608945252471111042932791772433135573173⟩⟩
def K : DyadicBox := ⟨6186218106870764307325494063613493529096,6201088856816370276163258798093663344978⟩
def mask : ℕ := 1267650600227846594978620896767
def R : DyadicBox := ⟨-254166872080813068811611113238631969,-227632232253112533086329905466887462⟩
def obs : Array DyadicBox := #[⟨-8042791478822178716976760527670461238,-6629183473914060426417295242105706332⟩,⟨-12693841301759876172257303413697338383,-11884381622660266917546579806529329822⟩,⟨-6242281920953751063999121391547987663,-5623397963172505604050837208120611700⟩,⟨-3185642855595987516145464734686332355,-2902883542775852921256387754243925350⟩,⟨-504558920568102412411183388959453021,-427460162891753874184844722267802088⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P162



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P163
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨8,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨325683985901862967718218772389136627398,325683985901862967718218772389136627399⟩,⟨586231174623353341892793790300445929315,615542733354521008987433479815468225785⟩,⟨720087292829019021624981705752381083176,720412976814920884592699924524770219807⟩,⟨659627975478197674055127175379899934886,659926314680132634558996522813359862504⟩⟩
def K : DyadicBox := ⟨6953022563544281910737822420492814588476,6970473511747992329954645619396840418559⟩
def mask : ℕ := 1267650600228223490522192270847
def R : DyadicBox := ⟨-273056257449697144535559760025278139,-240401712219135708284319738210112166⟩
def obs : Array DyadicBox := #[⟨-9154552259520477670745847302664555697,-7274031454237925206757874912689293713⟩,⟨-13828754552469962311493456064409161389,-12850760402492536834681444796954877486⟩,⟨-6141964238312361700202036660844149873,-5464173097743221245094784850042290819⟩,⟨-3262623268690886879834412189454949125,-2931186951712522898377660793591474996⟩,⟨-560515110331583874394020468441807112,-487987719275787817004465900157486482⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p) = T := by decide +kernel
theorem coeff : narrowCurvCoeffW47 B W p = some K := by decide +kernel

theorem chunk00 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    narrowCurvHybridChunkW47 B W K T NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some R := by
  rw [aff,narrowCurvHybridRow_from_chunks_w47 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P163
