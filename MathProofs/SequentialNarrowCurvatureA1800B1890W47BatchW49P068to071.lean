import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P068
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨120307706471120878502193342451102749385,120307706471120878502193342451102749386⟩,⟨216553871648017581303948016411984948892,227381565230418460369145417232584196340⟩,⟨266000339007648262368349480159388178890,266120646714119383246851673501839281642⟩,⟨33249888649593900878555710321767003094,33264927043374811733769892008931981389⟩⟩
def K : DyadicBox := ⟨1005686007700757267469834067975995941028,1006447910293435084894668324599264841760⟩
def mask : ℕ := 1267650600228229400397191577599
def R : DyadicBox := ⟨-9322397605139963719866746757304675,-9059902787423179589333904540703134⟩
def obs : Array DyadicBox := #[⟨-198062626405729256804029670747201054,-184703990404277104562425696399265530⟩,⟨-666076683189472249400352957489709528,-648891154746578762390095682082626556⟩,⟨-443704320880967764520642466632327496,-435651068910416229470097731990868989⟩,⟨-102280112246950753874656875280157436,-101058135869534437077604142880713678⟩,⟨-9596392444828563177201153720351748,-9440105817044669714999003146751653⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P068



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P069
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨144356356689609037524875796662494748413,144356356689609037524875796662494748414⟩,⟨259841442041296267544776433992490547143,272833514143361080922015255692115074503⟩,⟨319171904640725581967500386420775888741,319316260997415191005025262217438383492⟩,⟨57440417860959909852829073501930021574,57466397244886169423092677786643694136⟩⟩
def K : DyadicBox := ⟨1150302604164753932710969840341944060305,1151314013759852833827399891243838268922⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-19475957236694449670073336069000592,-18889892875039721735250468024078573⟩
def obs : Array DyadicBox := #[⟨-413941359453474771908291261765683120,-381240259038098650920589740587877061⟩,⟨-1398155093407165523100355208407566142,-1355587659962893444388772889755294012⟩,⟨-927557183758271952749507237871995760,-916837294763723622673721639324699516⟩,⟨-208273154946939691938134326668380791,-205414210275106478687028527998730172⟩,⟨-18092231840723250800695957812983321,-17687090517869183989054696497086401⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P069



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P070
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨118222943378205149369274938964867552638,118222943378205149369274938964867552639⟩,⟨212801298080769268864694890136761594748,223441362984807732307929634643599674488⟩,⟨261390927809211585255466890051322158882,261509150752589790404836164990287026438⟩,⟨31551147266079304865657029032752996145,31565417346253922371249818281524028711⟩⟩
def K : DyadicBox := ⟨995184431563168194044746147219779411104,995928919343029620656476641049156973130⟩
def mask : ℕ := 1267650600228229400397191577599
def R : DyadicBox := ⟨-7468529403134641752319070437475940,-7261096099994972194307533728548274⟩
def obs : Array DyadicBox := #[⟨-183792948207025809212111269189485315,-171572802328093321299102531821104710⟩,⟨-618240741575652433997914698578397551,-602499477449213330734129133601557011⟩,⟨-412364542302349238741122692062656202,-404962471386647670489369651799658122⟩,⟨-95455553695148673322779025246203819,-94330892928767486371760174746709138⟩,⟨-9025555257206770879333252238616482,-8882724046672645203489032096604513⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P070



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P071
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨146441119782524766657794200148729945160,146441119782524766657794200148729945161⟩,⟨263594015608544579984029560267713901287,276773716388971808983231038281099596355⟩,⟨323781315839162259080382976528841908748,323927756958944783847040770728990638697⟩,⟨59965157119343945721214788842370744533,59992278402527728600328861564597054237⟩⟩
def K : DyadicBox := ⟨1165117885140529221559256294222810359988,1166155823502416814261301473683102115515⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-17754066013776208623641343683509986,-17212772140445004504374918078992208⟩
def obs : Array DyadicBox := #[⟨-437103785355767385550214605465568272,-402123025781495801228254710463383899⟩,⟨-1477493369840784252335450864998368438,-1431825787460620981146372002054595139⟩,⟨-981440829556782292311077469115228125,-969990043880025664031834384884339940⟩,⟨-220161162736466581150707656517732310,-217109542637198619074532517818742055⟩,⟨-19019263132721153648999164300114838,-18582075349798650617951384460375506⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P071
