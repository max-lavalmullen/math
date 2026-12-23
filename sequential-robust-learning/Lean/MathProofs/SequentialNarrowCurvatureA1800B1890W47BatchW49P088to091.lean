import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P088
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨158116858351225152220346076610188106214,158116858351225152220346076610188106215⟩,⟨284610345032205273996622937898338591184,298840862283815537696454084793255520747⟩,⟨349596373814558811559185175385125902839,349754490672910036711405521461736090948⟩,⟨75482170987367837772742811839666117390,75516310368185281390007733961710290221⟩⟩
def K : DyadicBox := ⟨1255940578248162543963536707355110157914,1257144800907453955672771642784254860857⟩
def mask : ℕ := 1267650600228229366312331116543
def R : DyadicBox := ⟨-27535043925360618819717390208002747,-26563362841986611392504996284623035⟩
def obs : Array DyadicBox := #[⟨-579628828024285515920842767128204940,-529915034032005118826193379357401174⟩,⟨-1966727204774312292728738871647276312,-1900559108585277498725815758345356284⟩,⟨-1325905968019227961881441562477299777,-1298762782786319602809430117057196227⟩,⟨-296188647714757384253692501963631039,-291894118363121739559808967224259025⟩,⟨-24897236781246778918009522189226790,-24238257339618407317735258252910857⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P088



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P089
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨182165508569713311243028530821580105241,182165508569713311243028530821580105242⟩,⟨327897915425483960237451355478844189433,344292811196758158249323923252786398908⟩,⟨402767939447636131158336081646513612687,402950104956205844469579110177335192796⟩,⟨115427238164090089591209036134314383233,115479444061043545081752323803303218328⟩⟩
def K : DyadicBox := ⟨1492760480669132143238041750928512699264,1494425320564090173439775226375469187408⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-45310903794172447359278561807840359,-43503288645804667935540899105464613⟩
def obs : Array DyadicBox := #[⟨-942063245881091646504188846969538561,-851098133395164383192237437305241629⟩,⟨-3180407320571530589754415504858113532,-3054803444275733919909015410659312120⟩,⟨-2223972087996016783326865401822177274,-2174265237004778006063181177777153905⟩,⟨-512406272714011496812871257592955877,-504821901670832450407079264885229910⟩,⟨-41607927818124343087791108083739303,-40184061353826454790163638702687001⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P089



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P090
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨156032095258309423087427673123952909467,156032095258309423087427673123952909468⟩,⟨280857771464956961557369811623115237040,294900660038204809635238302204270998895⟩,⟨344986962616122134446302585277059882831,345142994711380443869390012950183835744⟩,⟨72535677834059701853900875912222608914,72568484563066513116611821582015563515⟩⟩
def K : DyadicBox := ⟨1238696839026030048450822470349075427116,1239869019194379924919383937876982281160⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-22577151940304494332525259965475570,-21845965728937798973307768138951181⟩
def obs : Array DyadicBox := #[⟨-552599363109386662709442321973662120,-505765491607644633588268231065626763⟩,⟨-1873960555027185122036308399554654145,-1811856021128480359548223876971131434⟩,⟨-1255243265968528139813353765566066026,-1239726237861397915859815442029468391⟩,⟨-281375043144374334042590275544012462,-277322746054431421554543729567316487⟩,⟨-23756504644605284552849656752641170,-23142913416950543230562259202664207⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P090



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P091
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨4,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨184250271662629040375946934307815301988,184250271662629040375946934307815301989⟩,⟨331650488992732272676704481754067543577,348233013442368886310539705841770920760⟩,⟨407377350646072808271218671754579632695,407561600917735437311594618688887448000⟩,⟨119435728585087505324248587270735098004,119489747458260317402640377676556326005⟩⟩
def K : DyadicBox := ⟨1517026347500748377837194529932456148780,1518740407960165549577643079063692338599⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-40614395561052507825940693509912781,-38915969289938478366005087032986981⟩
def obs : Array DyadicBox := #[⟨-978181944651946449968578628676243715,-882944680943209709826164045723875583⟩,⟨-3295709497961041190903403643626364497,-3163993778165461172835566362215272554⟩,⟨-2319317685191302955254741078239416819,-2255747881840341810338810343609428107⟩,⟨-535529483970190604589489102045183927,-527640355701996486935338837738449544⟩,⟨-43421309255004174962122212663890314,-41905460780560311071697574381171737⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P091
