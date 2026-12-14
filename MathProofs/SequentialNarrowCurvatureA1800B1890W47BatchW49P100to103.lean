import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P100
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨0,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨206503633910377300373639971150500009417,206503633910377300373639971150500009418⟩,⟨371706541038679140672551948070900016950,390291868090613097706179545474445017801⟩,⟨456579534575844211126117976213755520820,456786038209754588426491616184906020833⟩,⟨168148480862398328603904946256153867333,168224531735696563940225120361199617618⟩⟩
def K : DyadicBox := ⟨1822679437863049587768287763306456920146,1825041920780721517775813543961784744625⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-87166287951497721070226534405338552,-83117164372785139688326845754875811⟩
def obs : Array DyadicBox := #[⟨-1423850967710813085329120370514604456,-1276178622162360786081589234779341864⟩,⟨-4580505387510983468072407545118512744,-4379899967250189206476619365819281188⟩,⟨-3349959202177573958907334323862467463,-3265877166210147065586463446677738901⟩,⟨-849458639337637264720168834854591341,-807531140091615640762017546426405047⟩,⟨-67639174831766199773663755487987813,-64789924018446124685158898883790087⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P100



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P101
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨0,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨209397036770769710526040104599438915695,209397036770769710526040104599438915696⟩,⟨376914666187385478946872188278990048250,395760399496754752894215797692939550666⟩,⟨462976848300171829973074671269359442601,463186245336942599683600711373958881520⟩,⟨175315957240710866411468616513942300048,175395249849141762325720750668855887707⟩⟩
def K : DyadicBox := ⟨1869572118650136485354674306845795778655,1872038406503257884141959691508266669764⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-90776850332446664701505851355528636,-86624009393486560801238200348714421⟩
def obs : Array DyadicBox := #[⟨-1491603630259208370888351777261745488,-1336189435927460440292072897642887493⟩,⟨-4751408340841725924891705657188085254,-4542114057662110845490940054830765528⟩,⟨-3493715425208827601573679762303365390,-3401502695073509423149098374837720541⟩,⟨-888586000089173691795826408459811483,-859226990588665062169684196367472242⟩,⟨-71557793669552898752655085786882862,-68479716998288197364876067107033472⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P101



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P102
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨1,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨203644140419596864335919505838058368199,203644140419596864335919505838058368200⟩,⟨366559452755274355804655110508505062757,384887425393038073594887866033930315899⟩,⟨450257194467728667046718027407947052087,450460838608148263911053946913785110459⟩,⟨161259610959077837346198933515880245840,161332546106503924111167815891961602811⟩⟩
def K : DyadicBox := ⟨1778109344771128400762494354452130893059,1780374177883137469637445930479432626204⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-81603009114061547059988791044542549,-77904869317316338390278930810657131⟩
def obs : Array DyadicBox := #[⟨-1359436807750164835752304113790011606,-1219203530311666935791447727328819072⟩,⟨-4411970116993665435245039999066861212,-4220155809544185918006912336114245578⟩,⟨-3209035496883159225630906470462432936,-3132422773455766177373623156125590416⟩,⟨-802246383338244978792460457742384324,-767306627721332964614739001198435095⟩,⟨-63961039528353909706453902329961188,-61324033898185953281313087234676193⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P102



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P103
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨1,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨212256530261550146563760569911880556913,212256530261550146563760569911880556914⟩,⟨382061754470790263814769025841385002442,401164842194329777005507477133454252568⟩,⟨469299188408287374052474620075167911334,469511444938548924199038380645079791894⟩,⟨182596746208530249101050157450860533374,182679331801568933067174558245727498797⟩⟩
def K : DyadicBox := ⟨1917766250270963768397755485548225678979,1920340335244638098492822356456919112548⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-92330308818862912980866818501406529,-87886296281758534106410571842325645⟩
def obs : Array DyadicBox := #[⟨-1561278714056857664403885229905113116,-1397998286951516411713061301032208020⟩,⟨-4920487955000574994226964293439092241,-4702883778742509833100195573023159928⟩,⟨-3636578435400216345793351427767280806,-3535750520416305127932036762490601188⟩,⟨-947082150702256778219872849966195377,-895875382687883958741072916525422388⟩,⟨-75635198830420419598554499571179573,-72316473475628060437327337703421091⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P103
