import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P136
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨227536006717374041947673806224278310590,227536006717374041947673806224278310591⟩,⟨409564812091273275505812851203700959061,430043052695836939281103493763886007018⟩,⟨503082110852114006746306785561879344714,503309646858831380788254459368103623028⟩,⟨224936663170874296215600995621874703888,225038398432371751799597196886289843970⟩⟩
def K : DyadicBox := ⟨2210037881865976940125353149190354655795,2213288299561270854126487493459644028069⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-30519676291509445554025729306085049,-29008624960547097865171329147009537⟩
def obs : Array DyadicBox := #[⟨-1987192430738452061321211992200045485,-1778046409562433504893560797769980745⟩,⟨-5821315250236081347086019042181931142,-5567365981083084310627932500112277331⟩,⟨-4397069139152854126165764882858972443,-4240249567601112870626923651889810522⟩,⟨-1223511066697997899955778942939780336,-1178397635392335609540595090532692596⟩,⟨-101326582517626308081661805046104150,-96454232031071985463378590082278783⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P136



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P137
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨263982967723981516388311737843831328179,263982967723981516388311737843831328180⟩,⟨475169341903166729498961128118896390721,498927808998325065973909184524841210261⟩,⟨583666341637723132734557252372711066603,583930324605447114250945564110554897935⟩,⟨351267179375015634759066279942532612458,351426051912046397144755590788277765163⟩⟩
def K : DyadicBox := ⟨3225748357315326604990341229638311399212,3231598117901516041721198623219957448152⟩
def mask : ℕ := 1267650600228229401153097783295
def R : DyadicBox := ⟨-45219824593441518187072227406624283,-41105269050161789539285897156857846⟩
def obs : Array DyadicBox := #[⟨-3690555018786743508514470957299697573,-3010165708107521161236227868737599265⟩,⟨-8205647378389693449185215196303120111,-7509603082876849434973039285842780780⟩,⟨-5874554311697319153713375557817631174,-5535647253570115935621071073199472595⟩,⟨-2078162346274933251031314532400501809,-1979931603027742763962805847809956487⟩,⟨-198573032782414090833102181231209786,-188021493370063891569279225933309961⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P137



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P138
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨226984812199145551440444509943345352795,226984812199145551440444509943345352796⟩,⟨408572661958461992592800117898021635030,429001295056385092222440123792922716785⟩,⟨501863419772310814234822811484736575029,502090404584509959786263255994679920385⟩,⟨223305926717126885213139278877790112679,223406924422562039842362770184383414411⟩⟩
def K : DyadicBox := ⟨2198381087791527442953086803998105732233,2201603826902922963905257190409992737069⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-13153426419451182750437724319687622,-12503608451765211389175017778088290⟩
def obs : Array DyadicBox := #[⟨-1970051980116304252678556119020433361,-1762679898597634482208023197963882914⟩,⟨-5788985662633435894025324971492741350,-5536024135357256531032566557621304256⟩,⟨-4370144506182790686521324149520522604,-4215631679806208449854349328627651165⟩,⟨-1212214583611869768340478447582039603,-1167810907307969969517385270447306013⟩,⟨-100273506356060952433253825346480082,-95465557337695332066373078696712231⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P138



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P139
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨6,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨264534162242210006895541034124764285973,264534162242210006895541034124764285974⟩,⟨476161492035978012411973861424575714750,499969566637776913032572554495804500491⟩,⟨584885032717526325246041226449853836286,585149566879768535252936767483978600575⟩,⟨353472106799141227395357544166535001666,353631976589642874264373988103290557986⟩⟩
def K : DyadicBox := ⟨3245645881945191306979027229327563795587,3251549816808808329916182560282114455456⟩
def mask : ℕ := 1267650600228229401153097783295
def R : DyadicBox := ⟨-19716422856989588937745680142544390,-17916975111420745446224421873407526⟩
def obs : Array DyadicBox := #[⟨-3722807936915784562316855693294896057,-3036327858826032198089569236258791872⟩,⟨-8242552535451023761747865874836379797,-7542488123513262535404201115037907505⟩,⟨-5890120601134194605371516486748428642,-5548389795543676359223803716927962560⟩,⟨-2092468648049946196221198601013505287,-1992518010042765130568940383812520496⟩,⟨-200538275649677358017174760059943763,-189883416031477495503610410103535073⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P139
