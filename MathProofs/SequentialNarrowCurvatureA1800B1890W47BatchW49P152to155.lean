import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P152
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨267705488584382328036677700057262546273,267705488584382328036677700057262546274⟩,⟨481869879451888190466019860103072583290,505963373424482599989320853108226212458⟩,⟨591896835260069327289094394826607489809,592164540748653709617131072526664752359⟩,⟨366337754103399932965642266479580402814,366503442820769177620986292832578856195⟩⟩
def K : DyadicBox := ⟨3363373359590036953780076937212742546583,3369600068989734213821341115035817241392⟩
def mask : ℕ := 1267650600228229401496699885567
def R : DyadicBox := ⟨-95483904050012681387781134500878167,-87434317486417347068335562100637150⟩
def obs : Array DyadicBox := #[⟨-3903626804613467286077548816364292121,-3200445370287219703507035761231064997⟩,⟨-8356151376341979767857438422437619018,-7830068671502768379098312549025628818⟩,⟨-5974654790869396597953365645838391197,-5616947543202309171744158208398881766⟩,⟨-2191928388346528048659094175772333136,-2050260856102396160028386723415902908⟩,⟨-212177568698153320373123258779767566,-200924227325879973341082401059891188⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P152



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P153
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨299431789617181777735613312329017806152,299431789617181777735613312329017806153⟩,⟨538977221310927199924103962192232051072,565926082376473559920309160301843653630⟩,⟨662043686843588910573441033559458369401,662343118633206092351176646871787387211⟩,⟨512629471480199616663698352220415681347,512861325605699480805111151113324055706⟩⟩
def K : DyadicBox := ⟨4917316976541098362360860063546790228212,4928113799027867825154160212779154723925⟩
def mask : ℕ := 1267650600228229401451606046207
def R : DyadicBox := ⟨-123673973377590935353506321919693437,-112198736870834766952821083243888563⟩
def obs : Array DyadicBox := #[⟨-6273930185522793048763669075421897406,-5211691875292450656847689961926745635⟩,⟨-10846741319000992324975444695163197951,-10138205678937683625689366510882771515⟩,⟨-6320420833041492056648678678399497361,-5859155321933168182307790609065031635⟩,⟨-2928707895002052671169775107993476733,-2696626861951894585669376746303517381⟩,⟨-361931564914035879358944163661440281,-345716575402047673787498345143124660⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P153



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P154
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨266323234076774819855148938896836564705,266323234076774819855148938896836564706⟩,⟨479381821338194675739268090014305816468,503350912405104409526231494515021107295⟩,⟨588840670543749126699734303900905644562,589106993777825901519589452839802481130⟩,⟨360692424114900757595374185630018330392,360855559539647433650369832027860943847⟩⟩
def K : DyadicBox := ⟨3311371708740068209672001458955828232487,3317455375836782958460439865035001337143⟩
def mask : ℕ := 1267650600228229401496699361279
def R : DyadicBox := ⟨-70950373758252539016008628933833968,-65056501028660834103826604677102185⟩
def obs : Array DyadicBox := #[⟨-3829329441439678805696938788456677462,-3122709232206387298809531326655901076⟩,⟨-8263416270748593041336504588344057216,-7744733363760795925086262227872465130⟩,⟨-5938872016068332720026832402044172182,-5588067184227118827740836111482245940⟩,⟨-2138960572740071602759516889503383961,-2033284776698561337198698682958352036⟩,⟨-207034392308010594940734257144664361,-196042617617878027248452835841317818⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P154



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P155
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨7,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨300814044124789285917142073489443787721,300814044124789285917142073489443787722⟩,⟨541465279424620714650855732280998817897,568538543395851750383398518895048758795⟩,⟨665099851559909111162801124485160214650,665400665604033900448718266558649658442⟩,⟨519761584345027333966494023862018599892,519996664211307310146487915324642760280⟩⟩
def K : DyadicBox := ⟨5004197543076163779213645106069605133845,5015264599191699695763213363219203661691⟩
def mask : ℕ := 1267650600228229401451606046207
def R : DyadicBox := ⟨-94099287130526793691146946946283158,-85275513202913368017441600537578537⟩
def obs : Array DyadicBox := #[⟨-6401388873112716488375719511736479251,-5314903918249991190437102375933352916⟩,⟨-10982982020860558028766321899376512050,-10254266084146217911840918378687733083⟩,⟨-6315280148157814066083520234800960565,-5853064960961077026506324210307494453⟩,⟨-2956702102143595460269442432041143739,-2716148417259996942783376699528449942⟩,⟨-369844552660075166438880061450604217,-353543697774439553163646394617438857⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P155
