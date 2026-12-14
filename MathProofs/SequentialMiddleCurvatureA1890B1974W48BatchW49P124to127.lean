import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P124
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨195295689889606856595774936587575093637,195295689889606856595774936587575093638⟩,⟨369108853891356958966014630150516926973,385513691842083934920059724823873234842⟩,⟨431798770345920759933258384795128532031,431994066035810366789854159731716107128⟩,⟨142228892587714699458060220939997939698,142293220445058758571338402858107391510⟩⟩
def K : DyadicBox := ⟨1657393745821409827306336381096193535385,1659399262968583325562991349449099222911⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-55515563404314234399643459036883485,-53273668851886086594125568929677446⟩
def obs : Array DyadicBox := #[⟨-1190981938194056834597643098153729529,-1079122976024978398441253970752539682⟩,⟨-3885269218281518323470659683950748991,-3734450763349085392887620067854574582⟩,⟨-2776560026109199386023619070250474712,-2720298182385862356304993127219913595⟩,⟨-686352667341618549363659293170435234,-660146535852689959330406487430665293⟩,⟨-56021484517637449677479419202864443,-54066028046676977473360672681662668⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P124



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P125
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨206856198289684054770031417649969156264,206856198289684054770031417649969156265⟩,⟨390958214767502863515359379358441705338,408334135423836324116042018441039114468⟩,⟨457359054418491445096539464424081804499,457565910616781129151309495841731773659⟩,⟨169011193575275102745011393934293181760,169087634639759623370404886197492771628⟩⟩
def K : DyadicBox := ⟨1828295265754666882671899735878388105063,1830670123149911850114515555200440034201⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-66098369515243966720938368009446730,-63316186939076435154999593491233387⟩
def obs : Array DyadicBox := #[⟨-1446379403813162961080500249423890260,-1307405483067247067795409938627143001⟩,⟨-4550392258653163894083741462457097019,-4369168467598841014404331078504725830⟩,⟨-3313474423054110560023445953228081767,-3231749991319986196621398444228137934⟩,⟨-852862268011863616603859389665692114,-826716257231228415191485732345219655⟩,⟨-70557693418721949516027062648743316,-67875020217800323755752503955494248⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P125



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P126
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨193174169880298586029422523333408023701,193174169880298586029422523333408023702⟩,⟨365099181073764327595608569100141164794,381325811343709408822080061060147438789⟩,⟨427108089605340173711053199090165140402,427301263775220472297082621613498548430⟩,⟨137643914933252720267791308175109450016,137706169078405706572751865076138445705⟩⟩
def K : DyadicBox := ⟨1628809513452043060034059374651278828941,1630754773716087679576161387877013498685⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-49702171649414801495904156059338946,-47743837266666781278657125447709046⟩
def obs : Array DyadicBox := #[⟨-1148224426936110601678964685760910503,-1040981806774409456195028180563884420⟩,⟨-3765036215643586305909710854997301556,-3619956379357468382482617917737809147⟩,⟨-2680713532017909148192356208112622354,-2628330610116251612953453604239797058⟩,⟨-655637778560944655108727124525908600,-635023794961859730324784294141074315⟩,⟨-53669097993985760502779451899514178,-51827689447651036997437273743826167⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P126



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P127
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨6,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨208977718298992325336383830904136226201,208977718298992325336383830904136226202⟩,⟨394967887585095494885765440408817467519,412522015922210850214021682204764910524⟩,⟨462049735159072031318744650129045196130,462258712877371023644081033959949332360⟩,⟨174264852008418636930478065665840214648,174343669218734520529270683515530780105⟩⟩
def K : DyadicBox := ⟨1862661508487493076000488572895451277531,1865112430871442332833086436050487781743⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-63125598699161974262536795591567860,-60440976615631449554226922807829985⟩
def obs : Array DyadicBox := #[⟨-1497853479706800974871387635198233352,-1353533302251604343334512618024379190⟩,⟨-4673699053137540418122291038539928336,-4487251432640417898141986346217581438⟩,⟨-3413640746852353774863153002746042009,-3326409069152714866195253568953792132⟩,⟨-887043889182620083616200198279690342,-859385517502614182462688739947491782⟩,⟨-73571396963948419103335471605868271,-70734320715503669495495335926239874⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P127
