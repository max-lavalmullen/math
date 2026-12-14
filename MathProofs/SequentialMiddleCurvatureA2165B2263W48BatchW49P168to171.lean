import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P168
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨253107381167707293076055738110796891068,253107381167707293076055738110796891069⟩,⟨547977480228086289509660673009875269162,572782003582521604231114135344733364490⟩,⟨559620419761800824991159236962971926151,559873527142968532284235292701082723045⟩,⟨309616633059604364030646407202987810163,309756667719513728283939327332885136182⟩⟩
def K : DyadicBox := ⟨2864674864704979845402109478385251345016,2869561609802647304143275156425984184457⟩
def mask : ℕ := 1267650600228229401496670699519
def R : DyadicBox := ⟨-92565453265603920082807440611988840,-84902979833711259882366851017530525⟩
def obs : Array DyadicBox := #[⟨-3120514956105190163035563463543894310,-2777631814470007752748780495163783957⟩,⟨-7592300952315851952854586152811091325,-6829073096111707901911839674889649333⟩,⟨-4658470824656886190124563805568553909,-4437049272244864814402308453040226480⟩,⟨-1668103551867567988301903132278492196,-1576110543702577552086717384070595520⟩,⟨-190171337298644763407111098220585728,-183451428145275942993613440910598601⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P168



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P169
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨272783549528288514094614109738299435727,272783549528288514094614109738299435728⟩,⟨590576384728744633014839547583418278348,617309172582516907396111730337771623053⟩,⟨603124428007045904663191796631380052392,603397211556574193177286410741118351831⟩,⟨387582697763339208728519998413947186893,387757995229537010270233485523134860890⟩⟩
def K : DyadicBox := ⟨3563991408158668391783662250138065187284,3570776700909944304572984084010475213810⟩
def mask : ℕ := 1267650600227851098397507321855
def R : DyadicBox := ⟨-110960551323531362153386763544940567,-101253864158732323752855447078835428⟩
def obs : Array DyadicBox := #[⟨-4096010306050002992705933865259889745,-3618768446048764865458671615601291317⟩,⟨-9284343263826677708995003327139606113,-8419303217691803782691168408683212556⟩,⟨-5029982754285677004202978208020868519,-4712066827261420282720184377915084748⟩,⟨-1966640471448440495535588896564338376,-1850073985455575183084806224575135441⟩,⟨-276534738344679360400531184422949929,-246556274379104139384022678695667421⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P169



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P170
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨251401665909867151058213407985695366457,251401665909867151058213407985695366458⟩,⟨544284606694862382041032028289030468379,568921969954029362844736942271628614295⟩,⟨555849083326716270989709845056372455236,556100484992626138140768058464358150606⟩,⟨303399112611343357951365490241964222689,303536335186020582446142227234384830669⟩⟩
def K : DyadicBox := ⟨2813106798882881038373014047014403958692,2817859262511521427972608857171245420695⟩
def mask : ℕ := 1267650600228229401496695865343
def R : DyadicBox := ⟨-77962637632885889970117508423545322,-72549661027246853852449541690419494⟩
def obs : Array DyadicBox := #[⟨-3043250936075778702715556363581292590,-2709964785804544874661512783177192059⟩,⟨-7341946474250684877611678311345242111,-6818631049447033386945951956782759801⟩,⟨-4620015739032124424661235790015878718,-4402009322700283717934603874068182372⟩,⟨-1637255938956829156527731802309156525,-1550170481786429295706773153247894595⟩,⟨-184529947875108296844784464713872631,-177918232703013265292944132702375495⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P170



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P171
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2165 1000).hull (ratio 2263 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨274489264786128656112456439863400960338,274489264786128656112456439863400960339⟩,⟨594269258261968540483468192304263079131,621169206211009148782488923410876373248⟩,⟨606895764442130458664641188537979523307,607170253706916587320753644977842924271⟩,⟨394898918615513166200851340726406997561,395077525091594357139883837940665888115⟩⟩
def K : DyadicBox := ⟨3634916775765712617176380799136161232355,3641902029151896888990867942211205372576⟩
def mask : ℕ := 1267650600227851098397507321855
def R : DyadicBox := ⟨-97184631239179865840355298200138603,-88551224862167272599657465667013309⟩
def obs : Array DyadicBox := #[⟨-4186851773876264055747928980596199268,-3695587037693438482779214259316461106⟩,⟨-9461945855020897166717902666396513466,-8566271222036712841577529801151931998⟩,⟨-5050522708752888502966021519160561316,-4731846166891604595646472715778973006⟩,⟨-1989582122349829738812612370323334435,-1867619460217631536467765285725629619⟩,⟨-286859082275142901341552412173310181,-251053793679872478644278230410404312⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2165B2263W48.P171
