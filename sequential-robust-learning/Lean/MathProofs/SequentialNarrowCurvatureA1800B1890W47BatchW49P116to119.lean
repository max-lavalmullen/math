import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P116
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨8,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨189726854837269768229521072065192953761,189726854837269768229521072065192953762⟩,⟨341508338707085582813137929717347316769,358583755642439861953794826203214682611⟩,⟨419486076045203457555471090336141620765,419675802900040727323700611408206813722⟩,⟨130405609888145141293061141309751876871,130464590263490299656377767787051628969⟩⟩
def K : DyadicBox := ⟨1584051586764015682194455826986426753369,1585903411997873048544095062486003730417⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-17803596686817888612994348286704369,-17037902269521824847979035149137878⟩
def obs : Array DyadicBox := #[⟨-1077154417923363055562093654480444753,-970170751820508848687428204135002843⟩,⟨-3603989424892295383413197305236028501,-3455716540955093739725135296247974465⟩,⟨-2563306456860061331110734724160266924,-2489555963574017135080039996351647484⟩,⟨-599972841582003189391242593767648768,-591302980838551255113296164341104598⟩,⟨-48519100881441544943792173805351250,-46737528264593746478478259613221776⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P116



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P117
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨8,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨226173815843877242670159003684745971351,226173815843877242670159003684745971352⟩,⟨407112868518979036806286206632542748431,427468511944927988646600516964169885856⟩,⟨500070306830812583543721557146973342656,500296480646656460786391716150658088631⟩,⟨220920912409793534952859551492262353491,221020831411335730129229004025727872431⟩⟩
def K : DyadicBox := ⟨2181392501445637364337422171157212774092,2184575002310914339935676236041365235204⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-30059570477286279937367432313064846,-28517204826111062468683449417699908⟩
def obs : Array DyadicBox := #[⟨-1945097291958187346981103021266991119,-1740318080767796216954846675757193496⟩,⟨-5741390010401215837560306922177554457,-5489935550538080692944418015491024810⟩,⟨-4330412093491247193394060931495497447,-4179255689772736950075378019815379711⟩,⟨-1210791852420123601529077851157571876,-1139112953393204002632537723997843030⟩,⟨-98742605198999413080762749615593050,-94028228075438747133532009159429118⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P117



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P118
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨9,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨189175660319041277722291775784259995967,189175660319041277722291775784259995968⟩,⟨340516188574274299900125196411667992740,357541998002988014895131456232251392380⟩,⟨418267384965400265043987116258998851082,418456560625719306321709408034783111082⟩,⟨129272345378127323246947294007480651829,129330813196027878345656903819333876916⟩⟩
def K : DyadicBox := ⟨1577083503460603500718250282094099073941,1578920884716214582363818375371829406683⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-7648602966868577004773698996222572,-7325730613650936851471188108379533⟩
def obs : Array DyadicBox := #[⟨-1066913632498771884253702681920479167,-961146432817519227496171106113532364⟩,⟨-3572644271626821302214566903272110450,-3426065817598403188874064184630191394⟩,⟨-2535433784012491788447190503890372013,-2468178185738328475785494340708035728⟩,⟨-593239376586283886675043411328324490,-584646035454928110257768773159269898⟩,⟨-47983174090888653377315992804955642,-46229998251257966774527085679827457⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P118



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P119
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨5,by decide⟩,⟨9,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨226725010362105733177388299965678929145,226725010362105733177388299965678929146⟩,⟨408105018651790319719298939938222072460,428510269584379835705263886935133176087⟩,⟨501288997910615776055205531224116112339,501515722920977881788382919524081791272⟩,⟨222540030817823660535290708200617869150,222640682120771568115813227742997162631⟩⟩
def K : DyadicBox := ⟨2192917828920281784621946235473825117836,2196127615020112592787237418254999817007⟩
def mask : ℕ := 1267650600228229401496703205375
def R : DyadicBox := ⟨-13112542322451987670153661894881649,-12465415655822061339713783507694450⟩
def obs : Array DyadicBox := #[⟨-1962023626798561559673590867945101741,-1755484390033701375983231647130438043⟩,⟨-5773742034506272093917491860397519041,-5521256400723512580782973069586322735⟩,⟨-4357431069864302716859905324067317813,-4203998360405530312551547914009097096⟩,⟨-1206912786041062138723833252549492511,-1162840403783835846102168705360107866⟩,⟨-99780691730485478420456987124134175,-95002871652681209007963782100209458⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P119
