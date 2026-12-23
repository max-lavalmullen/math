import MathProofs.SequentialNarrowCurvatureReplayW47
import MathProofs.SequentialNarrowObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P064
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨125267276446984448018155608907557932849,125267276446984448018155608907557932850⟩,⟨225481097604572006432680096033604279127,236755152484800606754314100835284493087⟩,⟨276965948224282614568142051294610589529,277091215500729599016160206903518147465⟩,⟨37533819225546631501767255069733699722,37550795172731410620492613394052891810⟩⟩
def K : DyadicBox := ⟨1031877117420581925607999608058980435130,1032682883654013773788071366673900299098⟩
def mask : ℕ := 1267650600228229400397191577599
def R : DyadicBox := ⟨-13264424645733963987847392192926080,-12878560321083255158293458180248341⟩
def obs : Array DyadicBox := #[⟨-234826579576591557117474524042370174,-218445567817637962917997242824447642⟩,⟨-789631672231560584107269653614934998,-768588794238168180294478684342653705⟩,⟨-524864380122102456556186005092672149,-515080682505997257581379684441163295⟩,⟨-119894898425790090457144500949978944,-118415782082797375030827653564264506⟩,⟨-11051160803147848874916259222339651,-10858568121257948898494668309071062⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P064



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P065
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨139396786713745468008913530206039564949,139396786713745468008913530206039564950⟩,⟨250914216084741842416044354370871216907,263459926888978934536846572089414777756⟩,⟨308206295424091229767707815285553478102,308345692210804975235716728815759517670⟩,⟨51721146224995079325201743989820431466,51744538873672146299116353552909450211⟩⟩
def K : DyadicBox := ⟨1116633569598965787237213688836986020523,1117585336946513196971600426233537643969⟩
def mask : ℕ := 1267650600228229399297679949823
def R : DyadicBox := ⟨-20444529700048140479631899347508040,-19795890858709237498726572139549755⟩
def obs : Array DyadicBox := #[⟨-361665466725457838730566792402964478,-333976499368193182034653461931276005⟩,⟨-1219535343444010556829126866787383835,-1183706124378372041868623287648683579⟩,⟨-810707103047163643936960357932663495,-794831248188050924537543541119283277⟩,⟨-181878104933592385929604545956647822,-179442692816380159755648238303369377⟩,⟨-16021235307492581659489400304819757,-15684475992620228323817933386788997⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P065



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P066
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨122674307546718783992613770485798180705,122674307546718783992613770485798180706⟩,⟨220813753584093811186704786874436725268,231854441263298501746040026218158561535⟩,⟨271232893985795231407669046544099777538,271355568293341950191661660314585575722⟩,⟨35250939667336340233932823382295243491,35266883104544543011062598517248791773⟩⟩
def K : DyadicBox := ⟨1017967997070784557011643469156241546610,1018750392956015669442006637228310830621⟩
def mask : ℕ := 1267650600228229400397191577599
def R : DyadicBox := ⟨-11269441009524367957918526026878922,-10947149127845052860470086444756886⟩
def obs : Array DyadicBox := #[⟨-215107835169199656430775286344848359,-200363527732837129181287301239316533⟩,⟨-723303928829162419284846504094334268,-704354336924020559651991104471240398⟩,⟨-481252391658736941176830045925817546,-472406359613596167626153459351418490⟩,⟨-110437994960821453837631883333024427,-109097945309205389073743330620573000⟩,⟨-10273242128855452118271422000810918,-10100418471542397509083860300311352⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P066



open Set
namespace MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P067
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1800 1000).hull (ratio 1890 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : NarrowCurvTimeW47 := (⟨3,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨141989755614011132034455368627799317093,141989755614011132034455368627799317094⟩,⟨255581560105220037662019663530038770767,268360638110481039545120646706540709308⟩,⟨313939349662578612928180820036064290092,314081339418192624060215275404692089413⟩,⟨54661417237777075551383492369498799802,54686139724089955278001033523894773937⟩⟩
def K : DyadicBox := ⟨1133964769994421460437793469280954656274,1134947125104282077561547166882902594010⟩
def mask : ℕ := 1267650600228229399297679949823
def R : DyadicBox := ⟨-20372612033765701566436955402620639,-19715089116775962495004669485395712⟩
def obs : Array DyadicBox := #[⟨-388498159793447470594128914899286602,-358260094529923254662457702232348752⟩,⟨-1311133976535903756958740422102584246,-1271891506232586258615536597429572273⟩,⟨-872585328889800900791629107365162831,-855213629064360106503295931447187285⟩,⟨-195353471558105124619997868054079514,-192702678790717493478659793034976472⟩,⟨-17080958225120119274683925995121061,-16709775175726738634133096772749348⟩]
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
end MathProofs.SequentialRobustLearning.NarrowCurvA1800B1890W47.P067
