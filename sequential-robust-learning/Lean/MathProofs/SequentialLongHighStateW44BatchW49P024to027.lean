import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P024
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨17873630167239324209466050612179398909,17873630167239324209466050612179398910⟩,⟨98304965919816283152063278366986693999,98304965919816283152063278366986694005⟩,⟨39518596299766145827129437903528650987,39536469929933385151338903954140830389⟩,⟨35747260334478648418932101224358797818,35747260334478648418932101224358797820⟩⟩
def K : DyadicBox := ⟨373146595533480863422023770550719102036,373148872278520184928412826205702095220⟩
def obs : Array DyadicBox := #[⟨3908215253049401145567511943452198436,3908287315484203972519097144264583115⟩,⟨2761890228105621393941579767329834952,2762011239760617025393677827524856358⟩,⟨1379104246649047358972643448863040542,1379204168548180175501985474901422579⟩,⟨486424079253871750422934255546622268,486472845436691167449784783455336393⟩,⟨121133582352361044283759178289306906,121148955826082043944611415273498765⟩,⟨21286275986616931716546183350058460,21289514925053029678715228035393763⟩,⟨2637760224781005531064285271117564,2638223851824575053280625389682556⟩,⟨230334250648559011805981072621912,230379750618496716405046389794744⟩,⟨14162494230264334198797294228928,14165572293643596423259963389627⟩,⟨612693000326476385329213971574,612837026253175867005930110200⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P024


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P025
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨22960253863273291406138902279632786465,22960253863273291406138902279632786466⟩,⟨126281396248003102733763962537980325557,126281396248003102733763962537980325563⟩,⟨50765121291697247298973112940268090874,50788081545560520590379251842547723663⟩,⟨45920507726546582812277804559265572930,45920507726546582812277804559265572932⟩⟩
def K : DyadicBox := ⟨374786244243310260571339648471763729046,374790017768513219829329329251813511215⟩
def obs : Array DyadicBox := #[⟨4916747690072737050738397493770678742,4916880023531611990786786898020301876⟩,⟨3479988060246255433993620070475933006,3480183416939953316605374279017281557⟩,⟨1742963204415938414274012943130144915,1743124170136270944536428846054579692⟩,⟨617487747266665321986434846592999516,617566053878688295085420119634148569⟩,⟨154645159449071439913953509955004287,154669740117303200578317551353505044⟩,⟨27358020794379937231495824367964313,27363171912252809391849295686329484⟩,⟨3415826481469138487303073699330371,3416559104417981776366325048325271⟩,⟨300717381154039594099142353033105,300788744200328049999086640419305⟩,⟨18648508486130787338787043968489,18653295127310445465382893812738⟩,⟨813805617155836045342390954638,814027452161873750202329815584⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P025


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P026
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨16940161363143685160270988780345888137,16940161363143685160270988780345888138⟩,⟨93170887497290268381490438291902384753,93170887497290268381490438291902384759⟩,⟨37454696773910687889359156193344758670,37471636935273831574519427182125104562⟩,⟨33880322726287370320541977560691776274,33880322726287370320541977560691776276⟩⟩
def K : DyadicBox := ⟨372890707331199529263370296955524280038,372892751072362836286857778421963570430⟩
def obs : Array DyadicBox := #[⟨3716186444733882988510228981055390801,3716249969025103382273684547203060046⟩,⟨2625572109412517061607725532911809676,2625681176654823660014836642603231573⟩,⟨1310430939326075457464928489689871055,1310521030467415885394675774317108239⟩,⟨461888861675262785020403714531712844,461932853463859580044765781066601011⟩,⟨114922618475552601785166156037750401,114936496686566228876161098825012192⟩,⟨20173513624968422381873883664339237,20176440134244113171039202925261927⟩,⟨2496843243516975207565762443823551,2497262595471924571839114414353177⟩,⟨217737770457461813911697811807050,217778976452100274639499209084968⟩,⟨13368791535846044217174144539647,13371583066886443047695715142771⟩,⟨577488419851995588911755351914,577619246670263091997063658094⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P026


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P027
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨1,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨23893722667368930455333964111466297237,23893722667368930455333964111466297238⟩,⟨131415474670529117504336802613064634803,131415474670529117504336802613064634809⟩,⟨52829020817552705236743394650451983190,52852914540220074167198728614563449491⟩,⟨47787445334737860910667928222932594474,47787445334737860910667928222932594476⟩⟩
def K : DyadicBox := ⟨375132421873894568051820216880620857156,375136512244516022481373020277904299230⟩
def obs : Array DyadicBox := #[⟨5094139128813284436290678465842572099,5094285578683167207137504673955693799⟩,⟨3606759668386953299957336598265871583,3606970235243431372948470153321137329⟩,⟨1807648072932045194874002481533676740,1807821498276969444161331658128004171⟩,⟨641013320978164263501071184094660349,641097635720661187941041846227961252⟩,⟨160729911449655329937312205570509057,160756355800223789836385728617288841⟩,⟨28474320151915706781842581496084230,28479855983545454056998168509109153⟩,⟨3560699569519112284647988513088027,3561485912524926843049920791771318⟩,⟨313983448309980959701472147159722,314059930996323056847084782875780⟩,⟨19503612749982595127180357902496,19508734135353219958820724605154⟩,⟨852524075257696031241358305928,852760974103248460031549178526⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P027
