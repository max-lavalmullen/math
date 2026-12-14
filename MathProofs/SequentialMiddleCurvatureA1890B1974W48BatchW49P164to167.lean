import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P164
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨257165211147959304498206683393351132084,257165211147959304498206683393351132085⟩,⟨486042249069643085501610631613433639638,507644126806071667079459993018475134737⟩,⟨568592281848138022245534976982699353037,568849447059285981550033183666092704173⟩,⟨324748015272975216683249255121523319748,324894893615477693036339824662509987924⟩⟩
def K : DyadicBox := ⟨2992661832185503603499441246290237161264,2997885458081089257643271567754550288626⟩
def mask : ℕ := 1267650600228229401130199154687
def R : DyadicBox := ⟨-120611409743943213817784596137456352,-109775412481741735702523236480772557⟩
def obs : Array DyadicBox := #[⟨-3253928817839701037168201668917350286,-2931750281603182955423942343549825004⟩,⟨-7954510673731573641764933178173518410,-6955538771921921826450856745705104676⟩,⟨-5408003680065873080976909231366498542,-5139693085842090663331130653751260408⟩,⟨-1874011544585715974665306292316671290,-1794102410593836230899934222607864354⟩,⟨-183181227048462481654958833402608124,-174870414485680792105319100870767876⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P164



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P165
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨268725719548036502672463164455745194711,268725719548036502672463164455745194712⟩,⟨507891609945788990050955380821358418003,530464570387824056275442286635641014363⟩,⟨594152565920708707408816056611652625505,594421291640256743911488519776108370704⟩,⟨370542097802117121331318586517519342986,370709688077016314963761516678766524967⟩⟩
def K : DyadicBox := ⟨3402454502315400899199141042783349123732,3408789193970354640593780020974227485109⟩
def mask : ℕ := 1267650600228229401135881215999
def R : DyadicBox := ⟨-133262663217999134889990173324456228,-122356897570562926994631275687921498⟩
def obs : Array DyadicBox := #[⟨-3998499271414810377671823668744330444,-3414150167972352587131145068983584414⟩,⟨-8577773527096955587491359143116007142,-7895636646499280053350667320166803769⟩,⟨-5691305156634197039306236267711663243,-5378866702869906102358368635253205474⟩,⟨-2139752943853124529105022965626791158,-2040179713571323914031516839681620417⟩,⟨-225032681252126291904033871355317405,-215047495061082120242124169590545630⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P165



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P166
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨255043691138651033931854270139184062148,255043691138651033931854270139184062149⟩,⟨482032576252050454131204570563057877459,503456246307697140981480329254749338683⟩,⟨563901601107557436023329791277735961409,564156644798696087057261645547875145474⟩,⟨316776975496429099176933165239739851841,316920248664903286919663573726958187377⟩⟩
def K : DyadicBox := ⟨2924796338465938827523467961362796140421,2929840700009495499089818222568262116096⟩
def mask : ℕ := 1267650600228229401473798111231
def R : DyadicBox := ⟨-109006731409322393374967564503961742,-100263066603539258926675172135374356⟩
def obs : Array DyadicBox := #[⟨-3139575350609058653820147019182752718,-2842086238295948715027394311365267454⟩,⟨-7726203699340941005246194797224841776,-6905174578832590761759025054575648472⟩,⟨-5344822336475195568626540092099523124,-5085293003939841464282880665636235062⟩,⟨-1823872432820131898702537464064143887,-1749200219359644551838753079577389376⟩,⟨-176270245290081479087249115817888617,-168267003560186636443829928724876546⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P166



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P167
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨270847239557344773238815577709912264647,270847239557344773238815577709912264648⟩,⟨511901282763381621421361441871734180182,534652450886198582373421950399366810416⟩,⟨598843246661289293631021242316616017134,599114093900846638404260057894325929402⟩,⟨379387566289246810754431745817240905850,379559157228319287828495260853793253624⟩⟩
def K : DyadicBox := ⟨3485672241213759956706691262448591652041,3492238216897923670043922489903226311449⟩
def mask : ℕ := 1267650600228229401153063182335
def R : DyadicBox := ⟨-125274094850724182197625417027297954,-115979147602544922475151696174917082⟩
def obs : Array DyadicBox := #[⟨-4131520713295958112599698707514902770,-3526557054725170738058822037172755321⟩,⟨-8642693507165429654081888716915277666,-8131081130550467758422702256018669809⟩,⟨-5731599489214602089243963068528770407,-5412064256249140542504227221710681561⟩,⟨-2189057093269378306763613664582195441,-2082627904171349918594683011569073297⟩,⟨-233510864388696941472316953095196885,-223230654129377327067257146771374791⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P167
