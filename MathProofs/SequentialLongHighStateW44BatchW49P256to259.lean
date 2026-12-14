import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P256
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨163580730479279886332372476024364562561,163580730479279886332372476024364562562⟩,⟨899694017636039374828048618134005094085,899694017636039374828048618134005094091⟩,⟨361676995089687828680875544489870047822,361840575820167108567207916965894412388⟩,⟨327161460958559772664744952048729125122,327161460958559772664744952048729125124⟩⟩
def K : DyadicBox := ⟨652021412286127142202321835418815045605,652354719856955699538869698456559725985⟩
def obs : Array DyadicBox := #[⟨1598653060063010690206904990884968630,1602927000439811042215589719117209284⟩,⟨2145743266626849358364568748916961960,2149584100709711411443181240720333304⟩,⟨2181469443638360449820827018793255061,2183663125190562797597376482636616234⟩,⟨1390979445215035386709968600754227700,1391564025123350531227526550362940293⟩,⟨553662203644916993572881845496956085,553707751543607285852934503617456081⟩,⟨141689806112881203448166913102771899,141726799212048584268973822428955380⟩,⟨23773646229665196636924061172142951,23783162008006631657316356877393080⟩,⟨2619157442821204196614045423436011,2620263083608150502390275321620867⟩,⟨189196123103613831023464179626694,189264472998022376444075833518413⟩,⟨9031897406944303402667532085998,9034322195677085862446002317076⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P256


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P257
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨176701636441658577131002131407403648894,176701636441658577131002131407403648895⟩,⟨971859000429122174220511722740720068917,971859000429122174220511722740720068923⟩,⟨390687318172507114036645712541769467704,390864019808948772613776714673176871356⟩,⟨353403272883317154262004262814807297788,353403272883317154262004262814807297790⟩⟩
def K : DyadicBox := ⟨716462094747159675919404878070572963137,716889472502681953504426125994422520835⟩
def obs : Array DyadicBox := #[⟨943930273808175393289190774003751084,947048137437859186886239840876458928⟩,⟨1480302927721338596662886769008859763,1483698820736447871845543845785939663⟩,⟨1719075242895077444188499524738828158,1721463997809757904244187614974499676⟩,⟨1203280729062570926442256125006310540,1204090882088289451554906055811670356⟩,⟨507411586080908836092798780467341331,507494929450376610326363066416930202⟩,⟨134735029479686657882668679824448542,134761625584892444714588694842479261⟩,⟨23365930201631046760543068881678593,23375272635231746908275471174417886⟩,⟨2663512290762281717804456090638001,2664736619697033102870841862886924⟩,⟨198046597215179368816227997253359,198126802888149945562597182014327⟩,⟨9633144749425157958227659055974,9636026156333864637224937627094⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P257


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P258
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨163382300452717629749769929363228697755,163382300452717629749769929363228697756⟩,⟨898602652489946963623734611497757837652,898602652489946963623734611497757837658⟩,⟨361238266300958679376741313822098650736,361401648601411397006491083751461879437⟩,⟨326764600905435259499539858726457395510,326764600905435259499539858726457395512⟩⟩
def K : DyadicBox := ⟨651129054246088272762806310812226427930,651461098411061515521499547957071852243⟩
def obs : Array DyadicBox := #[⟨1610512747429501915015043019023541474,1614803936214842410531750925979719976⟩,⟨2156811644569919188263591120529218628,2160657457516595321764884203487117493⟩,⟨2188549043223290651707812407443691787,2190738720026195019629751333240778646⟩,⟨1393691064901814687790452876464327048,1394272202488160955140580497972422652⟩,⟨554291772608058607966825506114815957,554337069758016710926336570639795210⟩,⟨141771128683186410373676967092255166,141808244869402346315851415073986594⟩,⟨23775011437019817065727389939002527,23784524896925601671166656436127422⟩,⟨2618006357330966198969362570021180,2619110039722964171606321924056246⟩,⟨189038646107949803010062264283438,189106828693474777826420426261033⟩,⟨9022189285716150592486397403083,9024607991969295784097322362776⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P258


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P259
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨176900066468220833713604678068539513700,176900066468220833713604678068539513701⟩,⟨972950365575214585424825729376967325350,972950365575214585424825729376967325356⟩,⟨391126046961236263340779943209540864790,391302947027704484174493547887609404307⟩,⟨353800132936441667427209356137079027400,353800132936441667427209356137079027402⟩⟩
def K : DyadicBox := ⟨717524047554334377390008424323569569789,717953020888509150652771219267923436333⟩
def obs : Array DyadicBox := #[⟨935892744176350359896540675400212793,938993459735021857129218203509349495⟩,⟨1471290690161893555714976126524491972,1474678229615851722050014525589457305⟩,⟨1712233248873720236221552312636997310,1714623722027252513847684095720544603⟩,⟨1200341007103172446070807135537580294,1201154460914594056251673436291039135⟩,⟨506653571398109794210009734549772232,506737857544941268091486233282027615⟩,⟨134608911685370538271978292026532002,134635317382557161208359450357760921⟩,⟨23355149040565862243933842960437006,23364483434613920558701006166086160⟩,⟨2663685289030516220712751841984374,2664911181319669175394924590096844⟩,⟨198154804334409737373847204683885,198235200090125048557234383886336⟩,⟨9641557459503622895481196674894,9644446657019705836194483972360⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P259
