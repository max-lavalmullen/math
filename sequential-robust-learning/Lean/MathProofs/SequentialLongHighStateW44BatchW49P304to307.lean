import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P304
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨208431755642964863748955830773969597324,208431755642964863748955830773969597325⟩,⟨1146374656036306750619257069256832785282,1146374656036306750619257069256832785288⟩,⟨460842611726595313748941341841246779683,461051043482238278612690297672020749284⟩,⟨416863511285929727497911661547939194648,416863511285929727497911661547939194650⟩⟩
def K : DyadicBox := ⟨927307117835944688189056806069991440956,928076849949760056710014856503795268759⟩
def obs : Array DyadicBox := #[⟨192097065689459558741108553910374933,193071855366710543008686700436244483⟩,⟨451010626750933796761002838146886951,452768934118504242700857838169201729⟩,⟨760107017154546675021079463214304705,762188991011274800560433393267456414⟩,⟨723020275377401324458932662128052828,724205456436927586804297253943360507⟩,⟨374016173441983033916685836102608192,374294577729481377378856362074028181⟩,⟨110334381234791498923262784613984615,110351615408007939984126541071854422⟩,⟨20360966009890431236264175123884180,20366733864691057298706596082524885⟩,⟨2500496651308518651628378183482425,2501781808415992518874150285570174⟩,⟨203109896495800150963021847522577,203220613415974274403567675403333⟩,⟨10615387104849705574817340620513,10619903238393879917617794816672⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P304


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P305
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨213518379338998830945628682441422984880,213518379338998830945628682441422984881⟩,⟨1174351086364493570200957753427826416840,1174351086364493570200957753427826416846⟩,⟨472089136718526415220785016877986219569,472302655097865414051730645560427642557⟩,⟨427036758677997661891257364882845969760,427036758677997661891257364882845969762⟩⟩
def K : DyadicBox := ⟨970286308355944824426368577007397614357,971131524091526155161956877577550024668⟩
def obs : Array DyadicBox := #[⟨142736488272784353684188185331035911,143505017644636607964213814513770475⟩,⟨357263520653284448543415028948972573,358763724865911872293206433015876394⟩,⟨641827633366388394157577922240063057,643760291382198301694398386225114867⟩,⟨648530236119132727768141224887867934,649729949445634785361984279040010613⟩,⟨351133933500995325724536103520227723,351443035075541712735945753688701030⟩,⟨106069446780964696371568998978699170,106092153530097018465227737342763626⟩,⟨19737523207550344827056310361804076,19742329622571132396908640517753488⟩,⟨2442896490042105187382212157258718,2444141850221359572860134762806837⟩,⟨201323182246650460709558700762050,201437685509754519503389448834539⟩,⟨10684648491754342876724742886513,10689497535393770525723620556377⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P305


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P306
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨207498286838869224699760768942136086552,207498286838869224699760768942136086553⟩,⟨1141240577613780735848684229181748476036,1141240577613780735848684229181748476042⟩,⟨458778712200739855811171060131062887366,458986210487578725035870820900005023456⟩,⟨414996573677738449399521537884272173104,414996573677738449399521537884272173106⟩⟩
def K : DyadicBox := ⟨919738199438647032819246067194331457594,920494823040079684686110873441348616338⟩
def obs : Array DyadicBox := #[⟨202607251930217901062717564338857985,203623989454971936647463634862497217⟩,⟨470092324020306149985650458669064225,471899613263015834617699908863626264⟩,⟨783079468912026465498638331271644889,785186513960140318171679159482744181⟩,⟨736887804841500885661739468408700983,738068569484908874642328466075172952⟩,⟨378181785671470584675600877686741766,378454400827903543758211097935530967⟩,⟨111114161874299550488528567537655732,111130606565408680684017829003658643⟩,⟨20473739586719841069390158108730345,20479674351874924143894337870988329⟩,⟨2510310044981464526969291725535908,2511600755927442448930513405401120⟩,⟨203354778132533463812686369205869,203464730143409289701727293225802⟩,⟨10599463630070493518463607109910,10603920472516584944003827350122⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P306


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P307
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨15,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨214451848143094469994823744273256495652,214451848143094469994823744273256495653⟩,⟨1179485164787019584971530593502910726086,1179485164787019584971530593502910726092⟩,⟨474153036244381873158555298588170111886,474367488092524967628550122332443368385⟩,⟨428903696286188939989647488546512991304,428903696286188939989647488546512991306⟩⟩
def K : DyadicBox := ⟨978503328618528791688277719889799179838,979363174653673642019577252416196257898⟩
def obs : Array DyadicBox := #[⟨134999064364454171185266049844706543,135733693658358346212579221913101295⟩,⟨341853839627675601832151603727577065,343308552291618884790822223452681211⟩,⟨621411969775452388060550484172075345,623315160605951404727244963135730304⟩,⟨635089231457727966132187507938025934,636289806937800222557180267031619252⟩,⟨346902734873745022810634495427971725,347217283038513214392920094965776862⟩,⟨105284513082530088264758742656549732,105308391919054430821494185776804346⟩,⟨19622021537637085599719264495330230,19626642678580239187327570208466949⟩,⟨2431632883823374307718876943310356,2432869176954459420134064620280917⟩,⟨200912354779035642985911790137125,201027472543473187389840532700886⟩,⟨10694008615716935294592265652008,10698920369377801009580851666223⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P307
