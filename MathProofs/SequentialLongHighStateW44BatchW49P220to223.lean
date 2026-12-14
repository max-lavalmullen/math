import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P220
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨156009076268761059365720295397804374139,156009076268761059365720295397804374140⟩,⟨858049919478185826511461624687924057764,858049919478185826511461624687924057770⟩,⟨344936067630230702257607573124545471221,345092076706499463316973293419943275598⟩,⟨312018152537522118731440590795608748278,312018152537522118731440590795608748280⟩⟩
def K : DyadicBox := ⟨619552372480657906066884878362577845129,619840434998625599554952130032938363636⟩
def obs : Array DyadicBox := #[⟨2094424092767314387898045954701746821,2099331306669935487692912213499781128⟩,⟨2587342788111313908607080415207638899,2591334599594555475948438261805333516⟩,⟨2451351231461409334122423944467072882,2453376055742739433260341110729889088⟩,⟨1490831722001850068457442564448836503,1491286723115954262057500825133265702⟩,⟨575811321112918539825558291738096885,575857611683075491330938969021801456⟩,⟨144205189615987398915912055834453194,144246153536939075046730708857114741⟩,⟨23721269585654149962700768123727378,23730610063443814605506441200620437⟩,⟨2565785722974725715787626834973131,2566815052289533964641781788985688⟩,⟨182749573107662669922066829132328,182811811701117994877113612821181⟩,⟨8650299228562527473806439813894,8652507273411006444533902729992⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P220


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P221
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨157050701298502327020584343439422380399,157050701298502327020584343439422380400⟩,⟨863778857141762798613213888916823092194,863778857141762798613213888916823092200⟩,⟨347239100570988645042511983344562883062,347396151272287147369532567688002305445⟩,⟨314101402597004654041168686878844760798,314101402597004654041168686878844760800⟩⟩
def K : DyadicBox := ⟨623831752818182677385305893054942043292,624125692071346602545575183848863385988⟩
def obs : Array DyadicBox := #[⟨2020932396307020281124251309671911457,2025756288402664986492774966500482037⟩,⟨2524335826277473663706257752504257011,2528311633440875502311243132340493496⟩,⟨2414334870853476873915888810269037869,2416384639405773506963821078416896027⟩,⟨1477574203607227022292408257113424295,1478046729480063823041287761065135183⟩,⟨573007771601968846114259841521238679,573052823636330831330982440456332325⟩,⟨143933406697641803086613455329217886,143973912017368111125879111870619818⟩,⟨23741220215821554155023079185167991,23750594696836607425157995635684973⟩,⟨2574249904813362556051776066723239,2575289867429505533968600105167465⟩,⟨183687577524387620321667600146165,183750623425276148113994673550040⟩,⟨8704094309900705187522583171849,8706330376928043993440670299726⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P221


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P222
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨154979658612080102392140927885325383301,154979658612080102392140927885325383302⟩,⟨852388122366440563156775103369289608155,852388122366440563156775103369289608161⟩,⟨342660025191309106389023591554454422478,342815004849921186491415732482339747865⟩,⟨309959317224160204784281855770650766602,309959317224160204784281855770650766604⟩⟩
def K : DyadicBox := ⟨615379680906442279032922363055362854847,615662038987456780843897956757273511389⟩
def obs : Array DyadicBox := #[⟨2168711646466062066997769559730327883,2173699692156286637058832999117118162⟩,⟨2650277635246557784557184240898900680,2654283773424950076395786011451496372⟩,⟨2487864791322651130620897808074924739,2489864528095041651037108303337808688⟩,⟨1503766796948992556717387196034379205,1504204608473457166711818168649715600⟩,⟨578499324829309974045354292889626790,578547015544303973610511979450134974⟩,⟨144449486174593267388306398058724856,144490876344421308624204603163394705⟩,⟨23697566818339440244140424915670214,23706870888332934616685544783169308⟩,⟨2557081973410830225411868646776175,2558100774101788870432792106162922⟩,⟨181807415343816376526755499234006,181868866561760757398247633975408⟩,⟨8596751808581801227708015451971,8598932690687283022704955617159⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P222


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P223
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨158080118955183283994163710951901371238,158080118955183283994163710951901371239⟩,⟨869440654253508061967900410235457541809,869440654253508061967900410235457541815⟩,⟨349515143009910240911095964914653931807,349673223128865424195090128625605833181⟩,⟨316160237910366567988327421903802742476,316160237910366567988327421903802742478⟩⟩
def K : DyadicBox := ⟨628118288057370914120647131460291837886,628418140535078954557582676648007828112⟩
def obs : Array DyadicBox := #[⟨1949961759623363840719611199928236669,1954701908558285710947325660033647287⟩,⟨2462749057824387642718243398314487941,2466707554815272835170874784977508090⟩,⟨2377695774733111998998958700379436960,2379769723088643521070225112834543305⟩,⟨1464311214350028451710334751833124115,1464801176871575441691204047913564966⟩,⟨570156590808300654852341011710897218,570200824157209123506508929957857757⟩,⟨143640852817698386758162148270573324,143680877715002428326211603164515295⟩,⟨23756944172848719704103351040417845,23766349348827904933643747864842858⟩,⟨2582271401831985751833491399782858,2583321845600181670184230969705179⟩,⟨184599128907967215950336007753955,184662983144612044001754745013048⟩,⟨8756867674506619824666947774999,8759131977629970541487461479909⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P223
