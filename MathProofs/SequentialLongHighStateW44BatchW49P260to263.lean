import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P260
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨183231665622436136442790263992345831056,183231665622436136442790263992345831057⟩,⟨1007774160923398750435346451957902070808,1007774160923398750435346451957902070814⟩,⟨405125212691206297675009273687076632464,405308444356828733811452063951068978299⟩,⟨366463331244872272885580527984691662112,366463331244872272885580527984691662114⟩⟩
def K : DyadicBox := ⟨752905344216994885532645738030891468944,753388279281897940396315479497963559700⟩
def obs : Array DyadicBox := #[⟨705841429555429897051602481022783298,708411563068707771811057107899346926⟩,⟨1200895799404219583748394320772807652,1203995660847884199739985795520151709⟩,⟨1497732116557900453700542216715997111,1500154724482957642604458600991227986⟩,⟨1105490194298781344992216551301780118,1106405325255498839376150432221838251⟩,⟨481779514479627220425556386615023321,481897204128689123682669525583777067⟩,⟨130327211807223431726756078748734301,130347061577453442569617952196210720⟩,⟨22945184279148465562923949147085277,22954168775468396220702185252530300⟩,⟨2661143786662717392360516809130963,2662414193600608296235056259519332⟩,⟨201159183491156728671640460747792,201245769480384133165887980649400⟩,⟨9897698297072546515753943346970,9900851254066637309838707028970⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P260


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P261
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨184273290652177404097654312033963837316,184273290652177404097654312033963837317⟩,⟨1013503098586975722537098716186801105238,1013503098586975722537098716186801105244⟩,⟨407428245631964240459913683907094044305,407612518922616417864011338219128008146⟩,⟨368546581304354808195308624067927674632,368546581304354808195308624067927674634⟩⟩
def K : DyadicBox := ⟨759013912698443952723879011322772771169,759506318779779845422705822399805724041⟩
def obs : Array DyadicBox := #[⟨672671258003862636260027505632170496,675157845806718417849475920485030633⟩,⟨1159627533189162619512170939816295591,1162676552929305976973177259630098614⟩,⟨1463256664063977014937895917187068463,1465680160854017886911628120017992120⟩,⟨1089726387346722988648777811641144533,1090657423420090387312448076712174086⟩,⟨477573341170222503226337935464411216,477697275032101675935655373446284689⟩,⟨129580080711844977762618189976138760,129598766547824764697078784060022428⟩,⟨22866083378544122294075029063333491,22874992570177563701494490440632721⟩,⟨2659219955001919664738322232579389,2660496550917051790497712087437516⟩,⟨201566731877963033932112227132814,201654354886508289541088279262838⟩,⟨9937419357601614644308684715039,9940618608411968456529404891098⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P261


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P262
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨182202247965755179469210896479866840217,182202247965755179469210896479866840218⟩,⟨1002112363811653487080659930639267621193,1002112363811653487080659930639267621199⟩,⟨402849170252284701806425292116985583719,403031372500250456985894503013465450563⟩,⟨364404495931510358938421792959733680434,364404495931510358938421792959733680436⟩⟩
def K : DyadicBox := ⟨746950282859589874433168891468745818111,747424028142289702355334240159291537408⟩
def obs : Array DyadicBox := #[⟨739874868610872396881168133604865285,742528726908805682682625920476794180⟩,⟨1242576328761326683263559270221164303,1245725544703272359644644489000042563⟩,⟨1532049184066588789784508573925903043,1534469661234832020470055955116959864⟩,⟨1121031656786029177441801064041184019,1121930812331175205175877173725614760⟩,⟨485907218223658677013595316275293664,486018925990492172599742163970485477⟩,⟨131054705139672734878269242038019902,131075682280305705346032386966217392⟩,⟨23020245140520325960046659943696089,23029299069601431911815868599511628⟩,⟨2662626180026199757854563581641709,2663890128648774175014992554436063⟩,⟨200731676970560364294949725110889,200817242299686725829780865192480⟩,⟨9857745063795773072181721111838,9860853090549907499187397900293⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P262


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P263
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨185302708308858361071233679546442828154,185302708308858361071233679546442828155⟩,⟨1019164895698720985891785237505435554847,1019164895698720985891785237505435554853⟩,⟨409704288070885836328497665477185093048,409889590779194694689568899156731535880⟩,⟨370605416617716722142467359092885656308,370605416617716722142467359092885656310⟩⟩
def K : DyadicBox := ⟨765134016137841334771963152760374470705,765635955796001458412978393804510009106⟩
def obs : Array DyadicBox := #[⟨641113998685518118992568848684692818,643519239897235410429054126741024263⟩,⟨1119739506362141811734027562831678023,1122737442202443033299656736391188136⟩,⟨1429442545939274360197652248082889121,1431865654270013971418916108066634138⟩,⟨1074113603554374470063574710341218103,1075060084675598854343656042841418440⟩,⟨473388592643279767921424954825423473,473518901860397944785933991561805174⟩,⟨128831388491930004103235167049461068,128848901604007953562508019964399212⟩,⟨22784874505670973166277503440733070,22793704260756991021965295558306541⟩,⟨2656899904445307659464085237137909,2658182258861475110737768582201461⟩,⟨201944384243207536573879883365150,202033035676454441157143580107654⟩,⟨9975960911410456337090462006019,9979206742617922199742363430310⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P263
