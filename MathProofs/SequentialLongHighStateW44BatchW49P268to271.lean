import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P268
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨179423721097978901646139446255104274361,179423721097978901646139446255104274362⟩,⟨986830466038883959053766954403073508985,986830466038883959053766954403073508991⟩,⟨396705847347631351539614315670035550612,396885271068729330441260455116290654889⟩,⟨358847442195957803292278892510208548722,358847442195957803292278892510208548724⟩⟩
def K : DyadicBox := ⟨731274222334226210488222771472151409846,731723983088374982048281600508410107253⟩
def obs : Array DyadicBox := #[⟨838160254233959397080634310255261558,841045319824613827543298729510897253⟩,⟨1359510894497971266187475324401390299,1362788507717193624789848566515310369⟩,⟨1625803373390611828058959285087446464,1628212019084004290463114731133022667⟩,⟨1162763034034805201459864123444877651,1163617926185439740361600172836078004⟩,⟨496892600736371899944802541352628764,496989215159242209929376557480199534⟩,⟨132959853713508964526505180920112206,132983756356215966148266687625056594⟩,⟨23206822143536318422686731726223467,23216038982424954693844266747604912⟩,⟨2664551140563117495948857720669847,2665796084199780813368148400238942⟩,⟨199458044211725062018329832802048,199540880111949305377673209774877⟩,⟨9746566569749612208232358860293,9749557330762216202583794169129⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P268


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P269
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨188081235176634638894305129771205394011,188081235176634638894305129771205394012⟩,⟨1034446793471490513918678213741629667060,1034446793471490513918678213741629667066⟩,⟨415847610975539186595308641924135126158,416035692210715821234202947053906331555⟩,⟨376162470353269277788610259542410788022,376162470353269277788610259542410788024⟩⟩
def K : DyadicBox := ⟨782075072756452409940807361341050958526,782603632581536692930182837901263868534⟩
def obs : Array DyadicBox := #[⟨561792724739157283074283012060229517,563984890567870262884565851622601434⟩,⟨1016524285790216626284490465211218220,1019380613302709888588186915965501458⟩,⟨1339540530972813676184708647836318065,1341956212892677205378051107217222239⟩,⟨1031835393175689514756917438760117489,1032822071150142614294267202955368227⟩,⟨461964820426276226700024773993252624,462112807868131004927372759998632714⟩,⟨126763451921129441873785395982772192,126778132451627994791225233075775323⟩,⟨22551256305276631983724085373838878,22559846643852754513472053718728063⟩,⟨2648564401505946797263325825395858,2649860396972634398285576913045633⟩,⟨202836093679602633142504454773210,202927533143395507493584660646142⟩,⟨10076315507085604736004249479457,10079691236036750288845530678796⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P269


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P270
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨178673206384529239158288821000059603532,178673206384529239158288821000059603533⟩,⟨982702635114910815370588515500327819426,982702635114910815370588515500327819432⟩,⟨395046459316194147778976583231131783409,395225132522578677018134872052131843016⟩,⟨357346412769058478316577642000119207064,357346412769058478316577642000119207066⟩⟩
def K : DyadicBox := ⟨727137300344115559490745093718777033597,727580782085426464522105250261896421056⟩
def obs : Array DyadicBox := #[⟨866365225375960551256913153456962584,869313917458578609553397059541851409⟩,⟨1392201672491117206383008250890957011,1395512674211348668031163919551052089⟩,⟨1651388449418857665214151963307005463,1653792413396831956128684820605379788⟩,⟨1173973651057276551396882626730091864,1174816331038183876785610669026950375⟩,⟨499818155088991089352137221576743246,499910921268185900565963727792470894⟩,⟨133458771934783427492962176092469214,133483434586000847320945734173767108⟩,⟨23253081251395151651296549333960798,23262336038592472530731910903869290⟩,⟨2664552767313991668758777191988442,2665792212298727613190965551275435⟩,⟨199084757500932400834714821261206,199166863507461207417195393995561⟩,⟨9715727864048289491805041093103,9718687936054633199788548500908⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P270


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P271
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨13,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨188831749890084301382155755026250064840,188831749890084301382155755026250064841⟩,⟨1038574624395463657601856652644375356620,1038574624395463657601856652644375356626⟩,⟨417506999006976390355946374363038893361,417695830756866474657328530118065143429⟩,⟨377663499780168602764311510052500129680,377663499780168602764311510052500129682⟩⟩
def K : DyadicBox := ⟨786759048639200893177983491421487796934,787295027578748704855336789935261125079⟩
def obs : Array DyadicBox := #[⟨541780637654315971042468346776484523,543916965698980504994885979196480788⟩,⟨989755772853918520748232491632937104,992573022820898899504025369684248388⟩,⟨1315619816533030777772826967403680222,1318031879947630345681818722336821280⟩,⟨1020388198299091358723968477340874808,1021385329062694242879763332148536622⟩,⟨458849011309891170161454058360780660,459001807562993265783461678529844556⟩,⟨126194040820760472219067927065962969,126208097773682225949883940219522441⟩,⟨22484698453910050435891854192643206,22493217850894209574157414992390819⟩,⟨2645795886831927764486793049041289,2647095061268609565861370955271922⟩,⟨203044321887577676721351148866041,203136516089022591261630244888238⟩,⟨10102471280803737086037996371885,10105883152781842574416887341554⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P271
