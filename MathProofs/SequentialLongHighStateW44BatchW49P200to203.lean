import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P200
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨142397781591923520827185311100533645681,142397781591923520827185311100533645682⟩,⟨783187798755579364549519211052935051245,783187798755579364549519211052935051251⟩,⟨314841495099742904548906722843279890600,314983892881334828069733908154380424249⟩,⟨284795563183847041654370622201067291362,284795563183847041654370622201067291364⟩⟩
def K : DyadicBox := ⟨568646257379955750620575664033354175275,568866519991094434938083496045238082325⟩
def obs : Array DyadicBox := #[⟨3205969543845050136649758727807621882,3211782571695555996164698473681793859⟩,⟨3466295620875964060818289787394466075,3470360035149091378081650201161411919⟩,⟨2923717913222517487920711685760317347,2925389376334948728787427924480196374⟩,⟨1645974940948133916274977965527708853,1646225812007615310466470633723462144⟩,⟨603870712106215815230909142880109917,603957788674793945901967497389034387⟩,⟨145381458192706090712378102512432170,145426010259633404773310790595090313⟩,⟨23093810880459480518612146594634566,23102484183722157113027599609173953⟩,⟨2425330569240633435631218897363401,2426221468458852639490245259729354⟩,⟨169187144535498160105722605934893,169239791414008796431458568089454⟩,⟨7914439964925393902021569704712,7916327363991547681634575780563⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P200


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P201
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨143439406621664788482049359142151651941,143439406621664788482049359142151651942⟩,⟨788916736419156336651271475281834085675,788916736419156336651271475281834085681⟩,⟨317144528040500847333811133063297302441,317287967447122512122293182422439454096⟩,⟨286878813243329576964098718284303303882,286878813243329576964098718284303303884⟩⟩
def K : DyadicBox := ⟨572231399592134016908860925968866849919,572456306104416505412730082934252100091⟩
def obs : Array DyadicBox := #[⟨3111407207313735751382406520811575052,3117165683588795976414897946382631611⟩,⟨3395905571960313599404146989325700261,3399973127776262085821641361041780863⟩,⟨2888670731559822192853629762158050135,2890370126886510573257044928388066861⟩,⟨1635469344811613200382054676575776925,1635732448747794347247275234588287276⟩,⟨602341815930256042465247525710233529,602425456689380996635236389442829524⟩,⟨145453034446641513601297887152626136,145497459627714740941057048024490567⟩,⟨23165304621659066824069227864355880,23174040903456317445987042024557156⟩,⟨2437906744353683927681482436196411,2438808057970958449467790992615117⟩,⟨170303153533327285549349031517492,170356473748249799816302841009111⟩,⟨7972720443435578950819749793220,7974629677948019688183381418671⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P201


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P202
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨141368363935242563853605943588054654843,141368363935242563853605943588054654844⟩,⟨777526001643834101194832689734300601636,777526001643834101194832689734300601642⟩,⟨312565452660821308680322741273188841857,312706821024756551244176347216776896516⟩,⟨282736727870485127707211887176109309686,282736727870485127707211887176109309688⟩⟩
def K : DyadicBox := ⟨565150633611472297615799075984404787604,565366387992115547271217271822640657321⟩
def obs : Array DyadicBox := #[⟨3300857693419334199788527421674885186,3306721801028104903541483108714151581⟩,⟨3536265795522197890365272645510316900,3540325745809398198454080979044778671⟩,⟨2958109881619128170551184803584483831,2959753742370623739555982373638825588⟩,⟨1656103344967031242035390076732218861,1656342747995325651023212409604593071⟩,⟨605272242868759249109938833161088706,605362610761178671992687546081549453⟩,⟨145283791626160467713739581932725183,145328447165719665127421564824739969⟩,⟨23019472367369091856319098264986366,23028081935860682980620973480027323⟩,⟨2412627356763847331604638129569055,2413508012876030478343143911819274⟩,⟨168072728842665040704797412954274,168124719651492327603715349840197⟩,⟨7856552475282652690181208762419,7858418686715322250825988472088⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P202


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P203
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨144468824278345745455628726654630642780,144468824278345745455628726654630642781⟩,⟨794578533530901600005957996600468535290,794578533530901600005957996600468535296⟩,⟨319420570479422443202395114633388351186,319565039303700788947850743360042981832⟩,⟨288937648556691490911257453309261285560,288937648556691490911257453309261285562⟩⟩
def K : DyadicBox := ⟨575822646082954380930774146933886951842,576052224804468031077221349433142146752⟩
def obs : Array DyadicBox := #[⟨3019417146154702363741869017309566985,3025118958328611161195481431149587384⟩,⟨3326769634067975796133904857947253264,3330838922177311823222339966810188422⟩,⟨2853804033652016544221615079458384028,2855531007196221993759594556899816855⟩,⟨1624839305335061804398638575813816375,1625115349921353564015211325795908359⟩,⟨600723076703145968438943627203593068,600803217696879082066903871480284238⟩,⟨145496914633596945159244693444821069,145541191993588511387952924610291853⟩,⟨23232243280772012832994018947255837,23241040218958755163429050966720827⟩,⟨2450056219207619890888618772872154,2450967870934015087414452587132410⟩,⟨171394349360401541385431295871236,171448344518914907755802448810842⟩,⟨8030021904203421981364145642796,8031953120040430787115665135906⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P203
