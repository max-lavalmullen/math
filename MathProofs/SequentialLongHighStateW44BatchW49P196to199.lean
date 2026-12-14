import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P196
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨122746846448767270716767523132552377187,122746846448767270716767523132552377188⟩,⟨675107655468219988942221377229038074528,675107655468219988942221377229038074534⟩,⟨271393277498224435554772993646073305960,271516024344673202825489761169205858340⟩,⟨245493692897534541433535046265104754374,245493692897534541433535046265104754376⟩⟩
def K : DyadicBox := ⟨509420215326519528196986560382863119192,509566826612429764905179741077729549278⟩
def obs : Array DyadicBox := #[⟨5215348359066305405000796757982102179,5221585307525066534141379398154939092⟩,⟨4838542670106821024405916702724304140,4842304304316192215767662189234054243⟩,⟨3521099979534217132809907073354689534,3522272503771467413734909167007031312⟩,⟨1788678569851989812548689719866348927,1788845107801848155203769347796321451⟩,⟨610427752459462480038149317473758252,610560403740587940730325750747583704⟩,⟨138931633981836999767731491374239750,138975018907817846973037906808007815⟩,⟨21089828496548137364913918930664566,21097118974244997193429103311474848⟩,⟨2141187954230995090382767506366015,2141894461878505082751167058049343⟩,⟨146201211018111103659255016115087,146242784148337968278196609415499⟩,⟨6765651994474357039375567859305,6767191601635193298733776857930⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P196


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P197
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨135867752411145961515397178515591463519,135867752411145961515397178515591463520⟩,⟨747272638261302788334684481835753049354,747272638261302788334684481835753049360⟩,⟨300403600581043720910543161697972725840,300539468333454866872058558876488317307⟩,⟨271735504822291923030794357031182927038,271735504822291923030794357031182927040⟩⟩
def K : DyadicBox := ⟨547247780625810769223458133965866137629,547440755784207719069035517336847216578⟩
def obs : Array DyadicBox := #[⟨3830617312046208870003478086068315534,3836703685139535681374240043856008177⟩,⟨3915907238044592609214378128027521938,3919920990710812357535698754350850988⟩,⟨3137163095236481082262160553881705944,3138660629192057209927966243687483219⟩,⟨1705674467930837543594841315654360905,1705866064783851656775864536241545358⟩,⟨610854709103209373407486013413195871,610960917718698941257925419825205064⟩,⟨144307013662970729634818194314610676,144351874109397918984311419763511142⟩,⟨22561750560840105395747640838460380,22569997911439090136868722410224814⟩,⟨2340324751173943821506069089233132,2341151626376686579986732501140291⟩,⟨161934254901087837677974971983356,161982892623094976147622118118948⟩,⟨7542581682694256354005925072054,7544340886676357691499568736144⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P197


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P198
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨122548416422205014134164976471416512381,122548416422205014134164976471416512382⟩,⟨674016290322127577737907370592790818095,674016290322127577737907370592790818101⟩,⟨270954548709495286250638762978301908874,271077097125917491264772927954773325390⟩,⟨245096832844410028268329952942833024762,245096832844410028268329952942833024764⟩⟩
def K : DyadicBox := ⟨508897074956518499541901896948309130915,509043062466576344419409191862674423444⟩
def obs : Array DyadicBox := #[⟨5237168621806088970315553263499523018,5243403561261714886262099427991535928⟩,⟨4852415031498387319970289190695455471,4856171424599797360311271183607758644⟩,⟨3526320535701381944081199668787722063,3527488531871868032309172574764352793⟩,⟨1789513946938285291506370692183020198,1789681204238307034784428284953076971⟩,⟨610268139509923293559317629283143561,610401076576335481657205463521536553⟩,⟨138818553171881465353904457395436458,138861898790998829121206683701312808⟩,⟨21063815273352596550592645590810148,21071090763255589123063937921633884⟩,⟨2137922245849737298703980765202448,2138627027826365687442547243984535⟩,⟨145952997146956472293563060112407,145994472412117643958899955181987⟩,⟨6753633627141114799788768397948,6755170234978398292536666913648⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P198


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P199
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨9,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨136066182437708218097999725176727328325,136066182437708218097999725176727328326⟩,⟨748364003407395199538998488472000305787,748364003407395199538998488472000305793⟩,⟨300842329369772870214677392365744122926,300978395552210578432775392090920850258⟩,⟨272132364875416436195999450353454656650,272132364875416436195999450353454656652⟩⟩
def K : DyadicBox := ⟨547871473481091812043711679258435749099,548065233392418237589040822412308080941⟩
def obs : Array DyadicBox := #[⟨3810879900005203354536612092615634295,3816959803657938120995892255251263129⟩,⟨3902070836139621253163962111175097414,3906086896040363070678096979823355515⟩,⟨3130857019087093420607799959610686725,3132359771785952632780276583154993186⟩,⟨1704025891164280398871232007823136782,1704218786229218288439558753244100182⟩,⟨610710549229665197673236922818267784,610816237120334830963796171438727456⟩,⟨144355568140387030101497863128762109,144400430845784590101510285128051656⟩,⟨22579994400820861149409710753851144,22588255369988207814571369991569449⟩,⟨2343057747837603841162809663631275,2343886532643374596714698452274259⟩,⟨162160842560961278429856111028180,162209596911779782088689409071341⟩,⟨7554038774772794190609688620011,7555801666635791584165893441949⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P199
