import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P088
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨56922069006441054799324587579667718237,56922069006441054799324587579667718238⟩,⟨313071379535425801396285231688172450303,313071379535425801396285231688172450309⟩,⟨125854694573241172161306663138645325021,125911616642247613216105987726224992743⟩,⟨113844138012882109598649175159335436474,113844138012882109598649175159335436476⟩⟩
def K : DyadicBox := ⟨396875887450290289507874707431383574371,396900447970447371594124351603222908150⟩
def obs : Array DyadicBox := #[⟨9204618325552007636478779601586642601,9206183619658021568458624851735161019⟩,⟨6700404982180771991448685021133209564,6701380643366681253418183666090249996⟩,⟨3533314260736876172109767039980857779,3533997840081198918479660759776068100⟩,⟨1339117909362602448223242032545966811,1339448391873660229474906951554107213⟩,⟨361578338162609248353307744093169253,361680794966000076327926091008170482⟩,⟨69009935363201327019586369476764974,69030955978748891079297915835335451⟩,⟨9252864540254711006260239344583605,9255759604826854047388459629676676⟩,⟨867804526388304349659428602092966,868074189396354315582299481568884⟩,⟨56774698314859857599858516357624,56791763285744389813565426040475⟩,⟨2587012487177314565227019248211,2587748570246979504426402895080⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P088


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P089
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨65579583085096792047490271095768837886,65579583085096792047490271095768837887⟩,⟨360687706968032356261196491026728608373,360687706968032356261196491026728608379⟩,⟨144996458201149007217000989392744900565,145062037784234104009048479663840669407⟩,⟨131159166170193584094980542191537675772,131159166170193584094980542191537675774⟩⟩
def K : DyadicBox := ⟨405861111235420401188134404633593303498,405894449319143959993248230882651561003⟩
def obs : Array DyadicBox := #[⟨9468544677675964796317887458815139853,9470786946301431731295988272160628553⟩,⟨6993432390715747868388996293712826826,6994720623561388242528822585608331349⟩,⟨3780148203099680579189541097653415313,3780910476207985788625104753271648143⟩,⟨1474520697145935970509930263793189442,1474896256194850851053123889340024310⟩,⟨409321160097549279539483947007891450,409439669762103697673039816234980227⟩,⟨79978269286115329167900506164532530,80002900444953174281506697875993401⟩,⟨10918548783597283463489423863435505,10921961149257130404300205081707283⟩,⟨1036966046735317155619576374379410,1037283189035990896459214664991480⟩,⟨68368046415439568296264650967411,68387910267044274366975659951642⟩,⟨3127105555960058310291597683406,3127947399772756633450682655268⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P089


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P090
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨56171554292991392311473962324623047408,56171554292991392311473962324623047409⟩,⟨308943548611452657713106792785426760744,308943548611452657713106792785426760750⟩,⟨124195306541803968400668930699741557819,124251478096096959792980404662066180869⟩,⟨112343108585982784622947924649246094816,112343108585982784622947924649246094818⟩⟩
def K : DyadicBox := ⟨396165440528156675034644377212791190091,396189314826086230912081177490402587521⟩
def obs : Array DyadicBox := #[⟨9165305110695936146940425924681118788,9166816888890658213252499680693063710⟩,⟨6664562708330988180605362096738903999,6665514683225561548762249644406987694⟩,⟨3507784359354291869698139587328288716,3508458852919697403979721576397659010⟩,⟨1326417736386425456360611184983359191,1326743522882323397405839331698681923⟩,⟨357333218364246203723424160938110264,357434132342008576631936160380614087⟩,⟨68062268068823272310041588968365934,68082960086013713143999906207791025⟩,⟨9111031294864237722179515136136536,9113880695919217317704687835119219⟩,⟨853487687010318385765645656922267,853753200974456752600032766518371⟩,⟨55794282567408369030690336066334,55811101099422471655490828302811⟩,⟨2541224689464307390218731244077,2541951232707163990152164198056⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P090


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P091
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨66330097798546454535340896350813508715,66330097798546454535340896350813508716⟩,⟨364815537892005499944374929929474297932,364815537892005499944374929929474297938⟩,⟨146655846232586210977638721831648667768,146722176330384757432174062727999481280⟩,⟨132660195597092909070681792701627017430,132660195597092909070681792701627017432⟩⟩
def K : DyadicBox := ⟨406710166175487461805977593541737932257,406744343070485925179524766633034916003⟩
def obs : Array DyadicBox := #[⟨9475333231011852590008246534750293010,9477638745223607930838618252059778714⟩,⟨7008582381001683101533217826008585986,7009901148298512975220487324332235092⟩,⟨3797456840622061070967199849009440755,3798223336648426510957866217359945137⟩,⟨1485287254649396693429285390971719294,1485665839457886056437700561022911829⟩,⟨413344351846697443476312620908442565,413464092455550851145840287443948817⟩,⟨80929364022601027711853250946478694,80954293552370597598035391830193274⟩,⟨11064992718126635429808609498437795,11068449455685660059786083177185570⟩,⟨1051920548793491467825085471957422,1052241810620868782232184592169366⟩,⟨69393488389743664792936562721944,69413593106217410155637195074354⟩,⟨3174759154222664193662068653829,3175609866590896633841086750385⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P091
