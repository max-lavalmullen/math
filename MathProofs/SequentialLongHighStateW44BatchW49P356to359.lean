import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P356
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨231637203863467579025047397510718204853,231637203863467579025047397510718204854⟩,⟨1274004621249071684637760686308950126691,1274004621249071684637760686308950126697⟩,⟨512149857742126817224379795896197950929,512381494945990284803404843293708669138⟩,⟨463274407726935158050094795021436409706,463274407726935158050094795021436409708⟩⟩
def K : DyadicBox := ⟨1150383143669632832545285647680609037545,1151562621371659850047517215145993054187⟩
def obs : Array DyadicBox := #[⟨45268693213111679793507165377582215,45564376456777551274808524481913017⟩,⟨141024504005871748801827176915015280,141777544524612321584813156932102125⟩,⟨318120887281018476106052148042217570,319422092721836860468674912569819461⟩,⟨406258885206615812497979129861197059,407372190869117962089130308326075736⟩,⟨267711786816286362026777233898775214,268109695574325092152652170421511038⟩,⟨90703158159513601594270394264883046,90753240539805066567353821521759475⟩,⟨17516647926377035373090020387848720,17518513746581783933697071809446779⟩,⟨2199292220772157618485964257859067,2200268557751410315272026715822249⟩,⟨188985325590164696677942876373468,189105392746684431786126530484168⟩,⟨10656352151629264306912748512307,10662452697622698362447428679233⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P356


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P357
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨244758109825846269823677052893757291185,244758109825846269823677052893757291186⟩,⟨1346169604042154484030223790915665101517,1346169604042154484030223790915665101523⟩,⟨541160180824946102580149963948097370809,541404938934771948849973641000991128104⟩,⟨489516219651692539647354105787514582370,489516219651692539647354105787514582372⟩⟩
def K : DyadicBox := ⟨1312642356336467002641270482409022006856,1314145073065656066643110952125664180992⟩
def obs : Array DyadicBox := #[⟨18103466688542160542415642647910218,18237449014446951643377481887458344⟩,⟨65368739154027178751138028336445030,65775181778608425048985712868318396⟩,⟨172922550634710082147480066430237816,173780239854763277221183235972970966⟩,⟨264478927822028418023565433279962692,265409806304841524689213682851391901⟩,⟨207246808929830089151263446735969214,207674512558126621991674234745944909⟩,⟨79176337042823956924337000238765279,79247368750465391175711230997625813⟩,⟨16012907860027914999639223646495446,16015825366241462716861892731645868⟩,⟨2014091217473762677091715695849370,2014775135438990691882721423079183⟩,⟨175342102020435181674368167686745,175455217820138721491156957412290⟩,⟨10327425374007148318225024633522,10334320086032114894537428882436⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P357


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P358
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨231438773836905322442444850849582340047,231438773836905322442444850849582340048⟩,⟨1272913256102979273433446679672702870258,1272913256102979273433446679672702870264⟩,⟨511711128953397667920245565228426553843,511942567727234573242688010079276136187⟩,⟨462877547673810644884889701699164680094,462877547673810644884889701699164680096⟩⟩
def K : DyadicBox := ⟨1148153940635316271618712684285478452490,1149329115724505985918466665340861678129⟩
def obs : Array DyadicBox := #[⟨45875890731675968499715156037932188,46174947860809074273659085642452839⟩,⟨142586905713705424787699192570767660,143346437153338288227477104072502167⟩,⟨320854722407518817986988159114316689,322163051564994311375099452035488386⟩,⟨408651510890502467721605088821554745,409766902387194653225265792344111926⟩,⟨268633911198319432994758236192520758,269031100230812541799894484523110905⟩,⟨90873781579076851107740277358859211,90923543361662078015932668649233452⟩,⟨17540237269533577514855838284860017,17542110753518889080940474456366319⟩,⟨2202126144453158019909972810611709,2203106394041174713232505994253701⟩,⟨189166399440597884556635112532870,189286493061329693708264013841948⟩,⟨10659242340547666113196581149035,10665329438450487137983589245732⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P358


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P359
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨244956539852408526406279599554893155991,244956539852408526406279599554893155992⟩,⟨1347260969188246895234537797551912357950,1347260969188246895234537797551912357956⟩,⟨541598909613675251884284194615868767895,541843866153527660410690474215423661055⟩,⟨489913079704817052812559199109786311982,489913079704817052812559199109786311984⟩⟩
def K : DyadicBox := ⟨1315337680469989175520512401097979123195,1316845926768383519938017467048446627945⟩
def obs : Array DyadicBox := #[⟨17844841095594468063202083013386390,17977148102441083572722482242190200⟩,⟨64574148480385998873395539622290494,64976524785916062114692530339716273⟩,⟨171222135063736121284783710710437237,172073719626145020427956387609717421⟩,⟨262599207099627759885646266317177499,263526777578631124552579062415100095⟩,⟨206348721665712421359040722084454368,206776576859040574672481811614223865⟩,⟨78997394453568597614639968543034657,79068734248250102437763125161094493⟩,⟨15990981192256680929872356545355731,15993929280420594368924736856289059⟩,⟨2011381330336913008385728801047810,2012060425670339069817255669871807⟩,⟨175115835434510741978404676284411,175228765887247950916190467443555⟩,⟨10320351711412332300767245537181,10327256311580632642359041275153⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P359
