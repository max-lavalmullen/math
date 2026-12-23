import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P440
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨305733317713973983289605122667782387180,305733317713973983289605122667782387181⟩,⟨1681533247426856908092828174672803129490,1681533247426856908092828174672803129496⟩,⟨675976365465596477053316926218466858054,676282098783310451036606531341134640445⟩,⟨611466635427947966579210245335564774360,611466635427947966579210245335564774362⟩⟩
def K : DyadicBox := ⟨2666042993937337067284165859828090123320,2670806738386590528319017898391482290817⟩
def obs : Array DyadicBox := #[⟨109091856226150337270232235181108,110387050133866582216255448329605⟩,⟨705657229415285428803607920295575,713187785225619485242361969530440⟩,⟨3458585893953219651094710113824677,3491396877093969716467329397400581⟩,⟨11293144605300000336177050456700639,11384762307538878607791825057863585⟩,⟨22209776264962978057643176413914059,22350888840869221205699423282716317⟩,⟨21689278910650109397210909510822374,21779813745569378077114418062267514⟩,⟨8636868797860235077035124664956165,8654693627231112822263589183687617⟩,⟨1403486902548783096391222291357746,1404433274847290089927967845335649⟩,⟨117768482083331650970911311571212,117780763397605484541912913077470⟩,⟨6691536143216535738507140548756,6695309199347659808874218377277⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P440


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P441
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨306774942743715250944469170709400393440,306774942743715250944469170709400393441⟩,⟨1687262185090433880194580438901702163920,1687262185090433880194580438901702163926⟩,⟨678279398406354419838221336438484269895,678586173349098135089165805609193670292⟩,⟨613549885487430501888938341418800786880,613549885487430501888938341418800786882⟩⟩
def K : DyadicBox := ⟨2702191208523338143581932251490339066987,2707052529080556860073559081178277305121⟩
def obs : Array DyadicBox := #[⟨98826252575027700002430411307995,100007814430850251147481247308476⟩,⟨645028422366191944666783888773539,651964585915638625575351046428805⟩,⟨3189961619304494753296381072548152,3220484244143568026722558074469774⟩,⟨10528173372616641835850278702468140,10614480243711596089437619351380166⟩,⟨21004710314169287438061792181495584,21140059483232383786692454194542540⟩,⟨20899716957126771063331810206989424,20988714882224776547126979057903408⟩,⟨8479520322712742500030432367284568,8497510513393983367807385369634623⟩,⟨1394004156623860670142094596658700,1394982682211374693643275871869365⟩,⟨117253969733456194519867864954715,117266386687578089594217970352320⟩,⟨6639141366359683371359596087324,6642788124655799341765752261157⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P441


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P442
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨304703900057293026316025755155303396341,304703900057293026316025755155303396342⟩,⟨1675871450315111644738141653354168679875,1675871450315111644738141653354168679881⟩,⟨673700323026674881184732944648375809309,674005026926732174211048970403531112709⟩,⟨609407800114586052632051510310606792682,609407800114586052632051510310606792684⟩⟩
def K : DyadicBox := ⟨2630911943832236071927136390744801126530,2635581283852910394041888052732625961508⟩
def obs : Array DyadicBox := #[⟨120240130312615946325188255641862,121657797524106651931153327237069⟩,⟨770873792276931055487002677704509,779038333537243874438527077101039⟩,⟨3744696054751048810092779459693217,3779920143158255779427373911256396⟩,⟨12097737385585346842162392436396410,12194866921013937047357872047950300⟩,⟨23454583168787619397716521911769604,23601522361850740943475864230429625⟩,⟨22485067124277718326202372419036000,22577072990440061899115979080543699⟩,⟨8791493645942272564481161019821796,8809145353768192448773999529669672⟩,⟨1412739044159959621957818775000916,1413653902844881669298173099608015⟩,⟨118289908421279430343124574950419,118302310677341790918138662493514⟩,⟨6744583211099556675152072830387,6748481507109458291928264700188⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P442


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P443
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨307804360400396207918048538221879384278,307804360400396207918048538221879384279⟩,⟨1692923982202179143549266960220336613529,1692923982202179143549266960220336613535⟩,⟨680555440845276015706805318008575318638,680863245205676411914723366546797198026⟩,⟨615608720800792415836097076443758768556,615608720800792415836097076443758768558⟩⟩
def K : DyadicBox := ⟨2738520540346003174869263331855382920660,2743480367915973181809471525753024530086⟩
def obs : Array DyadicBox := #[⟨89597437468994856947084836595788,90676071964759377765766168419287⟩,⟨590001754078154589714680368513054,596393893773793942051504708879623⟩,⟨2943750740790520108281985692748455,2972155088619213745187530991772503⟩,⟨9818242717971208709429368844938393,9899555533662880417082795310295493⟩,⟨19866154486267045254848850159015029,19995942028656834275686027710026196⟩,⟨20135193321460527655211149850056360,20222627393956637821070172995771111⟩,⟨8323208544443590025774350953581490,8341352027157501894389866383451979⟩,⟨1384505117038825155254409132590441,1385515679824755320096695768125743⟩,⟨116757905104643734050386288532485,116770572310013130306566100700679⟩,⟨6588641386871724964872242085549,6592163891210271762958166201455⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P443
