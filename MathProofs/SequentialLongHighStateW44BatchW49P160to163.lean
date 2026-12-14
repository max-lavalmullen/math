import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P160
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨115175192238248443750115342505992188764,115175192238248443750115342505992188765⟩,⟨633463557310366440625634383782957038202,633463557310366440625634383782957038208⟩,⟨254652350038767309131505022280748729357,254767525231005557575255137623254721549⟩,⟨230350384476496887500230685011984377528,230350384476496887500230685011984377530⟩⟩
def K : DyadicBox := ⟨490412107344606705853255552456361884033,490536370433502768838244030590563080382⟩
def obs : Array DyadicBox := #[⟨6054017109558180475391199771678759376,6060088343086353143541289069383010726⟩,⟨5358855789696535363054460943202353770,5362389953109547015328116293633339399⟩,⟨3705103474474144556449166191084850458,3706113073159564068781190121687059068⟩,⟨1811028203095307254337667269035153643,1811235906630717577373695484480027901⟩,⟨601109958566741986475178300805583971,601251367036037961631778907860299866⟩,⟨133989616607538554782022028034704153,134031238253114499643261571418096447⟩,⟨20027000589068060103675161733485557,20033717329326713195157500412572226⟩,⟨2011972338329700500057962996780765,2012615072210351904913859368704586⟩,⟨136544888102623544892525013669617,136582890223038041481397570156002⟩,⟨6302092610626828804451236919970,6303523196989318719315913408116⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P160


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P161
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨116216817267989711404979390547610195025,116216817267989711404979390547610195026⟩,⟨639192494973943412727386648011856072637,639192494973943412727386648011856072643⟩,⟨256955382979525251916409432500766141200,257071599796793241627814411891313751398⟩,⟨232433634535979422809958781095220390050,232433634535979422809958781095220390052⟩⟩
def K : DyadicBox := ⟨492913574551776779243087023793586247150,493040741076619583278453361611542287344⟩
def obs : Array DyadicBox := #[⟨5938437660249621208321576107401837615,5944542332281213529255665381709129774⟩,⟨5288681421766537504005433746067280674,5292250115189579112838005122224289774⟩,⟨3681747946008314262566945636808141637,3682778730311517103035977222600152216⟩,⟨1809131634878490154238650575099412439,1809331302975576488751315478843175896⟩,⟨602781610844151862846316601946051889,602922065602563986124024674292710485⟩,⟨134743808021570699266776458162271871,134785701000833791403584451963543627⟩,⟨20181415413066866281967481230866992,20188211025623621547779300014493407⟩,⟨2030281569949454261341218115979424,2030932824382748753292930622936513⟩,⟨137894708412027758857370222604254,137933182849672882721856488309497⟩,⟨6366443829592833907670480926542,6367888800496084594478507575440⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P161


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P162
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨114145774581567486776535974993513197926,114145774581567486776535974993513197927⟩,⟨627801760198621177270947862464322588593,627801760198621177270947862464322588599⟩,⟨252376307599845713262921040710657680614,252490453374427280749697576685651193815⟩,⟨228291549163134973553071949987026395852,228291549163134973553071949987026395854⟩⟩
def K : DyadicBox := ⟨487974388962442956771802815021888505673,488095833727408671943492837655536524359⟩
def obs : Array DyadicBox := #[⟨6168067719275474664328256448304763707,6174102686041100543180870358102866376⟩,⟨5427632136438926845080841398033934348,5431131210180869721087289494904508524⟩,⟨3727527005089111677067331146701789980,3728516056739801485069841891946194829⟩,⟨1812527766373235445331469337271530761,1812743674791848233655922323330324080⟩,⟨599337696195366933953351944090025125,599479973075876548928654318938367993⟩,⟨133221922091551146722783075735284190,133263267927575763881428199191848660⟩,⟨19871976833875629701057058140248531,19878615753025024662560285077251791⟩,⟨1993722247124423248281181417384186,1994356639191084945707699407231660⟩,⟨135204651644182294371277095413153,135242192522300267409825441529491⟩,⟨6238324400299687628456237677227,6239740943139852613235603842665⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P162


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P163
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨117246234924670668378558758060089185863,117246234924670668378558758060089185864⟩,⟨644854292085688676082073169330490522246,644854292085688676082073169330490522252⟩,⟨259231425418446847784993414070857189943,259348671653371518453371972828917279132⟩,⟨234492469849341336757117516120178371726,234492469849341336757117516120178371728⟩⟩
def K : DyadicBox := ⟨495420556680386623774367995999882661695,495550644579442625702434157636703454917⟩
def obs : Array DyadicBox := #[⟨5824127035459888363979228867113004086,5830261486360089583732811556177082479⟩,⟨5218803918278530644502201239531697341,5222405753822086191437421908425380169⟩,⟨3658023876648231966588112866235653594,3659075988037366446410975019596030749⟩,⟨1806883809154493109092344740647332796,1807076673594865267402795967255392935⟩,⟨604312632354334053044095550707756513,604452068821147908254830883950511738⟩,⟨135466459503912695771670074652669866,135508612506428304342968941486915186⟩,⟨20331546515617764558776704308349272,20338420165902818929768962621922707⟩,⟨2048216603210088608767964741562759,2048876357420002167666883113662332⟩,⟨139222304251863472719542209034934,139261251152340274016183315978373⟩,⟨6429865926315884694659422821593,6431325292625797669158886305419⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P163
