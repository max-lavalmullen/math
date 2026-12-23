import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P488
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨329147962543191825570024273525082287401,329147962543191825570024273525082287402⟩,⟨1810313793987555040635133504387952580705,1810313793987555040635133504387952580711⟩,⟨727746145182997126335323668763956937443,728075293145540318160893693037482019734⟩,⟨658295925086383651140048547050164574802,658295925086383651140048547050164574804⟩⟩
def K : DyadicBox := ⟨3648777873511963998289143232091398910525,3656335531031184817122590984978367785371⟩
def obs : Array DyadicBox := #[⟨10813442154826128107661088464365,10962813569831588150409410252785⟩,⟨85286489694725356265834260719410,86357772235274185829068973004503⟩,⟨507949143474640419584805274721011,513717717880224669052789607102059⟩,⟨2076622578961765303071446489931911,2097474165336360086795554339037039⟩,⟨5493405070206573002515484418986007,5539685498203380532236289848380532⟩,⟨8056554012448634990288150206324193,8106883156204287840524881821478233⟩,⟨5058722466517833457773896486306647,5077206111002351779324569099708721⟩,⟨1148186859306305828148778561101260,1149897890482621449526462484830131⟩,⟨108138138879500896631002340585376,108176493989367255752809356884179⟩,⟨5826606165823436988374099674121,5827834018086526979627775922649⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P488


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P489
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨337805476621847562818189957041183407051,337805476621847562818189957041183407052⟩,⟨1857930121420161595500044763726508738780,1857930121420161595500044763726508738786⟩,⟨746887908810904961391017995018056512989,747225714287526808953836184975097696400⟩,⟨675610953243695125636379914082366814102,675610953243695125636379914082366814104⟩⟩
def K : DyadicBox := ⟨4121755908478072096006694384025012764798,4130748752005288161947561274353898911582⟩
def obs : Array DyadicBox := #[⟨4387776370535338207278106043894,4451692421334913884665824688216⟩,⟨37181366825072005895244132469305,37675548288481240796446487480387⟩,⟨237325055346198714357281583222275,240189792287870618572607947231857⟩,⟨1047060245231942891303796753776673,1058330885238961276829327648647498⟩,⟨3049175872113843405603312934061111,3077231939388398381475771143755836⟩,⟨5131803880347861211493824199801868,5168162186744718270718896181172638⟩,⟨3852016349840507119929803553074428,3868947808386234172061320384518654⟩,⟨1026663269623669087139613179834864,1028641103872152183436958530872486⟩,⟨104692585765863145542127302311483,104747992149430250400173245665578⟩,⟨5652043105036668938608190704469,5652612997854492637628590773667⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P489


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P490
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨328397447829742163082173648270037616572,328397447829742163082173648270037616573⟩,⟨1806185963063581896951955065485206891146,1806185963063581896951955065485206891152⟩,⟨726086757151559922574685936325053170240,726415154599389664737768109973323207860⟩,⟨656794895659484326164347296540075233144,656794895659484326164347296540075233146⟩⟩
def K : DyadicBox := ⟨3610964896483818433481717546163368014231,3618410127973503419877885337531489903501⟩
def obs : Array DyadicBox := #[⟨11678879630301693402640361541501,11839453845120952204097371738978⟩,⟨91538109668856735598959160092671,92682201731598241782390561306937⟩,⟨541889180140680533004603511983875,548009990275339438035809600635553⟩,⟨2200469454318854369864978828164180,2222427330573905016703355607903043⟩,⟨5770858620948233659950112048051939,5819088533151729087740432821156754⟩,⟨8359678330693646965459089584044107,8411304990725497817715847293736105⟩,⟨5168922476393593329772422406131465,5187496018813304869615234776515867⟩,⟨1157999045466497446592342918319523,1159685536977312721912317778261386⟩,⟨108422534555553365420711329252710,108459552985653100743929857237062⟩,⟨5844843390217622259101775429111,5846140506020283307372317214290⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P490


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P491
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨24,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨338555991335297225306040582296228077880,338555991335297225306040582296228077881⟩,⟨1862057952344134739183223202629254428340,1862057952344134739183223202629254428346⟩,⟨748547296842342165151655727456960280192,748885852833677462376961768039256508274⟩,⟨677111982670594450612081164592456155760,677111982670594450612081164592456155762⟩⟩
def K : DyadicBox := ⟨4166159472059387399126667901358325008096,4175289674323311278979094921659453798529⟩
def obs : Array DyadicBox := #[⟨4052905891137210678961758781157,4112212396061348925317717695146⟩,⟨34557021576156572215848670250560,35018539283917970347949157766228⟩,⟨221891461514003557702438632966088,224583790128103129878898698994515⟩,⟨985323354574400793738571300476599,995991524939643385439187040828196⟩,⟨2892485490494091672702962562836556,2919294611198095120762415963302118⟩,⟨4924414429200931572850249714266708,4959666564868722500297591201358442⟩,⟨3754048402372053679924481822236922,3770804332862791461015766312291037⟩,⟨1015437461231748770744175529100853,1017436371304200969779228509066478⟩,⟨104372019679202538310562128933479,104429016658343656740378763716674⟩,⟨5639654913363586849610446438378,5640197150215866734794287206822⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P491
