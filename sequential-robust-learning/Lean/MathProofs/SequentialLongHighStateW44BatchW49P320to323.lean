import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P320
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨224065549652948752058395216884158016430,224065549652948752058395216884158016431⟩,⟨1232360523091218136321173692862869090365,1232360523091218136321173692862869090371⟩,⟨495408930282669690801111824530873374326,495632995832322639553170219747757532346⟩,⟨448131099305897504116790433768316032860,448131099305897504116790433768316032862⟩⟩
def K : DyadicBox := ⟨1069573428905470106349217892747280758595,1070599499089091921765891053160340526672⟩
def obs : Array DyadicBox := #[⟨74398083726075055374502514942067717,74847773638183543590585617496366507⟩,⟨211930335754622130934417593228667279,212958478593531671563739609207889816⟩,⟨434900674663688257108775646966691798,436474976474424292259430418997817351⟩,⟨502101658246023975775587206257905267,503277317213324311333198869635020701⟩,⟨302836402137438437646366229347185614,303202282448201291511938469560870190⟩,⟨97166096065805004274256822774396539,97203986798361849915843646895055853⟩,⟨18432299008117774038749859692624079,18434906731380748058966988678154427⟩,⟨2305993257336664459070450340858435,2307104872578635371924152783058965⟩,⟨195219280999508418833284802880041,195338851352249166615418692172459⟩,⟨10724472193521059744694626887072,10730048400679087503196073991467⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P320


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P321
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨225107174682690019713259264925776022691,225107174682690019713259264925776022692⟩,⟨1238089460754795108422925957091768124800,1238089460754795108422925957091768124806⟩,⟨497711963223427633586016234750890786169,497937070398110323605729494015816562195⟩,⟨450214349365380039426518529851552045382,450214349365380039426518529851552045384⟩⟩
def K : DyadicBox := ⟨1080189171031240392056803569287516856751,1081235086822008996790610717346287015757⟩
def obs : Array DyadicBox := #[⟨69582094019411092573339159943035021,70007294833466384811356432327960841⟩,⟨200702613899709287875645464343300458,201689590258833849180527601771169487⟩,⟨417288099518020450890830109995522241,418824998823137837054650731021097549⟩,⟨488394313196508739520198814552592546,489563567272374904218952431168819909⟩,⟨298018201880965921777817751353298854,298389000305566628405228431126290462⟩,⟨96281793427862125294568620706923303,96321352818915735105750091771083966⟩,⟨18304672762804730080097575269586577,18307103450057470853087402321658365⟩,⟨2291574892859690595837614726043721,2292669708120706701038524428133980⟩,⟨194448080350817182395601637283170,194567893821211236531964901060766⟩,⟨10720130657918960573824340116043,10725779765484842004720004915316⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P321


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P322
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨223036131996267795084815849371679025592,223036131996267795084815849371679025593⟩,⟨1226698725979472872966487171544234640756,1226698725979472872966487171544234640762⟩,⟨493132887843748094932527842960782325583,493355923975744362727612658810154004612⟩,⟨446072263992535590169631698743358051184,446072263992535590169631698743358051186⟩⟩
def K : DyadicBox := ⟨1059232271976143346476577744233602863307,1060239101703890792614917950663050166899⟩
def obs : Array DyadicBox := #[⟨79449252808371682702284638904235733,79924276336092844274350577535639079⟩,⟨223530733902134915401029797818621480,224600580382351373971465822856401540⟩,⟨452801510856326023247631396039932975,454412582680682282018649977103859729⟩,⟨515798026567416019748150415467984211,516979311052767023013529228614025083⟩,⟨307591441566539371294673343228586677,307952319707508413008466237395876869⟩,⟨98038911207575467060064407844297623,98075156854297675838133923912691941⟩,⟨18558829024326903711249187090720936,18561640940882021605352397618717536⟩,⟨2320124237710140077627496104218346,2321251850216498411091195986648245⟩,⟨195952843569655483675253253415806,196072123009893432467657471772743⟩,⟨10727236996468708074997431940093,10732741147588189655258988447250⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P322


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P323
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨16,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨226136592339370976686838632438255013529,226136592339370976686838632438255013530⟩,⟨1243751257866540371777612478410402574409,1243751257866540371777612478410402574415⟩,⟨499988005662349229454600216320981834912,500214142254688600431287054953420089929⟩,⟨452273184678741953373677264876510027058,452273184678741953373677264876510027060⟩⟩
def K : DyadicBox := ⟨1090833106507467774295231984928009620209,1091899015559242163049538498168678867074⟩
def obs : Array DyadicBox := #[⟨65099692766159713078879700182844131,65501788153609933723514841639675279⟩,⟨190095275141487336072162886475435266,191042597853808673759069871977448645⟩,⟨400373751124475308891930250146554233,401873544136243485124289973078650462⟩,⟨475002486046229919428819008617270623,476164712500234682454372227299915057⟩,⟨293250540667826379817569872532380765,293626051138603685512143524420469345⟩,⟨95406607170097127487750360533716794,95447819224092177714901669350253703⟩,⟨18178992587654303173309017162734786,18181272324774954660609162296228461⟩,⟨2277220405915959541206722023319014,2278298024858399976753389089324206⟩,⟨193657811203731316884414115762249,193777812723659448167930183340507⟩,⟨10714294835543294148134420224655,10720015901454178239986701974666⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P323
