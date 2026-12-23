import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P208
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨138589837067466286030534493363292088986,138589837067466286030534493363292088987⟩,⟨762244103871064573167939713498106489423,762244103871064573167939713498106489429⟩,⟨306422129756167958413511764826238808747,306560719593235424699542299319602100840⟩,⟨277179674134932572061068986726584177972,277179674134932572061068986726584177974⟩⟩
def K : DyadicBox := ⟨555946563721859469546773741984415132053,556150541817105790208490598037823096939⟩
def obs : Array DyadicBox := #[⟨3563831664784871755392492578710143927,3569819006132739088470704611332743655⟩,⟨3726938108942019302817582525039296805,3730979368957871697115319550187165980⟩,⟨3049612672521545040771758043178140557,3051182259952361050363897450034765717⟩,⟨1682128973344891088980387964204942966,1682341524907042471401957091742262641⟩,⟨608499759957103221149674258439111727,608598495590303104851433043653737962⟩,⟨144886203221447638258652468745137925,144931033219830101164662363783998013⟩,⟨22800831865353122777346307374185282,22809262664409399219237128523177618⟩,⟨2377015640094041764613906611384338,2377868917469886950933854720322447⟩,⟨165009657018954229423629475292220,165059922543486818970165716170196⟩,⟨7698912194693396775702316172692,7700723087728691629090154230741⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P208


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P209
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨147247351146122023278700176879393208636,147247351146122023278700176879393208637⟩,⟨809860431303671128032850972836662647498,809860431303671128032850972836662647504⟩,⟨325563893384075793469206091080338384294,325711140735221915492484791257217777506⟩,⟨294494702292244046557400353758786417272,294494702292244046557400353758786417274⟩⟩
def K : DyadicBox := ⟨585759595633643217533546256618521547699,586002207685423269642732836423294888389⟩
def obs : Array DyadicBox := #[⟨2778598559086075974322243336438059792,2784134440142742346230175730483556194⟩,⟨3142471510042943705293679944039204234,3146538563534987661603372297591237723⟩,⟨2758660424924935659122171565802009925,2760461467990473806070918577722161567⟩,⟨1594971083013991783746546117850324588,1595285459863278395327429728615705592⟩,⟨595832994246850092161778585720426551,595903172950203156388509217944493281⟩,⟨145482855325222739205460111060514337,145526618729787449245109215325718693⟩,⟨23394220889791847757050435031069540,23403172968125558542203660245694337⟩,⟨2481424905245077518841415936579039,2482364658053478722758393413320308⟩,⟨174279411206397875499384789798494,174335276160800225312654406428220⟩,⟨8183168683134926330507430777094,8185161301168231705341627942714⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P209


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P210
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨137839322354016623542683868108247418157,137839322354016623542683868108247418158⟩,⟨758116272947091429484761274595360799863,758116272947091429484761274595360799869⟩,⟨304762741724730754652874032387335041545,304900581047084771276416716255443288966⟩,⟨275678644708033247085367736216494836314,275678644708033247085367736216494836316⟩⟩
def K : DyadicBox := ⟨553517191325466016686543069811540624246,553718084057773002193700002074515019695⟩
def obs : Array DyadicBox := #[⟨3636514926582649398209886823681091000,3642531765245575997780305535624165720⟩,⟨3778846922590343275263665113862254228,3782881496458419241649330894058932469⟩,⟨3073970148123838778821558187883659882,3075519779357303470104871514191379953⟩,⟨1688818610066336126408329565326620588,1689024845474905999834145389463762697⟩,⟨609229849429837510413246084078214659,609330716707078387456559656625319006⟩,⟨144745244537468616924284506076678603,144790096383396117325630360906088854⟩,⟨22737340906266915467649327410552969,22745721883587920733470872614581493⟩,⟨2367073825728859062191413700535581,2367919780175864022441542857301266⟩,⟨164168914589946781469709281916316,164218725247149527703107338512275⟩,⟨7655992606592852746092981106018,7657789008048775993138811399757⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P210


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P211
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨147997865859571685766550802134437879465,147997865859571685766550802134437879466⟩,⟨813988262227644271716029411739408337057,813988262227644271716029411739408337063⟩,⟨327223281415512997229843823519242151497,327371279281372568915610374321376589379⟩,⟨295995731719143371533101604268875758930,295995731719143371533101604268875758932⟩⟩
def K : DyadicBox := ⟨588505884318902724357491821578415839065,588752125457978464721856574017516741063⟩
def obs : Array DyadicBox := #[⟨2715465010871589605330821511244618165,2720952987217988103524183428832838190⟩,⟨3093308310866781991264828606566303808,3097373008445174391708527978071549015⟩,⟨2732727283576831105372551560108895734,2734548184459843377631691342576942529⟩,⟨1586621028271920253265681538548915035,1586946635634900818750146113111690663⟩,⟨594385160800576350411251873824136114,594452519976685716346091862474871059⟩,⟨145446127506885085501468348864460423,145489722477084454099842606950414934⟩,⟨23433237652885374568992169273759058,23442229315578809391309951967477532⟩,⟨2489532457319104381236134687661143,2490479842250401387270024586044925⟩,⟨175043152167642195251433811146179,175099534401257826769305833025139⟩,⟨8224144063386076193914405911905,8226153804186748558598807279070⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P211
