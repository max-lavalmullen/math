import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P204
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨140375282258777171056280909287615955033,140375282258777171056280909287615955034⟩,⟨772064052423274440809545001081887752681,772064052423274440809545001081887752687⟩,⟨310369749074156325205437090434918876577,310510124356415102376493371344206492536⟩,⟨280750564517554342112561818575231910066,280750564517554342112561818575231910068⟩⟩
def K : DyadicBox := ⟨561822582133192050472140857195143121602,562034062597717102439541379380883898598⟩
def obs : Array DyadicBox := #[⟨3393717502559673194878646540845260479,3399628147181915176561102263799355832⟩,⟨3604124606184854457163201597971521453,3608178981955743730362791034896827777⟩,⟨2991044188951506558776732356881736678,2992661450327047483937481339878560031⟩,⟨1665628599945811376275308017585158402,1665857853147123279331648109334579042⟩,⟨606519694534516746119081148552425125,606613139497526608403198955236002640⟩,⟨145164154848954361105051532391422000,145208890026083741624171648633500774⟩,⟨22944322003112322189401044569962971,22952868760470506170767616456801405⟩,⟨2400118540284172132678180270964099,2400989364248188021759497931302234⟩,⟨166987055589586785541115105682331,167038422200734083233122958056470⟩,⟨7800440453059165480912752443427,7802286584868368585247991534784⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P204


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P205
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨145461905954811138252953760955069342589,145461905954811138252953760955069342590⟩,⟨800040482751461260391245685252881384239,800040482751461260391245685252881384245⟩,⟨321616274066087426677280765471658316464,321761735972042237815533719232613385810⟩,⟨290923811909622276505907521910138685178,290923811909622276505907521910138685180⟩⟩
def K : DyadicBox := ⟨579333049339334284465836717591832632215,579567214705270196002170431287838204635⟩
def obs : Array DyadicBox := #[⟨2932079258343465299942001535045033731,2937723892783447541533506929983740807⟩,⟨3260500066313085799709897128075378623,3264569720584462021481795183237190275⟩,⟨2819964223452775697217998966452333019,2821717748763825938138294535159946236⟩,⟨1614357600817743211265854089347095070,1614646636682901304406994136750049298⟩,⟨599061592563594323491559415352212852,599138259241628307156098996965877381⟩,⟨145514030199830079059980733649879579,145558143383719595535329154385285137⟩,⟨23293286496843610328475967380892501,23302140372726311957340929916028335⟩,⟨2461509143322780823708385592295156,2462430807884342403907712655116934⟩,⟨172435738637653709133885421548196,172490393974279510854483579161987⟩,⟨8085016206098954279018189502720,8086969015182824144577164356557⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P205


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P206
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨139441813454681532007085847455782444261,139441813454681532007085847455782444262⟩,⟨766929974000748426038972161006803443435,766929974000748426038972161006803443441⟩,⟨308305849548300867267666808724734984260,308445291361755548799673894572190766708⟩,⟨278883626909363064014171694911564888522,278883626909363064014171694911564888524⟩⟩
def K : DyadicBox := ⟨558733388643058330590243124074743166907,558940917916118003596660783812449363573⟩
def obs : Array DyadicBox := #[⟨3482158204403402708404526115763521173,3488110081151557215779555041660300806⟩,⟨3668210212176184434898445212080054055,3672258223504327099056352523143021791⟩,⟨3021771613485658436478416824778408547,3023363919925288352325284266182010616⟩,⟨1674357216848003436988772354641030331,1674577102222936080677585253609967463⟩,⟨607597367504212159587612874602911020,607693617189693046965633351366690860⟩,⟨145028915816000777328295273890195475,145073708197258628296184560273996672⟩,⟨22870636515467875175321483780044123,22879123113838775894529114351835718⟩,⟨2388137083877922476317534835684896,2388998712548251649347631624040441⟩,⟨165957260391613672238539292546787,166008047971968056365893278651113⟩,⟨7747461492509504057626182237281,7749289064747846425362342772765⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P206


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P207
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨146395374758906777302148822786902853361,146395374758906777302148822786902853362⟩,⟨805174561173987275161818525327965693485,805174561173987275161818525327965693491⟩,⟨323680173591942884615051047181842208781,323826568966701791392353196004629111637⟩,⟨292790749517813554604297645573805706722,292790749517813554604297645573805706724⟩⟩
def K : DyadicBox := ⟨582674358366254617452109726182855429127,582912907342770415669375768445591078575⟩
def obs : Array DyadicBox := #[⟨2851262870492750373108208928796663671,2856851579693443273745384532315650469⟩,⟨3198608169794636562561170372669942169,3202676989641551640151257527557756072⟩,⟨2787984445560788920581937179796412522,2789762856600546735413541154076565212⟩,⟨1604307136242415578616261752221654923,1604609218210333691856461295737723381⟩,⟨597411881075268946955034941078342949,597485194350753370921505133126310132⟩,⟨145507631453011628072019927336449971,145551570624277459796792507595575182⟩,⟨23347477077407423238281256277872829,23356382985352175466188551925760618⟩,⟨2472030921539069879972378072083444,2472962030164582163420770131009767⟩,⟨173404299429297152432282782505064,173459583516601438946432541333522⟩,⟨8136449468599342259684344066320,8138422930087207636868127293016⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P207
