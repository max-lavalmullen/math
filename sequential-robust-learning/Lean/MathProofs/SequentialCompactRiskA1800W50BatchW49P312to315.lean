import MathProofs.SequentialCompactRiskA1800W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P312
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨301859313683938156472770362351147565183,301859313683938156472770362351147565184⟩,⟨543346764631088681650986652232065617328,543346764631088681650986652232065617332⟩,⟨667410942555187263961295271158387266619,667712801868871202117768041520738414188⟩,⟨603718627367876312945540724702295130366,603718627367876312945540724702295130368⟩⟩
def K : DyadicBox := ⟨2535593319397109770526296874882975856836,2541231497018836944831414229744441151437⟩
def obs : Array DyadicBox := #[⟨10804067493467411516575835477200232207,10844598017226952708020641200715790707⟩,⟨8941218332256616687279724869523274861,8958087897603413723081919481376868033⟩,⟨1272385461275908296565539804592435157,1273820635264378714873409052167655047⟩,⟨851939732422432011832169631761813311,852887533006792302466657846569957697⟩,⟨501428827952108519678232087687353533,502414005591664009574379636078402392⟩,⟨54818020695704921101349791678711607,55026662244200979266796780424320059⟩,⟨2076422464967279632136391949616796,2089167928305691966881132865008937⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P312


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P313
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨318655590701302571019265686495017996883,318655590701302571019265686495017996884⟩,⟨573580063262344627834678235691032394388,573580063262344627834678235691032394392⟩,⟨704547511040579984523596432840484791108,704866166631281287094615698526979809108⟩,⟨637311181402605142038531372990035993766,637311181402605142038531372990035993768⟩⟩
def K : DyadicBox := ⟨3159561703507500947690023767868433407748,3167217733266957585187966009200754205334⟩
def obs : Array DyadicBox := #[⟨10426146299435098875147852811845079107,10469668938951842697221470512739399411⟩,⟨10623023899217897983614943835104636512,10643582317503269027476489103951267272⟩,⟨2282160554002604669862809844614808599,2284432333170034746192101377330913619⟩,⟨724726465314074810677764050729230887,725408874889994036034533937990915087⟩,⟨598704083155309684615832862050148419,599714333249842439103269280006602997⟩,⟨74019319258264687071337941912759514,74281511372351918333128231558148778⟩,⟨2910243288525662114691374136408372,2928115545750919206944156296897765⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P313


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P314
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨301127531885793005082549253501510280823,301127531885793005082549253501510280824⟩,⟨542029557394427409148588656302718505480,542029557394427409148588656302718505484⟩,⟨665792972999488334237516399491839230899,666094100531374127242598948745340741183⟩,⟨602255063771586010165098507003020561646,602255063771586010165098507003020561648⟩⟩
def K : DyadicBox := ⟨2512085269805410730887262536760676287642,2517649957105920380473583949922529400925⟩
def obs : Array DyadicBox := #[⟨10814269641318861283300717187918739903,10854653876445569266765689142511498724⟩,⟨8864522094170078538763171891429643067,8881241763017893624447209806803426534⟩,⟨1237986838227212291521222988797409232,1239393937771136428596723233765286434⟩,⟨856031065756733425729923028228876342,856990009964944056708088464569344561⟩,⟨497188650989497799413813668271870890,498171309254352774185354820501805893⟩,⟨54101643212952171120602536116372472,54308075083011690374387055335391069⟩,⟨2047492976224812590603622024355180,2060056260042412629419308248907458⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P314


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P315
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨319387372499447722409486795344655281243,319387372499447722409486795344655281244⟩,⟨574897270499005900337076231620379506236,574897270499005900337076231620379506240⟩,⟨706165480596278914247375304507032826828,706484867968778361969784791302377482113⟩,⟨638774744998895444818973590689310562486,638774744998895444818973590689310562488⟩⟩
def K : DyadicBox := ⟨3190856268939757634526317448900984149001,3198616652813985631187077136457475592867⟩
def obs : Array DyadicBox := #[⟨10403988482267816535139470979186101508,10447624793163926414913006308325881409⟩,⟨10691721371849960219080539725085983670,10712450987822902447310198116661248478⟩,⟨2335717003041491230071254226451715036,2338033481697225136302275705133333398⟩,⟨718009246161780431013732289796114182,718680162518105968921732441753717754⟩,⟨602842212137375143568330256537437607,603852008443583712720156747886794636⟩,⟨74982406419530307089649549363554094,75247005678136531887291932100007410⟩,⟨2955182382878126003653367551881461,2973324201136300275767111260094104⟩]
def chunk (j : Fin 7) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (compactRiskTimeBoxW50 p) = T := by decide +kernel
theorem checked_K : compactRiskCoeffW50 B W p = some K := by decide +kernel
theorem checked00 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 0 = some (chunk 0) := by decide +kernel
theorem checked01 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 1 = some (chunk 1) := by decide +kernel
theorem checked02 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 2 = some (chunk 2) := by decide +kernel
theorem checked03 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 3 = some (chunk 3) := by decide +kernel
theorem checked04 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 4 = some (chunk 4) := by decide +kernel
theorem checked05 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 5 = some (chunk 5) := by decide +kernel
theorem checked06 : compactRiskChunkW50 T K NarrowObsCacheN7W40.table 6 = some (chunk 6) := by decide +kernel
theorem chunks (j : Fin 7) :
    compactRiskChunkW50 T K NarrowObsCacheN7W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06

theorem checkedRow :
    compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
      NarrowObsCacheN7W40.table p = some (row p) := by
  rw [checked_T, compactRiskRow_from_chunks_w50 _ _ _ _ _ chunks]
  decide +kernel

theorem checked : ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p) := ⟨K,checked_K,checkedRow⟩
#print axioms checked
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P315
