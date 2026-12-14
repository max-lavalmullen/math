import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P080
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨60730013530898289595975405316909274931,60730013530898289595975405316909274932⟩,⟨334015074419940592777864729243001012120,334015074419940592777864729243001012126⟩,⟨134274059916816118296701621155686406872,134334789930347016586297596561003316150⟩,⟨121460027061796579191950810633818549862,121460027061796579191950810633818549864⟩⟩
def K : DyadicBox := ⟨400646993543146656992769726000151839229,400675215816471777457322829818845653359⟩
def obs : Array DyadicBox := #[⟨9363358406875759925499491904479996143,9365208599015686071596376166224745766⟩,⟨6856414872921314264283520752639263877,6857520231347802696201213343016062274⟩,⟨3652647705255685122503776736368089878,3653372225332050623633493463575714979⟩,⟨1401199812727717157624598577364695954,1401552300528638696798519794291911568⟩,⟨382865434163942165501190844300570804,382975360325497467571104692308336230⟩,⟨73829126560890356527157653777222746,73851775231718023176445610573417244⟩,⟨9979374715868440224456586207082824,9982499072799374891381961400613268⟩,⟨941366030206359587305526734764164,941656620787863001028311964229931⟩,⟨61814536731340162726587341627997,61832840294237557863576010682234⟩,⟨2822108614132063600657202589914,2822892099863070796965841521144⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P080


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P081
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨61771638560639557250839453358527281192,61771638560639557250839453358527281193⟩,⟨339744012083517564879616993471900046556,339744012083517564879616993471900046562⟩,⟨136577092857574061081606031375703818715,136638864496134700638856870829062345999⟩,⟨123543277121279114501678906717054562384,123543277121279114501678906717054562386⟩⟩
def K : DyadicBox := ⟨401727603250849288804721066965278651286,401756880737783807430780629364493906784⟩
def obs : Array DyadicBox := #[⟨9395020511373849406894522978498676345,9396952317558711865313803187508990798⟩,⟨6891619904105247099029790760965458224,6892762812362355934734871122376650077⟩,⟨3682333864875651578472805213427520339,3683067943042384647422354005108140482⟩,⟨1417493192588858668570342122446166779,1417851128858735277324593067484967212⟩,⟨388612078479919498181145963762095130,388723938553256952249814276126948066⟩,⟨75149559688017396927854128172781847,75172642491069582061250081415408454⟩,⟨10179919834034903787598502487319561,10183106335915926630824384631164935⟩,⟨961734137043588204122497128652615,962030430161638685378002994475150⟩,⟨63210509952307552046720578485834,63229149711695114690103885549281⟩,⟨2887143212730670492502681557160,2887939403724145675448131255891⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P081


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P082
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨59700595874217332622396037804430284093,59700595874217332622396037804430284094⟩,⟨328353277308195329423178207924366562511,328353277308195329423178207924366562517⟩,⟨131998017477894522428117639585595358129,132057718073768739760740035623399788416⟩,⟨119401191748434665244792075608860568186,119401191748434665244792075608860568188⟩⟩
def K : DyadicBox := ⟨399599887073451404629929798837577801389,399627089367071811734430499059221629022⟩
def obs : Array DyadicBox := #[⟨9327126917324377558675576558546332010,9328897960150235584692796345928402341⟩,⟨6818482429084743202808878159816785602,6819551282337257634401566856256852034⟩,⟨3622064648986440088719010427167189765,3622779001733649823532743216968044492⟩,⟨1384806144580075409481245517186766158,1385152998581150812956682777760679197⟩,⟨377153289232147942442125737684353484,377261257106101492846761654479171137⟩,⟨72524872903184144768024837583147747,72547087858360192676751726915465909⟩,⟨9781905588952794283567678910141167,9784968313228225078439638270679567⟩,⟨921335819332859992669701234095705,921620767929399528055659727005120⟩,⟨60441908842106240344703312623534,60459879219836353547945655540346⟩,⟨2758125792765491107737834970762,2758896618023468477192354625218⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P082


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P083
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨62801056217320514224418820871006272030,62801056217320514224418820871006272031⟩,⟨345405809195262828234303514790534496165,345405809195262828234303514790534496171⟩,⟨138853135296495656950190012945794867458,138915936352712977464414431766665873733⟩,⟨125602112434641028448837641742012544060,125602112434641028448837641742012544062⟩⟩
def K : DyadicBox := ⟨402816540085792917221356183639004987153,402846883580764150266123705173509932815⟩
def obs : Array DyadicBox := #[⟨9421402790473664115953099853777285615,9423416706032808130136301776408560541⟩,⟨6923289770367066108753691824685015288,6924470305796384133831626549228597232⟩,⟨3710431302930636416224088208529207381,3711174074913137322598114139759136024⟩,⟨1433303545096418653404537081309335175,1433666608165845109930288874761700694⟩,⟨394257671591454964118389101497269058,394371395009821553991615324333530459⟩,⟨76454953257847102952930962011734760,76478460527816339936210990707159321⟩,⟨10378792487925166866001837578305484,10382040222922950753459806660449784⟩,⟨981957389586715594331654541987074,982259315555109820773859546266903⟩,⟨64596721085193696071237566376139,64615692361850781948416444037039⟩,⟨2951686819297080543189708909516,2952495469187051745616024845206⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P083
