import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P288
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨283875023198259470859815339047610298264,283875023198259470859815339047610298265⟩,⟨766462562635300571321501415428547805312,766462562635300571321501415428547805317⟩,⟨627647676291351690071051714634266369461,627931551314549949541911529973313979763⟩,⟨567750046396518941719630678095220596528,567750046396518941719630678095220596530⟩⟩
def K : DyadicBox := ⟨2030058531953158297857078397467021870280,2034163305585835255252765739988133529175⟩
def obs : Array DyadicBox := #[⟨2259051824958800489557321268995757565,2271729361488244487491573314153155800⟩,⟨5016811675352145170104365020866298619,5033341163083395572014885832453579403⟩,⟨5312792664669380114798936673419152428,5321407785026074199745727070087523432⟩,⟨1181169118297146932273886436742022504,1182124824390094503553420175355603957⟩,⟨252773990955373941004793052991642633,252974001814711401488779062512546327⟩,⟨121159671248525993938526293760452672,121340039579697803121838770616045158⟩,⟨9394446211017651154328974936512149,9423652525816671257883351505845643⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P288


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P289
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨296606661549223790342411932453641356572,296606661549223790342411932453641356573⟩,⟨800837986182904233924512217624831662744,800837986182904233924512217624831662748⟩,⟨655797328685333800447072782655001039380,656093935346883024237415194587454680740⟩,⟨593213323098447580684823864907282713144,593213323098447580684823864907282713146⟩⟩
def K : DyadicBox := ⟨2372799939121410913405241301528995240644,2377933356678488833295580947875113682883⟩
def obs : Array DyadicBox := #[⟨1718588943958982670419591695793207958,1729392064331362772073201987988529075⟩,⟨4457269799408948270399274823429008440,4474194780273223397503201845711776486⟩,⟨5477912000217811504840865286246265422,5488162608103368346893508974219799065⟩,⟨1767190376169311697228701316260018489,1768713799006420431812437129652492076⟩,⟨178990772235707700799772561934010947,179114805351557354680702472768337395⟩,⟨137570292888113314403986499635735215,137745027559438797142038446456601173⟩,⟨12202966904437933129708193535354919,12237614834737426073846655311852882⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P289


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P290
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨282771325090245261318858537201956370574,282771325090245261318858537201956370575⟩,⟨763482577743662205560918050445282200549,763482577743662205560918050445282200554⟩,⟨625207399774532272775996225753525535338,625490171099622518037315084290727491713⟩,⟨565542650180490522637717074403912741148,565542650180490522637717074403912741150⟩⟩
def K : DyadicBox := ⟨2003434367605278742807936628223002323350,2007461328838044104929564557490347546629⟩
def obs : Array DyadicBox := #[⟨2310375913219490641472985303142746357,2323211729586372274346219706608887887⟩,⟨5062700798672074999841893174257792414,5079177282671049972587565383042604220⟩,⟨5288009089628589512464001112786725079,5296482534332146991804416407322379640⟩,⟨1133668220196551491631785831656753769,1134581190231895068269433938671578207⟩,⟨259403094084342730044166807877356458,259610516332332834971732141388443601⟩,⟨119621495225274273580546646282756191,119801840507631415157638813313887714⟩,⟨9180617164307471004105484787460950,9209350634329527774177168727676284⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P290


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P291
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨297710359657237999883368734299295284262,297710359657237999883368734299295284263⟩,⟨803817971074542599685095582608097267507,803817971074542599685095582608097267511⟩,⟨658237605202153217742128271535741873503,658535315561810455742011640270041168791⟩,⟨595420719314475999766737468598590568524,595420719314475999766737468598590568526⟩⟩
def K : DyadicBox := ⟨2405883204371299682960780275952127271278,2411118401627714324935487059402182430625⟩
def obs : Array DyadicBox := #[⟨1676236291476135857170400446769118832,1686874900920750227130131470148960458⟩,⟨4406780832356453845542300175093359357,4423720224970185522296283091790641593⟩,⟨5482490076772255901592651017070689911,5492881783906998653725005733600131477⟩,⟨1819447652622252420731012673201722302,1821026123739847028770862994730892411⟩,⟨173598067947060412587047246695634065,173716771692392608482224387827663245⟩,⟨138816495911593626954998065805936238,138990216768354760695858357526090428⟩,⟨12476682885404977530746782554770175,12511787815991585763266058190023259⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P291
