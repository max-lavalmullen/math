import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P308
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨303891633017138204004719727720067251879,303891633017138204004719727720067251880⟩,⟨820507409146273150812743264844181580073,820507409146273150812743264844181580077⟩,⟨671904400600892569054435317989068693904,672208292233909707258440037716788761159⟩,⟨607783266034276408009439455440134503758,607783266034276408009439455440134503760⟩⟩
def K : DyadicBox := ⟨2602349188534055644540659431007144777357,2608197129206956176066174970298044571258⟩
def obs : Array DyadicBox := #[⟨1452214455648226294732065292263002463,1461934111196989170348044156717225957⟩,⟨4120502436485298119138538736363249153,4137460169107945185801705804146069145⟩,⟨5482608845097561944644079195072139136,5493785594688938621194821768524393518⟩,⟨2109039340079536778319724007980793758,2110940673930244863544098379225661860⟩,⟨149645813248663824254604437824405955,149739983561307775306586172295260862⟩,⟨145003614374700165417658853668333184,145170119939039796815605998406870077⟩,⟨14098780882052616041855675840197654,14136340596381347721208955179315624⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P308


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P309
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨316623271368102523487316321126098310187,316623271368102523487316321126098310188⟩,⟨854882832693876813415754067040465437504,854882832693876813415754067040465437509⟩,⟨700054052994874679430456386009803363823,700370676266242781953943702330929462137⟩,⟨633246542736205046974632642252196620374,633246542736205046974632642252196620376⟩⟩
def K : DyadicBox := ⟨3074614873593699914874906044576011478488,3081989068342861035200274108909505944059⟩
def obs : Array DyadicBox := #[⟨1059274165568281477604741085372448037,1067154264783029988285691199676660873⟩,⟨3523286170787125968198182876179421669,3539936469745383396348983644842479260⟩,⟨5363525877648021991299498384586834272,5376272663590883967575938000514244215⟩,⟨2654295764523859760967407268550466597,2656927211955249321306861226272136247⟩,⟨149865599935894576695075543072688377,149944338711932633572048030291961565⟩,⟨151855059728523554018856958740439538,151999138335224570980619004020088345⟩,⟨17890741427232510493347041126045860,17932433874080340197833259512382202⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P309


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P310
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨302787934909123994463762925874413324189,302787934909123994463762925874413324190⟩,⟨817527424254634785052159899860915975310,817527424254634785052159899860915975314⟩,⟨669464124084073151759379829108327859781,669766912018982275753843592034202273109⟩,⟨605575869818247988927525851748826648378,605575869818247988927525851748826648380⟩⟩
def K : DyadicBox := ⟨2565825199815538895434638042782259412692,2571558178161819874270492460108142071145⟩
def obs : Array DyadicBox := #[⟨1490585222243789174116928041959954791,1500468358337272112906109156055534915⟩,⟨4171972112048550043646694131142173425,4188934445067693946714525793745162272⟩,⟨5485637654502638339096389095625647101,5496675005077887324526947169531709175⟩,⟨2057986478557909657368283437932059663,2059828450030277258692591721240523462⟩,⟨153018129919249745858745358190245710,153115963986612980353819168058895102⟩,⟨144008906012966299573357055837691712,144176888331751037495480913370173881⟩,⟨13798151708694546451974491664488765,13835288689046960677953215925715556⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P310


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P311
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨317726969476116733028273122971752237877,317726969476116733028273122971752237878⟩,⟨857862817585515179176337432023731042267,857862817585515179176337432023731042272⟩,⟨702494329511694096725511874890544197945,702812056481170213458540148013515950187⟩,⟨635453938952233466056546245943504475754,635453938952233466056546245943504475756⟩⟩
def K : DyadicBox := ⟨3120392358050689225688367131760465373104,3127918171475170662263423635404599757337⟩
def obs : Array DyadicBox := #[⟨1029378394021922501514378841113214119,1037104735668335768009787199995036556⟩,⟨3471700995941836863414830029773595705,3488302424534439203692388605609293779⟩,⟨5346663438392763198212283789015249495,5359541998359244999452601697849155227⟩,⟨2696484706554278838104179027066662892,2699182887116010646589317581625038222⟩,⟨153844726381526426890649771524424939,153924664069023026423703221992438483⟩,⟨151966847308906900811960222979975904,152108567156492764133688616637194663⟩,⟨18245191234797715716927519898475097,18287160238534019746694678893963129⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P311
