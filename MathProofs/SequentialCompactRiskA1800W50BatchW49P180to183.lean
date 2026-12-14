import MathProofs.SequentialCompactRiskA1800W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P180
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨9,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨189391892522185268071544598240092525328,189391892522185268071544598240092525329⟩,⟨340905406539933482528780276832166545589,340905406539933482528780276832166545593⟩,⟨418745474366551627706185106708844573500,418934866259073812974256651307084666028⟩,⟨378783785044370536143089196480185050656,378783785044370536143089196480185050658⟩⟩
def K : DyadicBox := ⟨789905494083495885536138874595011345384,790827009922277051265991789489261185896⟩
def obs : Array DyadicBox := #[⟨5259395030260102627760337213157638214,5271053026464781624112648743322167857⟩,⟨1545898099367118821378848214293964584,1550571149537843648981224459236494743⟩,⟨695484031686776475267968174202770637,697366167741924651835226944429277752⟩,⟨466133445519095608060823574535460203,467215283086455485465511658458557615⟩,⟨106601375286238652414136363123890595,106911804627410938333051794748408185⟩,⟨10767634211607990933559168930126080,10808475895562531929407080477592655⟩,⟨589056185993616045979716259118677,591836242407582922039871804730627⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P180


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P181
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨9,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨190923694036510661681638786536589593357,190923694036510661681638786536589593358⟩,⟨343662649265719191026949815765861268042,343662649265719191026949815765861268045⟩,⟨422132287514725072978103357032399590912,422323211208761583639784995818936180509⟩,⟨381847388073021323363277573073179186714,381847388073021323363277573073179186716⟩⟩
def K : DyadicBox := ⟨799679294085208024646829866019442837411,800621120170013533916024455790314410594⟩
def obs : Array DyadicBox := #[⟨5391547561848490087391578170403713678,5403550216074065878008381596180718589⟩,⟨1563888759200398826732596369408428858,1568624527712051857740800082958610333⟩,⟨690371321439712616764580188897262712,692239639370402377779033626820982633⟩,⟨473626580318489926794643816069955791,474718986423300267998245512130504589⟩,⟨108613675269605811646173902009190306,108929650281688363781559506628727883⟩,⟨10910971880033217446539007540620938,10952484436032536610502475845136482⟩,⟨591364311453714152395364514337939,594170137982551501220413013397446⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P181


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P182
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨9,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨187878043027066213698633763662917538801,187878043027066213698633763662917538802⟩,⟨338180477448719184657540774593251569841,338180477448719184657540774593251569844⟩,⟨415398353132843398487679251458710678288,415586231175870464701377885222373595831⟩,⟨375756086054132427397267527325835077602,375756086054132427397267527325835077604⟩⟩
def K : DyadicBox := ⟨780439563099944745170293877746221374687,781341512961783385988568718825958705719⟩
def obs : Array DyadicBox := #[⟨5129390383815128696428258217195295586,5140712660946408065016978575840410148⟩,⟨1529093528625244562172225508382905480,1533705278228852043253462883825575371⟩,⟨700242452604054541487665864977779712,702137290141604566946154638314620330⟩,⟨458875017101758599958550047663639895,459946468315891064419785854397725784⟩,⟨104672107785060563129649123940138425,104977205373506852436467006202629734⟩,⟨10631182063072428579379948810262666,10671383090845885818479319923219283⟩,⟨587003482549763592387843979091473,589759279350071833691475336090803⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P182


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P183
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨9,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨192437543531629716054549621113764579884,192437543531629716054549621113764579885⟩,⟨346387578356933488898189318004776243790,346387578356933488898189318004776243794⟩,⟨425479408748433302196609212282533486123,425671846291964931912663761903647250706⟩,⟨384875087063259432109099242227529159768,384875087063259432109099242227529159770⟩⟩
def K : DyadicBox := ⟨809536146685343958038632690059855194956,810498565291771778423413654782979207828⟩
def obs : Array DyadicBox := #[⟨5522655671829185240958030948034799639,5535003749881503120234602773691009668⟩,⟨1582732034282922447435948921721458829,1587530552740240477348881415442155939⟩,⟨685025252065458089502210276899997714,686878975990081554102482147013964982⟩,⟨481177383640218683782152917166140595,482280285001802680560470772628856184⟩,⟨110663152597873131841518195854576880,110984759226542745045298518182999768⟩,⟨11057964373823035095692926072654840,11100162849232079383139520419590883⟩,⟨593875929539046115962097941748158,596708456595219977846270472350808⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P183
