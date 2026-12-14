import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P296
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨280593117401404357955062418557214734526,280593117401404357955062418557214734527⟩,⟨757601416983791766478668530104479783220,757601416983791766478668530104479783224⟩,⟨620391382574505035438643007430001778036,620671975691906439796598069848558992774⟩,⟨561186234802808715910124837114429469052,561186234802808715910124837114429469054⟩⟩
def K : DyadicBox := ⟨1952204914321641507316586326228241743524,1956083058164294288459003613289953415618⟩
def obs : Array DyadicBox := #[⟨2413722822080927226754178136660526048,2426867920516281750015101706510071577⟩,⟨5151701494611897151557437374870814928,5168065253734211104494709289659153460⟩,⟨5233885303817368329025201846993537768,5242079592255220312448480245869098273⟩,⟨1042340932437677548106124390317715426,1043172889374866019632519306912365832⟩,⟨272256656843610387652339370590122492,272478874390894060556763214395464743⟩,⟨116558860835340644417612081585298873,116738934518450996182606152323814368⟩,⟨8771980846706492214464482008064166,8799786557077837238674515894654085⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P296


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P297
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨299888567346078903247164852944036920309,299888567346078903247164852944036920310⟩,⟨809699131834413038767345102948899684834,809699131834413038767345102948899684838⟩,⟨663053622402180455079481489859265630803,663353510969526533982728654712209667727⟩,⟨599777134692157806494329705888073840618,599777134692157806494329705888073840620⟩⟩
def K : DyadicBox := ⟨2472907547725286102231161285474682865117,2478350203118435389023077893322997639803⟩
def obs : Array DyadicBox := #[⟨1594750159650882186979311183752954204,1605064222669075618729328953715286680⟩,⟨4306510044138257336986401374151061876,4323468074851053859566301417932712502⟩,⟨5487369393230530054671516704673178702,5498038849474173665863161696291309049⟩,⟨1922319674124103894655253402915763645,1924009180665487770544567546057693510⟩,⟨163841864023462575763643594926978173,163950846623821004037031751545663775⟩,⟨141159510108108726096659689354251985,141330983994731675939795768753979378⟩,⟨13031097141512148051256900726888593,13067089465562496959421402366783393⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P297


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P298
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨280301308538812804157117496996720815694,280301308538812804157117496996720815695⟩,⟨756813533054794571224217241891146202373,756813533054794571224217241891146202378⟩,⟨619746193179315109991386785859749723499,620026494487853922795543903356746444318⟩,⟨560602617077625608314234993993441631388,560602617077625608314234993993441631390⟩⟩
def K : DyadicBox := ⟨1945471682377623283287856012052882105234,1949330356751081323857447064312059046980⟩
def obs : Array DyadicBox := #[⟨2427773870640687917122189744105432262,2440960065689087128997976223066376649⟩,⟨5163458908286803972347002250361676874,5179806762925263231570635368245635074⟩,⟨5226103704085570797615360998375284333,5234260649243358514109419695702678818⟩,⟨1030367701836346043607755794187337329,1031189147023859621478082602891466214⟩,⟨273949174779426388020223027388353988,274173386637395629168686922607674856⟩,⟨116146385972911392794466873983220778,116326400892993928790947400635807834⟩,⟨8718569528984546785779182246190886,8746251610533756935356702662702584⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P298


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P299
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨14,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨300180376208670457045109774504530839141,300180376208670457045109774504530839142⟩,⟨810487015763410234021796391162233265680,810487015763410234021796391162233265685⟩,⟨663698811797370380526737711429517685340,663998992173579050983782821204022216183⟩,⟨600360752417340914090219549009061678282,600360752417340914090219549009061678284⟩⟩
def K : DyadicBox := ⟨2482065091395981421109079964134574304608,2487536220850294730204277449011923155590⟩
def obs : Array DyadicBox := #[⟨1584044722159535566892431229974968070,1594315342305939445485349734924015020⟩,⟨4293020088603149637652049311482000758,4309979618387462329873781346437069822⟩,⟨5487613444911233928488998859586995488,5498320028761709276658653702909144621⟩,⟨1936054118385141580118819688336969702,1937758733983631204445603750362398032⟩,⟨162633827170534239421375542967168549,162741592118347621888770967431813930⟩,⟨141460830540721633130935422965202473,141631978739205486666046638321645608⟩,⟨13106799826945078364260428580359179,13142909382716094685053936296555976⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P299
