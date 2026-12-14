import MathProofs.SequentialCompactRiskA1800W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P132
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨6,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨121709825314029558168630864299034982647,121709825314029558168630864299034982648⟩,⟨219077685565253204703535555738262968764,219077685565253204703535555738262968767⟩,⟨269100423769319353110842840965166346632,269222133594633382669011471829465381618⟩,⟨243419650628059116337261728598069965294,243419650628059116337261728598069965296⟩⟩
def K : DyadicBox := ⟨506457843506544915571034470107124332879,506844818220096288999072333995090288459⟩
def obs : Array DyadicBox := #[⟨971930352927028456381222277428108608,973849578928932618379089936325689144⟩,⟨867949523374752845290109693644885992,869922522196496348785213681543928241⟩,⟨613061313625189897104243743657082538,614545312263013450447297653888468723⟩,⟨259683297917761679979970793966771439,260352677060151961689111157099595630⟩,⟨61367387280006342905434229637398167,61542828923204944982794058179684956⟩,⟨8482289714400003968033036236090143,8509769469647485743003820553445334⟩,⟨728301235831363363468417667337135,730976792766862699000436224891717⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P132


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P133
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨6,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨138506102331393972715126188442905414348,138506102331393972715126188442905414349⟩,⟨249310984196509150887227139197229745826,249310984196509150887227139197229745829⟩,⟨306236992254712073673144002647263871123,306375498357043467645859128835706776541⟩,⟨277012204662787945430252376885810828696,277012204662787945430252376885810828698⟩⟩
def K : DyadicBox := ⟨555407192862322591436657321735014840459,555877968653633743508483709952994939120⟩
def obs : Array DyadicBox := #[⟨1668920739849804725589208482988444201,1672267573413527737019710914472845267⟩,⟨1089076849280930430812467181210475302,1091733318566281023529650368242753746⟩,⟨691902868037358529197000702687702021,693656594608653880846143496371344789⟩,⟨295565636837953267607690982183129244,296337192535448147233897857168750896⟩,⟨66975490078140947273230342781501611,67171388670690061405050090671879390⟩,⟨8457239539564504501351729515727958,8485939236073422539389921453224825⟩,⟨645461714096813227406680773576441,647996299222424480937983605318154⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P133


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P134
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨6,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨120978043515884406778409755449397698287,120978043515884406778409755449397698288⟩,⟨217760478328591932201137559808915856916,217760478328591932201137559808915856919⟩,⟨267482454213620423387063969298618310912,267603432257136307793842379054067708614⟩,⟨241956087031768813556819510898795396574,241956087031768813556819510898795396576⟩⟩
def K : DyadicBox := ⟨504562762524550749237162982237162817566,504946576532876243663609913729007956073⟩
def obs : Array DyadicBox := #[⟨947253818775010826374570964542761144,949123403054661120140326409496103455⟩,⟨857493544486208971240048427936418563,859437522849409207806836104562572560⟩,⟨608745692399441004419538355277768026,610216122026236905782429987570249835⟩,⟨258129212240305686940700629266473381,258793832751743576072751437427519476⟩,⟨61154521116961983629028850733326639,61329102176277478043960776073845096⟩,⟨8488668600032944432347627766891430,8516106169779086604351669751175506⟩,⟨732697270899669104442792735918908,735380689618048054083059758129111⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P134


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P135
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨6,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨139237884129539124105347297292542698707,139237884129539124105347297292542698708⟩,⟨250628191433170423389625135126576857672,250628191433170423389625135126576857675⟩,⟨307854961810411003396922874313811906841,307994199694540542521028221611104449543⟩,⟨278475768259078248210694594585085397414,278475768259078248210694594585085397416⟩⟩
def K : DyadicBox := ⟨557795214965682161925501595859015229393,558270181993740112751894371588883709317⟩
def obs : Array DyadicBox := #[⟨1705189162706961274196579355520967727,1708611680166453023224291068195091123⟩,⟨1097657219345443966060704873485420060,1100343757597901588989321852980492033⟩,⟨694433682152046983731351412804872802,696197049606153978186693950524203829⟩,⟨297206262001771603384842598637492198,297982045290153895757132572214976736⟩,⟨67267989600056447419619031684411955,67464858577619012993491696449307858⟩,⟨8462842513511070951796961529274461,8491613189133284037430610796695657⟩,⟨642651836191851639425318889144311,645182381174721331524709530215126⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA1800W50.P135
