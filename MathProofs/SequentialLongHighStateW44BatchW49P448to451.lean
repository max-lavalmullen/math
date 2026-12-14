import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P448
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨301925373189516748492954304930540830485,301925373189516748492954304930540830486⟩,⟨1660589552542342116711248677117974567667,1660589552542342116711248677117974567673⟩,⟨667557000122021530917921968201425776202,667858925495211047666414922506356317036⟩,⟨603850746379033496985908609861081660970,603850746379033496985908609861081660972⟩⟩
def K : DyadicBox := ⟨2538949675664824076183352460551544407988,2543373923893935992977267887842277062194⟩
def obs : Array DyadicBox := #[⟨156067278938904885922463504132896,157872927744232369037184893362960⟩,⟨976705010106271114840718295501529,986838600028147438865756570850562⟩,⟨4630925235512829940719476490667827,4673483290091223447786014239310920⟩,⟨14531142757042604229682692520947918,14644522995096023800519638980247929⟩,⟨27093024762912707553044775763682219,27256307375397296484053977659529273⟩,⟨24707162080849750644046155475817089,24802879478882801898143162957981126⟩,⟨9203969088572623494285581631745793,9221108813777795393834343670063845⟩,⟨1437182482790989720719072860788907,1438013587482304904307667615621008⟩,⟨119766249369137997116098783760317,119779691026007762652068588196323⟩,⟨6893903455295917402785111052130,6898140704417237861999954903631⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P448


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P449
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨310582887268172485741119988446641950135,310582887268172485741119988446641950136⟩,⟨1708205879974948671576159936456530725742,1708205879974948671576159936456530725748⟩,⟨686698763749929365973616294455525351748,687009346637197538459357414443971993702⟩,⟨621165774536344971482239976893283900270,621165774536344971482239976893283900272⟩⟩
def K : DyadicBox := ⟨2839669027886521313462550274419876352279,2844905405272370611416271821904519767751⟩
def obs : Array DyadicBox := #[⟨68641073497639217468850456693715,69482836330365271553346664925546⟩,⟨462911595584310715048229687436089,468028324438283164809126689605874⟩,⟨2365059527359685910303704340902526,2388396840483161375139815472061201⟩,⟨8112291165973979609026826734804096,8181320102304336128194918324136712⟩,⟨17041430778650736135687332699582550,17156894889315588123158926612572763⟩,⟨18152056423398288517105696813567232,18235069955266780744181079494194072⟩,⟨7897904365934834916731577515748593,7916408060467241429436391314079326⟩,⟨1358174080105542836680772499083503,1359272375380685137336292861101341⟩,⟨115475771962246551790246250143620,115489756440910012227895995191704⟩,⟨6458771553817456580092546806910,6461962489495153476439508698800⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P449


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P450
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨301174858476067086005103679675496159656,301174858476067086005103679675496159657⟩,⟨1656461721618368973028070238215228878108,1656461721618368973028070238215228878114⟩,⟨665897612090584327157284235762522008999,666198786949060394243289339442197505162⟩,⟨602349716952134172010207359350992319312,602349716952134172010207359350992319314⟩⟩
def K : DyadicBox := ⟨2514806284404524978262791959524797489181,2519166683676174639663256703689823449529⟩
def obs : Array DyadicBox := #[⟨167381007277723868948702503631307,169307630719210417708287200531305⟩,⟨1040674997615763133111125207215214,1051411843101477919184781693882648⟩,⟨4901792147539801366174140443956173,4946553689442680362150676350146732⟩,⟨15259039494532267351575529233938363,15377168704857449392268070888254111⟩,⟨28148123344314026884066350178570143,28315966108214346151271958943756516⟩,⟨25325255573408133161410640116957152,25421905936467065937868330501845534⟩,⟨9314054260261032598164852050941337,9331045314851923330091685410188167⟩,⟨1443667825897602548757137492727292,1444476631229528135707071520508134⟩,⟨120183222087729418044104934695267,120197244941575773066141016493193⟩,⟨6935732012990134365123367254039,6940060751960598965997040211806⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P450


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P451
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨22,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨311333401981622148228970613701686620964,311333401981622148228970613701686620965⟩,⟨1712333710898921815259338375359276415302,1712333710898921815259338375359276415308⟩,⟨688358151781366569734254026894429118951,688669485183348191882482997508130805575⟩,⟨622666803963244296457941227403373241928,622666803963244296457941227403373241930⟩⟩
def K : DyadicBox := ⟨2867786011794667574112960724468903101530,2873099849437727029428408669800635580547⟩
def obs : Array DyadicBox := #[⟨63845611027920329512073648373287,64632459623571188398846649930839⟩,⟨433344336169428122409035817146089,438160030000306931798178499581212⟩,⟨2228133005835060124867318343386335,2250251093100696752685912835028007⟩,⟨7700022366756953580905140193388727,7766016809469906572246741409568567⟩,⟨16337864203937767977885544617839000,16449635668631534899329876187636010⟩,⟨17636933000725195543552192793612662,17718708283194337769611160908702472⟩,⟨7782326489544042803167659457975143,7800913339517997985539102463198452⟩,⟨1350875063599268031438320075374483,1351997359808632513984766202725714⟩,⟨115142552169164125077762427130059,115156973837536644379443735668516⟩,⟨6425314973517408455816248078920,6428417518970720439675298516962⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P451
