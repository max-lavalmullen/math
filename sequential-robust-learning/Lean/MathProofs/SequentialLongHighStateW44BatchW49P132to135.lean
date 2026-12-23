import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P132
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨82762681213540099554668987723343788200,82762681213540099554668987723343788201⟩,⟨455194746674470547550679432478390835100,455194746674470547550679432478390835106⟩,⟨182988288163137160115373131856313115710,183071050844350700214927800844036459501⟩,⟨165525362427080199109337975446687576400,165525362427080199109337975446687576402⟩⟩
def K : DyadicBox := ⟨428297282215828544753311315018090355474,428353316120081074191530452370956245620⟩
def obs : Array DyadicBox := #[⟨9043906531505663512574056543509124674,9047694816140191846581925257493599623⟩,⟨6964252760666914226373795850423756456,6966350208580204057994613258652056888⟩,⟨4020143555931409031394929015502614287,4020907007581801338879635395281416230⟩,⟨1680544728243313252830778910651343915,1680947720494616960575534381113804579⟩,⟨495384304104546289710175747365792794,495524266908903839794330412868555048⟩,⟨101367089133435112321347979724245731,101398142121994042853746822960630109⟩,⟨14291266359619316710943098521759942,14295713860914301803384573740654131⟩,⟨1384846123771542110737495895656516,1385261208486621218387663812638859⟩,⟨92267077200980791337955372582716,92292561173834158720222876493381⟩,⟨4234404751828089052017337681598,4235443669213905460919554276976⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P132


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P133
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨94184149585347901446285808141175681756,94184149585347901446285808141175681757⟩,⟨518012822719413457954571944776466249658,518012822719413457954571944776466249664⟩,⟨208241154733204210097737921800139432362,208335338882789557999184207608280608047⟩,⟨188368299170695802892571616282351363512,188368299170695802892571616282351363514⟩⟩
def K : DyadicBox := ⟨446964317516987814758678610104810569836,447040048455395236616793996256589455053⟩
def obs : Array DyadicBox := #[⟨8208867576181690250550513779792341135,8213662874676449453474772529012874369⟩,⟨6572329596797994003626337404691765098,6574990612256100783631625094153003525⟩,⟨4011452460698465399839191305275566345,4012215872455599547581072680963804454⟩,⟨1767486840930314533957313462922496684,1767856138617425005290854936867659035⟩,⟨543139413456016667939557303033373637,543285973162887929297339575802193115⟩,⟨114518594145244935386159889084262794,114553635066491852638678285133708144⟩,⟨16470546512510485878214739538996894,16475740333253325108129089487951303⟩,⟨1615100124156432228199456933779616,1615587675493308874245472799431154⟩,⟨108227469467013049001829212782648,108256973591641506072600966111511⟩,⟨4973688938303481352784104533504,4974858043625799466814046434510⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P133


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P134
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨82265069590801396609318633705590434835,82265069590801396609318633705590434836⟩,⟨452457882749407681351252485380747391592,452457882749407681351252485380747391598⟩,⟨181888068865261887903203499123060451420,181970333934852689299812817756766041858⟩,⟨164530139181602793218637267411180869670,164530139181602793218637267411180869672⟩⟩
def K : DyadicBox := ⟨427555485253258353998633243488191070476,427610751445364892323834983897018313678⟩
def obs : Array DyadicBox := #[⟨9071683556942688797263999244800975824,9075426040164379824963480526342384374⟩,⟨6975320136133068788449195981634066508,6977392616502085427491268467188187999⟩,⟨4017619488020794595167440661614713087,4018384027528623921991199861696546002⟩,⟨1675810671715822776453825101882318327,1676214170236704039292283344911372965⟩,⟨493103097720615643825999721661616643,493242635601433072996340719633826801⟩,⟨100767640144971562415196834667649867,100798515843177014619500170342181080⟩,⟨14194237163561559869222563545835367,14198653509855408072359044334500356⟩,⟨1374719473826770314433936920112237,1375131563374779375262526388168349⟩,⟨91568984993693112668479411029453,91594300545266186934129275101215⟩,⟨4202110481478574259281624112401,4203143776065364009635548051679⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P134


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P135
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨6,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨94681761208086604391636162158929035121,94681761208086604391636162158929035122⟩,⟨520749686644476324153998891874109693165,520749686644476324153998891874109693171⟩,⟨209341374031079482309907554533392096652,209436055792287568914299190695551025690⟩,⟨189363522416173208783272324317858070242,189363522416173208783272324317858070244⟩⟩
def K : DyadicBox := ⟨447851915708348269151193990978940582795,447928601044375421335943239639697530739⟩
def obs : Array DyadicBox := #[⟨8165077328372723345529274812475110056,8169913356222956601414183436581233976⟩,⟨6549878660893643466025548869168671444,6552563405918473104019259262252458206⟩,⟨4008300141282649298689381553287861982,4009065440401965667325223123107506229⟩,⟨1770298330183667765592035152006229785,1770665204733183909836392002424714859⟩,⟨544996116976262775903761476964924604,545142825334294764849405468802925958⟩,⟨115059545639490776226299296683988515,115094756715554385682427010780689334⟩,⟨16562707160489917141345052637653506,16567934940750010182407875925694818⟩,⟨1624983817434333492005110677196187,1625474702088589013529644424635676⟩,⟨108917561729093481251595876063730,108947248778627675916082276384881⟩,⟨5005733443481434274371502386360,5006908319636091824475304254863⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P135
