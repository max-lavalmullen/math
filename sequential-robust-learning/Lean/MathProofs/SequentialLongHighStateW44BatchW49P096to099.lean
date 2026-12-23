import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P096
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨54690373064579578024092601646198734895,54690373064579578024092601646198734896⟩,⟨300797051855187679132509309054093041922,300797051855187679132509309054093041928⟩,⟨120920414845785447011268742239745402852,120975105218850026589292834841391601591⟩,⟨109380746129159156048185203292397469790,109380746129159156048185203292397469792⟩⟩
def K : DyadicBox := ⟨394794611340958810471858430807752567141,394817164814915149069031775859180049735⟩
def obs : Array DyadicBox := #[⟨9079921416326483480911924765179202265,9081330252552979270906667494013901705⟩,⟨6588881734257745937304924040202485664,6589787172756291222185530699773984309⟩,⟨3455452073863454827181582668907434184,3456107755535535893343423290154544459⟩,⟨1300906392343746482241062152325744243,1301222595019390826563784467038031673⟩,⟨348909071140974462952449230832160162,349006876120865032718401416107316578⟩,⟨66194690599229258335738580347555923,66214726636348335874364175442379978⟩,⟨8832546928560568024070497790835530,8835305681237423612929286507341146⟩,⟨825422899300439823413487936932520,825680192027664578110862095097765⟩,⟨53873008034512960909085762259482,53889337389229438823450044417924⟩,⟨2451448835672125773407087148352,2452156339575989857858179083657⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P096


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P097
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨67811279026958268822722257029237821228,67811279026958268822722257029237821229⟩,⟨372962034648270478524972413660808016754,372962034648270478524972413660808016760⟩,⟨149930737928604732367038910291644822735,149998549207631690635861632548674060559⟩,⟨135622558053916537645444514058475642456,135622558053916537645444514058475642458⟩⟩
def K : DyadicBox := ⟨408419534468398341065265995486256301135,408455404974355819878810311878204036191⟩
def obs : Array DyadicBox := #[⟨9481435527561018880105532201029581876,9483867636579740570795206475067254777⟩,⟨7033811161077654659687190633131259185,7035191090735908987096419289850782073⟩,⟨3829730658918611794475811349892397225,3830504117584740343670882982303958880⟩,⟨1506074872325208786068062314156753245,1506458975198189917028015229618377529⟩,⟨421224484046197767554477995282720795,421346575734944013681010013476171695⟩,⟨82804819438983481466580634422232781,82830331712353916883433435710065197⟩,⟨11354681712920087980473843929455377,11358225990312636905672279035533211⟩,⟨1081539927045517586715727479039240,1081869339173242602613301927284735⟩,⟨71424756913000426793966383439997,71445337133320877299241116394312⟩,⟨3269102639885113024443058867099,3269970747652846350034072734433⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P097


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P098
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨54491943038017321441490054985062870090,54491943038017321441490054985062870091⟩,⟨299705686709095267928195302417845785495,299705686709095267928195302417845785501⟩,⟨120481686057056297707134511571974005768,120536178000094315028576001626959068642⟩,⟨108983886076034642882980109970125740180,108983886076034642882980109970125740182⟩⟩
def K : DyadicBox := ⟨394614101781935038586247746048257104856,394636481651842662602282673595629373355⟩
def obs : Array DyadicBox := #[⟨9067695818291780418405588370509134498,9069091137873037673945457819167611851⟩,⟨6578243951760274417156392733238147017,6579143181946278324916477127056381049⟩,⟨3448244777430417627702192740722933324,3448897854354003635481455697611285636⟩,⟨1297443712403134139621282330705244376,1297758600619714720134405426823756771⟩,⟨347775913486597571924354787346054877,347873295687207641610106116062704333⟩,⟨65944789442675676556354372707661333,65964736850724542167647292690314003⟩,⟨8795387905043824433785185169829680,8798134458017809844858869892341515⟩,⟨821682893729638855587098260323719,821939081415292130305169741796942⟩,⟨53617040980338202562908263644917,53633304494618024370867797318366⟩,⟨2439483628334635549239778714063,2440188559338891859945296715866⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P098


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P099
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨4,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨68009709053520525405324803690373686034,68009709053520525405324803690373686035⟩,⟨374053399794362889729286420297055273187,374053399794362889729286420297055273193⟩,⟨150369466717333881671173140959416219821,150437476426387402196578465763106593510⟩,⟨136019418107041050810649607380747372068,136019418107041050810649607380747372070⟩⟩
def K : DyadicBox := ⟨408651954162078998000269063571222282535,408688055446231270856384183255800717114⟩
def obs : Array DyadicBox := #[⟨9481524184343731785389200125300652538,9483973422923235077271758802513844096⟩,⟨7036723577738576004187502131597545422,7038112001957555013366192159880574635⟩,⟨3833864952110386135162808721541309611,3834639202105743720134908296802707987⟩,⟨1508813111004482096215526628809956714,1509197906625743280983147705407738893⟩,⟨422273978314287112692773541197356868,422396377044865510750386924741258454⟩,⟨83055866849673757970649998312176547,83081456596409432026860378803827123⟩,⟨11393551710755924799518665899722950,11397107717010059331198236290995675⟩,⟨1085517947978413676031733075579059,1085848454421651301364371017849119⟩,⟨71697592394257739631307959642474,71718236351431424762997316715372⟩,⟨3281769539627036215326783964316,3282639967686512383653230580521⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P099
