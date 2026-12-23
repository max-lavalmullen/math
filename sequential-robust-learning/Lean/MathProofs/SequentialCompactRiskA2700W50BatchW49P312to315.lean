import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P312
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨301859313683938156472770362351147565183,301859313683938156472770362351147565184⟩,⟨815020146946633022476479978348098425993,815020146946633022476479978348098425998⟩,⟨667410942555187263961295271158387266619,667712801868871202117768041520738414188⟩,⟨603718627367876312945540724702295130366,603718627367876312945540724702295130368⟩⟩
def K : DyadicBox := ⟨2535593319397109770526296874882975856836,2541231497018836944831414229744441151437⟩
def obs : Array DyadicBox := #[⟨1523415416500995634469344244425829080,1533436371799974638002035184638930344⟩,⟨4215177049404556587466534161958815166,4232140577846298234081162089127456895⟩,⟨5487187295213692403288815458870599250,5498107068724249999931722508151976290⟩,⟨2014751182180247568770166438185168398,2016543762913533902531224103748724028⟩,⟨156188241160617749541885750577741581,156289411213012836090898771212046041⟩,⟨143132292587065349964826199107863270,143301454765193804918604017401326971⟩,⟨13548884041010110563624171662277702,13585659510872939465136928180803611⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P312


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P313
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨318655590701302571019265686495017996883,318655590701302571019265686495017996884⟩,⟨860370094893516941752017353536548591583,860370094893516941752017353536548591588⟩,⟨704547511040579984523596432840484791108,704866166631281287094615698526979809108⟩,⟨637311181402605142038531372990035993766,637311181402605142038531372990035993768⟩⟩
def K : DyadicBox := ⟨3159561703507500947690023767868433407748,3167217733266957585187966009200754205334⟩
def obs : Array DyadicBox := #[⟨1004720196701738764375404294789254670,1012318066761492725184332309310799154⟩,⟨3428378666939020357014299639272340312,3444936241813207242195369173342307046⟩,⟨5331754112426464438511076041271758360,5344742870100237896704221235145462735⟩,⟨2731228048290755696469454264039370719,2733982752061861189426283762775905360⟩,⟨157731006660667724021744208118863737,157812283408961716006204724384937242⟩,⟨151991574454059066504640374971486061,152131266411395028858720749897324736⟩,⟨18546214038615206330051312715024218,18588403615910558801934581575329848⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P313


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P314
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨301127531885793005082549253501510280823,301127531885793005082549253501510280824⟩,⟨813044336091641113722882984454077758221,813044336091641113722882984454077758226⟩,⟨665792972999488334237516399491839230899,666094100531374127242598948745340741183⟩,⟨602255063771586010165098507003020561646,602255063771586010165098507003020561648⟩⟩
def K : DyadicBox := ⟨2512085269805410730887262536760676287642,2517649957105920380473583949922529400925⟩
def obs : Array DyadicBox := #[⟨1549639434448655460280091127375189097,1559769141243289731491787029201004789⟩,⟨4249151384333765632493672185352647656,4266114141733093445976396565785314588⟩,⟨5487753319086652343936126827346174267,5498580264187926985862504408828995325⟩,⟨1980525016838587846110316753176376042,1982279042841582302217273525050460660⟩,⟨158888714393226390136501738229136642,158992671460246848173437117037690421⟩,⟨142417084736731146832250096141299733,142587135957351323823570877149188628⟩,⟨13354833116036048352695504897632011,13391320202702193729970880234024208⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P314


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P315
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨15,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨319387372499447722409486795344655281243,319387372499447722409486795344655281244⟩,⟨862345905748508850505614347430569259355,862345905748508850505614347430569259360⟩,⟨706165480596278914247375304507032826828,706484867968778361969784791302377482113⟩,⟨638774744998895444818973590689310562486,638774744998895444818973590689310562488⟩⟩
def K : DyadicBox := ⟨3190856268939757634526317448900984149001,3198616652813985631187077136457475592867⟩
def obs : Array DyadicBox := #[⟨985604968724113818779331984755135800,993102196592573893499719660414606091⟩,⟨3394297383370354210801935026518338525,3410818644069083490177152482716442673⟩,⟨5319550129697279171323417655144104704,5332625274994436396384186086836034606⟩,⟨2758110837352235259656011886142769114,2760910320448284376762506421167204058⟩,⟨161143293409623481466087878335552205,161225838999348961518583317085393364⟩,⟨151965321627464290522061261348116027,152103388790051141594071004959938619⟩,⟨18785173722487225848001075232995154,18827529094419564725398803765109485⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P315
