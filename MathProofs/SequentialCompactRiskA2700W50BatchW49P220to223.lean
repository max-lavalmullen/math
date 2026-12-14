import MathProofs.SequentialCompactRiskA2700W50Scalar


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P220
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨11,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨229425112159942734361353375585006432558,229425112159942734361353375585006432559⟩,⟨619447802831845382775654114079517367906,619447802831845382775654114079517367910⟩,⟨507258922985633385672952313418449222385,507488348097793328407313666794034228821⟩,⟨458850224319885468722706751170012865116,458850224319885468722706751170012865118⟩⟩
def K : DyadicBox := ⟨1125339549435626974529855076293285732987,1127013225853061386463435044012490257850⟩
def obs : Array DyadicBox := #[⟨5423899775168036146700076328841232589,5441775285011940707922909963734197931⟩,⟨6095128129231779934323288905374646462,6106695057322180305901975999067684187⟩,⟨2285254123252674372101006978157784000,2287761351819866280933399379810138421⟩,⟨251238829705754434989846011399192101,251469996880902781787598641261495139⟩,⟨348090246197443728434231854600463356,348532351636229124640870395636805683⟩,⟨53798028021205521500442926562518901,53919061446613806213926885994401121⟩,⟨3165006815673857293451954797459525,3176501337139638569700723501647624⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P220


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P221
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨11,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨230956913674268127971447563881503500588,230956913674268127971447563881503500589⟩,⟨623583666920523945522908422480059451587,623583666920523945522908422480059451591⟩,⟨510645736133806830944870563742004239799,510876693047481099072842011305885743304⟩,⟨461913827348536255942895127763007001176,461913827348536255942895127763007001178⟩⟩
def K : DyadicBox := ⟨1142217106493560109312707047163966009746,1143931291563439938894351603770357705099⟩
def obs : Array DyadicBox := #[⟨5326974362341433112442981545771333776,5344809304432700466235859794621213682⟩,⟨6114462732491802849619132912950472714,6126208165055076333153953852667284059⟩,⟨2393337662022149208186954471993248699,2395968768721766303631299069111525683⟩,⟨242551019762697470765438920979487862,242771558524870060837415226760200703⟩,⟨351477549429889497666312465370899906,351919055851650065024527282538579383⟩,⟨55164953937336111428337519016097954,55288297590582930106311360429687506⟩,⟨3252045588660806120811517993103332,3263851763413341224528090260761810⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P221


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P222
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨11,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨227911262664823679988442541007831446031,227911262664823679988442541007831446032⟩,⟨615360409195023935968794860721144904283,615360409195023935968794860721144904287⟩,⟨503911801751925156454446458168315327174,504139713014589980134434900709323158624⟩,⟨455822525329647359976885082015662892062,455822525329647359976885082015662892064⟩⟩
def K : DyadicBox := ⟨1109012753260092399995557135116441894134,1110647461359625382920276611026621531429⟩
def obs : Array DyadicBox := #[⟨5519213172201787083203645214621881527,5537121263101457174656961449434805153⟩,⟨6072307971961357948567986255640386446,6083697855781595600029524568710625525⟩,⟨2179791914263806812177974415224347974,2182180887732336647934387121020488438⟩,⟨260672261210905361818374505483629981,260914787724562415416636851215428495⟩,⟨344567487422320224507011155650408246,345009830556306037692341398553956942⟩,⟨52481780232901163835843730808841799,52600544202110998551080357687941659⟩,⟨3082224683731303397836327899160929,3093420715818357656438474932253254⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P222


open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P223
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def p : CompactRiskTimeW50 := (⟨11,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨232470763169387182344358398458678487115,232470763169387182344358398458678487116⟩,⟨627671060557345392329767675838431915210,627671060557345392329767675838431915214⟩,⟨513992857367515060163376418992138135011,514225328130684447345720777390596813501⟩,⟨464941526338774364688716796917356974230,464941526338774364688716796917356974232⟩⟩
def K : DyadicBox := ⟨1159258365805728973852847895744811955661,1161013681916582518586430419496093545044⟩
def obs : Array DyadicBox := #[⟨5230812516530829592011728171209299801,5248599929631974316565888706315908016⟩,⟨6129897488958997924640664768164439523,6141818575373117234339235009355014465⟩,⟨2501266643267588976786940406583239134,2504024256173455976656980641434623740⟩,⟨234932835186376996840548488104850572,235143815279800431579200607798932310⟩,⟨354633867736385855110213133591191460,355074417792643251150016694983292144⟩,⟨56550831410273800566137529225575601,56676469169351861635789671253656960⟩,⟨3341419139386162287005687512777740,3353543036518077671100385710007964⟩]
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
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50.P223
