import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P116
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨68301667741417116562627585943469463354,68301667741417116562627585943469463355⟩,⟨375659172577794141094451722689082048447,375659172577794141094451722689082048453⟩,⟨151014987376273244719969592521010983475,151083289044014661836532220106954452942⟩,⟨136603335482834233125255171886938926708,136603335482834233125255171886938926710⟩⟩
def K : DyadicBox := ⟨408995399892329359703326747518784138597,409031842415709871153822560988132085190⟩
def obs : Array DyadicBox := #[⟨9481343973359670951048470924207771861,9483818485163988595290013110246488443⟩,⟨7040809314904653967166233338820946642,7042210255707492414503841569484758419⟩,⟨3839866859533638863296254532057099273,3840642212019616958250018748709071977⟩,⟨1512821909414484710205463309110827987,1513207704075834356724662376636451166⟩,⟨423815432109049388290471887270932152,423938279188346477327398075887854707⟩,⟨83425141385465808522179735131344327,83450844873748427568230648010076010⟩,⟨11450766655111620113815895726496534,11454339920688147138384295302107066⟩,⟨1091375034684060649199615458171684,1091707152428757556821178471504118⟩,⟨72099317288055188731439659226563,72120055045901455340369996725115⟩,⟨3300418236005440446834179724113,3301292073892820168195846695347⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P116


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P117
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨81422573703795807361257241326508549686,81422573703795807361257241326508549687⟩,⟨447824155370876940486914827295797023273,447824155370876940486914827295797023279⟩,⟨180025310459092530075739760572910403355,180106733032796325883101017814236911908⟩,⟨162845147407591614722514482653017099372,162845147407591614722514482653017099374⟩⟩
def K : DyadicBox := ⟨426312652212682958250162687212552208926,426366634766061799228697718663566411871⟩
def obs : Array DyadicBox := #[⟨9116848836292246086552944726902052881,9120513643465087119059803779499977127⟩,⟨6992795437016800966033589362681279208,6994825649012782183117179615936661010⟩,⟨4012769881933042762600636977529003814,4013535848568304588377132100756492368⟩,⟨1667621421001933016172869412446753322,1668025593874178734476920415473486252⟩,⟨489207137096959785023743917899340869,489345929273384430935792328906316479⟩,⟨99748766777383401792446810904024557,99779341518376938930066623043605214⟩,⟨14029701450958559240258309430301079,14034065278918989890566354087110070⟩,⟨1357566968791178771066317035448999,1357974014848310722468097743221042⟩,⟨90387078752979047179786942648382,90412110227694653571933091362921⟩,⟨4147435287059357900137824713514,4148459061896538684836031639812⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P117


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P118
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨68103237714854859980025039282333598548,68103237714854859980025039282333598549⟩,⟨374567807431701729890137716052834792014,374567807431701729890137716052834792020⟩,⟨150576258587544095415835361853239586389,150644361825258950275815386892521919991⟩,⟨136206475429709719960050078564667197096,136206475429709719960050078564667197098⟩⟩
def K : DyadicBox := ⟨408761785099176236644249380601419579846,408797995480221743167028973565542835914⟩
def obs : Array DyadicBox := #[⟨9481506674495272555149483263265144654,9483964000346876564193523961876705150⟩,⟨7038058264384610009730247369971046795,7039450695954118857292893481241337672⟩,⟨3835798158406034798588714871389737879,3836572769617455903902014694510391920⟩,⟨1510099930880970454646396026196545453,1510485049170866910629224181853094539⟩,⟨422768134123315361798908569351944978,422890676924805360219499211032692789⟩,⟨83174177134368904289850380692356453,83199803350141831183466804269265781⟩,⟨11411877415865059803443505702555172,11415438950817947516632811153042182⟩,⟨1087393738906469731237969671647994,1087724761371850932183731993726290⟩,⟨71826247218056510489664734011201,71846921221210528925788519298881⟩,⟨3287742172948421711712384785010,3288613693872093194347755090261⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P118


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P119
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨5,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨81621003730358063943859787987644414492,81621003730358063943859787987644414493⟩,⟨448915520516969351691228833932044279706,448915520516969351691228833932044279712⟩,⟨180464039247821679379873991240681800441,180545660251552037443817851028669444859⟩,⟨163242007460716127887719575975288828984,163242007460716127887719575975288828986⟩⟩
def K : DyadicBox := ⟨426603895694126103159408482346739300278,426658178759279510087484064819956143083⟩
def obs : Array DyadicBox := #[⟨9106424331018421874222653234601400587,9110107445391985801097776346381831902⟩,⟨6988823614894205058422397498378800507,6990863780945764715002437469538416373⟩,⟨4013977539338472450651497251239112922,4014743216702235066145957647558625167⟩,⟨1669569855789207027172924453037533940,1669973890506351537823531284760350770⟩,⟨490128508974428583389151441435095997,490267479761616220376735640890246510⟩,⟨99989175755923861288668388396843979,100019821472051191758930256908041413⟩,⟨14068481706242850155287156865617670,14072857878098146746417157267894028⟩,⟨1361607548127321163615881155166688,1362015778978901082485759110530455⟩,⟨90665440829015577156517865204528,90690539091975825016642840847239⟩,⟨4160312358821547809824718537315,4161338375891881902342771495294⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P119
