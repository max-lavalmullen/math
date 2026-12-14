import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P432
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨286932101366103177632693752182404715073,286932101366103177632693752182404715074⟩,⟨1578126557513567476979815637003225932901,1578126557513567476979815637003225932907⟩,⟨634406876120454125745885886075296825026,634693808221820228923518579827479229744⟩,⟨573864202732206355265387504364809430146,573864202732206355265387504364809430148⟩⟩
def K : DyadicBox := ⟨2107243772979783673753957502043996342795,2110559834662803932937692451209654047369⟩
def obs : Array DyadicBox := #[⟨608595049668033922033957819268625,614930703711210406215369987685553⟩,⟨3333797311228053279879037936514924,3364582761805828139686434413049167⟩,⟨13795086679737215612789693692096783,13905964617513647474933440797562838⟩,⟨36622516490374395325670374075143050,36864083897271527244516088563314958⟩,⟨54699373005920824701207039644335593,54961520918638797276843177999783996⟩,⟨38227373645827207852589110291476944,38335023917453613291711844463146754⟩,⟨11274219525029357368549827531124811,11287799945151711911006897139210461⟩,⟨1562343779574652073379133723188171,1562771100320698043953044753034618⟩,⟨129818144832006735796545878889256,129857365828424974440190350911584⟩,⟨7829137217034000346038162155533,7835092298464189002501036553507⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P432


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P433
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨298353569737910979524310572600236608630,298353569737910979524310572600236608631⟩,⟨1640944633558510387383708149301301347465,1640944633558510387383708149301301347471⟩,⟨659659742690521175728250676019123141680,659958096260259086707774986591723378293⟩,⟨596707139475821959048621145200473217260,596707139475821959048621145200473217262⟩⟩
def K : DyadicBox := ⟨2426599836165873499924706738314302624727,2430728769925552572956637878076148123557⟩
def obs : Array DyadicBox := #[⟨217371552236715659255562607092134,219825410274645698653274164293904⟩,⟨1318502098891087260222939881297284,1331818687806324968733865659843693⟩,⟨6057173529633466638229789194663553,6111161770640368592855066252990163⟩,⟨18292641888602008115910868609222099,18430071187962220381352795079081870⟩,⟨32402607192915070590284091880468319,32588091311851916537957947753268506⟩,⟨27712730826756418934772126737741589,27812600885050721311337648723295067⟩,⟨9722325560697539555161591348239151,9738722572720705941860744187318252⟩,⟨1467684977002737141917669522854550,1468411150680367974316336040299388⟩,⟨121824877729831921710656685099295,121842118602758596754636321118922⟩,⟨7098387026575753867673330761574,7103057772907060894926441220811⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P433


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P434
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨286434489743364474687343398164651361709,286434489743364474687343398164651361710⟩,⟨1575389693588504610780388689905582489399,1575389693588504610780388689905582489405⟩,⟨633306656822578853533716253342044160738,633593091312322218008403596740208812103⟩,⟨572868979486728949374686796329302723418,572868979486728949374686796329302723420⟩⟩
def K : DyadicBox := ⟨2094590609444793637889253465289046438431,2097875327765754598802830618257646776035⟩
def obs : Array DyadicBox := #[⟨635851470969670570873689215534919,642446960071491172086182225664639⟩,⟨3467399971101668755948203388901048,3499290188280887354460094817780557⟩,⟨14280775999489877680985479520916032,14395017546676943084887721626721950⟩,⟨37690916595397405084208009551334288,37938042378529200770799021869948042⟩,⟨55867607976837652393476437773936974,56133166449353763879702057462542916⟩,⟨38709227669570549230195405986411053,38817011979104250539476861316701501⟩,⟨11337983375614314430070647266480577,11351431188238512598816850726795312⟩,⟨1566491978643248312208521310018261,1566908157297435158773065192159443⟩,⟨130219320639292380187653219662638,130259547142921554912470314250308⟩,⟨7862929544630007175317250952942,7868934397449550196616413612514⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P434


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P435
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨21,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨298851181360649682469660926617989961994,298851181360649682469660926617989961995⟩,⟨1643681497483573253583135096398944790967,1643681497483573253583135096398944790973⟩,⟨660759961988396447940420308752375805968,661058813169757097622889969678993795934⟩,⟨597702362721299364939321853235979923988,597702362721299364939321853235979923990⟩⟩
def K : DyadicBox := ⟨2441869990700761802692413642724679168660,2446038790114337664215466891100869932749⟩
def obs : Array DyadicBox := #[⟨207621240096437226217810011290363,209973116998926865258667853643915⟩,⟨1264875786966047430171485972807690,1277699127105423948316996072309729⟩,⟨5836607900876595678576994591851275,5888854819774138888616255770881622⟩,⟨17721793925602869038167312848929914,17855648640448231537071521541231472⟩,⟨31618442427697429762475033208718851,31800761147393639673290466587337102⟩,⟨27284534338277664499223751349740240,27383870651390592280900116732328726⟩,⟨9650976892891326617914597713821168,9667482477962327525593936640260451⟩,⟨1463485732476216114561715291301416,1464226346260419999617909280600692⟩,⟨121526568918310162245823875721465,121543100421698164034787567074980⟩,⟨7069094462013682266673238054196,7073705202338079780589275904379⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P435
