import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P252
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨164430449274565330785878893506968158949,164430449274565330785878893506968158950⟩,⟨904367471010109319322333914288324874219,904367471010109319322333914288324874225⟩,⟨363555723346063946367578233543906599436,363720153795338511698364112437413567598⟩,⟨328860898549130661571757787013936317898,328860898549130661571757787013936317900⟩⟩
def K : DyadicBox := ⟨655868858268134032790632361945468353012,656207625727499277375843418922472715696⟩
def obs : Array DyadicBox := #[⟨1548549907954771497961151527536474999,1552749722989157896225152999568475096⟩,⟨2098667857501908964258720610457286549,2102486754801781656468414710117403349⟩,⟨2151162661411583299918715575230494943,2153373194487382217956456164419724631⟩,⟨1379316473953944465963694981950519801,1379915807692006751222494400533559864⟩,⟨550939090077665579531653186969879608,550985713492574197303360005137455111⟩,⟨141332686461082089454200632006754468,141369140820524125715955930096916444⟩,⟨23766142510854512030270483008083886,23775666712674989773343207238039933⟩,⟨2623930956594301413622690453098306,2625044947544501359542555316955253⟩,⟨189863106817757871664388548626727,189932177454067531441306443913765⟩,⟨9073280579010058223745341683069,9075731672270128243813303188420⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P252


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P253
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨175851917646373132677495713924800052506,175851917646373132677495713924800052507⟩,⟨967185547055052229726226426586400288783,967185547055052229726226426586400288789⟩,⟨388808589916130996349943023487732916090,388984441833777369482620519201657716146⟩,⟨351703835292746265354991427849600105012,351703835292746265354991427849600105014⟩⟩
def K : DyadicBox := ⟨711945722844889783360346776457107062605,712366330732119933033415277558753989719⟩
def obs : Array DyadicBox := #[⟨978942426915597441057737878051856114,982133997213847768518070925726276171⟩,⟨1519260986252336605509768663980627821,1522692154028162842273772005772461509⟩,⟨1748444538532156596485181793292024065,1750825470734429919870147610630085616⟩,⟨1215842565162237660442357365348890448,1216638521018640478938935136476046527⟩,⟨510640959185995957656579138815995171,510720608033078645298751825362436571⟩,⟨135268968254242169086470644354006570,135296368991588637220430968854317853⟩,⟨23410616054290203450537056748136016,23419990960002406435524203917222780⟩,⟨2662599335019769872137385259354226,2663816868694648573824573521250460⟩,⟨197573961119814574364272645378865,197653355955314163554229015196872⟩,⟨9596869264910277580910499016286,9599717627523515199465383966956⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P253


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P254
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨163932837651826627840528539489214805585,163932837651826627840528539489214805586⟩,⟨901630607085046453122906967190681430717,901630607085046453122906967190681430723⟩,⟨362455504048188674155408600810653935148,362619436885840500783249129350143149957⟩,⟨327865675303653255681057078978429611170,327865675303653255681057078978429611172⟩⟩
def K : DyadicBox := ⟨653610556581375349414410343462307828009,653946116811174892625272490445611169125⟩
def obs : Array DyadicBox := #[⟨1577757143771799928064777650668884409,1582000418278171565312835486728250708⟩,⟨2126172660682487894194319689619029274,2130004525684842018628952385947605822⟩,⟨2168908842601911450503234878623149674,2171109566189788990415489181787201357⟩,⟨1386156536042096477705533100714725606,1386747227279602146905468975804171055⟩,⟨552539108581893248251607175712137526,552585101821409386896057047791185749⟩,⟨141543562577119930282422624604893898,141580334725901307214154955218642297⟩,⟨23770862730263181756861228954865738,23780382296626361212361350424463804⟩,⟨2621166181746353371390216069637845,2622275289931475484065761837905255⟩,⟨189473962479920854080662011065727,189542610193191209607726941122837⟩,⟨9049083136374638002430193915498,9051518774256641159638665852856⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P254


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P255
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨12,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨176349529269111835622846067942553405870,176349529269111835622846067942553405871⟩,⟨969922410980115095925653373684043732285,969922410980115095925653373684043732291⟩,⟨389908809214006268562112656220985580378,390085158743275380397735502288928133787⟩,⟨352699058538223671245692135885106811740,352699058538223671245692135885106811742⟩⟩
def K : DyadicBox := ⟨714584487956661607540582632960509313263,715009048109168109848881964782699507568⟩
def obs : Array DyadicBox := #[⟨958321480161235698867922069459305217,961469833605121214419452640742058407⟩,⟨1496374516947826516961968373117323175,1499785125464666814179801321646363075⟩,⟨1731231629342320796439208595764663264,1733617233737482809770084955480189630⟩,⟨1208491420549731571764975511199691528,1209295702608564232845017635829881166⟩,⟨508753060873391602150626244591624759,508834821990240638408490884415803719⟩,⟨134957496685381887805275817625271013,134984428331687347265119034264408810⟩,⟨23384739389457449759203682646654288,23394095662516315587669183697579184⟩,⟨2663167815669679249946591490525634,2664389348365623095290960946429133⟩,⟨197852564012214502278491933294494,197932433066941481004678120153867⟩,⟨9618161962924400681265984273851,9621029614760089105121437359896⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P255
