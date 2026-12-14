import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P408
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨274702783835841671415884336335999373569,274702783835841671415884336335999373570⟩,⟨1510865311097129192787363849847996554629,1510865311097129192787363849847996554635⟩,⟨607367855061045935500520267638894614960,607642557844881777171936151975230614338⟩,⟨549405567671683342831768672671998747138,549405567671683342831768672671998747140⟩⟩
def K : DyadicBox := ⟨1822839073276666841454056952609916545426,1825468103032274936858799895659756891370⟩
def obs : Array DyadicBox := #[⟨1741154529494799984628505367498512,1757698078284241115033560858095649⟩,⟨8516028191149964992567576387375244,8586981802913103768179517323634023⟩,⟨31284195794258336130615615435977133,31506820507253204739870307281089448⟩,⟨71544100101445250417806456074676560,71947625721444141654194627868975023⟩,⟨88351500061133002667770333101124392,88693588193732068322144478577018151⟩,⟨50350587993215214920982040100735330,50456624941925810538587391600085281⟩,⟨12755607281989048594715102619290279,12765844211269007481848113821311326⟩,⟨1669188904618193499975904001074573,1669409304081258797513044868014893⟩,⟨140973062542617709300913040958056,141037383223203463782523790563612⟩,⟨8673534079301166743111049496507,8680475824820214392403522931989⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P408


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P409
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨283360297914497408664050019852100493218,283360297914497408664050019852100493219⟩,⟨1558481638529735747652275109186552712699,1558481638529735747652275109186552712705⟩,⟨626509618688953770556214593892994190504,626792978986868267964878643912846291001⟩,⟨566720595828994817328100039704200986436,566720595828994817328100039704200986438⟩⟩
def K : DyadicBox := ⟨2018555753665328998121222585170976248827,2021653599802768425017410268406472747521⟩
def obs : Array DyadicBox := #[⟨831875989229713425127731575667463,840312507602189889059938665715303⟩,⟨4410748849721676190748147753010633,4450305664928436203776202698985394⟩,⟨17642255861920640255981626193018266,17779276704110022182239551833360886⟩,⟨44892021077848945338251905864723484,45175451001898483732404422512885223⟩,⟨63462933439476149570882356138595279,63749430200577470298023701528909023⟩,⟨41715706074932721217368856528576476,41823932950473713313794543295994857⟩,⟨11724942697885658660175773745270693,11737561239936622953327386325391990⟩,⟨1592380305323043127205566637787476,1592731891477697535750812764149671⟩,⟨132798706894824243860421878109303,132845194937319255325462754215880⟩,⟨8073777924945669400100016460693,8080074266716416336910540554389⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P409


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P410
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨273952269122392008928033711080954702740,273952269122392008928033711080954702741⟩,⟨1506737480173156049104185410945250865070,1506737480173156049104185410945250865076⟩,⟨605708467029608731739882535199990847757,605982419298731123748810568911071802464⟩,⟨547904538244784017856067422161909405480,547904538244784017856067422161909405482⟩⟩
def K : DyadicBox := ⟨1807063345129885113378754466472188229300,1809655390050168869695571076699126568781⟩
def obs : Array DyadicBox := #[⟨1853929468314737724813173436661944,1871443036204838189852606392536936⟩,⟨9003268445334480509620299476309066,9077789737812453961127852859919565⟩,⟨32824556188553473533365046959673190,33056305868684691031010434524415591⟩,⟨74356053641332103523243502708456358,74771166781378293246034437012590149⟩,⟨90748074149527408063900445377352805,91094594285556163628175522492967229⟩,⟨51103703936998805804116131837159577,51209327043564422692903826773159458⟩,⟨12841359435480629859765501951136498,12851389369391070883582796522045764⟩,⟨1676215244138727813657428273291087,1676428362745971599262061592399650⟩,⟨141741338093963521389491537488899,141807195636507435073374624288841⟩,⟨8724968560536718103151201786955,8731952500329496165198811888678⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P410


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P411
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨284110812627947071151900645107145164047,284110812627947071151900645107145164048⟩,⟨1562609469453708891335453548089298402258,1562609469453708891335453548089298402264⟩,⟨628169006720390974316852326331897957707,628453117533018921388004226977005102875⟩,⟨568221625255894142303801290214290328094,568221625255894142303801290214290328096⟩⟩
def K : DyadicBox := ⟨2036784885516186053839393697204617133873,2039927300581921542719269578779964721220⟩
def obs : Array DyadicBox := #[⟨779295102949466600480949468781893,787242194648954941602239375336489⟩,⟨4160487187188922957363297599357876,4198031471579296175176953382577547⟩,⟨16761280806866858636308293311341033,16892411431549276495845267708716110⟩,⟨43035407781422366999738776054802217,43309662210053907516077542347774754⟩,⟨61548428804531555577884618606456277,61829843174809157789450724680341926⟩,⟨40977447094349426273490670382336850,41085626892921553004286780939056246⟩,⟨11631563974446818866837409013333384,11644386353101601167498564250897023⟩,⟨1586012336970881332467643183658586,1586379114139130255056980519475732⟩,⟨132152971544453831813853903192139,132197923891351211126208895223881⟩,⟨8022022677248494411504613723674,8028250520089359052214516498943⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P411
