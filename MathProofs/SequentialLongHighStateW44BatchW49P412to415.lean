import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P412
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨273320806689265639094158767885133986615,273320806689265639094158767885133986616⟩,⟨1503264436790961015017873223368236926382,1503264436790961015017873223368236926388⟩,⟨604312303589966328037185035794031244405,604585624396655593676279194561916378395⟩,⟨546641613378531278188317535770267973230,546641613378531278188317535770267973232⟩⟩
def K : DyadicBox := ⟨1793928938123989996746485228884628297193,1796490285795688907944281046229050360259⟩
def obs : Array DyadicBox := #[⟨1954145204793915113308793561999066,1972515632514711902834268628753797⟩,⟨9433101681606074026532827830829468,9510747757427116029414908988448423⟩,⟨34172340832344213105978486580432441,34411999498078608193237435175668699⟩,⟨76789701660134482439918156138353982,77214698622161983997929923585547985⟩,⟨92793167266279761902771928785386157,93143353828131022546362087403662759⟩,⟨51737267745990935299402480205910435,51842516937328728326055285695233639⟩,⟨12913126815336657262540724592867670,12922982728785041580474106974611209⟩,⟨1682180373294724679693540188943603,1682389145921261594617171518714116⟩,⟨142394552479315237730588582750290,142461699310497553849327260347665⟩,⟨8768077816193937713575798031530,8775095447826711762137856225650⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P412


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P413
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨284742275061073440985775588302965880172,284742275061073440985775588302965880173⟩,⟨1566082512835903925421765735666312340946,1566082512835903925421765735666312340952⟩,⟨629565170160033378019549825737857561060,629849912435094451460535601326160526943⟩,⟨569484550122146881971551176605931760344,569484550122146881971551176605931760346⟩⟩
def K : DyadicBox := ⟨2052287643787880797161472635595154540844,2055468078479112732945617567083776402804⟩
def obs : Array DyadicBox := #[⟨737523863877680229306805204102650,745079947804519367239062345944158⟩,⟨3960289945952318734360342924081764,3996213641950005793752165550550219⟩,⟨16051159101129605129298402247894705,16177501969506071438068816654677541⟩,⟨41523593535764970467426230875298082,41790284282510796314468513836304782⟩,⟨59967796383147587948451263384509408,60244917333769239533934237705081181⟩,⟨40358306628571365970200058589176318,40466416406557099443933829813348082⟩,⟨11552456701535107985574666959886777,11565449951764239460643425787702430⟩,⟨1580680362655685017439096305293138,1581059974473527580224685098863986⟩,⟨131617673614902051344763959160164,131661337127169176920321854003693⟩,⟨7978601910487705150357482290675,7984770751272703789339873006133⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P413


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P414
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨272823195066526936148808413867380633251,272823195066526936148808413867380633252⟩,⟨1500527572865898148818446276270593482880,1500527572865898148818446276270593482886⟩,⟨603212084292091055825015403060778580117,603484907487157582761164211474645960754⟩,⟨545646390133053872297616827734761266502,545646390133053872297616827734761266504⟩⟩
def K : DyadicBox := ⟨1783667070831498629125944793378178528695,1786204495502062481313654940680713648696⟩
def obs : Array DyadicBox := #[⟨2036712596355384531579413277899506,2055785538291613431725615526369139⟩,⟨9785129489304349133795078381765443,9865319645815407464988301021862100⟩,⟨35268759435628912348117987589881950,35514802096378484900685130803878524⟩,⟨78751786859852177071685860794289550,79184657313873897543125585170353691⟩,⟨94423083813625699346422542451355467,94776117683890936255651685090938408⟩,⟨52236407506442157054838545346590709,52341345756863903623723301119603755⟩,⟨12969444086239090513953230324782248,12979162975572601984475790497734129⟩,⟨1686916900140073354509787070439115,1687122264546221506685766698639031⟩,⟨142913601246943421403612136811232,142981761286599460219877082957305⟩,⟨8801930581592625931901855452694,8808973590185192640086810415133⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P414


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P415
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨285239886683812143931125942320719233536,285239886683812143931125942320719233537⟩,⟨1568819376760966791621192682763955784448,1568819376760966791621192682763955784454⟩,⟨630665389457908650231719458471110225347,630950629344592462375650584413430944585⟩,⟨570479773367624287862251884641438467072,570479773367624287862251884641438467074⟩⟩
def K : DyadicBox := ⟨2064611861229411806938657449017987781592,2067822596178019558078426679169127353637⟩
def obs : Array DyadicBox := #[⟨706119875128757813804539482304404,713380643437272134073336120307616⟩,⟨3808926363847616461644205144348851,3843618185770082572867703830591405⟩,⟨15510921694631011281116013710430731,15633597406287773485585581044131087⟩,⟨40363926029668656090029260006182177,40624757056567877120736619312325117⟩,⟨58741614709897190679690892076780758,59015343044745205480932492401464844⟩,⟨39871791494305775106278465250281953,39979826437730601921703631403027205⟩,⟨11489765683851102944274796883631993,11502893136710760848866016369494051⟩,⟨1576493937790112988334617776022331,1576883699564720576379138004742785⟩,⟨131201006229984635454335281112905,131243656394063528636430392516828⟩,⟨7944476393090058235218473040392,7950597882637874199434352386149⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P415
