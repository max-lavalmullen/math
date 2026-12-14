import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P392
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨259709512012428100555623783587863258157,259709512012428100555623783587863258158⟩,⟨1428402316068354553055930809733247919863,1428402316068354553055930809733247919869⟩,⟨574217731059478530328484185512765663784,574477440571490958429039809296353527046⟩,⟨519419024024856201111247567175726516314,519419024024856201111247567175726516316⟩⟩
def K : DyadicBox := ⟨1539191244773849200440157207473830321496,1541175310751171805575604214441375738691⟩
def obs : Array DyadicBox := #[⟨5865899042629754622950259340143317,5915341290428278157810454792147054⟩,⟨24777272807095175270208211299818148,24957060740852628095572575974591802⟩,⟨77743525686789310612028116048194514,78211095846953536400386868127356472⟩,⟨146039265706496105477422144517746826,146700632427621340954119954456001463⟩,⟨142720571136141379011510329435997812,143131786568051590982116583288689010⟩,⟨65206413598240199942751125369779378,65298718289726070696476303123929659⟩,⟨14400224424819371892176678285584424,14406398100264413565090515857084946⟩,⟨1824673496065880709870686773980941,1824978158017953766512213723593354⟩,⟨157683370608620564331219254217515,157776435659834925472392099571609⟩,⟨9630260199890855161391201831279,9637595597496363612411902620444⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P392


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P393
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨271130980384235902447240604005695151713,271130980384235902447240604005695151714⟩,⟨1491220392113297463459823322031323334421,1491220392113297463459823322031323334427⟩,⟨599470597629545580310848975456591980437,599741728609929816213296216060597675592⟩,⟨542261960768471804894481208011390303426,542261960768471804894481208011390303428⟩⟩
def K : DyadicBox := ⟨1749343876675654825542677493091106781323,1751801676119591870523578514228459510893⟩
def obs : Array DyadicBox := #[⟨2342916870374727320678699329195402,2364569922886460434182861381989102⟩,⟨11075267722713707067353959602631633,11164672961093065055119350858545399⟩,⟨39233827345753292397022541109894706,39502602590965870837393271799631022⟩,⟨85722992696396150819477567714130296,86183177903969013463921074152690290⟩,⟨100085165837970086400048150814964338,100447589573333234127215348572966647⟩,⟨53932292956921838258865344615023853,54036069211107488978656560226766992⟩,⟨13159479248954693781925995075132916,13168733059485742011988001950863176⟩,⟨1703268248240589063660296081036728,1703463709523741774018263547152820⟩,⟨144706120014518008892742983154186,144777703657986825480975930168735⟩,⟨8916156904487191203726825554688,8923278407078718448847064294044⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P393


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P394
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨259211900389689397610273429570109904792,259211900389689397610273429570109904793⟩,⟨1425665452143291686856503862635604476356,1425665452143291686856503862635604476362⟩,⟨573117511761603258116314552779512999494,573376723661992947513924826209083109403⟩,⟨518423800779378795220546859140219809584,518423800779378795220546859140219809586⟩⟩
def K : DyadicBox := ⟨1530824236447074072796814129655979075771,1532789957747243288712682000790662326682⟩
def obs : Array DyadicBox := #[⟨6098460847605741476618367898376816,6149650690989069122066893174246412⟩,⟨25630166012073504172176913925866430,25815242354970670988415793036065409⟩,⟨79981148927399769265260956510807726,80459304081651240347367408902123491⟩,⟨149233882952010296997598931719418855,149904438234482517408690485266637537⟩,⟨144733980814233551144919668303088703,145146655374173264212840305625325349⟩,⟨65687363525212337980350020417736977,65779049380804566649536029689315120⟩,⟨14453362614515558034843457263325065,14459405552875197150374297136583036⟩,⟨1830430405790859057124150388163903,1830747979464054256842916646202714⟩,⟨158272814277248887061458231704782,158366721286521446727129100759475⟩,⟨9658378487616699952956509858985,9665711139997045526137271894470⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P394


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P395
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨271628592006974605392590958023448505078,271628592006974605392590958023448505079⟩,⟨1493957256038360329659250269128966777929,1493957256038360329659250269128966777935⟩,⟨600570816927420852523018608189844644727,600842445519427827128411199147868093236⟩,⟨543257184013949210785181916046897010156,543257184013949210785181916046897010158⟩⟩
def K : DyadicBox := ⟨1759345727778085466109116213529250095113,1761826667654571068298658032106652562534⟩
def obs : Array DyadicBox := #[⟨2248625528745007526231447984190084,2269488114534448284547947220454924⟩,⟨10680450402656047621017172921805996,10767053022136545250008138348092763⟩,⟨38028930533369780452494894869902489,38290854747908437308858006134301843⟩,⟨83624480407237409889553744346521706,84076548857396563477189352075996303⟩,⟨98401204133977088414247378849405988,98760915212126723119127448263955725⟩,⟨53433910707968601091002269643266200,53538045158953312868926255569473160⟩,⟨13103826893776839446268569862123889,13113217305685148021495865179758963⟩,⟨1698420491679432326445316677288584,1698617729151454758041016496109658⟩,⟨144174710664934068481333473561382,144245291442429650733749735850449⟩,⟨8882722120614674100068701392747,8889821798692004276425741845089⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P395
