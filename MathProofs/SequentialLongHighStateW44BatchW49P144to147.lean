import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P144
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨99541398228264555440675956395803769658,99541398228264555440675956395803769659⟩,⟨547477690255455054923717760176920733119,547477690255455054923717760176920733125⟩,⟨220086031482692932079334539591122134713,220185572880921196634775215547517938486⟩,⟨199082796456529110881351912791607539316,199082796456529110881351912791607539318⟩⟩
def K : DyadicBox := ⟨456864336819372762339552743326156920738,456950802522878213132926805799776336198⟩
def obs : Array DyadicBox := #[⟨7712164351699427763485028837965141013,7717377233633797378784003226978019925⟩,⟨6310897911023506258585057730598467433,6313808479119648030564583370238881580⟩,⟨3966164915774728061915847820877275547,3966953509920102074611841157362319381⟩,⟨1793304232156674737434278867543200382,1793643338588177307692041708374598897⟩,⟨562009048395337727073520932306543702,562156574605853130863190930168982171⟩,⟨120168858491206113900655523634670821,120205709888909374133638379977232567⟩,⟨17446392878242118636808523397361842,17451958623639261695454482733190599⟩,⟨1720556501719663861802350824021130,1721080778483584743277427170657445⟩,⟨115620106206775261675823507441256,115651620190447638069598837555218⟩,⟨5317553987710030267131948935822,5318785971316411002715946548385⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P144


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P145
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨104628021924298522637348808063257157214,104628021924298522637348808063257157215⟩,⟨575454120583641874505418444347914364677,575454120583641874505418444347914364683⟩,⟨231332556474624033551178214627861574600,231437184496548332073815563435924831760⟩,⟨209256043848597045274697616126514314428,209256043848597045274697616126514314430⟩⟩
def K : DyadicBox := ⟨466990507821730544734132128259643549972,467088154514215335144711640224891190859⟩
def obs : Array DyadicBox := #[⟨7197791967741376868774361078495977177,7203350600039021749533482810941659155⟩,⟨6027153914077962578398740360133316186,6030286834958332380150916340029160139⟩,⟨3901078603637175890837139085259227292,3901912836225508471943260548257234053⟩,⟨1808580496195662877713354064051976984,1808882724582065550909371460154865959⟩,⟨577485585370296658686446958580875160,577632675491694786166217168939619012⟩,⟨125140686666154068364820222941947021,125179198168308611714334274349191746⟩,⟨18334722509740977351055687719366415,18340653518766771119215244174847677⟩,⟨1818399263985676129690844323529252,1818960184939716458286410573747965⟩,⟨122549178733188425543818243233576,122582692067430795853744735017971⟩,⟨5641355056918853647246592912912,5642648696068627678431286602594⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P145


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P146
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨98607929424168916391480894563970258886,98607929424168916391480894563970258887⟩,⟨542343611832929040153144920101836423873,542343611832929040153144920101836423879⟩,⟨218022131956837474141564257880938242396,218120739886261643057955738775502212659⟩,⟨197215858848337832782961789127940517772,197215858848337832782961789127940517774⟩⟩
def K : DyadicBox := ⟨455084006031277331716085462427037745956,455168526837700057019108036999838152082⟩
def obs : Array DyadicBox := #[⟨7802447658434490484493331264837188743,7807591349194951452299428454525025518⟩,⟨6359434242336348024594778648055142308,6362302345882465734899878479033014337⟩,⟨3975823954492393663895094922714027366,3976607190436835536252458149420573382⟩,⟨1789516946836420652903999138256643179,1789861960247603442468306964493279874⟩,⟨558903596559260619178514440101972979,559051056488848817403630080683785638⟩,⟨119213070934085201343853210004089518,119249610657931989360283136632211398⟩,⟨17279100788464037399548446468927998,17284600743387496213744317213942589⟩,⟨1702342900747943619781364913251948,1702860643203861294181833947363845⟩,⟨114338296419791914178046597550450,114369453523312518754249627561482⟩,⟨5257828627156197896867561833875,5259049523017837085682598510734⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P146


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P147
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨105561490728394161686543869895090667986,105561490728394161686543869895090667987⟩,⟨580588199006167889275991284422998673923,580588199006167889275991284422998673929⟩,⟨233396456000479491488948496338045466916,233502017491207885650635040207940557588⟩,⟨211122981456788323373087739790181335972,211122981456788323373087739790181335974⟩⟩
def K : DyadicBox := ⟨468928656883607146838036795077398945257,469028466427686495423431312121066217659⟩
def obs : Array DyadicBox := #[⟨7099922158554126192751670324628150592,7105537947717370971889999069402301929⟩,⟨5971894199144550879383021799623543162,5975066095573189598287154778269085186⟩,⟨3886932982339903975628280502441955941,3887778759154850653559706601034059837⟩,⟨1810392117458502095743925275287524876,1810686731510724834190459344177411438⟩,⟨580049892190084060100958305502788940,580196749911681961416438113306920547⟩,⟨126006934908504531442863315166328860,126045742487245343188556995692694601⟩,⟨18493120167585000719779436671062601,18499119355314828638011191448158206⟩,⟨1836071783660519671118084274545006,1836639623649803839221272833561463⟩,⟨123809491483903453211818392083712,123843382423744017517793197788162⟩,⟨5700447463489658306609070088975,5701752677817197517123305280874⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P147
