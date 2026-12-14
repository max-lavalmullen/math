import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P212
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨137207859920890253708808924912426702033,137207859920890253708808924912426702034⟩,⟨754643229564896395398449087018346861181,754643229564896395398449087018346861187⟩,⟨303366578285088350950176532981375438194,303503786145009241203885341906287864900⟩,⟨274415719841780507417617849824853404066,274415719841780507417617849824853404068⟩⟩
def K : DyadicBox := ⟨551491568616711360246201340755521186924,551689896141106926684090189817776718954⟩
def obs : Array DyadicBox := #[⟨3698190995090289804735086014254807215,3704231368715027271982960725561542646⟩,⟨3822640168216435996849564547573648500,3826668584499214667018484191857833929⟩,⟨3094337558885770069688492263936636233,3095870448399299405838448893994347802⟩,⟨1694331628319335395658273580314941452,1694532627759716775601619241019652016⟩,⟨609796693324537195368048302306070505,609899311987441543453386885746472740⟩,⟨144615592206731705163855219976887817,144660454403313245200836727128037181⟩,⟨22682482671098545306347977235427638,22690821269160042271078353448730825⟩,⟨2358605388778666721613553759889745,2359445207168991145216332450666333⟩,⟨163457258883025491314548876728071,163506690426693166849332351431376⟩,⟨7619772514941377201267374889111,7621556866890311787830342627388⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P212


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P213
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨148629328292698055600425745330258595589,148629328292698055600425745330258595590⟩,⟨817461305609839305802341599316422275739,817461305609839305802341599316422275745⟩,⟨328619444855155400932541322925201754847,328768074183448098988141748670532013446⟩,⟨297258656585396111200851490660517191178,297258656585396111200851490660517191180⟩⟩
def K : DyadicBox := ⟨590837391490415837944104251963824383356,591086722717960789797572213151913840839⟩
def obs : Array DyadicBox := #[⟨2662988594200653821790079288749210296,2668435300946739739555011454937062707⟩,⟨3052158954713900522349588598112145085,3056221086279972440758402757255642756⟩,⟨2710838328958306642116558375895465470,2712675870753320248660771469659090907⟩,⟨1579506195867299904796917451892464293,1579841541657259133623831636674610084⟩,⟨593126237467459887028929876908004296,593191184403728772190773782519314564⟩,⟨145404461841901030262777211074741545,145447905103370332126195859583896242⟩,⟨23464489849279438126375161166391379,23473513999150345158355022546918783⟩,⟨2496230790461796407502311686586367,2497184608069114967339647536686760⟩,⟨175680472385351412063858287496453,175737293926675634460825173287241⟩,⟨8258486995378920899048747130963,8260511325507149303668284490956⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P213


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P214
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨136710248298151550763458570894673348668,136710248298151550763458570894673348669⟩,⟨751906365639833529199022139920703417674,751906365639833529199022139920703417680⟩,⟨302266358987213078738006900248122773904,302403069235511230288770358819017447256⟩,⟨273420496596303101526917141789346697336,273420496596303101526917141789346697338⟩⟩
def K : DyadicBox := ⟨549907061859474425366364346122301153972,550103387493354115543397549485604485359⟩
def obs : Array DyadicBox := #[⟨3747123258123055247204128959510620336,3753181342586043074544583397411832793⟩,⟨3857222373478626631238039966997370512,3861245597060122450595276658485804086⟩,⟨3110303985269999158352480743964724373,3111823717148616089441782687044772486⟩,⟨1698600612836237432081196769067147922,1698797763761913377194298023570880173⟩,⟨610212644479732014803463541985278432,610316616260048379232617490799948555⟩,⟨144506310876529966432515216612523268,144551176146801697511354032994966777⟩,⟨22638333086535146045153683306549224,22646638004530846938239323459736108⟩,⟨2351866021883147600162843298503340,2352701021501695733457246323461421⟩,⟨162893734212991246899465776440719,162942869298495669185842308182294⟩,⟨7591160813780655824851958468960,7592935761137316574385179364536⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P214


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P215
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨10,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨149126939915436758545776099348011948954,149126939915436758545776099348011948955⟩,⟨820198169534902172001768546414065719247,820198169534902172001768546414065719253⟩,⟨329719664153030673144710955658454419137,329868791092946109903256731757802431089⟩,⟨298253879830873517091552198696023897908,298253879830873517091552198696023897910⟩⟩
def K : DyadicBox := ⟨592688224943320742202714093167260287013,592940015129572628045243306991838626109⟩
def obs : Array DyadicBox := #[⟨2622052166847521718513706565183308032,2627465747146611688026125943005095830⟩,⟨3019873807372284711543401108009297293,3023933539190337971268266648595773282⟩,⟨2693546550704915313596999426109067979,2695397157691032971953105745228911062⟩,⟨1573843094190153663209796568237211310,1574186211585874667702239150713851416⟩,⟨592108217132407468772599413076167154,592171306321159360145202518518165517⟩,⟨145364726855927391854741171161421189,145408044067211744852140878788954851⟩,⟨23488099157187009219043957181068981,23497148365494202503920639623879581⟩,⟨2501429215209342649857573928987179,2502388108399871417711875335031912⟩,⟨176179263305365780805422941505817,176236433678388496740933270168443⟩,⟨8285463792772766812619126762032,8287499739035849297872365693449⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P215
