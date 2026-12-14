import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P340
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨237676844329786290596930201181428744889,237676844329786290596930201181428744890⟩,⟨1307222643813824598283116106497858096889,1307222643813824598283116106497858096895⟩,⟨525503502813157488509812674812138954949,525741179657487274800409605013320383697⟩,⟨475353688659572581193860402362857489778,475353688659572581193860402362857489780⟩⟩
def K : DyadicBox := ⟨1221315302022769024263498604083871071431,1222633692019130060734726309331462251896⟩
def obs : Array DyadicBox := #[⟨29944936387703143435666133518486196,30152395612598120773038700837991516⟩,⟨99965314946954716299616094106971566,100539060067172349460005964755570466⟩,⟨242879016416221192288911100056990279,243967804928140033927565978615946025⟩,⟨336839934398432160053185093584471116,337879302572167365897632721317337634⟩,⟨239694408148888411598015372834545869,240110627098003053080394751901000304⟩,⟨85464309433583375006237544045720954,85524129509694426409386335814287238⟩,⟨16810700049643247888922632394514550,16812760799281459662215251210867240⟩,⟨2113049390843625978792902652150825,2113898564517239685377088408607632⟩,⟨183076373367792986843483222891828,183194534628605532429822695818283⟩,⟨10538911408784802068611365416430,10545405689021847346299564581983⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P340


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P341
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨238718469359527558251794249223046751149,238718469359527558251794249223046751150⟩,⟨1312951581477401570384868370726757131319,1312951581477401570384868370726757131325⟩,⟨527806535753915431294717085032156366790,528045254223274958852968879281379413545⟩,⟨477436938719055116503588498446093502298,477436938719055116503588498446093502300⟩⟩
def K : DyadicBox := ⟨1234175624370611476226126276223303899456,1235519606272553220981838709036385944093⟩
def obs : Array DyadicBox := #[⟨27843267397400851461881370005741673,28038087521716822354068181933937890⟩,⟨94045012868147668510834402149898828,94591336329826590476028086328754087⟩,⟨231405550475232792340894166008579252,232458896530307749488221890691046069⟩,⟨325564449272356980955646231490799975,326589179676556014872662116202056289⟩,⟨234883494380251174764319251997441798,235302116302375353878972694940951441⟩,⟨84550400143415456342463912719579641,84611889469316177382886702934721594⟩,⟨16691367411450376237292993755450709,16693519702996142097873200825694364⟩,⟨2098274430754009667980788050578816,2099100252685126035086081782508373⟩,⟨181986626552878450937652638441436,182104237963647056025359565666288⟩,⟨10512818970795529581012178300925,10519377154256085071030573268203⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P341


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P342
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨236647426673105333623350833668949754050,236647426673105333623350833668949754051⟩,⟨1301560846702079334928429585179223647275,1301560846702079334928429585179223647281⟩,⟨523227460374235892641228693242047906204,523464107800908997974852044075716855962⟩,⟨473294853346210667246701667337899508100,473294853346210667246701667337899508102⟩⟩
def K : DyadicBox := ⟨1208791761429969157657661704344211821124,1210085347689451488248150889145282523642⟩
def obs : Array DyadicBox := #[⟨32163948967526077222414409239748772,32384594211213315466582219213342948⟩,⟨106130306318809780287030984601451339,106732145167728345844404968882984743⟩,⟨254640512077962182684868878656854393,255764734120865413395485243687044604⟩,⟨348190241592426077352008514065486942,349243564946904253275236234673640384⟩,⟨244457439313249223145459475740610375,244871055484450617493690659731819070⟩,⟨86364212426877481545966948966831008,86422378562297456135990316126730411⟩,⟨16929334382070398341684861102719871,16931321043635435372040985911227474⟩,⟨2127698307139091866384315713457724,2128570180864789037216492147716955⟩,⟨184134423662981552705996533437681,184253063514786437455547255436203⟩,⟨10563000208081202036439090134397,10569429981080594432031576999272⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P342


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P343
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨239747887016208515225373616735525741987,239747887016208515225373616735525741988⟩,⟨1318613378589146833739554892045391580928,1318613378589146833739554892045391580934⟩,⟨530082578192837027163301066602247415533,530322326079853235678526440218982941278⟩,⟨479495774032417030450747233471051483974,479495774032417030450747233471051483976⟩⟩
def K : DyadicBox := ⟨1247074392541623253249950058958337415986,1248444164889687091060048981840422828530⟩
def obs : Array DyadicBox := #[⟨25900084602653990798170144556427894,26083079396543775525448023637197781⟩,⟨88495426048633623912717906953794566,89015628581072154603013188021592597⟩,⟨220481083543793826935394771157238549,221499843656319357132826888923107699⟩,⟨314631063012335664240672883311676211,315640839352514388536079155210543890⟩,⟨230139068362581380250087917560291212,230559831491153547743379389655504988⟩,⟨83643730270586893295728232991680221,83706864120568733759274605980305578⟩,⟨16574134194095622190035409489660254,16576377315394364082045697820468741⟩,⟨2083730535899474590650612554165369,2084532922312059927218254603802858⟩,⟨180891717052210951294291571453447,181008719938777844496679664422791⟩,⟨10485331347476780901165559773507,10491951204670208230467409745092⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P343
