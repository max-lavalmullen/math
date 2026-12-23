import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P172
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨109985270567215176631738956317885245116,109985270567215176631738956317885245117⟩,⟨604918988119683471474564259748368848138,604918988119683471474564259748368848144⟩,⟨243177433224112755532774832418844276951,243287418494679970709406571375162162199⟩,⟨219970541134430353263477912635770490232,219970541134430353263477912635770490234⟩⟩
def K : DyadicBox := ⟨478462949596523064457537035103793328367,478573503884428550831326073293736734927⟩
def obs : Array DyadicBox := #[⟨6625380709743914716620335881185535303,6631237608618644934413762142103908826⟩,⟨5698718773516629832457585774673682458,5702066669037004502624371079152509512⟩,⟨3811163637390744329176987357649751363,3812074335601930655697809151096540422⟩,⟨1814765087629703130664502252321545121,1815020142220064393494007956837631002⟩,⟨590977727347431954807326176669194075,591122795877977651239800769959446485⟩,⟨129900611692343740943598601733404956,129940774473881716799144168673695733⟩,⟨19222076698094841329805417656267029,19228403073959665323188756635035762⟩,⟨1918473049878029522193971350617133,1919074520745082266234230764115236⟩,⟨129728218601990962888162009921462,129763948612520146646587679454288⟩,⟨5978942191077274243177501758202,5980303582838785827712426898089⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P172


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P173
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨121406738939022978523355776735717138673,121406738939022978523355776735717138674⟩,⟨667737064164626381878456772046444262701,667737064164626381878456772046444262707⟩,⟨268430299794179805515139622362670593605,268551706533118828493662978139406310748⟩,⟨242813477878045957046711553471434277346,242813477878045957046711553471434277348⟩⟩
def K : DyadicBox := ⟨505913919041744948096938184368398930293,506056358856487170779074826056701327910⟩
def obs : Array DyadicBox := #[⟨5362992850853332783253625124321375086,5369213753204750002338412574150788804⟩,⟨4932048712291716242036303643052394064,4935774173492377838238242137545072518⟩,⟨3555964098380514057978049443373001109,3557106304153641239133111967832276742⟩,⟨1794063694134255344457610321156460312,1794235062187079067196555070370517834⟩,⟨609260777979847185946030520267760943,609395298124700412687131431048542323⟩,⟨138150313037660160786397726169977635,138193424528395451830698055121706205⟩,⟨20912145080929982667268518117811662,20919334222224779737553901633570642⟩,⟨2119000495727745752820484221781749,2119695405668703172607915286952598⟩,⟨144519561184071312802233315606621,144560478066332424821820451300383⟩,⟨6684343654752146390785527834381,6685863165321015845380574880901⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P173


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P174
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨109487658944476473686388602300131891752,109487658944476473686388602300131891753⟩,⟨602182124194620605275137312650725404636,602182124194620605275137312650725404642⟩,⟨242077213926237483320605199685591612663,242186701585181959794291588287891744558⟩,⟨218975317888952947372777204600263783504,218975317888952947372777204600263783506⟩⟩
def K : DyadicBox := ⟨477361187363826886893133972675271393441,477470491152343465926841358362396102410⟩
def obs : Array DyadicBox := #[⟨6679497891100580449598096371068227728,6685330235005919720075827242445823529⟩,⟨5730297485435058681246791148083472212,5733626336916916075507099911805927715⟩,⟨3820384915995989642183382875108303476,3821287230226469934053344959827451508⟩,⟨1814620846545290879913130778602930985,1814880633518159239271529339634405878⟩,⟨589851585948064733768084463449773549,589996914382451918410541496021135259⟩,⟨129480691395828389102436474504229760,129520706199355881120050466677024857⟩,⟨19141952048926579568594296862326687,19148241318641220536457315891509681⟩,⟨1909321359550918842805591695165187,1909918977362460959238179236396381⟩,⟨129067141198718114502476440359625,129102660074707345323324108493352⟩,⟨5947749000052726159370022852852,5949103954781124891128861566209⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P174


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P175
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨8,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨121904350561761681468706130753470492037,121904350561761681468706130753470492038⟩,⟨670473928089689248077883719144087706203,670473928089689248077883719144087706209⟩,⟨269530519092055077727309255095923257893,269652423442616839408777961226676728389⟩,⟨243808701123523362937412261506940984074,243808701123523362937412261506940984076⟩⟩
def K : DyadicBox := ⟨507208570134970297900687146724686008333,507352547652044417987931520736175732180⟩
def obs : Array DyadicBox := #[⟨5308095490930174377511196053232756070,5314323029882029468829804526667507174⟩,⟨4897379419159580987034817549083713992,4901118524441386359296223164330522950⟩,⟨3543126679829511373364376738908928994,3544280071406390122280122833109481397⟩,⟨1792134538057572479401366008024827872,1792304120301665893428191616284605472⟩,⟨609718484683565912066516005177454828,609852327583056907011171934833356770⟩,⟨138445252489297482052727708802540357,138488467675706938626839424521797320⟩,⟨20978669223490919369726669135659596,20985896022932266149470639822707461⟩,⟨2127275274163785741082605734184689,2127974475044129228615120988376252⟩,⟨145145446741547191536873062868601,145186606024523541282665091149906⟩,⟨6714573902329528215198708393902,6716100831815925362433739834446⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P175
