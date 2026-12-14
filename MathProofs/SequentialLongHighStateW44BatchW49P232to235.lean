import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P232
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨6,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨150819154597727792247343909209697430491,150819154597727792247343909209697430492⟩,⟨829505350287502857360391500653335867700,829505350287502857360391500653335867706⟩,⟨333461150815576148658877383262641018815,333611969970173876451124727171850716249⟩,⟨301638309195455584494687818419394860982,301638309195455584494687818419394860984⟩⟩
def K : DyadicBox := ⟨599072656647531908284074517079024490410,599332969070441441896853820926301329822⟩
def obs : Array DyadicBox := #[⟨2485615048752444770867826815626166145,2490912148897291299091038507566625763⟩,⟨2911048999670962896436960428725569651,2915098063109732928047313836982091010⟩,⟨2634482817883467784610350249317249872,2636377483309102466095359735137202530⟩,⟨1554223451207255425719712966716225477,1554593351735713629947395058051163390⟩,⟨588478158196345676282687614300980680,588535659788673962227021614234220883⟩,⟨145184398330968297667136493468239576,145227243399905213066634145254872697⟩,⟨23561632333043974483087790741327288,23570763020767518107947033001685781⟩,⟨2518571499211667516193019187620038,2519547687095385288093936033576594⟩,⟨177852382035547913933928489499555,177910756247646667895989614285901⟩,⟨8376621639840785245824908352735,8378697892361425317417470213158⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P232


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P233
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨6,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨162240622969535594138960729627529324047,162240622969535594138960729627529324048⟩,⟨892323426332445767764284012951411282258,892323426332445767764284012951411282264⟩,⟨358714017385643198641242173206467335467,358876258008612734235381133936094864795⟩,⟨324481245939071188277921459255058648094,324481245939071188277921459255058648096⟩⟩
def K : DyadicBox := ⟨646039366380990436581165252021940664507,646364225764559233262408327933829929104⟩
def obs : Array DyadicBox := #[⟨1679924960501008187534958586940878951,1684314876170402833739334903880778188⟩,⟨2221040659793808922906809118092436830,2224914056113075734714697011936684909⟩,⟨2229292201062494878369514148019616494,2231458343528537067909775703873571312⟩,⟨1409201673385530728372905011553430543,1409763034789177851126758350162680102⟩,⟨557865943276682187381533719797654922,557910285966461406817728822879247795⟩,⟨142223534495325553547778453333375520,142261338857095123067547299828282351⟩,⟨23780012320387342921288272117160944,23789509909058984662649023706779707⟩,⟨2611118234040218234065974405806872,2612210591838597087788977007587977⟩,⟨188120116529452153742021780837130,188187343905215311221770454858477⟩,⟨8966013504065981861605599971477,8968397651871902467891866752540⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P233


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P234
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨7,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨150321542974989089301993555191944077126,150321542974989089301993555191944077127⟩,⟨826768486362439991160964553555692424193,826768486362439991160964553555692424199⟩,⟨332360931517700876446707750529388354525,332511253060675865536009744084580298606⟩,⟨300643085949978178603987110383888154252,300643085949978178603987110383888154254⟩⟩
def K : DyadicBox := ⟨597180655642591462978569286381591026821,597438436077651338713386216592430648786⟩
def obs : Array DyadicBox := #[⟨2525288232802711757828230784957478506,2530620183389904650406172846506451851⟩,⟨2942891977812468962054175109504196973,2946944582208988255539706536308610034⟩,⟨2651890766320360198618804738922027362,2653772540783215576426194239560349725⟩,⟨1560049734475801389282884483510719785,1560411704016650833826648055582302044⟩,⟨589572260712360317126140431096356300,589631283385967101710950604885519863⟩,⟨145244644853185620906744600579257338,145287635794037563279557868115638336⟩,⟨23541096167305339547242616589717378,23550203509940645476246122610397775⟩,⟨2513617358728988909825896050364723,2514588456257959146144290564736516⟩,⟨177364135028918060386858834744441,177422152408593034628085109066840⟩,⟨8349910170413616062577241703982,8351974439975536010456499340890⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P234


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P235
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨7,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨162738234592274297084311083645282677412,162738234592274297084311083645282677413⟩,⟨895060290257508633963710960049054725766,895060290257508633963710960049054725772⟩,⟨359814236683518470853411805939719999757,359976974918110745150496117023365282438⟩,⟨325476469184548594168622167290565354824,325476469184548594168622167290565354826⟩⟩
def K : DyadicBox := ⟨648248462805253972601326239113610879862,648576436181023232941077579524734272734⟩
def obs : Array DyadicBox := #[⟨1649424085501699884147547780666767862,1653771082247667607709907776898919526⟩,⟨2192931811777307550212998629039651413,2196793408535320633993064760070175309⟩,⟨2211532215656505422278961645455204931,2213708717535540970458697347830694912⟩,⟨1402460474149681643711037434160989001,1403030448489542923364284299622243827⟩,⟨556318324797454731966591825123827826,556362877813459503623284843402957685⟩,⟨142029611846635813801635057261844583,142067120450954804618200641409934073⟩,⟨23778430926035690467668793434394807,23787935958481853323400181171843962⟩,⟨2614175891242199735170715830558402,2615273196483589050656752107149014⟩,⟨188523066573550965414051821923807,188590708731782725080387596468882⟩,⟨8990564824742952674904508712700,8992963944044210830658546949169⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P235
