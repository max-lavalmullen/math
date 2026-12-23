import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P148
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨4,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨97755953036953670414929540471479903611,97755953036953670414929540471479903612⟩,⟨537657741703245187282112472593139469860,537657741703245187282112472593139469866⟩,⟨216138412164704565287409213982442066883,216236168117741518957824143522913546790⟩,⟨195511906073907340829859080942959807222,195511906073907340829859080942959807224⟩⟩
def K : DyadicBox := ⟨453479716633776069249518705851525646379,453562490259958604788422855224562202718⟩
def obs : Array DyadicBox := #[⟨7883563745257746930965446762389673298,7888642885835688371614838670100020970⟩,⟨6402683112987029335707204353935450925,6405512057650266397540787637744818999⟩,⟨3983999697588815507033641621677455792,3984777975065641964325562511154188361⟩,⟨1785796611441422152333111634007406626,1786146779677984613754182943497368089⟩,⟨556000413153975631161709632071191665,556147774391791070567076615759662327⟩,⟨118329736458648452181165463800496961,118365990176190733536589736614537419⟩,⟨17125352665693737354685235384883183,17130792929546987292041724801383227⟩,⟨1685656270235536682184424338476902,1686168099257761080776158536438796⟩,⟨113165908628663376844058050328961,113196742551234356043577745907421⟩,⟨5203242737160697468797144945375,5204453566005354359661615572038⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P148


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P149
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨4,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨106413467115609407663095223987581023261,106413467115609407663095223987581023262⟩,⟨585274069135851742147023731931695627935,585274069135851742147023731931695627941⟩,⟨235280175792612400343103540236541642430,235386589259728009750766635460529223456⟩,⟨212826934231218815326190447975162046522,212826934231218815326190447975162046524⟩⟩
def K : DyadicBox := ⟨470719739301237331545170219200592834887,470821554031478779189616735780146511179⟩
def obs : Array DyadicBox := #[⟨7009823207923000135095807128161522357,7015489320542141649025815831019146611⟩,⟨5920687112158243396309122279994312781,5923894043281639567085881879606239967⟩,⟨3873449760132290214352660332756149119,3874306211171109414975265722603238529⟩,⟨1811775568116380889377468177208150072,1812063007350007457934905723890407812⟩,⟨582312990950605355414331687532449265,582459593490022961435334977352276606⟩,⟨126784342820501820819312306114966301,126823417834457194726553356097211926⟩,⟨18636344576654449852873309035854028,18642406271948067026437674465276296⟩,⟨1852118238240316213005515989959866,1852692446774819512879918274980490⟩,⟨124956452508546180194737507454651,124990691169267183707066184103499⟩,⟨5754285015425481052438360711333,5755600874210466512281849088415⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P149


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P150
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨5,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨97005438323504007927078915216435232782,97005438323504007927078915216435232783⟩,⟨533529910779272043598934033690393780301,533529910779272043598934033690393780307⟩,⟨214479024133267361526771481543538299680,214576029571590865534698560458754734917⟩,⟨194010876647008015854157830432870465564,194010876647008015854157830432870465566⟩⟩
def K : DyadicBox := ⟨452082644912862327911521204758034761969,452163901219870268426169908861171654388⟩
def obs : Array DyadicBox := #[⟨7953952609217026487027030752007123978,7958973827215968833085029300588484190⟩,⟨6439923768562675202502618356486907716,6442717914868071908827387279395082161⟩,⟨3990689477474192483112750577470796811,3991463394593328699934185888480717161⟩,⟨1782311754703054764395569916100707714,1782666275972281486914420207771988066⟩,⟨553389442834231278908954774623224642,553536687280676456038799664702183956⟩,⟨117543135113345368209188733190654343,117579135753906840965523121768757824⟩,⟨16989103778624420410024549173111143,16994491745778540526422115495407886⟩,⟨1670908964441198516627367327381683,1671415623773212756245450867820688⟩,⟨112131264876650454072694214729491,112161816068470661074391408412931⟩,⟨5155100798721398315343718787698,5156302798701246213060777357336⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P150


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P151
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨5,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨107163981829059070150945849242625694090,107163981829059070150945849242625694091⟩,⟨589401900059824885830202170834441317495,589401900059824885830202170834441317501⟩,⟨236939563824049604103741272675445409632,237046727805878663173892218524688035330⟩,⟨214327963658118140301891698485251388180,214327963658118140301891698485251388182⟩⟩
def K : DyadicBox := ⟨472315179643087907520704626664776862892,472418785729721654373683811237645419163⟩
def obs : Array DyadicBox := #[⟨6929890663447451765002513097457684716,6935599610475335929652684527928994604⟩,⟨5874994542740686778328286446615765389,5878231898823319479316652234538837545⟩,⟨3861126034883477837829375090510579878,3861992819420746778406633659007718419⟩,⟨1812780503468746668604309294604873949,1813061445478487655144728530009837765⟩,⟨584244699151585853550294125674272608,584391042257459719705473382910400605⟩,⟨127458514716267819221933543595300514,127497822954658190968793798755801388⟩,⟨18761421977759172969100972567399105,18767538948666366418864132976863013⟩,⟨1866185987515596256740438103750717,1866765848756873858557345452560227⟩,⟨125964114013004499042424022552856,125998661476212699021261484762176⟩,⟨5801633219600754758455616540566,5802958521087506875934909907030⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P151
