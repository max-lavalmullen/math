import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P400
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨0,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨278510728360298906212535154073240930263,278510728360298906212535154073240930264⟩,⟨1531809005981643984168943347402825116446,1531809005981643984168943347402825116452⟩,⟨615787220404620881635915225655935696811,616065731132981180542127760810008937745⟩,⟨557021456720597812425070308146481860526,557021456720597812425070308146481860528⟩⟩
def K : DyadicBox := ⟨1905727196136642356071019159733513355526,1908552559957708446860815785099812177136⟩
def obs : Array DyadicBox := #[⟨1262364929366810741880224820051582,1274712218136096474910251578083322⟩,⟨6399407178454011781617853484678375,6454507987629500739795260791806579⟩,⟨24417540956585637344878410083105752,24598259632425406736192082297240056⟩,⟨58565595035112556576083332879270280,58913132659475512279577908978221697⟩,⟨76772791902143938465832484566290689,77091297289871281092245468419432269⟩,⟨46534158440733089002620302976987049,46641761693743384733499971673831856⟩,⟨12312240115126092771209463341234609,12323528178231686485155115349852597⟩,⟨1634529488055296900354526174889185,1634797355733491938083459582047609⟩,⟨137216995290590536494423271307802,137273471794208468205661394273047⟩,⟨8410257216128046133016096317324,8416949829200680900565722573221⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P400


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P401
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨0,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨279552353390040173867399202114858936524,279552353390040173867399202114858936525⟩,⟨1537537943645220956270695611631724150882,1537537943645220956270695611631724150888⟩,⟨618090253345378824420819635875953108654,618369805698768864594687035078067967594⟩,⟨559104706780080347734798404229717873048,559104706780080347734798404229717873050⟩⟩
def K : DyadicBox := ⟨1929255535069325204946327568419470814320,1932137231718644319576553226631091616655⟩
def obs : Array DyadicBox := #[⟨1155020191138982167674836503018119,1166406476451364108981422887542273⟩,⟨5912360648835884077261534778011074,5963720592181019057681375625033008⟩,⟨22791256085623917746127539228746850,22961722008854778685818281371708429⟩,⟨55371777460785585297029838530104158,55704850088868954473500034773839877⟩,⟨73777243011484162614627455506414869,74089026563717779794022914112399018⟩,⟨45493714770680383748541188479485269,45601584997462125968560658673119669⟩,⟨12188353553772971861553034210015237,12199928718876230109894070766736160⟩,⟨1625309359976456262362657568336386,1625592547541541360933335958925612⟩,⟨136232630992105018647585113290040,136286956791969897286277482671731⟩,⟨8337883818797553487822976131060,8344498455400433462913937360416⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P401


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P402
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨1,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨277481310703617949238955786560761939425,277481310703617949238955786560761939426⟩,⟨1526147208869898720814256826084190666837,1526147208869898720814256826084190666843⟩,⟨613511177965699285767331244085844648068,613788659276402903716570199872405410011⟩,⟨554962621407235898477911573121523878850,554962621407235898477911573121523878852⟩⟩
def K : DyadicBox := ⟨1882841261850782107883859379141030413117,1885612083659689581996060579112588013311⟩
def obs : Array DyadicBox := #[⟨1377722089941198345955072776887061,1391093153753472129107711050694769⟩,⟨6917249461774012077244058942233981,6976286696603085058729144049640411⟩,⟨26126244576271993536395896560580302,26317592307823017269026897079458690⟩,⟨61868431876983902850728282717292961,62230629924151404193889801131859313⟩,⟨79806166284165634270902366668036035,80131210502728571066404752365096222⟩,⟨47564344812600996763617386934978450,47671614843390432329758705338849934⟩,⟨12433534421959910723275904481133922,12444538414690425809696584540821789⟩,⟨1643745905572035773675888796315730,1643998724456615036265533164769687⟩,⟨138208330480490171717555269182927,138266932086656042244660278022302⟩,⟨8481698092047957476451396453327,8488463705833386355202578106408⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P402


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P403
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨20,by decide⟩,⟨1,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨280581771046721130840978569627337927362,280581771046721130840978569627337927363⟩,⟨1543199740756966219625382132950358600491,1543199740756966219625382132950358600497⟩,⟨620366295784300420289403617446044157397,620646877555347141420244596015671495328⟩,⟨561163542093442261681957139254675854724,561163542093442261681957139254675854726⟩⟩
def K : DyadicBox := ⟨1952881401104120741412745524801075187978,1955819925948288953182237506604057496287⟩
def obs : Array DyadicBox := #[⟨1057500470824504457838411411542465,1068006115903837449297530961507295⟩,⟨5465167122095091783278511573067252,5513056861565618487447580090668476⟩,⟨21280342480130415403820401206866372,21441156204808333196072781472371806⟩,⟨52357427850808586398490683523747397,52676575341465993629107181426582150⟩,⟨70890107779682060693487892423837438,71195155547934273639421506334059444⟩,⟨44467931682656453809582002779334666,44575995170300908305783787248692783⟩,⟨12064738048987919756055167885436573,12076596426320817523357391478134973⟩,⟨1616293409436833498706524112177471,1616593931012484179742330395391976⟩,⟨135278609012575622386579740424652,135330810701013607239081585000776⟩,⟨8266347964542058069602084529266,8272881588639845810914750840001⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P403
