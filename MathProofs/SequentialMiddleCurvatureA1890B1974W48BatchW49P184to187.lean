import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P184
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨2,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨288099971777135528449422556796239151307,288099971777135528449422556796239151308⟩,⟨544508946658786148769408632344891995969,568709344288065533159160127115776084683⟩,⟨636989037599246653401673273076484763539,637277137571023788930122695633281002694⟩,⟨456603777188993213368086746630161529984,456810291787450469457353181160523430279⟩⟩
def K : DyadicBox := ⟨4272602756548472117174882906534471971790,4281439549107676661706600844704381166164⟩
def mask : ℕ := 1267650600228229401485428742143
def R : DyadicBox := ⟨-156713235284933329871517720590581450,-143586046934444755604811516309015107⟩
def obs : Array DyadicBox := #[⟨-5419334512576940007352062370559433646,-4485839075951578595632451193992763446⟩,⟨-10052024240115861958423405096044058652,-9487266206469649844388389945105909650⟩,⟨-5922124828168506808808573463304383858,-5563600433518430174208485829253885676⟩,⟨-2557684176957581028769591085281443139,-2394191261692012090658574445506080664⟩,⟨-311925671034955868806777821136189796,-299782297899620254799681430799818491⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P184



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P185
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨2,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨299660480177212726623679037858633213934,299660480177212726623679037858633213935⟩,⟨566358307534932053318753381552816774334,591529787869817922355142420732941964309⟩,⟨662549321671817338564954352705438036007,662848982151994551291578031743296669225⟩,⟨513804928643084018832826973067178021925,514037314409091745661787998382902661476⟩⟩
def K : DyadicBox := ⟨4931558843243597111425622102824593984568,4942399868863318764335054050162332835999⟩
def mask : ℕ := 1267650600227851098406449405951
def R : DyadicBox := ⟨-171455955377925569476322134546835757,-157396360612734495216927653149830260⟩
def obs : Array DyadicBox := #[⟨-6290011402881234495796822751131021342,-5347400224395228047412340425327653375⟩,⟨-11152180230908993216541915263882019926,-10597185926495683951564270500300896156⟩,⟨-5967487875076600031152896989104602798,-5520475659162902301917647968079161497⟩,⟨-2749885824368929035193518644402794897,-2552961291128248197043747920720599626⟩,⟨-386066608471456168615183225066368869,-350835061721974827350785383609116046⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P185



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P186
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨3,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨285978451767827257883070143542072081371,285978451767827257883070143542072081372⟩,⟨540499273841193517399002571294516233790,564521463789691007061180463352050288630⟩,⟨632298356858666067179468087371521371911,632584335310433894437351157515063443996⟩,⟨446590812742601512026062384955677097553,446792798637102914790434190647651623614⟩⟩
def K : DyadicBox := ⟨4164157946676635075388303773715164257816,4172673387473024614954616833530207831820⟩
def mask : ℕ := 1267650600228229401494018676735
def R : DyadicBox := ⟨-142536464373163501910000863193076846,-131057630420635095946382633890992257⟩
def obs : Array DyadicBox := #[⟨-5253235804187429092655067691298365965,-4352480687596332240986068968492954703⟩,⟨-9824808797710638059853901761072529091,-9340817512529078540219017582784304550⟩,⟨-5911573064251368337999419143558840367,-5555678305959818488126561697192487865⟩,⟨-2521246554873795264834076141877455930,-2356218876444938992856686221526309963⟩,⟨-301381490817853319785571733055508851,-289387955930944985125198844002676069⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P186



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P187
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨9,by decide⟩,⟨3,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨301782000186520997190031451112800283870,301782000186520997190031451112800283871⟩,⟨570367980352524684689159442603192536513,595717668368192448453122084496667760363⟩,⟨667240002412397924787159538410401427636,667541784412584445784349569861514227923⟩,⟨524795195766010300552448059385240325193,525032552254371227870653598986952328968⟩⟩
def K : DyadicBox := ⟨5066193213414823891415568890866590826648,5077453939485285653923883545968475530834⟩
def mask : ℕ := 1267650600227851098440809144319
def R : DyadicBox := ⟨-161502038471026833107491522436821232,-148306171526965746586642371080590399⟩
def obs : Array DyadicBox := #[⟨-6476370569505833517918361262472011528,-5499651092684277872086545822188089881⟩,⟨-11364523907994976910335687087331552330,-10828306586631951001716557377384718490⟩,⟨-5959109211529296363442005069578045773,-5512257945346907104289898511479913419⟩,⟨-2774052812969829266168288323554870601,-2579968639292022892399937562696670531⟩,⟨-406591853126295171551205854795658812,-355952933730678618959185480961956889⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P187
