import MathProofs.OrderValueStrongAverage.MixedDeficitStrict
import MathProofs.OrderValueStrongAverage.Multi55Cut0
import MathProofs.OrderValueStrongAverage.Multi55Cut1
import MathProofs.OrderValueStrongAverage.Multi55Cut2
import MathProofs.OrderValueStrongAverage.Multi55Cut3
import MathProofs.OrderValueStrongAverage.Multi55Cut4
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def multiP55:Fin 5→Fin 55→ℚ:=![(fun i=>Multi55Cut0.p (Multi55Cut0.rankBlock i)), (fun i=>Multi55Cut1.p (Multi55Cut1.rankBlock i)), (fun i=>Multi55Cut2.p (Multi55Cut2.rankBlock i)), (fun i=>Multi55Cut3.p (Multi55Cut3.rankBlock i)), (fun i=>Multi55Cut4.p (Multi55Cut4.rankBlock i))]
def multiQ55:Fin 5→Fin 55→ℚ:=![Multi55Cut0.q, Multi55Cut1.q, Multi55Cut2.q, Multi55Cut3.q, Multi55Cut4.q]
def multiCert55:List (MixedRow 55 5×ℚ):=[
  (.inl (.inl (.deficit 0)), (45094587548761430975304020123876887/52499545832539176786828917973705600:ℚ)),
  (.inl (.inl (.orderedY 0 1)), (68367340504534993763072474310432943/35062196681017235925489313075296240:ℚ)),
  (.inl (.inl (.deficit 1)), (45094587548761430975304020123876887/52499545832539176786828917973705600:ℚ)),
  (.inl (.inl (.orderedY 1 2)), (858352919228850211581295576624496753/350621966810172359254893130752962400:ℚ)),
  (.inl (.inl (.strong 2)), (45094587548761430975304020123876887/104999091665078353573657835947411200:ℚ)),
  (.inl (.inl (.orderedY 2 3)), (4958566475811391644314872376055329/2043251554837834261392151111614000:ℚ)),
  (.inl (.inl (.deficit 3)), (45094587548761430975304020123876887/52499545832539176786828917973705600:ℚ)),
  (.inl (.inl (.orderedY 3 4)), (11308306849178258603466741308186183/5156205394267240577277840158131800:ℚ)),
  (.inl (.inl (.strong 4)), (45094587548761430975304020123876887/104999091665078353573657835947411200:ℚ)),
  (.inl (.inl (.orderedY 4 5)), (65769538369812313049288603982618971/35062196681017235925489313075296240:ℚ)),
  (.inl (.inl (.orderedX 5 6)), (45094587548761430975304020123876887/52499545832539176786828917973705600:ℚ)),
  (.inl (.inl (.orderedY 5 6)), (6653341690778881951104053346168169757/9817415070684826059137007661082947200:ℚ)),
  (.inl (.inl (.strong 6)), (7448475900921561462178892588367613897/8924922791531660053760916055529952000:ℚ)),
  (.inl (.inl (.orderedX 6 7)), (217603982367881803622790832691456893/4462461395765830026880458027764976000:ℚ)),
  (.inl (.inl (.orderedY 6 7)), (1724467965578057158293732010320921209/1487487131921943342293486009254992000:ℚ)),
  (.inl (.inl (.orderedX 7 8)), (18083231803627693913051930996522287/19921702659668884048573473338236500:ℚ)),
  (.inl (.inl (.strong 8)), (201829549598725281343458781252375377841/359971885925110288835023614239708064000:ℚ)),
  (.inl (.inl (.orderedX 8 9)), (138268690058873210067454381328050681/214268979717327552877990246571254800:ℚ)),
  (.inl (.inl (.strong 9)), (3065037478820270969626365614795326411/4075153425567286288698380538562732800:ℚ)),
  (.inl (.inl (.orderedY 9 10)), (159761797556121400869113296008641/374996755946708405620206556955040:ℚ)),
  (.inl (.inl (.strong 10)), (541377731154369534143923152746206687/1784984558306332010752183211105990400:ℚ)),
  (.inl (.inl (.orderedX 10 11)), (4021968878117407007790092667137507/15937362127735107238858778670589200:ℚ)),
  (.inl (.inl (.deficit 11)), (3227573551097357970197560169155771399/3272471690228275353045669220360982400:ℚ)),
  (.inl (.inl (.orderedX 11 12)), (3653273950138798805321036722185619/29218497234181029937907760896080200:ℚ)),
  (.inl (.inl (.strong 12)), (569815193216228931770791239492505593/1212026551936398278905803414948512000:ℚ)),
  (.inl (.inl (.orderedX 12 13)), (226744393893763364477441896682563/5186715485357579278918537437174000:ℚ)),
  (.inl (.inl (.strong 13)), (44309348301902514443323768926028665577/98174150706848260591370076610829472000:ℚ)),
  (.inl (.inl (.orderedY 13 14)), (134313005800115980771799846918659/18214128145982979701552889909244800:ℚ)),
  (.inl (.inl (.deficit 14)), (602145614039371901347508739532104401/701243933620344718509786261505924800:ℚ)),
  (.inl (.inl (.strong 15)), (5896470860560651406491328/13766383245782844970368075:ℚ)),
  (.inl (.inl (.strong 16)), (51236715321465951687938743/120142981054104828832303200:ℚ)),
  (.inl (.inl (.mean 17)), (99595157747912034390346280907083/37051264568371940076990931503372000:ℚ)),
  (.inl (.inl (.strong 17)), (125653144761630953171486148867329023/296410116546975520615927452026976000:ℚ)),
  (.inl (.inl (.pair 18)), (77810244253884473540113585021592789/1370896789029761782848664465624764000:ℚ)),
  (.inl (.inl (.strong 18)), (10888152363320367782974484738378443/29561116744577073484607320013472000:ℚ)),
  (.inl (.inl (.mean 19)), (337911541986204777096442714527923783/3015972935865475922267061824374480800:ℚ)),
  (.inl (.inl (.strong 19)), (8904724089865631810384002681732823131/24127783486923807378136494594995846400:ℚ)),
  (.inl (.inl (.mean 20)), (7319350736107063031382598445640774911/45239594037982138834005927365617212000:ℚ)),
  (.inl (.inl (.strong 20)), (124568150922728511656016209315104674301/361916752303857110672047418924937696000:ℚ)),
  (.inl (.inl (.deficit 21)), (84383107564128172773628487244981425954077/257263894207434801041902358299061525952000:ℚ)),
  (.inl (.inl (.pair 21)), (7587555697617676770758516443813093116268081/77436432156437875113612609848017519311552000:ℚ)),
  (.inl (.inl (.old 21)), (8419926007003752479358447011866929684308947/77436432156437875113612609848017519311552000:ℚ)),
  (.inl (.inl (.mean 22)), (26640101850594217157812931208463326305297/107670233810397490424934107130168964560000:ℚ)),
  (.inl (.inl (.strong 22)), (32449001350182028646103648817324499595989/107670233810397490424934107130168964560000:ℚ)),
  (.inl (.inl (.mean 23)), (221605071412388960618732345059253231041/143560311747196653899912142840225286080000:ℚ)),
  (.inl (.inl (.old 23)), (2592110659500680361122161122959372640397/9163424154076382163824179330227145920000:ℚ)),
  (.inl (.inl (.mean 24)), (42765501157686640354101792880356026017/820344638555409450856640816229858777600:ℚ)),
  (.inl (.inl (.old 24)), (654667676373424022122242807829071215867/2461033915666228352569922448689576332800:ℚ)),
  (.inl (.inl (.mean 25)), (25017312306286505736186493145835163825081/254306837952176929765558653031256221056000:ℚ)),
  (.inl (.inl (.old 25)), (191186972728357799631480333074087281158959/762920513856530789296675959093768663168000:ℚ)),
  (.inl (.inl (.mean 26)), (518778666698773224044081171825236654207/3685606347132998982109545696105162624000:ℚ)),
  (.inl (.inl (.old 26)), (60136185677476317636208408454660371947919/254306837952176929765558653031256221056000:ℚ)),
  (.inl (.inl (.mean 27)), (90616652268275793038547316553606160455/504266550469273912013757329087619173376:ℚ)),
  (.inl (.inl (.old 27)), (109881238368470030721635187906250240175173/491659886707542064213413395860428694041600:ℚ)),
  (.inl (.inl (.mean 28)), (1236475237952298093284231351604930273694777/5736032011587990749156489618371668097152000:ℚ)),
  (.inl (.inl (.old 28)), (191585922341883690936130313205847274084837/905689264987577486708919413427105489024000:ℚ)),
  (.inl (.inl (.mean 29)), (1248130498972983314662545413369024578457/5019376577957405614235139189630045004800:ℚ)),
  (.inl (.inl (.old 29)), (69918261030330786599115307956417311663/348714583310725021620546512121666284544:ℚ)),
  (.inl (.inl (.mean 30)), (2883471366204028105575491774952496106963833/10324857620858383348481681313069002574873600:ℚ)),
  (.inl (.inl (.old 30)), (5894422606202530692351781369576355159388191/30974572862575150045445043939207007724620800:ℚ)),
  (.inl (.inl (.mean 31)), (15647067982634063363193700908150652481159/50861367590435385953111730606251244211200:ℚ)),
  (.inl (.inl (.old 31)), (3941969860613542530048523476547690930807/21797728967329451122762170259821961804800:ℚ)),
  (.inl (.inl (.mean 32)), (223912628621562534767811381530000890602793/670445300055739178472836448900584582784000:ℚ)),
  (.inl (.inl (.old 32)), (346080486469772452110582978504340100718767/2011335900167217535418509346701753748352000:ℚ)),
  (.inl (.inl (.mean 33)), (165228295271722634270856248723963093860127/460931143788320685200075058619151900664000:ℚ)),
  (.inl (.inl (.old 33)), (453283942707140338416079747599292675346891/2765586862729924111200450351714911403984000:ℚ)),
  (.inl (.inl (.mean 34)), (8888683404325630042917011378863065338137/39508383753284630160006433595927305771200:ℚ)),
  (.inl (.inl (.pair 34)), (345802752289792543573837187724248403106369/1106234745091969644480180140685964561593600:ℚ)),
  (.inl (.inl (.mean 35)), (5342967341809373120371366402760284527487/21088352983779377754251800067542897416000:ℚ)),
  (.inl (.inl (.pair 35)), (25171475334381902443600703242391405072281/84353411935117511017007200270171589664000:ℚ)),
  (.inl (.inl (.mean 36)), (53119444276846971493965333600492409287199/189795176854014399788266200607886076744000:ℚ)),
  (.inl (.inl (.pair 36)), (216477801608311895171160257230222948570897/759180707416057599153064802431544306976000:ℚ)),
  (.inl (.inl (.mean 37)), (3401687894793303589855750510506785305037/11164422167883199987545070623993298632000:ℚ)),
  (.inl (.inl (.pair 37)), (207059301739033516103995407073977066774037/759180707416057599153064802431544306976000:ℚ)),
  (.inl (.inl (.mean 38)), (18592366182952221342197038075405355062408717/56694530685963444279609232210155683781672000:ℚ)),
  (.inl (.inl (.pair 38)), (59215353223917586971414369989997210032441401/226778122743853777118436928840622735126688000:ℚ)),
  (.inl (.inl (.mean 39)), (1133089842777679500673432319895165663086521/3239687467769339673120527554866039073238400:ℚ)),
  (.inl (.inl (.pair 39)), (283709705463016235661191574722385609746153/1133890613719268885592184644203113675633440:ℚ)),
  (.inl (.inl (.mean 40)), (108180903973176487786549263165273630352589/292187309821589033861472641581673686416000:ℚ)),
  (.inl (.inl (.pair 40)), (10253844928538036789153727902052616920977/42730950448216578074602718334078760464000:ℚ)),
  (.inl (.inl (.mean 41)), (357696829239233640993842699128545552861437/918302973724994106421771159256688728736000:ℚ)),
  (.inl (.inl (.pair 41)), (109561578805689573577705140147889168480211227/475680940389546947126477460494964761485248000:ℚ)),
  (.inl (.inl (.mean 42)), (426600936668716638580229323354400206850141/1046438272384295609643413646594831342048000:ℚ)),
  (.inl (.inl (.pair 42)), (17132867739782079864758789327870384595364873/77436432156437875113612609848017519311552000:ℚ)),
  (.inl (.inl (.mean 43)), (1495156912262566482867258002823112092511627/3519837825292630686982391356728069059616000:ℚ)),
  (.inl (.inl (.pair 43)), (1497306941966942198244312387357178111926563/7039675650585261373964782713456138119232000:ℚ)),
  (.inl (.inl (.mean 44)), (49483922423739190198294730805775468928849/112226713270199819005235666446402201900800:ℚ)),
  (.inl (.inl (.pair 44)), (1056343277355638324921039477599377031224479/5162428810429191674240840656534501287436800:ℚ)),
  (.inl (.inl (.mean 45)), (841077612812617950715649196087139851477331/1843724575153282740800300234476607602656000:ℚ)),
  (.inl (.inl (.pair 45)), (726403453688553263199935294007297874656959/3687449150306565481600600468953215205312000:ℚ)),
  (.inl (.inl (.mean 46)), (51039857304688996748330364201566365196999/108454386773722514164723543204506329568000:ℚ)),
  (.inl (.inl (.pair 46)), (41164911313026957011409899921635853987371/216908773547445028329447086409012659136000:ℚ)),
  (.inl (.inl (.mean 47)), (461822868125340559310196161084607520660907/953650642320663486620844948867210828960000:ℚ)),
  (.inl (.inl (.pair 47)), (496363016720591160481585259232008034181/2713088598351816462648207535895336640000:ℚ)),
  (.inl (.inl (.mean 48)), (9676803165608443241559627911240847485447/19462258006544152788180509160555323040000:ℚ)),
  (.inl (.inl (.pair 48)), (411998425661080081141161359453987321791/2334518096256214165534504158793661760000:ℚ)),
  (.inl (.inl (.mean 49)), (548559247518751318101142240886155548883/1076702338103974904249341071301689645600:ℚ)),
  (.inl (.inl (.pair 49)), (34122957952635481525493957911159786613/200316714065855796139412292335198073600:ℚ)),
  (.inl (.inl (.mean 50)), (594767791383353546905461144800574952378903/1141304478390213398504301535579791024336000:ℚ)),
  (.inl (.inl (.pair 50)), (93884029214201040566188320234103924473053/570652239195106699252150767789895512168000:ℚ)),
  (.inl (.inl (.mean 51)), (2400784015362274787431849725837653455363/4511084894822977859700796583319332112000:ℚ)),
  (.inl (.inl (.pair 51)), (8247853462579595180680828297728734683279/51877476290464245386559160708172319288000:ℚ)),
  (.inl (.inl (.mean 52)), (19641910414110591158952284923093283177/36191675230385711067204741892493769600:ℚ)),
  (.inl (.inl (.pair 52)), (2781800089830190399339258924110067903/18095837615192855533602370946246884800:ℚ)),
  (.inl (.inl (.mean 53)), (4762926985545379519246970260754070599/8617065531044216920763033783927088000:ℚ)),
  (.inl (.inl (.pair 53)), (8970681195117298979560037936972048561/60319458717309518445341236487489616000:ℚ)),
  (.inl (.inl (.mean 54)), (7612943022953316323826146833543883/13539721373133449707147303364195200:ℚ)),
  (.inl (.inl (.pair 54)), (106312764749282095936353740776153/738530256716369984026216547137920:ℚ)),
  (.inr 0, (32869003558110284486530427/131008192453675152437175552:ℚ)),
  (.inr 1, (316366431685288261450080615949/1680966117373105880921399507712:ℚ)),
  (.inr 2, (124753651988564823282406728673/516086088667181630107447217280:ℚ)),
  (.inr 3, (26106324327865475345299275227/852663972580560954090564967680:ℚ)),
  (.inr 4, (485050280881730054852646495515/1680966117373105880921399507712:ℚ))]

theorem multiCert55_valid:mixedCertValid multiCert55:=by
  unfold multiCert55
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  apply mixed_valid_cons
  · exact ⟨by unfold mixedValid; first | trivial | (unfold extValid; decide +kernel),by decide +kernel⟩
  exact mixed_valid_nil

theorem multiCert55_eq:∀ k,mixedVector multiP55 multiQ55 multiCert55 k=target (33844052001727038495031/5758487109347072405905600:ℚ) k:=by
  intro k
  rw [←targetFast_eq]
  rcases k with k|⟨k|⟨k|k⟩⟩ <;> fin_cases k <;> decide +kernel

theorem cuts55 {F:ℝ→ℝ}{c:Fin 55→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i:Fin 55,B≤F (c i))(sort:Antitone c):
    ∀ j,(∑ r∈range 55,subsetAvg univ (r+1) (subsetG M))≤
      (∑ i:Fin 55,(multiP55 j i:ℝ)*deficit F B (c i))+
      (∑ i:Fin 55,(multiQ55 j i:ℝ)*surplus F B (c i)):=by
  intro j
  fin_cases j
  · exact Multi55Cut0.cut_bound M hF muB act sort
  · exact Multi55Cut1.cut_bound M hF muB act sort
  · exact Multi55Cut2.cut_bound M hF muB act sort
  · exact Multi55Cut3.cut_bound M hF muB act sort
  · exact Multi55Cut4.cut_bound M hF muB act sort

theorem strong_active_55_sorted {F:ℝ→ℝ}{c:Fin 55→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈(univ:Finset (Fin 55)),(c i:ℝ)≤B)
    (act:∀ i:Fin 55,B≤F (c i))(sorted:Antitone c):
    5724643057345345367410569*M.RB univ≤5758487109347072405905600*M.HB univ:=by
  have H:=mixed_sorted_bound (by decide : 0<55) (33844052001727038495031/5758487109347072405905600:ℚ) multiP55 multiQ55 multiCert55 multiCert55_valid multiCert55_eq M hF muB bounds act sorted (cuts55 M hF muB act sorted)
  norm_num at H
  linarith only [H]

theorem strong_active_55_sorted_strict {F:ℝ→ℝ}{c:Fin 55→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0<B)
    (bounds:∀ i∈(univ:Finset (Fin 55)),(c i:ℝ)≤B)
    (act:∀ i:Fin 55,B≤F (c i))(sorted:Antitone c)
    (strict:∀ t>0,F t<F 0+t):
    5724643057345345367410569*M.RB univ<5758487109347072405905600*M.HB univ:=by
  have witness:∃ a∈multiCert55,0<a.2 ∧ dot (mixedCoeff multiP55 multiQ55 a.1)
    (value B (F B) (F 0) (fun i=>deficit F B (c i)) (fun i=>surplus F B (c i))
      (fun i=>subsetAvg univ (i.val+1) (subsetG M)))<0:=by
    refine ⟨(.inl (.inl (.deficit 0)), (45094587548761430975304020123876887/52499545832539176786828917973705600:ℚ)), ?_,by decide +kernel,?_⟩
    · simp [multiCert55]
    · simpa only [Prod.fst] using mixed_deficit_strict multiP55 multiQ55 M hF muB strict 0 (act 0)
  have H:=mixed_sorted_strict (by decide : 0<55) (33844052001727038495031/5758487109347072405905600:ℚ) multiP55 multiQ55 multiCert55 multiCert55_valid multiCert55_eq M hF muB.le bounds act sorted (cuts55 M hF muB.le act sorted) witness
  norm_num at H
  linarith only [H]

#print axioms strong_active_55_sorted
#print axioms strong_active_55_sorted_strict
end
end StrongAverage
end HeterogeneousSure
end OrderValue
