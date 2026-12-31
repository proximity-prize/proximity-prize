import ProximityPrize.SubmissionLower.JetEdgeCover4
import ProximityPrize.SubmissionLower.CoverPack
import ProximityPrize.SubmissionLower.JetDispatch
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.EuclideanDomain
import ProximityPrize.SubmissionLower.QuadLift
import ProximityPrize.SubmissionLower.BevelSieve
import ProximityPrize.SubmissionLower.TwinJetCase
import Mathlib.Tactic.FinCases
import ProximityPrize.SubmissionLower.JetEdgeBand
import ProximityPrize.SubmissionLower.MixedPlain
import ProximityPrize.SubmissionLower.SingleDispatch
import ProximityPrize.SubmissionLower.TwinJetWitnessDispatch
import ProximityPrize.SubmissionLower.PeakRemainder7114
import ProximityPrize.SubmissionLower.JetEdgeCover1
import ProximityPrize.SubmissionLower.JetEdgeCover7
import ProximityPrize.SubmissionLower.RootSeven
import ProximityPrize.SubmissionLower.Ceiling67
import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.TwinJetAffected
import ProximityPrize.SubmissionLower.TwinJetQuad
import ProximityPrize.SubmissionLower.EntrySeedGrid
import ProximityPrize.SubmissionLower.Square8D15
import ProximityPrize.SubmissionLower.SquareOrdinaryAll
import ProximityPrize.SubmissionLower.SquareCompact
import ProximityPrize.SubmissionLower.SquareTicket
import ProximityPrize.SubmissionLower.Arc119
import ProximityPrize.SubmissionLower.JetVanish
import ProximityPrize.SubmissionLower.QuinticSupply
import ProximityPrize.SubmissionLower.Last7101
import ProximityPrize.SubmissionLower.AtlasMinimum
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel EdgeSheets
private theorem n16z:MixedCovered ⟨8,7,3,0,0,0⟩ 6 1048568 1644413:=
 mixedScanned (xs:=edgeList e97 106203 1048568 [⟨1335158,560208,10635,3391762325270331324003⟩] ++ edgeList e51 81932 1335159 [⟨1423915,563391,10379,3419416793023670991116⟩,⟨1494054,564857,10076,3477878739727544132124⟩,⟨1553231,568327,10090,3528764485207180139686⟩] ++ edgeList e52 85097 1553232 [⟨1596936,573878,10424,3836581572639390538382⟩,⟨1644412,573592,10101,3879905952934037544939⟩]) Kq
private theorem n16A:MixedCovered ⟨8,7,3,0,0,0⟩ 6 1644413 1915421:=
 mixedScanned (xs:=edgeList e52 85097 1644413 [⟨1692535,576474,10117,3925417150077507907989⟩,⟨1735898,579085,10132,3966796189538712920096⟩,⟨1775410,578142,9820,4003581045044078310493⟩] ++ edgeList e98 88262 1775411 [⟨1818765,583532,10107,4344647246690322969418⟩,⟨1867576,586525,10128,4395494173872087866058⟩,⟨1915420,589474,10149,4445800936378481660152⟩]) Kq
private theorem n16B:MixedCovered ⟨8,7,3,0,0,0⟩ 6 1915421 2245549:=
 mixedScanned (xs:=edgeList e54 91427 1915421 [⟨1959857,591148,10073,4816649005015664126574⟩,⟨2010483,594309,10099,4874082383686955664312⟩] ++ edgeList e55 94592 2010484 [⟨2064525,600696,10380,5283828298189613933931⟩,⟨2118110,604192,10411,5351744669933621538859⟩] ++ edgeList e99 97757 2118111 [⟨2178368,606151,10286,5797097494075174436966⟩,⟨2245548,610580,10329,5888695356823956288239⟩]) Kq
private theorem n16C:MixedCovered ⟨8,7,3,0,0,0⟩ 6 2245549 2674576:=
 mixedScanned (xs:=edgeList e56 100922 2245549 [⟨2315246,618233,10602,6385658490903529121553⟩] ++ edgeList e58 107253 2315247 [⟨2400175,623805,10640,7367549755827264107375⟩,⟨2494500,630574,10720,7532604055681011339347⟩,⟨2601419,631524,10351,7712802828713882209020⟩,⟨2674575,636717,10413,7841165422670395070403⟩]) Kq
theorem n16y:MixedCovered ⟨8,7,3,0,0,0⟩ 6 1048568 2674576:=
 (MixedCovered.join n16z (MixedCovered.join n16A (MixedCovered.join n16B n16C)))
private theorem n19w:WitnessCovered ⟨8,7,3,2,0,0⟩ 7 1048568 1629479:=
 witnessScanned (xs:=edgeList e100 105585 1048568 [⟨1365191,558136,10147,3224793679908973222558⟩,⟨1436500,561188,10026,3280513399794173184086⟩,⟨1497354,562195,9747,3327323196279728966565⟩] ++ edgeList e1 70903 1497355 [⟨1546994,565016,9759,3312095773332103960013⟩,⟨1586742,567293,9770,3343605193989773199056⟩] ++ edgeList e2 73616 1586743 [⟨1629478,569700,9777,3628459150026312772047⟩]) Kq
private theorem n19x:WitnessCovered ⟨8,7,3,2,0,0⟩ 7 1629479 1893522:=
 witnessScanned (xs:=edgeList e2 73616 1629479 [⟨1676165,572406,9792,3668720003987734928993⟩,⟨1721403,575039,9807,3708043185767594624634⟩,⟨1760459,577319,9820,3742255348967191473743⟩] ++ edgeList e3 76330 1760460 [⟨1800141,579204,9791,4051585983212570843178⟩,⟨1847132,581976,9809,4096109444098552616367⟩,⟨1893521,584735,9828,4140454347898198692181⟩]) Kq
private theorem n19y:WitnessCovered ⟨8,7,3,2,0,0⟩ 7 1893522 2233966:=
 witnessScanned (xs:=edgeList e3 76330 1893522 [⟨1940562,587540,9847,4185823968934844912997⟩] ++ edgeList e4 79043 1940563 [⟨1990980,589673,9790,4535406481971072730685⟩,⟨2047060,593058,9816,4593842645436312004759⟩] ++ edgeList e5 81756 2047061 [⟨2105921,599654,10094,4980380402078312215919⟩,⟨2165539,598899,9761,5046834269908270600916⟩] ++ edgeList e6 84470 2165540 [⟨2233965,606034,10026,5472840198977666219280⟩]) Kq
private theorem n19z:WitnessCovered ⟨8,7,3,2,0,0⟩ 7 2233966 2674576:=
 witnessScanned (xs:=edgeList e7 87183 2233966 [⟨2307021,613693,10295,5931956023769313692018⟩,⟨2392075,613913,9952,6043565897048366560122⟩,⟨2483811,619900,10013,6168418706151479600981⟩] ++ edgeList e9 89897 2483812 [⟨2591115,624077,9888,6719511035579808856171⟩,⟨2674575,629637,9949,6842794844092500512061⟩]) Kq
theorem n19v:WitnessCovered ⟨8,7,3,2,0,0⟩ 7 1048568 2674576:=
 (WitnessCovered.join n19w (WitnessCovered.join n19x (WitnessCovered.join n19y n19z)))
private theorem n18N:WitnessCovered ⟨8,7,3,2,0,0⟩ 0 1048568 1597872:=
 witnessScanned (xs:=edgeList e1 70903 1048568 [⟨1298496,555894,10353,3118435718951826248748⟩,⟨1382794,558441,10060,3182354652628729661507⟩,⟨1439528,559201,9767,3226055304320324086604⟩] ++ edgeList e2 73616 1439529 [⟨1499217,565322,10096,3513646489624784493576⟩,⟨1552597,568488,10112,3560095272072488854146⟩,⟨1597871,571176,10125,3599850640195762018827⟩]) Kq
private theorem n18O:WitnessCovered ⟨8,7,3,2,0,0⟩ 0 1597872 1915593:=
 witnessScanned (xs:=edgeList e2 73616 1597872 [⟨1647447,571085,9819,3641257329297972810598⟩] ++ edgeList e3 76330 1647448 [⟨1699582,576982,10128,3952970096498403196349⟩,⟨1749199,579981,10146,4000678167120942485569⟩,⟨1800169,579589,9828,4048129865465998996397⟩] ++ edgeList e4 79043 1800170 [⟨1856197,585793,10120,4391008818146294420818⟩,⟨1915592,589451,10146,4453457579825138186535⟩]) Kq
private theorem n18P:WitnessCovered ⟨8,7,3,2,0,0⟩ 0 1915593 2378446:=
 witnessScanned (xs:=edgeList e4 79043 1915593 [⟨1972709,588998,9819,4512057160580030090585⟩] ++ edgeList e5 81756 1972710 [⟨2039941,595977,10099,4898908207543682793872⟩] ++ edgeList e6 84470 2039942 [⟨2112880,603572,10385,5317792552130821013186⟩,⟨2189064,603672,10039,5410239143692866837540⟩] ++ edgeList e101 87183 2189065 [⟨2279902,612453,10320,5886467731826445127956⟩] ++ edgeList e7 87183 2279903 [⟨2378445,613574,9983,6016934500297747806998⟩]) Kq
private theorem n18Q:WitnessCovered ⟨8,7,3,2,0,0⟩ 0 2378446 2674576:=
 witnessScanned (xs:=edgeList e7 87183 2378446 [⟨2480240,620238,10051,6155216792665171226612⟩] ++ edgeList e9 89897 2480241 [⟨2601699,625377,9936,6725065919554573311018⟩,⟨2674575,630262,9990,6832836149444284996329⟩]) Kq
theorem n18M:WitnessCovered ⟨8,7,3,2,0,0⟩ 0 1048568 2674576:=
 (WitnessCovered.join n18N (WitnessCovered.join n18O (WitnessCovered.join n18P n18Q)))
private theorem n17Q:WitnessCovered ⟨18,7,3,2,0,0⟩ 6 2359278 2895909:=
 witnessScanned (xs:=edgeList e102 111936 2359278 [⟨2461416,602391,8858,4508035237433532803107⟩] ++ edgeList e62 76663 2461417 [⟨2536417,605378,8807,4797225821193927216491⟩,⟨2630905,610526,8839,4888524014919898307462⟩,⟨2703089,610374,8597,4957076731057723701693⟩,⟨2788704,614979,8627,5039562358735743490691⟩] ++ edgeList e64 78750 2788705 [⟨2895908,623137,8807,5442812849841074552416⟩]) Kq
private theorem n17R:WitnessCovered ⟨18,7,3,2,0,0⟩ 6 2895909 3825828:=
 witnessScanned (xs:=edgeList e64 78750 2895909 [⟨3013746,625096,8582,5562406905220446219769⟩] ++ edgeList e66 80838 3013747 [⟨3163332,630803,8499,6042203359037637821831⟩,⟨3309482,633893,8293,6202715789364534833915⟩] ++ edgeList e67 82925 3309483 [⟨3470995,645036,8477,6744430517781580010112⟩,⟨3647012,649469,8287,6951397333508747691233⟩,⟨3825827,649963,7927,7158379099943750847358⟩]) Kq
private theorem n17S:WitnessCovered ⟨18,7,3,2,0,0⟩ 6 3825828 4346889:=
 witnessScanned (xs:=edgeList e69 87100 3825828 [⟨3916059,649975,7747,8083650449524485172775⟩] ++ edgeList e103 85013 3916060 [⟨4006827,649964,7573,7782410213480561010187⟩] ++ edgeList e69 87100 4006828 [⟨4084308,649966,7431,8312217474281987461517⟩] ++ edgeList e71 89187 4084309 [⟨4177638,649971,7267,8891942198565226564671⟩,⟨4260759,649977,7127,9009142146331117197406⟩] ++ edgeList e70 89187 4260760 [⟨4346888,649971,6987,9126412594934824650921⟩]) Kq
private theorem n17T:WitnessCovered ⟨18,7,3,2,0,0⟩ 6 4346889 4457626:=
 witnessScanned (xs:=edgeList e72 91274 4346889 [⟨4457625,649966,6815,9754084649834650419684⟩]) Kq
theorem n17P:WitnessCovered ⟨18,7,3,2,0,0⟩ 6 2359278 4457626:=
 (WitnessCovered.join n17Q (WitnessCovered.join n17R (WitnessCovered.join n17S n17T)))
private theorem n17V:WitnessCovered ⟨18,7,3,2,0,0⟩ 7 2359278 3012364:=
 witnessScanned (xs:=edgeList e104 119014 2359278 [⟨2528916,605961,8873,4662566910515467227649⟩] ++ edgeList e62 76663 2528917 [⟨2618917,609812,8831,4877371660289131987298⟩,⟨2689864,613680,8854,4946768461375784265303⟩,⟨2774160,614133,8618,5025982298972197540192⟩] ++ edgeList e64 78750 2774161 [⟨2891538,622822,8801,5438788110380448537033⟩,⟨3012363,624944,8577,5561575330531882175949⟩]) Kq
private theorem n17W:WitnessCovered ⟨18,7,3,2,0,0⟩ 7 3012364 4066238:=
 witnessScanned (xs:=edgeList e66 80838 3012364 [⟨3157791,630413,8492,6036731246447911331035⟩,⟨3300970,633384,8287,6194006686384649388165⟩] ++ edgeList e67 82925 3300971 [⟨3466810,644718,8471,6740155479117450127564⟩,⟨3639959,648997,8280,6943657904718920278265⟩] ++ edgeList e105 85013 3639960 [⟨3841387,656825,8210,7580472524236154895411⟩] ++ edgeList e69 87100 3841388 [⟨4066237,659569,7880,8284863552497912218504⟩]) Kq
private theorem n17X:WitnessCovered ⟨18,7,3,2,0,0⟩ 7 4066238 4457626:=
 witnessScanned (xs:=edgeList e71 89187 4066238 [⟨4335316,670380,7836,9108999801600162860011⟩] ++ edgeList e72 91274 4335317 [⟨4457625,672523,7708,9763910077836517275402⟩]) Kq
theorem n17U:WitnessCovered ⟨18,7,3,2,0,0⟩ 7 2359278 4457626:=
 (WitnessCovered.join n17V (WitnessCovered.join n17W n17X))
private theorem n19Q:SingleCovered ⟨14,7,3,0,0,0⟩ 5 2280000 2815423:=
 singleScanned (xs:=edgeList e106 89241 2280000 [⟨2331571,606784,9671,5558017342586792376817⟩] ++ edgeList e107 97334 2331572 [⟨2402264,613928,9912,6054868492326230947406⟩] ++ edgeList e108 100612 2402265 [⟨2478931,621604,10153,6594274634119457441906⟩] ++ edgeList e109 103889 2478932 [⟨2571562,624750,10008,7188825412494114437212⟩] ++ edgeList e110 105742 2571563 [⟨2682275,633536,10176,7643406128012088158881⟩,⟨2815422,636208,9869,7861501605381853679376⟩]) Kq
private theorem n19R:SingleCovered ⟨14,7,3,0,0,0⟩ 5 2815423 3744406:=
 singleScanned (xs:=edgeList e110 105742 2815423 [⟨2963610,639634,9586,8105594251070977070987⟩,⟨3126104,643780,9328,8373949989230713774116⟩,⟨3308255,655549,9447,8684527703635320728933⟩,⟨3499070,654267,8874,8990902787445576554292⟩,⟨3698404,659968,8673,9321066110819671503141⟩] ++ edgeList e111 105742 3698405 [⟨3744405,598725,5687,9371787539710851487344⟩]) Kq
theorem n19P:SingleCovered ⟨14,7,3,0,0,0⟩ 5 2280000 3744406:=
 (SingleCovered.join n19Q n19R)
private theorem n19N:SingleCovered ⟨14,7,3,0,0,0⟩ 4 2280000 2853603:=
 singleScanned (xs:=edgeList e112 89241 2280000 [⟨2334142,607017,9678,5560167115165929156785⟩] ++ edgeList e113 97334 2334143 [⟨2407658,614366,9922,6060771259343746066552⟩] ++ edgeList e114 100612 2407659 [⟨2492253,622590,10169,6612496343207255203059⟩] ++ edgeList e115 103889 2492254 [⟨2590418,626104,10028,7216837500895438565304⟩] ++ edgeList e116 105742 2590419 [⟨2712669,635704,10204,7693142372164171937258⟩,⟨2853602,638875,9903,7924007973096127969279⟩]) Kq
private theorem n19O:SingleCovered ⟨14,7,3,0,0,0⟩ 4 2853603 3744406:=
 singleScanned (xs:=edgeList e116 105742 2853603 [⟨3009814,642787,9625,8181242441826131715888⟩,⟨3186366,647767,9374,8473037275984268007503⟩,⟨3366949,652745,9138,8771710464246208662520⟩,⟨3567472,658746,8927,9104214503812956331406⟩,⟨3744405,663013,8711,9396658636363624510319⟩]) Kq
theorem n19M:SingleCovered ⟨14,7,3,0,0,0⟩ 4 2280000 3744406:=
 (SingleCovered.join n19N n19O)
private theorem n2ad:SingleCovered ⟨15,7,3,0,0,0⟩ 1 2320000 3157086:=
 singleScanned (xs:=edgeList e117 98450 2320000 [⟨2412696,615735,10001,6208349818681913733581⟩] ++ edgeList e118 102036 2412697 [⟨2521379,625748,10273,6849016730861378802674⟩] ++ edgeList e119 105623 2521380 [⟨2656815,631870,10162,7576185187702472711150⟩] ++ edgeList e120 105742 2656816 [⟨2803513,635564,9870,7835217660822046358221⟩,⟨2974728,640502,9602,8118083941306868897900⟩,⟨3157085,645886,9355,8419717767597310273245⟩]) Kq
private theorem n2ae:SingleCovered ⟨15,7,3,0,0,0⟩ 1 3157086 3922711:=
 singleScanned (xs:=edgeList e120 105742 3157086 [⟨3362718,652470,9135,8760631227858389112794⟩,⟨3568969,658840,8928,9102847824341995032298⟩,⟨3790057,665888,8741,9470773324742699043583⟩,⟨3922710,667139,8505,9687518507189817451893⟩]) Kq
theorem n2ac:SingleCovered ⟨15,7,3,0,0,0⟩ 1 2320000 3922711:=
 (SingleCovered.join n2ad n2ae)
private theorem n2bh:SingleCovered ⟨17,7,3,0,0,0⟩ 7 2480000 3484260:=
 singleScanned (xs:=edgeList e121 126152 2480000 [⟨2592342,619921,9603,6414888281741012362940⟩] ++ edgeList e122 102112 2592343 [⟨2716622,631434,9914,7171764737994223006670⟩] ++ edgeList e123 105742 2716623 [⟨2879806,638966,9820,7984583950854899206446⟩,⟨3058691,644343,9563,8280334251253338760115⟩,⟨3262272,650995,9333,8618440403728599955385⟩,⟨3484259,658557,9128,8988673960002788384520⟩]) Kq
private theorem n2bi:SingleCovered ⟨17,7,3,0,0,0⟩ 7 3484260 4279321:=
 singleScanned (xs:=edgeList e123 105742 3484260 [⟨3705810,659042,8612,9347198318544508878675⟩,⟨3946436,667015,8449,9747750338276532662575⟩,⟨4196099,675302,8300,10165242857295604649446⟩,⟨4279320,673257,8056,10296860632302219710446⟩]) Kq
theorem n2bg:SingleCovered ⟨17,7,3,0,0,0⟩ 7 2480000 4279321:=
 (SingleCovered.join n2bh n2bi)
private theorem n2a5:SingleCovered ⟨17,7,3,0,0,0⟩ 3 2480000 3578935:=
 singleScanned (xs:=edgeList e124 93063 2480000 [⟨2613073,622097,9674,6442870117566289513100⟩] ++ edgeList e125 105742 2613074 [⟨2759732,637640,10156,7780814969937361188911⟩,⟨2948243,643928,9891,8093304736662348198299⟩,⟨3141291,650186,9642,8413670556471493479778⟩,⟨3351805,650746,9074,8752783965731197177717⟩,⟨3578934,658382,8881,9130398189526852888245⟩]) Kq
private theorem n2a6:SingleCovered ⟨17,7,3,0,0,0⟩ 3 3578935 4279321:=
 singleScanned (xs:=edgeList e125 105742 3578935 [⟨3819560,666596,8707,9532083400517253188508⟩,⟨4078175,675687,8554,9966560034444105127218⟩,⟨4279320,673815,8079,10287696484337867253878⟩]) Kq
theorem n2a4:SingleCovered ⟨17,7,3,0,0,0⟩ 3 2480000 4279321:=
 (SingleCovered.join n2a5 n2a6)
private theorem n15x:MixedCovered ⟨18,7,3,0,0,0⟩ 0 2359278 4093820:=
 mixedScanned (xs:=edgeList e96 100702 2359278 [⟨2724124,636621,10221,6981696903617666726507⟩] ++ edgeList e49 105742 2724125 [⟨2996468,646995,9914,8173350432390386754637⟩,⟨3258260,651267,9359,8598474594551587956490⟩,⟨3526630,661728,9178,9049295825574861384449⟩,⟨3801631,665461,8695,9497266123424198249102⟩,⟨4093819,676623,8562,9990071682328058752893⟩]) Kq
private theorem n15y:MixedCovered ⟨18,7,3,0,0,0⟩ 0 4093820 4457626:=
 mixedScanned (xs:=edgeList e49 105742 4093820 [⟨4389411,680445,8145,10472842221782346487951⟩,⟨4457625,677322,7898,10578494483263532921524⟩]) Kq
theorem n15w:MixedCovered ⟨18,7,3,0,0,0⟩ 0 2359278 4457626:=
 (MixedCovered.join n15x n15y)
end Aster71.Step14
end
section
set_option linter.all false
set_option maxRecDepth 32000
set_option maxHeartbeats 36000000
namespace Aster71.Step14
open Bevel
private def sc0:Sheet:=Aster71.Step14.CoverPack.sh 0x111dd242209911e8b947c39f083614d710660585eea8478b1ae0a4fba551317011bce97c204da1e30c6c8359cc32e4e6b856d40554a7820883808f590e00ccb80f576210121601b4e1a58174503320e5c01977063fd9d0014020c7ac61000990000000003cc340614000045901006fcc3726e1569145dcaa26aa4d4a5800000138f0d38f0d38f0c9eb10
private def sc1:Sheet:=Aster71.Step14.CoverPack.sh 0x10f4eda2204ea1e41bcd0396c2358fe50c651c05dfc2b28b0170a350be812eb3118d0b58200341dda80ec3521032474188560a85424bf4086fb08d237d20cad60f113d4811eac1ac03d80170c0320141c01935061ba418013c20c32425800958000000003cbed1c080000450ae806c4731e7d29c77e999f0acf9cccaa10000013626136261362609eb10
private def sc2:Sheet:=Aster71.Step14.CoverPack.sh 0x1fbbe7173cba33ad4c176706266cadf344cf29cc7fee7797c3696e80df92b66f29c99a544ed764bdbd2e88e58088fbd8e8ff368f5f8d3d1c5f31b7148343200c30b21ee4572ec55eb80189614896e3f280fe6d1084d8821a7481cf907dc2afd43331fbe843c485be4946066980a8f105c092ca13f9f0a00c12826d301500de504cef11200cbf099de22400aae133bc44800004000000005d2ca7febbbb28201e0521da3ef236fe2e35ab72187cdfce6e00000246fba46fba46fb92d838
private def sc3:Sheet:=Aster71.Step14.CoverPack.sh 0x10fea04f209911e444e9c39ee23571708c65fc45d722310b1938a1911641312a113cca38204301d010da435840300be3b8569c04e60506087bc07e76a980cbaa0cca379411f1c155b711016f882611d23018d8048eee84012b809150c18006f4000000003c8e17c74000045901006a22c049fd546c4ced0b66aa4d4a5800000138f0d38f0d38f0c9eb10
private def sc4:Sheet:=Aster71.Step14.CoverPack.sh 0x1110b330207fa1e7440e639c3435ebe3c065b605ea34180b1238a4815fb1308211aff810203461e1b6e343573032c27ee8569085514fc1087cf08f0808c0cc1a0f4fea04120801b42ff9817330330f0af01964063dcdae013f40c76b7100098c000000003cc300e0c000045629c06ebb94ff5b6b2cacea8f06aa4d4a5800000137fcd37fcd37fcc9eb10
private def sc5:Sheet:=Aster71.Step14.CoverPack.sh 0x10b0aa051fc571dc9c1f63878834bfdfac636f85c99d578ad2e0a103088129b51151a5261f7c61d7f7f883442031c6fa6054a30538baf1084ca08cb65c20c7940f197c2011a281af1f6c816b18328bd10018da062ebac0013900c58d0dc00974000000003cc12d208000044159806726b286fde4dc65877886aa4d4a580000013101531015310149eb10
private theorem n2zE:JetCovered ⟨15,5,3,0,0,0⟩ 0 2104000 2652289:=
 jetScanned (xs:=[⟨sc0,⟨2104000,2195381,133788,645900,13370,6019205957737321013887,0,0,0,0⟩⟩,
  ⟨sc0,⟨2195382,2286762,133788,652752,13370,6177416971248706785079,0,0,0,0⟩⟩,
  ⟨sc0,⟨2286763,2378144,133788,647640,12490,6319421265569288307728,0,0,0,0⟩⟩,
  ⟨sc0,⟨2378145,2469525,133788,655424,12588,6475054667557355304743,0,0,0,0⟩⟩,
  ⟨sc0,⟨2469526,2560907,133788,654287,12069,6625252378410128878245,0,0,0,0⟩⟩,
  ⟨sc0,⟨2560908,2652288,133788,661986,12169,6781061525591616993261,0,0,0,0⟩⟩]) Kq
private theorem n2zF:JetCovered ⟨15,5,3,0,0,0⟩ 0 2652289 3200576:=
 jetScanned (xs:=[⟨sc0,⟨2652289,2743669,133788,660509,11676,6931096135733089116247,0,0,0,0⟩⟩,
  ⟨sc0,⟨2743670,2835050,133788,668126,11777,7087089548053822458808,0,0,0,0⟩⟩,
  ⟨sc0,⟨2835051,2926432,133788,666360,11309,7236982234324760847345,0,0,0,0⟩⟩,
  ⟨sc0,⟨2926433,3017813,133788,673892,11410,7393124426866988003707,0,0,0,0⟩⟩,
  ⟨sc0,⟨3017814,3109194,133788,671847,10964,7542844655639464882269,0,0,0,0⟩⟩,
  ⟨sc0,⟨3109195,3200575,133788,679306,11065,7699155542602977640817,0,0,0,0⟩⟩]) Kq
private theorem n2zG:JetCovered ⟨15,5,3,0,0,0⟩ 0 3200576 3566101:=
 jetScanned (xs:=[⟨sc0,⟨3200576,3383338,133788,684417,10741,8005212406679018878710,0,0,0,0⟩⟩,
  ⟨sc0,⟨3383339,3566100,133788,689207,10434,8311210208805050802268,0,0,0,0⟩⟩]) Kq
theorem n2zD:JetCovered ⟨15,5,3,0,0,0⟩ 0 2104000 3566101:=(n2zE.join (n2zF.join n2zG))
private theorem n2zI:JetCovered ⟨15,5,3,0,0,0⟩ 1 2104000 2652289:=
 jetScanned (xs:=[⟨sc0,⟨2104000,2195381,133788,645900,13370,6023646820911652570461,0,0,0,0⟩⟩,
  ⟨sc0,⟨2195382,2286762,133788,652752,13370,6182199658976490793527,0,0,0,0⟩⟩,
  ⟨sc0,⟨2286763,2378144,133788,647286,12464,6323471349311115552838,0,0,0,0⟩⟩,
  ⟨sc0,⟨2378145,2469525,133788,655057,12562,6479109413347938453393,0,0,0,0⟩⟩,
  ⟨sc0,⟨2469526,2560907,133788,653936,12045,6629315629826339090832,0,0,0,0⟩⟩,
  ⟨sc0,⟨2560908,2652288,133788,661623,12145,6785127922146966810550,0,0,0,0⟩⟩]) Kq
private theorem n2zJ:JetCovered ⟨15,5,3,0,0,0⟩ 1 2652289 3200576:=
 jetScanned (xs:=[⟨sc0,⟨2652289,2743669,133788,660165,11654,6935169533492383458083,0,0,0,0⟩⟩,
  ⟨sc0,⟨2743670,2835050,133788,667754,11754,7091137971958106446376,0,0,0,0⟩⟩,
  ⟨sc0,⟨2835051,2926432,133788,666010,11288,7241051908095458478056,0,0,0,0⟩⟩,
  ⟨sc0,⟨2926433,3017813,133788,673531,11389,7397186028113815503159,0,0,0,0⟩⟩,
  ⟨sc0,⟨3017814,3109194,133788,671493,10944,7546904277180867828190,0,0,0,0⟩⟩,
  ⟨sc0,⟨3109195,3200575,133788,678942,11045,7703219112609004578633,0,0,0,0⟩⟩]) Kq
private theorem n2zK:JetCovered ⟨15,5,3,0,0,0⟩ 1 3200576 3566101:=
 jetScanned (xs:=[⟨sc0,⟨3200576,3383338,133788,684051,10722,8009256925404798195704,0,0,0,0⟩⟩,
  ⟨sc0,⟨3383339,3566100,133788,688863,10417,8315298632314005390998,0,0,0,0⟩⟩]) Kq
theorem n2zH:JetCovered ⟨15,5,3,0,0,0⟩ 1 2104000 3566101:=(n2zI.join (n2zJ.join n2zK))
private theorem n2zM:JetCovered ⟨15,5,3,0,0,0⟩ 2 2104000 2652289:=
 jetScanned (xs:=[⟨sc1,⟨2104000,2195381,123809,644894,13290,5916710657131567969527,0,0,0,0⟩⟩,
  ⟨sc1,⟨2195382,2286762,123809,651705,13290,6071910292630401132421,0,0,0,0⟩⟩,
  ⟨sc0,⟨2286763,2378144,133788,646933,12438,6327543751263486268103,0,0,0,0⟩⟩,
  ⟨sc0,⟨2378145,2469525,133788,654690,12536,6483163977663513287621,0,0,0,0⟩⟩,
  ⟨sc0,⟨2469526,2560907,133788,653585,12021,6633378015948466174041,0,0,0,0⟩⟩,
  ⟨sc0,⟨2560908,2652288,133788,661245,12120,6789191456442876995090,0,0,0,0⟩⟩]) Kq
private theorem n2zN:JetCovered ⟨15,5,3,0,0,0⟩ 2 2652289 3200576:=
 jetScanned (xs:=[⟨sc0,⟨2652289,2743669,133788,659805,11631,6939221807941337619401,0,0,0,0⟩⟩,
  ⟨sc0,⟨2743670,2835050,133788,667399,11732,7095215953284165795477,0,0,0,0⟩⟩,
  ⟨sc0,⟨2835051,2926432,133788,665643,11266,7245099242956598396800,0,0,0,0⟩⟩,
  ⟨sc0,⟨2926433,3017813,133788,673153,11367,7401236834580911844256,0,0,0,0⟩⟩,
  ⟨sc0,⟨3017814,3109194,133788,671139,10924,7550964511019657182987,0,0,0,0⟩⟩,
  ⟨sc0,⟨3109195,3200575,133788,678577,11025,7707256948934605816335,0,0,0,0⟩⟩]) Kq
private theorem n2zO:JetCovered ⟨15,5,3,0,0,0⟩ 2 3200576 3566101:=
 jetScanned (xs:=[⟨sc0,⟨3200576,3383338,133788,683666,10702,8013286825312283223046,0,0,0,0⟩⟩,
  ⟨sc0,⟨3383339,3566100,133788,688498,10399,8319344319040656410547,0,0,0,0⟩⟩]) Kq
theorem n2zL:JetCovered ⟨15,5,3,0,0,0⟩ 2 2104000 3566101:=(n2zM.join (n2zN.join n2zO))
private theorem n2z2:JetCovered ⟨15,5,3,0,1,0⟩ 3 2104000 2652289:=
 jetScanned (xs:=[⟨sc0,⟨2104000,2195381,133788,643234,13158,6029710483775968974480,0,0,0,0⟩⟩,
  ⟨sc0,⟨2195382,2286762,133788,649978,13158,6186390130249774805280,0,0,0,0⟩⟩,
  ⟨sc0,⟨2286763,2378144,133788,656722,13158,6344865520299381486976,0,0,0,0⟩⟩,
  ⟨sc0,⟨2378145,2469525,133788,654323,12510,6487217730995432955389,14,5192048867146031,529714000518114,0⟩⟩,
  ⟨sc0,⟨2469526,2560907,133788,653234,11997,6637439038016987798709,0,0,0,0⟩⟩,
  ⟨sc0,⟨2560908,2652288,133788,660882,12096,6793256100167480068196,0,0,0,0⟩⟩]) Kq
private theorem n2z3:JetCovered ⟨15,5,3,0,1,0⟩ 3 2652289 3200576:=
 jetScanned (xs:=[⟨sc0,⟨2652289,2743669,133788,659461,11609,6943298272294562186674,0,0,0,0⟩⟩,
  ⟨sc0,⟨2743670,2835050,133788,667027,11709,7099260126047063366816,0,0,0,0⟩⟩,
  ⟨sc0,⟨2835051,2926432,133788,665293,11245,7249162706271643515707,0,0,0,0⟩⟩,
  ⟨sc0,⟨2926433,3017813,133788,672792,11346,7405292568161615084964,0,0,0,0⟩⟩,
  ⟨sc0,⟨3017814,3109194,133788,670785,10904,7555025456948663880653,0,0,0,0⟩⟩,
  ⟨sc0,⟨3109195,3200575,133788,678213,11005,7711322702533939321837,0,0,0,0⟩⟩]) Kq
private theorem n2z4:JetCovered ⟨15,5,3,0,1,0⟩ 3 3200576 3566101:=
 jetScanned (xs:=[⟨sc0,⟨3200576,3383338,133788,683320,10684,8017367304907078684028,0,0,0,0⟩⟩,
  ⟨sc0,⟨3383339,3566100,133788,688134,10381,8323416911447142314851,0,0,0,0⟩⟩]) Kq
theorem n2z1:JetCovered ⟨15,5,3,0,1,0⟩ 3 2104000 3566101:=(n2z2.join (n2z3.join n2z4))
private theorem n2z6:JetCovered ⟨15,5,3,0,2,0⟩ 3 2104000 2652289:=
 jetScanned (xs:=[⟨sc2,⟨2104000,2195381,244658,1223147,25080,75388340514131466190325,0,0,0,0⟩⟩,
  ⟨sc2,⟨2195382,2286762,244658,1236001,25080,77355022610512943336804,0,0,0,0⟩⟩,
  ⟨sc3,⟨2286763,2378144,133788,646593,12413,6331614789446973593890,0,0,0,0⟩⟩,
  ⟨sc3,⟨2378145,2469525,133788,654323,12510,6487218260709433473503,0,0,0,0⟩⟩,
  ⟨sc3,⟨2469526,2560907,133788,653234,11997,6637439038016987798709,0,0,0,0⟩⟩,
  ⟨sc3,⟨2560908,2652288,133788,660882,12096,6793256100167480068196,0,0,0,0⟩⟩]) Kq
private theorem n2z7:JetCovered ⟨15,5,3,0,2,0⟩ 3 2652289 3200576:=
 jetScanned (xs:=[⟨sc3,⟨2652289,2743669,133788,659461,11609,6943298272294562186674,0,0,0,0⟩⟩,
  ⟨sc3,⟨2743670,2835050,133788,667027,11709,7099260126047063366816,0,0,0,0⟩⟩,
  ⟨sc3,⟨2835051,2926432,133788,665293,11245,7249162706271643515707,0,0,0,0⟩⟩,
  ⟨sc3,⟨2926433,3017813,133788,672792,11346,7405292568161615084964,0,0,0,0⟩⟩,
  ⟨sc3,⟨3017814,3109194,133788,670785,10904,7555025456948663880653,0,0,0,0⟩⟩,
  ⟨sc3,⟨3109195,3200575,133788,678213,11005,7711322702533939321837,0,0,0,0⟩⟩]) Kq
private theorem n2z8:JetCovered ⟨15,5,3,0,2,0⟩ 3 3200576 3566101:=
 jetScanned (xs:=[⟨sc3,⟨3200576,3383338,133788,683320,10684,8017367304907078684028,0,0,0,0⟩⟩,
  ⟨sc3,⟨3383339,3566100,133788,688134,10381,8323416911447142314851,0,0,0,0⟩⟩]) Kq
theorem n2z5:JetCovered ⟨15,5,3,0,2,0⟩ 3 2104000 3566101:=(n2z6.join (n2z7.join n2z8))
private theorem n2zQ:JetCovered ⟨15,5,3,0,0,14⟩ 4 2104000 2652289:=
 jetScanned (xs:=[⟨sc4,⟨2104000,2195381,133380,645900,13370,5998133709916086827558,0,0,0,0⟩⟩,
  ⟨sc4,⟨2195382,2286762,133380,646733,12910,6145092582334080255321,0,0,0,0⟩⟩,
  ⟨sc4,⟨2286763,2378144,133380,646035,12372,6294333823177895954414,0,0,0,0⟩⟩,
  ⟨sc4,⟨2378145,2469525,133380,653745,12469,6448779423427045600446,0,0,0,0⟩⟩,
  ⟨sc4,⟨2469526,2560907,133380,652693,11960,6597862186777847354116,0,0,0,0⟩⟩,
  ⟨sc4,⟨2560908,2652288,133380,660306,12058,6752459179538758505629,0,0,0,0⟩⟩]) Kq
private theorem n2zR:JetCovered ⟨15,5,3,0,0,14⟩ 4 2652289 3200576:=
 jetScanned (xs:=[⟨sc4,⟨2652289,2743669,133380,658914,11574,6901405775570213506597,0,0,0,0⟩⟩,
  ⟨sc4,⟨2743670,2835050,133380,666445,11673,7056152600657843750125,0,0,0,0⟩⟩,
  ⟨sc4,⟨2835051,2926432,133380,664759,11213,7204927818204166577610,0,0,0,0⟩⟩,
  ⟨sc4,⟨2926433,3017813,133380,672225,11313,7359872910086224103608,0,0,0,0⟩⟩,
  ⟨sc4,⟨3017814,3109194,133380,670254,10874,7508475693891820057087,0,0,0,0⟩⟩,
  ⟨sc4,⟨3109195,3200575,133380,677649,10974,7663585301199173539210,0,0,0,0⟩⟩]) Kq
private theorem n2zS:JetCovered ⟨15,5,3,0,0,14⟩ 4 3200576 3566101:=
 jetScanned (xs:=[⟨sc4,⟨3200576,3383338,133380,682762,10655,7967288556220633261781,0,0,0,0⟩⟩,
  ⟨sc4,⟨3383339,3566100,133380,687566,10353,8270985976928264924212,0,0,0,0⟩⟩]) Kq
theorem n2zP:JetCovered ⟨15,5,3,0,0,14⟩ 4 2104000 3566101:=(n2zQ.join (n2zR.join n2zS))
private theorem n2zU:JetCovered ⟨15,5,3,0,0,15⟩ 4 2104000 2652289:=
 jetScanned (xs:=[⟨sc4,⟨2104000,2195381,133380,638608,12790,5989091394455001278078,12,15885782089268162688,1989358728128415087,0⟩⟩,
  ⟨sc4,⟨2195382,2286762,133380,645163,12790,6144847737882411625604,0,0,0,0⟩⟩,
  ⟨sc4,⟨2286763,2378144,133380,651719,12790,6300288450935855280265,0,0,0,0⟩⟩,
  ⟨sc4,⟨2378145,2469525,133380,658274,12790,6457339453881729448006,0,0,0,0⟩⟩,
  ⟨sc4,⟨2469526,2560907,133380,664829,12790,6616007660700386409907,0,0,0,0⟩⟩,
  ⟨sc4,⟨2560908,2652288,133380,660306,12058,6752459179538758505629,0,0,0,0⟩⟩]) Kq
private theorem n2zV:JetCovered ⟨15,5,3,0,0,15⟩ 4 2652289 3200576:=
 jetScanned (xs:=[⟨sc4,⟨2652289,2743669,133380,658914,11574,6901405775570213506597,0,0,0,0⟩⟩,
  ⟨sc4,⟨2743670,2835050,133380,666445,11673,7056152600657843750125,0,0,0,0⟩⟩,
  ⟨sc4,⟨2835051,2926432,133380,664759,11213,7204927818204166577610,0,0,0,0⟩⟩,
  ⟨sc4,⟨2926433,3017813,133380,672225,11313,7359872910086224103608,0,0,0,0⟩⟩,
  ⟨sc4,⟨3017814,3109194,133380,670254,10874,7508475693891820057087,0,0,0,0⟩⟩,
  ⟨sc4,⟨3109195,3200575,133380,677649,10974,7663585301199173539210,0,0,0,0⟩⟩]) Kq
private theorem n2zW:JetCovered ⟨15,5,3,0,0,15⟩ 4 3200576 3566101:=
 jetScanned (xs:=[⟨sc4,⟨3200576,3383338,133380,682762,10655,7967288556220633261781,0,0,0,0⟩⟩,
  ⟨sc4,⟨3383339,3566100,133380,687566,10353,8270985976928264924212,0,0,0,0⟩⟩]) Kq
theorem n2zT:JetCovered ⟨15,5,3,0,0,15⟩ 4 2104000 3566101:=(n2zU.join (n2zV.join n2zW))
private theorem n2zY:JetCovered ⟨15,5,3,0,0,15⟩ 5 2104000 2652289:=
 jetScanned (xs:=[⟨sc5,⟨2104000,2195381,147573,642593,13107,5713739773762864742358,11,19695696416704731852,2466470039244014500,0⟩⟩,
  ⟨sc5,⟨2195382,2286762,147573,644221,12718,5855398270968459793250,0,0,0,0⟩⟩,
  ⟨sc5,⟨2286763,2378144,147573,643751,12204,5996034381396971316579,0,0,0,0⟩⟩,
  ⟨sc5,⟨2378145,2469525,147573,651233,12291,6141323227431515055996,0,0,0,0⟩⟩,
  ⟨sc5,⟨2469526,2560907,147573,650412,11804,6281822721143675466591,0,0,0,0⟩⟩,
  ⟨sc5,⟨2560908,2652288,147573,657794,11892,6427270993892546255098,0,0,0,0⟩⟩]) Kq
private theorem n2zZ:JetCovered ⟨15,5,3,0,0,15⟩ 5 2652289 3200576:=
 jetScanned (xs:=[⟨sc5,⟨2652289,2743669,147573,656660,11430,6567624629647443448495,0,0,0,0⟩⟩,
  ⟨sc5,⟨2743670,2835050,147573,663941,11518,6713221522660281625701,0,0,0,0⟩⟩,
  ⟨sc5,⟨2835051,2926432,147573,662542,11080,6853455951081552656715,0,0,0,0⟩⟩,
  ⟨sc5,⟨2926433,3017813,147573,669716,11167,6999162313066780760170,0,0,0,0⟩⟩,
  ⟨sc5,⟨3017814,3109194,147573,668060,10750,7139268811612257947419,0,0,0,0⟩⟩,
  ⟨sc5,⟨3109195,3200575,147573,675154,10837,7285110562459130473495,0,0,0,0⟩⟩]) Kq
private theorem n2z0:JetCovered ⟨15,5,3,0,0,15⟩ 5 3200576 3566101:=
 jetScanned (xs:=[⟨sc0,⟨3200576,3383338,133788,682589,10646,8025468694243914922289,0,0,0,0⟩⟩,
  ⟨sc0,⟨3383339,3566100,133788,687404,10345,8331498766671006548783,0,0,0,0⟩⟩]) Kq
theorem n2zX:JetCovered ⟨15,5,3,0,0,15⟩ 5 2104000 3566101:=(n2zY.join (n2zZ.join n2z0))
end Aster71.Step14
namespace Peak7114Low
open Aster71.Step14 Aster71.Swell

theorem jetFiveExtra(g:ℕ)(hg:g≤5):
  PlainJetReady14 15 5 g 2104000 3566101:=by
 interval_cases g
 · exact .fixed n2zD
 · exact .fixed n2zH
 · exact .fixed n2zL
 · exact .pair n2z1 n2z5
 · refine .crest ?_
   intro d hd hb
   have hmin:14≤d:=by omega
   interval_cases d
   · exact n2zP
   · exact n2zT
 · refine .crest ?_
   intro d hd hb
   have hmin:15≤d:=by omega
   interval_cases d
   · exact n2zX

end Peak7114Low
end
section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2300000
noncomputable section
namespace Aster71.MobilePole
open Polynomial Finset
open scoped Classical
variable{E L:Type} [Field E][Field L]
local notation "Ao" => MvPolynomial (Fin 3) E
variable(ψ:MvPolynomial (Fin 3) E →+* L)

def Floor(D:Ao):Prop:=ψ D≠0∧MvPolynomial.degreeOf 2 D=0

theorem Floor.mul{ψ:Ao →+* L}{a b:Ao}(ha:Floor ψ a)(hb:Floor ψ b):
  Floor ψ (a*b):=by
 refine⟨by rw[map_mul];exact mul_ne_zero ha.1 hb.1,?_⟩
 exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le _ _ _).trans
  (by rw[ha.2,hb.2]))

def Filled(x:L):Prop:= ∃d f:Ao,Floor ψ d∧ψ f=ψ d*x

theorem floor_one:Floor ψ 1:=⟨by rw[map_one];exact one_ne_zero,by simp⟩

private theorem combine(v:ℕ→ L)(hv:∀i,Filled ψ (v i))(n:ℕ):
  ∃d:Ao,Floor ψ d∧ ∀i<n,∃f,ψ f=ψ d*v i:=by
 induction n with
 | zero=>exact⟨1,floor_one ψ,by intro i hi;omega⟩
 | succ n ih=>
  obtain⟨d,hd,h⟩:=ih
  obtain⟨e,q,he,hq⟩:=hv n
  refine⟨d*e,hd.mul he,fun i hi=> ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
  · obtain⟨f,hf⟩:=h i hlt
    exact⟨f*e,by rw[map_mul,map_mul,hf];ring⟩
  exact⟨d*q,by rw[map_mul,map_mul,hq,mul_assoc]⟩

theorem clear_top{S:Subring L}(hs:∀x∈S,Filled ψ x)
  {w:L}(hi:IsIntegral S w):
  ∃G:Polynomial Ao,Floor ψ G.leadingCoeff∧G.eval₂ ψ w=0:=by
 obtain⟨p,hp,hw⟩:=hi
 let n:=p.natDegree
 let v:ℕ→ L:=fun i=> ↑(p.coeff i)
 obtain⟨d,hd,hg⟩:=combine ψ v (fun i=>hs _ (p.coeff i).property) n
 have aux:∀i, ∃f:Ao,(i≤n→ψ f=ψ d*v i)∧(i=n→f=d):=by
  intro i
  rcases lt_trichotomy i n with h|he|h
  · obtain⟨f,hf⟩:=hg i h
    exact⟨f,fun _=>hf,fun he=>(h.ne he).elim⟩
  · subst i
    have hv:v n=1:=congrArg Subtype.val hp
    exact⟨d,fun _=>by rw[hv,mul_one],fun _=>rfl⟩
  exact⟨d,fun he=>(h.not_ge he).elim,fun _=>rfl⟩
 choose f hf hf' using aux
 let G:Polynomial Ao:= ∑i∈range (n+1),C (f i)*«X»^i
 have hcoef (j:ℕ):G.coeff j=if j≤n then f j else 0:=by
  simp[G,coeff_C_mul_X_pow,Nat.lt_succ_iff]
 have hd':G.coeff n=d:=by rw[hcoef,if_pos le_rfl,hf' _ rfl]
 have hn:G.natDegree=n:=by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun j h=>by rw[hcoef,if_neg h.not_ge])
  rw[hd']
  exact fun h=>hd.1 (by rw[h,map_zero])
 refine⟨G,by rw[leadingCoeff,hn,hd'];exact hd,?_⟩
 rw[eval₂_eq_sum_range,hn]
 rw[eval₂_eq_sum_range] at hw
 calc
  _=ψ d*(∑j∈range (p.natDegree+1),algebraMap S L (p.coeff j)*w^j):=by
   rw[mul_sum]
   refine sum_congr rfl ?_
   intro i hi
   have hil:=Nat.le_of_lt_succ (mem_range.mp hi)
   rw[hcoef,if_pos hil,hf i hil,mul_assoc]
   rfl
  _=0:=by rw[hw,mul_zero]

theorem flat_of_integral{S:Subring L}(hs:∀x∈S,Filled ψ x)
  {w:L}(hi:IsIntegral S w){F:Polynomial Ao}
  (hF:∀P:Polynomial Ao,P.eval₂ ψ w=0→F∣P):
  MvPolynomial.degreeOf 2 F.leadingCoeff=0:=by
 obtain⟨G,hG,h⟩:=clear_top ψ hs hi
 obtain⟨Q,rfl⟩:=hF G h
 rw[Floor,leadingCoeff_mul] at hG
 obtain⟨hx,hy⟩:=mul_ne_zero_iff.mp
  (show F.leadingCoeff*Q.leadingCoeff≠0 from fun h=>hG.1 (by rw[h,map_zero]))
 rw[MvPolynomial.degreeOf_mul_eq hx hy] at hG
 exact(Nat.add_eq_zero.mp hG.2).1

theorem filled_range(f:Ao):Filled ψ (ψ f):=
 ⟨1,f,floor_one ψ,by rw[map_one,one_mul]⟩

def denRing:Subring L where
 carrier:={x | Filled ψ x}
 one_mem':=by simpa using filled_range ψ 1
 zero_mem':=by simpa using filled_range ψ 0
 add_mem':=by
  rintro x y ⟨d,f,hd,hf⟩ ⟨e,q,he,hq⟩
  refine⟨d*e,f*e+q*d,hd.mul he,?_⟩
  rw[map_add,map_mul,map_mul,map_mul,hf,hq]
  ring
 mul_mem':=by
  rintro x y ⟨d,f,hd,hf⟩ ⟨e,q,he,hq⟩
  refine⟨d*e,f*q,hd.mul he,?_⟩
  rw[map_mul,map_mul,hf,hq]
  ring
 neg_mem':=by
  rintro x ⟨d,f,hd,hf⟩
  exact⟨d,-f,hd,by rw[map_neg,hf,mul_neg]⟩

variable[Algebra E L]{T:Set L}

theorem ground(hT:∀x∈T, ∃P:Ao,MvPolynomial.degreeOf 2 P=0∧ψ P=x)
  (hc:∀c:E,ψ (MvPolynomial.C c)=algebraMap E L c)
  {x:L}(hx:x∈IntermediateField.adjoin E T):x∈denRing ψ:=by
 have aux {y:L} (h:y∈Algebra.adjoin E T):
   ∃P:Ao,MvPolynomial.degreeOf 2 P=0∧ψ P=y:=by
  induction h using Algebra.adjoin_induction with
  | mem x hx=>exact hT x hx
  | algebraMap a=>exact⟨_,by simp,hc a⟩
  | add a b _ _ ha hb=>
   obtain⟨p,hp,rfl⟩:=ha
   obtain⟨q,hq,rfl⟩:=hb
   exact⟨p+q,Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le _ _ _).trans
    (by rw[hp,hq];exact le_rfl)),map_add ..⟩
  | mul a b _ _ ha hb=>
   obtain⟨p,hp,rfl⟩:=ha
   obtain⟨q,hq,rfl⟩:=hb
   exact⟨p*q,Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le _ _ _).trans
    (by rw[hp,hq])),map_mul ..⟩
 obtain⟨u,hu,v,hv,rfl⟩:=IntermediateField.mem_adjoin_iff_div.mp hx
 by_cases h:v=0
 · rw[h,div_zero];exact zero_mem _
 obtain⟨p,hp,rfl⟩:=aux hu
 obtain⟨q,hq,rfl⟩:=aux hv
 exact⟨q,p,⟨h,hq⟩,by rw[mul_div_cancel₀ _ h]⟩

theorem derive_ground(δ:Derivation ℤ L L)
  (hs:∀x∈IntermediateField.adjoin E T,x∈denRing ψ)
  (hc:∀c:E,δ (algebraMap E L c)∈denRing ψ)
  (ht:∀t∈T,δ t∈denRing ψ){x:L}(hx:x∈IntermediateField.adjoin E T):
  δ x∈denRing ψ:=by
 induction hx using IntermediateField.adjoin_induction with
 | mem t ht'=>exact ht t ht'
 | algebraMap a=>exact hc a
 | add a b _ _ ha hb=>rw[map_add];exact add_mem ha hb
 | mul a b h₁ h₂ ha hb=>
  rw[δ.leibniz,smul_eq_mul,smul_eq_mul]
  exact add_mem (mul_mem (hs a h₁) hb) (mul_mem (hs b h₂) ha)
 | inv a h ha=>
  rw[δ.leibniz_inv,smul_eq_mul]
  exact mul_mem (neg_mem (pow_mem (hs _ (inv_mem h)) 2)) ha

end Aster71.MobilePole
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1700000
noncomputable section
namespace Aster71.MobilePole

open Polynomial
open scoped Classical
variable{K L:Type} [Field K][Field L][Algebra K L]

variable(δ:Derivation ℤ L L)(O:ValuationSubring L)
private theorem mul_stable{a b:L}
  (ha:a∈O∧δ a∈O)(hb:b∈O∧δ b∈O):
  a*b∈O∧δ (a*b)∈O:=by
 rw[δ.leibniz,smul_eq_mul,smul_eq_mul]
 exact⟨mul_mem ha.1 hb.1,add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩

private theorem eval_stable(hK:∀c:K,algebraMap K L c∈O∧δ (algebraMap K L c)∈O)
  {t:L}(ht:t∈O)(hd:δ t=0)(p:Polynomial K):
  aeval t p∈O∧δ (aeval t p)∈O:=by
 induction p using Polynomial.induction_on with
 | C a=>rw[aeval_C];exact hK a
 | add a b ha hb=>
  rw[map_add,map_add]
  exact⟨add_mem ha.1 hb.1,add_mem ha.2 hb.2⟩
 | monomial n a ih=>
  rw[pow_succ,←mul_assoc,map_mul,aeval_X]
  exact mul_stable δ O ih ⟨ht,by rw[hd];exact O.zero_mem⟩

private theorem reduced_fraction{t z:L}(hz:z≠0)
  (hs:z∈IntermediateField.adjoin K {t}):
  ∃p q:Polynomial K,IsCoprime p q∧aeval t q≠0∧aeval t p=z*aeval t q:=by
 obtain⟨p,q,e⟩:=(IntermediateField.mem_adjoin_simple_iff K z).mp hs
 have hq:aeval t q≠0:=by
  intro h
  exact hz (by rw[e,h,div_zero])
 have hq':q≠0:=fun h=>hq (by rw[h,map_zero])
 let g:=GCDMonoid.gcd p q
 have hg:g≠0:=gcd_ne_zero_of_right hq'
 have h₁:g*(p/g)=p:=EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_left ..)
 have h₂:g*(q/g)=q:=EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_right ..)
 have hn:aeval t g≠0∧aeval t (q/g)≠0:=
  mul_ne_zero_iff.mp (by rw[←map_mul,h₂];exact hq)
 refine⟨p/g,q/g,isCoprime_div_gcd_div_gcd hq',hn.2,?_⟩
 apply mul_left_cancel₀ hn.1
 rw[←map_mul,h₁,mul_left_comm,←map_mul,h₂]
 exact((eq_div_iff hq).mp e).symm

private theorem same_chart(hK:∀c:K,algebraMap K L c∈O∧δ (algebraMap K L c)∈O)
  {t z:L}(ht:t∈O)(hd:δ t=0)
  (hz:z∈O)(hs:z∈IntermediateField.adjoin K {t}):δ z∈O:=by
 by_cases e:z=0
 · rw[e,map_zero];exact O.zero_mem
 obtain⟨p,q,⟨a,b,he⟩,hq,hm⟩:=reduced_fraction e hs
 have hh:=eval_stable δ O hK ht hd
 let u:=aeval t a*z+aeval t b
 have hu:u∈O:=add_mem (mul_mem (hh a).1 hz) (hh b).1
 have hi:u*aeval t q=1:=by
  have h:=congrArg (aeval t) he
  rw[map_add,map_mul,map_mul,hm,map_one] at h
  unfold u
  rw[add_mul,mul_assoc]
  exact h
 have heq:=congrArg δ hm
 rw[δ.leibniz,smul_eq_mul,smul_eq_mul] at heq
 have hx:=mul_mem hu (sub_mem (hh p).2 (mul_mem hz (hh q).2))
 rw[heq,add_sub_cancel_left,←mul_assoc,hi,one_mul] at hx
 exact hx

theorem no_new_pole{S:Subring L}{z t:L}
  (hK:∀c:K,algebraMap K L c∈S∧δ (algebraMap K L c)∈S)
  (hz:z∈S)(ht:δ t=0)(hs:z∈IntermediateField.adjoin K {t}):
  IsIntegral S (δ z):=by
 change δ z∈(integralClosure S L).toSubring
 have hh:=iInf_valuationSubring_superset (s:=(S:Set L))
 rw[Subring.closure_eq] at hh
 rw[←hh,Subring.mem_iInf]
 rintro ⟨V,hV⟩
 have hK':∀c:K,algebraMap K L c∈V∧δ (algebraMap K L c)∈V:=
  fun c=>⟨hV (hK c).1,hV (hK c).2⟩
 rcases V.mem_or_inv_mem t with h|h
 · exact same_chart δ V hK' h ht (hV hz) hs
 have hle:IntermediateField.adjoin K {t}≤IntermediateField.adjoin K {t⁻¹}:=by
  apply IntermediateField.adjoin_simple_le_iff.mpr
  simpa only[inv_inv] using inv_mem (IntermediateField.subset_adjoin K ({t⁻¹}:Set L) (Set.mem_singleton t⁻¹))
 have hδ:δ t⁻¹=0:=by rw[δ.leibniz_inv,ht,smul_zero]
 exact same_chart δ V hK' h hδ (hV hz) (hle hs)
end Aster71.MobilePole
end
end
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.Quad
open MvPolynomial
variable{E:Type} [Field E]

theorem width_of_flat_general(H:MvPolynomial (Fin 4) E){t:ℕ}
  (ht:degreeOf 3 H=t)(hflat:degreeOf 2 (lastEquiv H).leadingCoeff=0):
  Banner.width H≤ max (2*Bevel.topPair H+t-1) (3*t):=by
 refine Finset.sup_le fun x hx=> ?_
 change Banner.tail x≤_
 rw[Banner.tail_eq]
 have hj:x 3≤t:=(le_degreeOf_of_mem_support 3 hx).trans_eq ht
 rcases hj.eq_or_lt with hj | hj
 · let m:=Finsupp.equivFunOnFinite.symm (fun i:Fin 3=>x i.castSucc)
   have hm (i:Fin 3):m i=x i.castSucc:=by simp[m]
   have he:exponent m t=x:=by
    ext i
    refine Fin.lastCases ?_ (fun j=> ?_) i
    · exact(exponent_last m t).trans hj.symm
    · exact(exponent_lower m t j).trans (hm j)
   have hs:m∈(lastEquiv H).leadingCoeff.support:=by
    rw[Polynomial.leadingCoeff,lastEquiv_natDegree,ht,mem_support_iff,
     coeff_lastEquiv,he]
    exact mem_support_iff.mp hx
   have hz:x 2≤0:=
    (show x 2=m 2 from (hm 2).symm).le.trans
     ((le_degreeOf_of_mem_support 2 hs).trans_eq hflat)
   exact le_max_of_le_right (by omega)
 · have hp:Finsupp.weight DoubleCut.tag x≤Bevel.topPair H:=
    Finset.le_sup (f:=fun d=>Finsupp.weight DoubleCut.tag d) hx
   rw[DoubleCut.tag_eq] at hp
   exact le_max_of_le_left (by omega)


end Aster71.Plane.Quad
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2500000
noncomputable section
namespace Aster71.Plane.Quad
open Deck Gauge Pool MobilePole
open scoped Classical
open MvPolynomial Koala73.Geometry
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
  {δ η:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}

private theorem low_axis(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(i:Fin 3):
  frontMap φ (MvPolynomial.X i)=axis φ i.castSucc:=by
 simp[frontMap,axis]

private theorem has_ground(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)
  {x:Φ}(hx:x∈base φ 2):x∈denRing (frontMap φ):=by
 refine ground (frontMap φ) (T:=axis φ '' outside 2) ?_ ?_ hx
 · rintro _ ⟨i,hi,rfl⟩
   obtain⟨hi,hj⟩:=hi
   fin_cases i
   · exact⟨MvPolynomial.X 0,degreeOf_X_of_ne Dp,low_axis φ 0⟩
   · exact⟨MvPolynomial.X 1,degreeOf_X_of_ne Dp,low_axis φ 1⟩
   · exact(hi rfl).elim
   · exact(hj rfl).elim
 intro c
 simp[frontMap]

private theorem below(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(i:Fin 3):
  axis φ i.castSucc∈denRing (frontMap φ):=by
 rw[←low_axis]
 exact filled_range _ _

private theorem ground_step(hf:Flow φ d₀ η)
  {x:Φ}(hx:x∈base φ 2):η x∈denRing (frontMap φ):=by
 apply derive_ground (frontMap φ) η (T:=axis φ '' outside 2) (fun x h=>has_ground φ h) _ _ hx
 · intro c
   rw[hf.start]
   exact has_ground φ ((base φ 2).algebraMap_mem _)
 rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
 fin_cases i
 · change η (axis φ 0)∈denRing (frontMap φ)
   rw[hf.next 0 Dp]
   exact below φ 1
 · change η (axis φ 1)∈denRing (frontMap φ)
   rw[hf.next 1 Dp]
   exact below φ 2
 · exact(hi rfl).elim
 · exact(hj rfl).elim

theorem flat_leading(hp:Banner.principal φ H)(hd:Follows φ H d₀ δ)
  (hn:φ (pderiv 3 H)≠0)(hm:¬ Multiplicity φ δ 2):
  degreeOf 2 (lastEquiv H).leadingCoeff=0:=by
 obtain⟨η,hf,hc⟩:=has_flow hd hn
 by_contra hbad
 apply hm
 apply Plane.double
 intro t ht _ hs
 have hK (c:base φ 2):
   algebraMap (base φ 2) Φ c∈denRing (frontMap φ) ∧
   η (algebraMap (base φ 2) Φ c)∈denRing (frontMap φ):=
  ⟨has_ground φ c.property,ground_step hf c.property⟩
 have hi:IsIntegral (denRing (frontMap φ)) (η (axis φ 2)):=
  no_new_pole η hK (below φ 2) (hc _ ht) hs
 rw[hf.next 2 Dp] at hi
 apply hbad
 refine flat_of_integral (frontMap φ) (fun _ h=>h)
  (show IsIntegral (denRing (frontMap φ)) (finalJet φ) from hi) ?_
 intro P hP
 have h:φ (lastEquiv.symm P)=0:=by rw[←lift_read,lastEquiv.apply_symm_apply];exact hP
 obtain⟨U,hu⟩:=(hp _).mp h
 exact⟨lastEquiv U,by rw[←map_mul,←hu,lastEquiv.apply_symm_apply]⟩
end Aster71.Plane.Quad
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}

variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}

open Koala73.Protocol
open Layers Census

variable{ι:Coord}{ν:Coord →₀ ℕ}

variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}

variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}

open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

variable{χ:ℕ}


open Aster71.Step14

private theorem regularEdgeSeven(h: Full family J H b u₁ I₀)(g: MidConcrete k₀ family J)
    (hn: mid_cost (income b u₁)<I₀.card)(hx: floorCash u₁≤cash b u₁)
    (hp: core b u₁)(hR: ShortEq k₀ H)
    (hu: u₁=7)(hb₀: 8≤b)(hb₁: b≤18)(htop: Clipped.endWeight H≤ 1)
    (hφ: Banner.principal φ H)(hf: Fractions φ.toRingHom):
    ∃(B₁: Box Coord) (v₀: K→ Scale Φ),Tile B₁ (b-1) (u₁-2) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ (1003/1000*(steadyRate b u₁:ℚ)^2) (117768/6):= by
  subst u₁
  have hs: clearSet H J I₀⊆I₀:= filter_subset _ _
  have ht:= (mid_clear_price h g hn hx).2
  have hh:= h.restrict hs (card_pos.mp (by have:= ht.1;omega))
  have he:∀z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:= fun z hz=>(mem_filter.mp hz).2
  obtain⟨B,hB⟩:= tile (by decide: 0 < 5) (show 5 < (b-1) by omega)
  have hb: b≤ 28:= by unfold core narrow at hp;omega
  have hN: (b-1)≤ 54:= by omega
  have hv: 5≤ (b-1):= by omega
  have hj:= g.jets.sub hh.inside (le_refl 3)
  rw[g.base_eq] at hj
  have high: 90000000000000000≤ (clearSet H J I₀).card:= by
    have hc:= (mid_clear_price h g hn hx).1
    have hi: 1000000*(cash b 7+18) < (clearSet H J I₀).card:= by exact_mod_cast mid_restore hc
    change 90000000000≤ cash b 7 at hx
    omega
  have hz:= hj.mid_steadySeven g.properties g.rates high hh.prime hR hh.vanishes he
    hB.speed (hh.model hB.toRoom).law htop hb le_rfl hv hN
  have hrate: mid_freshRate b ((b-1))≤ mid_steadyRate b 7:= by
    interval_cases b<;>decide
  have hcost: ((mid_freshRate b ((b-1)):ℚ)^2/(6:ℚ)^2)≤ (mid_steadyRate b 7:ℚ)^2/(6:ℚ)^2:= by
    gcongr
  have hT: B.Scene H (clearSet H J I₀) J (fun _=>1) ((mid_steadyRate b 7:ℚ)^2/(6:ℚ)^2)
      (117768/(6:ℚ)):=
    ⟨hh.prime,hB.toStandard,(fun z hz=>by rw[thick_one,aeval_eq_eval];exact hh.vanishes z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono hcost,
      (mid_linearSevenSurface (hh.model hB.toRoom) htop g hB le_rfl hh.inside hh.vanishes he).1,
      by have: 0<mid_steadyRate b 7:= by interval_cases b<;>decide
         positivity,by positivity⟩
  obtain⟨v,hv⟩:= has_setting (A₀:=((mid_steadyRate b 7:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) Dp (by simpa only[Nat.cast_ofNat] using hT) he
  exact⟨B,v,hB,hv.mid_raise (mid_steadyRate_sq _ _)⟩


theorem selectSEdgeMixed(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hi:u₁=7∧8≤b∧b≤18)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius 5*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regularEdgeSeven hh g hn hgate hp hr hi.1 hi.2.1 hi.2.2 htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius 5):=
  Plane.linear_multiplicity hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr


theorem selectSFEdgeMixed(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hi:u₁=7∧8≤b∧b≤18)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius 5*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<auctionCost l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regularEdgeSeven hh g hn hgate hp hr hi.1 hi.2.1 hi.2.2 htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius 5):=
  Plane.linear_multiplicity hφ hf hsep hd htop hm
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=auctionWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold auctionCost
 gcongr


theorem rejectSEdgeMixed(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)
  (hi:u₁=7∧8≤b∧b≤18)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:MixedAffine.SimpleOffer χ b u₁ z₀ l e (Banner.width H) n r)
  (hd:d≤1091)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (selectSEdgeMixed hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectSFEdgeMixed hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


variable{tailZ tailP tailL:ℕ}

theorem selectSEdgeTailSingle(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:u₁=7∧8≤b∧b≤18)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈SlopeTrim.roof φ l
   ⟨a,w,tailZ,tailP,tailL⟩ SlopeTrim.TailOrder.scale (n+1))
  (htail:weightedTotalDegree SlopeTrim.TailOrder.scale H=3)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:6*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regularEdgeSeven hh g hn hgate hp hr hi.1 hi.2.1 hi.2.2 htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded_tail (A:=⟨a,w,tailZ,tailP,tailL⟩) hφ hf hsep hd hb hsmall hv hu htail h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ (SlopeTrim.TailOrder.widen_plain hroof) (hl.trans Dp) hμ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr


theorem selectSFEdgeTailSingle(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:u₁=7∧8≤b∧b≤18)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈SlopeTrim.roof φ l
   ⟨a,w,tailZ,tailP,tailL⟩ SlopeTrim.TailOrder.scale (n+1))
  (htail:weightedTotalDegree SlopeTrim.TailOrder.scale H=3)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:6*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<auctionCost l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regularEdgeSeven hh g hn hgate hp hr hi.1 hi.2.1 hi.2.2 htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded_tail (A:=⟨a,w,tailZ,tailP,tailL⟩) hφ hf hsep hd hb hsmall hv hu htail h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.mid_auctionFacet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ (SlopeTrim.TailOrder.widen_plain hroof) (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.mid_clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=auctionWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold auctionCost
 gcongr


theorem rejectSEdgeTailSingle(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:u₁=7∧8≤b∧b≤18)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈SlopeTrim.roof φ l
   ⟨a,w,tailZ,tailP,tailL⟩ SlopeTrim.TailOrder.scale (n+1))
  (htail:weightedTotalDegree SlopeTrim.TailOrder.scale H=3)
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:SingleAffine.SimpleOffer χ b u₁ z₀ l e 6 n r)
  (hd:d≤1059)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (selectSEdgeTailSingle hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof htail page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectSFEdgeTailSingle hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof htail page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


end Aster71.Swell
end

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}


private theorem priceEightEdge:
  569750000000000*firstCost (↑(8-1:ℕ)) 5+mid_discard 8 7 ≤
   (mid_cost (income 8 7):ℚ):=by decide+kernel

theorem singleSmallEightEdge(g:JetInlet ρ fam R E)(hh:MidPrimeCase fam jets R H)
  (hu:Raw.index H=7)(hb:H.totalDegree=8)
  (he:Clipped.endWeight H≤1)(hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 obtain⟨table⟩:=g.table
 have he':Clipped.endWeight (toE H)≤1:=(Clipped.base_top _).le.trans he
 have hf:=hh.full.mid_graph_countC_five table (hh.short)
  (show Raw.index H=5+2 from hu) (show H.totalDegree-1≤17 by omega)
  Dp Dp he' hd (by omega) (by omega)
  (show firstCost (↑(H.totalDegree-1:ℕ)) 5≤firstCost (↑(H.totalDegree-1:ℕ)) 5 from le_rfl)
 rw[hu] at hf
 apply hh.raised.not_ge
 rw[hu]
 rw[hb] at hf ⊢
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans priceEightEdge)

theorem JetTrace.mixedEdgeWindow(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hcase:Raw.index H=7∧8≤H.totalDegree∧H.totalDegree≤18)
  (ht:Clipped.endWeight H≤1)(hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hs:topSlope H=H.totalDegree+j)
  (hc:sheet.mixedCheck (data14 H 3 0 0 0) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 obtain⟨htest,hcut,_,hwin⟩:=Aster71.Step14.Sheet.mixedTerms hc
 let f:=data14 H 3 0 0 0
 have hm:MidMeans ρ fam E H f:=MidMeans.standard hh rfl
 change sheet.mixedSimple f j=true at htest
 rw[Aster71.Step14.Sheet.mixedSimple,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨hf,hb,ha,hlt,he,hw₁,hw₂,hb₁,hu,hz,hp,hpermit⟩,hchain⟩,hrest⟩:=htest
 have page:Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=
  ⟨hf,hb,ha,hlt,he,hw₁,hw₂⟩
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have hwin':x.mixedBasic mixedEmpty H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
   (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true:=hwin
 rw[Aster71.Step14.Sheet.tip,Aster71.Step14.Sheet.edge,if_pos hz,if_pos hz] at hwin'
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.mixedBasic_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:mixedEmpty.tallMet (altitude (131071+D.natDegree) H) D.natDegree μ:=
  fun _=>Nat.zero_le _
 have hpay:=Bevel.Window.mixedLicensed hguard hr hdue
 obtain⟨table⟩:=g.table
 have ht':Clipped.endWeight (toE H)≤1:=by rw[Clipped.base_top];exact ht
 have hu7:f.u=7:=hcase.1
 have hu5:¬(f.u=5∧0<sheet.cut):=by omega
 rw[if_neg hu5,if_pos hu7] at hrest
 simp only[Bool.and_eq_true] at hrest
 obtain⟨⟨⟨h3,h4⟩,h5⟩,h6,h7⟩:=hrest
 have hw:3≤Banner.width (toE H)∧Banner.width (toE H)≤7:=
  ⟨Plane.partial_width hh.full.derivative,hq.trans hcase.1.le⟩
 have charge: ∑t∈range (sheet.w+1),Banner.increment sheet.a sheet.w H.totalDegree
   (Raw.index H) (Banner.width (toE H)) t*sheet.fast.cost 5 (Banner.width (toE H)) t≤ sheet.c:=by
  have hw':Banner.width (toE H)=3∨Banner.width (toE H)=4 ∨
    Banner.width (toE H)=5∨Banner.width (toE H)=6∨Banner.width (toE H)=7:=by
   clear * - hw
   omega
  have ha':∃c d:ℕ,2*c+3*d=Banner.width (toE H)∧c+d≤H.totalDegree:=by
   have hbmin:3≤H.totalDegree:=by
    clear * - hcase
    omega
   clear * - hw' hbmin
   rcases hw' with h|h|h|h|h
   · exact⟨0,1,by omega,by omega⟩
   · exact⟨2,0,by omega,by omega⟩
   · exact⟨1,1,by omega,by omega⟩
   · exact⟨0,2,by omega,by omega⟩
   exact⟨2,1,by omega,by omega⟩
  have hplan:=ordinaryPlan_sound hw₁ hw₂ hb₁ hu hq ha'
  have hpos:0<Banner.width (toE H):=by clear * - hw;omega
  refine Nodes.bound hplan hpos ?_
  rcases hw' with hw'|hw'|hw'|hw'|hw'
  · rw[hw']
    exact h3
  · rw[hw']
    exact h4
  · rw[hw']
    exact h5
  · rw[hw']
    exact h6
  rw[hw']
  exact h7
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.full_vault hh.toAtom τ.positive
  (Bevel.index_caps H).1 (by rw[hz]) (Bevel.index_caps H).2 (by rw[hp]) hs.le (Or.inl hs)
  (bdr:=sheet.fast.cost 5 (Banner.width (toE H))) (π:=S.swap sheet.l)
  (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
 simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
 exact rejectSEdgeMixed (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band (hh.short)
  hpermit ht' hmix hcase hφ hff ρ h₀ hroof page (MixedAffine.simpleOffer he hq hn hchain)
  τ.tight hstep (fun z hz i j h₁ h₂=>τ.mixedFurther hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)

theorem JetTraceCore.edgeTailWindow(τ:JetTraceCore ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hcase:Raw.index H=7∧H.totalDegree=18)
  (ht:Clipped.endWeight H≤1)
  (hnomix:Raw.index H=7→pderiv 2 (pderiv 3 (toE H))=0)
  (hs:topSlope H=H.totalDegree+j)
  (hc:sheet.edgeTailCheck (data14 H 3 0 0 0) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 rw[Aster71.Step14.Sheet.edgeTailCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
 obtain⟨hpos,hc⟩:=hc
 have hm:MidMeans ρ fam E H (data14 H 3 0 0 0):=MidMeans.standard hh rfl
 obtain⟨htest,hcut,_,hwin⟩:=Aster71.Step14.Sheet.singleTerms hc
 let f:=data14 H 3 0 0 0
 change sheet.singleSimple f j=true at htest
 rw[Aster71.Step14.Sheet.singleSimple,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨hf,hb,ha,hlt,he,hw₁,hw₂,hb₁,hu,hz,hp,hpermit⟩,hchain⟩,hrest⟩:=htest
 have page:Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=
  ⟨hf,hb,ha,hlt,he,hw₁,hw₂⟩
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have hwin':x.sevenBasic Aster71.Contact.Triple.Seven.allowed (f.jetFund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
   (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true:=hwin
 rw[Aster71.Step14.Sheet.tip,Aster71.Step14.Sheet.edge,if_pos hz,if_pos hz] at hwin'
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.sevenBasic_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant (f:=f) (j:=j) (μ:=μ) g hh hm hd rfl rfl hs (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) (by intro h;cases h)
  (fun _ he=>(by change 3≤0 at he;omega)) (by intro h;cases h) (by intro h;cases h) hμ
 have hpay:=Bevel.Window.sevenLicensed hguard hr hdue (by
  intro h7 hb7
  clear * - hcase hb7
  omega)
 obtain⟨table⟩:=g.table
 have ht':Clipped.endWeight (toE H)≤1:=by rw[Clipped.base_top];exact ht
 have hmix:simpleIndex f.lane H.totalDegree (Raw.index H)=5 →
   pderiv 2 (pderiv 3 (toE H))≠0:=by
  rw[hcase.2,hcase.1]
  simp[simpleIndex]
 have hu7:f.u=7:=hcase.1
 have hcut5:¬(f.u=5∧0<sheet.cut):=by omega
 have hcut7:f.u=7∧0<sheet.cut:=⟨hu7,hpos⟩
 rw[if_neg hcut5] at hrest
 have rights:Raw.index H=7∧8≤H.totalDegree∧H.totalDegree≤18:=by
  clear * - hcase
  omega
 · rw[if_pos hcut7,Bool.and_eq_true,decide_eq_true_eq] at hrest
   obtain⟨⟨hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩:=hrest
   have hi:Raw.index H=7:=hcut7.1
   have htail:weightedTotalDegree SlopeTrim.TailOrder.scale (toE H)=3:=
    SlopeTrim.TailOrder.width ((base_index _).trans hi) hh.full.derivative (hnomix hi) ht'
   have hZ:Clipped.endWeight (toE H)≤7:=
    (Clipped.base_top _).le.trans ((Bevel.index_caps H).1.trans hi.le)
   have hP:Bevel.topPair (toE H)≤7:=
    (SlopeTrim.base_pair _).le.trans ((Bevel.index_caps H).2.trans hi.le)
   have hS:Bevel.topSlope (toE H)=H.totalDegree+j:=(SlopeTrim.base_slope _).trans hs
   have hI:idx (toE H)=7:=(base_index _).trans hi
   let A:SlopeTrim.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-sheet.cut⟩
   have hA:A.allows (toE H):=by
    unfold SlopeTrim.FrameBounds.allows A
    dsimp only
    rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hs]
    exact⟨plan.meter.size,plan.meter.width,(Bevel.index_caps H).1.trans plan.meter.cap,
     (Bevel.index_caps H).2.trans plan.meter.joint,
     plan.meter.sloped.trans (Nat.sub_le_sub_left hcut _)⟩
   unfold A at hA
   rw[hz,hp] at hA
   have hw7:7≤ sheet.w:=hi.ge.trans hu
   have hw7':sheet.w-7≤ sheet.a-H.totalDegree:=by
    change sheet.w-Raw.index H≤ sheet.a-H.totalDegree at hw₂
    rwa[hi] at hw₂
   have hand:=SlopeTrim.TailOrder.direct hw₁ hy₂ hY₂ hw7' hy₃ hY₃ hw7 hb₁ hg
    hφ (base_ne hh.prime.ne_zero) hA (base_degree _) hI hZ hP hS htail
   have charge:=Nodes.bound hand (by decide:0<6) hnodes
   have charge': ∑t∈range (sheet.w+1),SlopeTrim.increment A (A.residual (toE H))
     SlopeTrim.TailOrder.scale (weightedTotalDegree SlopeTrim.TailOrder.scale (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree
      (Raw.index H)) 6 t≤ sheet.c:=by
    unfold A
    rw[hz,hp,htail]
    exact charge
   obtain⟨n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.seven_weighted_vault hh.toAtom τ.positive
    (Bevel.index_caps H).1 (Or.inr (by rw[hz])) (Bevel.index_caps H).2 (Or.inr (by rw[hp])) hs
    (Nat.sub_le_sub_left hcut _) SlopeTrim.TailOrder.ord_bound
    (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) 6)
    (π:=S.swap sheet.l) (fun P hv=>Bevel.stable_axis S P hv)
    hμ IRSProfile.card_index hpay hφ plan charge'
   simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
   have hqu:6≤Raw.index H:=by omega
   exact rejectSEdgeTailSingle (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band (hh.short)
    hpermit ht' hmix rights hφ hff ρ h₀ hroof htail page (SingleAffine.simpleOffer he hqu hn hchain)
    τ.tight hstep (fun z hz i j h₁ h₂=>τ.toTrace.sevenFurther hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
end Aster71.Swell
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false

namespace Peak7114Low
open Aster71.Step14 Aster71.Swell

theorem edgeSinglePlan{b v:ℕ}(hb:14≤b)(ht:b≤17)(hv:v≤7):
  PlainSingleReady14 b 7 v (altEnd b 7) ((b+7)*178305+1):=by
 interval_cases b<;>interval_cases v
 · exact .fixed n19A
 · exact .fixed n19D
 · exact .fixed n19G
 · exact .fixed n19J
 · exact .fixed n19M
 · exact .fixed n19P
 · exact .fixed n19S
 · exact .fixed n19V
 · exact .fixed n19Z
 · exact .fixed n2ac
 · exact .fixed n2af
 · exact .fixed n2ai
 · exact .fixed n2al
 · exact .fixed n2ao
 · exact .fixed n2ar
 · exact .fixed n2au
 · exact .fixed n2ax
 · exact .fixed n2aA
 · exact .fixed n2aD
 · exact .fixed n2aG
 · exact .fixed n2aJ
 · exact .fixed n2aM
 · exact .fixed n2aP
 · exact .fixed n2aS
 · exact .fixed n2aV
 · exact .fixed n2aY
 · exact .fixed n2a1
 · exact .fixed n2a4
 · exact .fixed n2a7
 · exact .fixed n2ba
 · exact .fixed n2bd
 · exact .fixed n2bg

theorem edgeTailPlan{v:ℕ}(hv:v≤7):
  EdgeTailCovered ⟨18,7,3,0,0,0⟩ v (131071*18) ((18+7)*178305+1):=by
 interval_cases v
 · exact n2bj
 · exact n2bm
 · exact n2bp
 · exact n2bs
 · exact n2bv
 · exact n2by
 · exact n2bB
 · exact n2bE

theorem edgeMixedPlan{b v:ℕ}(hb:b=8∨b=18)(hv:v≤7):
  MixedCovered ⟨b,7,3,0,0,0⟩ v (131071*b) ((b+7)*178305+1):=by
 rcases hb with rfl | rfl<;>interval_cases v
 · exact n15U
 · exact n15Z
 · exact n16e
 · exact n16j
 · exact n16o
 · exact n16t
 · exact n16y
 · exact n16D
 · exact n15w
 · exact n15z
 · exact n15C
 · exact n15F
 · exact n15I
 · exact n15L
 · exact n15O
 · exact n15R

theorem edgeQuadPlan{b r v:ℕ}(hb:b=8∨b=18)(hl:2≤r)(hr:r≤3)(hv:v≤7):
  WitnessReady14 b 7 r 2 v (131071*b) ((b+7)*178305+1):=by
 rcases hb with rfl | rfl<;>interval_cases r<;>interval_cases v
 · exact .fixed n17Y
 · exact .fixed n18d
 · exact .fixed n18i
 · exact .fixed n18n
 · exact .fixed n18s
 · exact .fixed n18x
 · exact .fixed n18C
 · exact .fixed n18H
 · exact .fixed n18M
 · exact .fixed n18R
 · exact .fixed n18W
 · exact .fixed n19b
 · exact .fixed n19g
 · exact .fixed n19l
 · exact .fixed n19q
 · exact .fixed n19v
 · exact .fixed n16I
 · exact .fixed n16M
 · exact .fixed n16Q
 · exact .fixed n16U
 · exact .fixed n16Y
 · exact .fixed n17c
 · exact .fixed n17h
 · exact .fixed n17l
 · exact .fixed n17p
 · exact .fixed n17u
 · exact .fixed n17y
 · exact .fixed n17C
 · exact .fixed n17G
 · exact .fixed n17K
 · exact .fixed n17P
 · exact .fixed n17U
end Peak7114Low
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}

open Peak7114Low

theorem JetTrace.edgeSeven(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)(hd':D.natDegree≤1054)
  (he:Raw.index H=7)(hb:H.totalDegree=8∨H.totalDegree=18)
  (hL:altitude (131071+D.natDegree) H≤(H.totalDegree+Raw.index H)*178305):
  Clipped.endWeight H=2∧Widespread ρ fam E H:=by
 have hl:131071*H.totalDegree≤altitude (131071+D.natDegree) H:=by
  exact(Nat.mul_le_mul_right _ (Nat.le_add_right _ D.natDegree)).trans (altitude_degree _ hh.prime.ne_zero)
 have hr:=Nat.lt_succ_of_le hL
 have hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H):=by
  rw[he]
  rcases hb with hb|hb<;>rw[hb]<;>decide+kernel
 have hu:Raw.index H≤7:=he.le
 let v:=topSlope H-H.totalDegree
 have hdg:topSlope H=H.totalDegree+v:=(Nat.add_sub_of_le (slope_range H).1).symm
 have hv:v≤7:=by have:=(slope_range H).2;omega
 have hmax:=pairHigh14 hu
 have ht:3*Clipped.endWeight H≤Raw.index H:=by
  have he:Clipped.endWeight H≤Raw.index H/3:=by
   refine Finset.sup_le fun x hx=> ?_
   have hx':Contact.ord x≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
   rw[Clipped.tag_eq]
   rw[Contact.ord_eq] at hx'
   omega
  omega
 by_cases h:Clipped.endWeight H=2
 · have hmin:2≤Bevel.topPair H:=by
    change 2≤DoubleCut.topPair H
    refine h.ge.trans ?_
    refine Finset.sup_le fun x hx=> ?_
    have hx':Finsupp.weight DoubleCut.tag x≤DoubleCut.topPair H:=
     Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hx
    rw[Clipped.tag_eq]
    rw[DoubleCut.tag_eq] at hx'
    omega
   have card:WitnessReady14 H.totalDegree (Raw.index H) (Bevel.topPair H) 2 v
     (131071*H.totalDegree) ((H.totalDegree+Raw.index H)*178305+1):=by
    rw[he]
    exact edgeQuadPlan hb hmin hmax hv
   exact⟨h,τ.n4Ol g hh hd hgate hu h hdg hl hr card⟩
 exfalso
 have hlin:Clipped.endWeight H≤1:=by omega
 by_cases hm:pderiv 2 (pderiv 3 (toE H))=0
 · rcases hb with hb|hb
   · exact singleSmallEightEdge g hh he hb hlin hm
   have cover:EdgeTailCovered (data14 H 3 0 0 0) v
     (131071*H.totalDegree) ((H.totalDegree+Raw.index H)*178305+1):=by
    unfold data14
    rw[hb,he]
    exact edgeTailPlan hv
   obtain⟨s,x,hl₁,hr₁,hc⟩:=cover _ hl hr
   exact(τ.toCore (by omega)).edgeTailWindow g hh hd hgate ⟨he,hb⟩ hlin (fun _=>hm)
    hdg hc hl₁ hr₁
 have cover:MixedCovered (data14 H 3 0 0 0) v
   (131071*H.totalDegree) ((H.totalDegree+Raw.index H)*178305+1):=by
  unfold data14
  rw[he]
  exact edgeMixedPlan hb hv
 obtain⟨s,x,hl₁,hr₁,hc⟩:=cover _ hl hr
 have hcase:Raw.index H=7∧8≤H.totalDegree∧H.totalDegree≤18:=by
  clear * - he hb
  omega
 exact τ.mixedEdgeWindow g hh hd hgate hcase hlin hm hdg hc hl₁ hr₁
end Aster71.Swell
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Census Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open Aster71.Step14 Aster71.Swell Aster71.Bevel MvPolynomial
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK

def JetBlock(b u h:ℕ):Prop:=Pending b u h∨u=7∧(b=8∨b=18)

theorem jet_block{f:Family}{D:Polynomial baseK}{S:Banner.Axis baseK}
  {R H:Form baseK}(τ:JetTrace embedK f D S)(g:JetInlet embedK f R extK)
  (hh:MidPrimeCase f (sitesK f) R H)(hd:980<D.natDegree)(hd':D.natDegree≤1054)
  (hp:JetBlock H.totalDegree (Raw.index H) D.natDegree)
  (hL:altitude (131071+D.natDegree) H≤(H.totalDegree+Raw.index H)*178305):
  H.totalDegree≤18∧Raw.index H≤7∧Clipped.endWeight H=2 ∧
   Widespread embedK f extK H:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 let P:=MvPolynomial.map (algebraMap (Polynomial baseK) extK) H
 rcases hp with hp|⟨he,hb⟩
 case inr=>exact⟨by omega,he.le,τ.edgeSeven g hh hd hd' he hb hL⟩
 suffices RemainingJet f H from ⟨this.1.trans Dp,this.2⟩
 have hl:altStart H.totalDegree (Raw.index H)≤altitude (131071+D.natDegree) H:=
  (Nat.mul_le_mul_right _ (Nat.le_add_right _ D.natDegree)).trans (altitude_degree _ hh.prime.ne_zero)
 by_cases hr:altitude (131071+D.natDegree) H<altEnd H.totalDegree (Raw.index H)
 · exact jet_interior τ g hh hd hd' hp hl hr
 have left:=le_of_not_gt hr
 have right:=Nat.lt_succ_of_le hL
 have hcases:=hp.2.2
 have hu:Raw.index H≤7:=by clear * - hcases;omega
 have hgate:=priceGate14 hcases
 let v:=topSlope H-H.totalDegree
 have hdg:topSlope H=H.totalDegree+v:=(Nat.add_sub_of_le (slope_range H).1).symm
 have hv:v≤Raw.index H:=by have:=(slope_range H).2;omega
 by_cases hf:Raw.index H=5
 · exfalso
   have hb:H.totalDegree=15:=by omega
   have ht:3*Clipped.endWeight H≤Raw.index H:=by
    have he:Clipped.endWeight H≤Raw.index H/3:=by
     refine Finset.sup_le fun x hx=> ?_
     have hx':Contact.ord x≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
     rw[Clipped.tag_eq]
     rw[Contact.ord_eq] at hx'
     omega
    omega
   have low:5≤Banner.width P:=Plane.mixed_width (hh.mixed hf)
   have hw:Banner.width P≤Raw.index H:=(Banner.width_bound P).trans hh.full.index.le
   have card:PlainJetReady14 H.totalDegree (Raw.index H) v
     (altEnd H.totalDegree (Raw.index H)) ((H.totalDegree+Raw.index H)*178305+1):=by
    rw[hb,hf]
    exact jetFiveExtra v (by omega)
   exact τ.routePlain14 g hh hd hgate (Or.inl ⟨hf,hb⟩) (by omega)
    ⟨(by decide:3≤5).trans low,hw.trans (by omega)⟩ hdg left right card
 have non:Raw.index H=7→14≤H.totalDegree→ Clipped.endWeight H≤1 →
   pderiv 2 (pderiv 3 P)≠0:=by
  intro he h₃ ht hnomix
  have h₂:H.totalDegree≤17:=by omega
  have top:Clipped.endWeight P≤1:=by unfold P;rw[Clipped.base_top];exact ht
  have w₆:Banner.width P≤6:=noMixed14 (hh.full.index.trans he) top hnomix
  have card:PlainSingleReady14 H.totalDegree (Raw.index H) v
    (altEnd H.totalDegree (Raw.index H)) ((H.totalDegree+Raw.index H)*178305+1):=by
   rw[he]
   exact edgeSinglePlan h₃ h₂ (by omega)
  exact(τ.toCore (by omega)).n4Oj g hh hd hgate (Or.inr ⟨he,h₃,h₂⟩) ht
   (fun _=>hnomix) ⟨Plane.partial_width hh.full.derivative,w₆⟩ hdg left right card
 exact(n2zB τ g hh hd hd' hp (by omega) non right).resolve_left hr
end Peak7114Low
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}

open Bevel.Tilt Bevel.Tilt.Four


open Deck
open Plane.Quad Gauge Pool

theorem Widespread.small_width(hw:Widespread ρ fam E H)(hh:MidPrimeCase fam jets R H)
  (ht:Clipped.endWeight H=t):
  Banner.width (toE H)≤ max (2*Bevel.topPair H+t-1) (3*t):=by
 obtain⟨L,hL,hAL,φ,hφ,hff⟩:=field hh.full.prime
 obtain⟨table,η,hη,hm⟩:=hw.singlyRuled hh L φ hφ hff
 have hsep:φ (pderiv 3 (toE H))≠0:=fun he=>
  partial_out hh.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hy:degreeOf 3 (toE H)=t:=by
  rw[←Clipped.endWeight_eq,Clipped.base_top,ht]
 have hpair:Bevel.topPair (toE H)=Bevel.topPair H:=SlopeTrim.base_pair H
 simpa only[hpair] using width_of_flat_general (toE H) hy (flat_leading hφ hη hsep hm)

theorem Widespread.no_eight(hw:Widespread ρ fam E H)(hh:MidPrimeCase fam jets R H)
  (ht:Clipped.endWeight H=2)(hq:Banner.width (toE H)=8)
  (hr:Bevel.topPair H≤3):False:=by
 have h:=hw.small_width hh ht
 omega
end Aster71.Swell
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.MidGrid
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol Tests Swell
open scoped Classical Pointwise

private theorem tall_quote:
  ((List.range 13).all fun u=>(List.range 36).all fun b=>
   decide (Quote (117768^2) b u 292 128 (mid_cost (income b u))))=true:=by decide+kernel

private theorem tall_income{b u:ℕ}(h:core b u):
  mid_slice b u 292 128<(mid_cost (income b u):ℚ):=by
 unfold core narrow at h
 have hu:=List.all_eq_true.mp tall_quote u (List.mem_range.mpr (by omega))
 have hh:=List.all_eq_true.mp hu b (List.mem_range.mpr (by omega))
 exact Quote.basic (of_decide_eq_true hh)

variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{R H:Form k}
local notation "toE" => MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

theorem ordinary_height(hh:MidPrimeCase fam jets R H)
  (g:MidConcrete k fam jets)(fit:Fits fam 132125):
  altitude 132125 H<(H.totalDegree+Raw.index H)*178305:=by
 by_contra! ht
 obtain⟨F,hF,hne⟩:=JointSeed.Ordinary.pick (JointSeed.Ordinary.ranked ρ fam)
 have f:=JointSeed.Ordinary.to_raw hF hne
 obtain⟨G,hG,hn,m,ha,hb⟩:=remove_tall hh.toAtom ht f.ne f.height f.local_contact
  (full_box.mpr ⟨f.degree,f.order⟩)
 have hframe:toE G∈flat.frame E 292 128:=by
  rw[flat_mem,base_degree,base_index]
  exact full_box.mp hG
 have hupper:((hits fam jets H).card:ℚ)≤ mid_slice H.totalDegree (Raw.index H) 292 128:=by
  refine hh.full.mid_intersection g.toMidSetup hframe
   (fun he=>hn ((local_dvd hh.prime hh.degree_pos).mp he)) ?_
  intro z hz
  have hz':=hh.full.inside hz
  rw[←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46180) hz' (fit z hz') Dp
   (by rw[mul_zero,add_zero];exact ha) hb
 exact hh.raised.not_ge ((Nat.cast_lt (α:=ℚ)).mp (hupper.trans_lt (tall_income hh.band))).le

end Aster71.Contact.MidGrid

namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Census Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open Aster71.Step14 Aster71.Swell Aster71.Bevel MvPolynomial
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK

private theorem ordinary_partition{b u h:ℕ}(h₀:980<h)(hb:core b u):
  JetBlock b u h∨b=18∧u=6∨SquareBand b u:=by
 unfold core narrow at hb
 have hl:5≤u:=by omega
 have hr:u≤12:=by omega
 interval_cases u<;>norm_num[JetBlock,Pending,cutoff,SquareBand] at hb ⊢<;>omega

theorem ordinary_reach{f:Family}{D:Polynomial baseK}{S:Banner.Axis baseK}
  {R H:Form baseK}(τ:JetTrace embedK f D S)(g:JetInlet embedK f R extK)
  (hh:MidPrimeCase f (sitesK f) R H)(hd:980<D.natDegree)(hd':D.natDegree≤1042)
  (hgrand:264940000000000000≤f.labels.card):
  H.totalDegree≤18∧Raw.index H≤7 ∧
   (Clipped.endWeight H=2∨H.totalDegree=18∧Raw.index H=6) ∧
   Widespread embedK f extK H:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 have hD:131071+D.natDegree≤132125:=by omega
 have fit:Aster71.Contact.Fits f 132125:=fun z hz=>(τ.fits z hz).trans hD
 have hL:=(altitude_mono hD H).trans_lt (MidGrid.ordinary_height hh g.table.some fit)
 have hj:=Nat.lt_succ_of_le hL.le
 rcases ordinary_partition hd hh.band with hb|⟨hb,hu⟩|hb
 · obtain⟨hb,hu,ht,hw⟩:=jet_block τ g hh hd (by omega) hb hL.le
   exact⟨hb,hu,.inl ht,hw⟩
 · exact⟨hb.le,by omega,.inr ⟨hb,hu⟩,τ.n40D g hh hd hd' hb hu hj⟩
 by_contra hx
 refine τ.square_ordinary_all g hh hd hd' hb hj hgrand ?_ ?_
 · intro hu he ht hw
   exact hx ⟨by omega,hu.le,.inl ht,hw⟩
 · exact fun ht hw hq hr=>hw.no_eight hh ht hq hr

end Peak7114Low
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 42000
set_option maxHeartbeats 30000000
namespace Aster71.Swell
open Bevel Step14
theorem costSixTop:SquareCover 18 6 166100000000000000 0 13 0 2 2490000 4279321 :=compact ⟨30822,14791,14791,205705,391,28810401395479493338,6,6,0,0,3033556,[1003034063,1434003855876,3917005071635,7052007936107,10702011646972,14791015904040],[4730020205,4770224945,4890626253,4251165513,4451794265,3892522281,3373312845,2254164421,1855076613,1496033533,577024341,17117281]⟩ Kq
theorem n07A:SquareCover 18 6 166100000000000000 0 0 0 2 2376936 2490000 :=compact ⟨37744,18492,18492,246064,502,67943198788174232049,6,0,6681,0,3703278,[1003703785,1793004734334,4897006287971,8817009889227,13380014516226,18492019838950],[6209886877,5169959997]⟩ Kq
theorem n07B:SquareCover 18 6 166100000000000000 0 1 0 2 2376936 2490000 :=compact ⟨38120,18494,18494,254575,505,68888581446869157746,6,1,6818,0,3770210,[1003770717,1793004799110,4898006328131,8818009914913,13382014536064,18494019858542],[6089669665,6209959997]⟩ Kq
theorem n07C:SquareCover 18 6 166100000000000000 0 2 1 0 2376936 2490000 :=compact ⟨34509,16374,16374,219345,487,39275591937087098229,6,2,6087,1,3298581,[1003299088,1219003980404,3329004774980,5993007046553,9095010021095,12570013566231,16374017527582],[4129876241,3209959997]⟩ Kq
theorem n07D:SquareCover 18 6 166100000000000000 0 3 1 0 2376936 2490000 :=compact ⟨34307,16439,16439,222115,486,39690057103866948045,6,3,6315,1,3323366,[1003323873,1223004007150,3342004801838,6017007080103,9132010065513,12620013626473,16439017603383],[4049736517,4129959997]⟩ Kq
theorem n07F:SquareCover 18 6 166100000000000000 1 4 1 0 2376936 2490000 :=compact ⟨43000,20644,20644,268667,561,98311787514115109220,6,4,8534,1,4094960,[1004095467,1536004955314,4197005976262,7556008855070,11467012614230,15848017140813,20644022134874],[271288816406658416800004689575113,916389855293607200006969707417,16202673306491202400007049948157,264258067689066422400003489959997]⟩ Kq
theorem n07E:SquareCover 18 6 264147557326021934 0 4 1 0 2376936 2490000 :=compact ⟨46144,22056,22056,363048,653,125101357099451634420,6,4,8860,1,3900803,[1003901311,1641004830657,4484006070941,8073009254857,12252013334898,16932018129787,22056023467039],[5449887005,4249959997]⟩ Kq
theorem n07H:SquareCover 18 6 166100000000000000 1 5 1 0 2376936 2490000 :=compact ⟨47513,22794,22794,295967,615,146607093161245200224,6,5,11349,1,4516483,[1004516991,1696005466560,4634006595207,8343009775108,12662013927132,17499018929999,22794024443636],[393173260110818416804005249571613,391861373633859216800005129644437,526753665949533606400006129738117,654543396305052804800006249859457,446413264511938412000005289959997]⟩ Kq
theorem n07G:SquareCover 18 6 264147557326021934 0 5 1 0 2376936 2490000 :=compact ⟨35842,16995,16995,283610,502,44596419567341405132,6,5,7734,1,3028471,[1003028979,1265003744736,3455004692407,6221007141090,9440010280933,13047013976617,16995018088873],[4249851877,3329959997]⟩ Kq
theorem n07I:SquareCover 18 6 166100000000000000 0 6 1 0 2376936 2490000 :=compact ⟨28838,13479,13479,186360,400,18599101206940168075,6,6,6736,1,2762200,[1002762708,1003003322282,2741003963621,4934005822949,7487008264522,10348011182665,13479014443029],[3369939535,2649959997]⟩ Kq
theorem n2h5:SquareCover 18 6 264147557326021934 0 13 1 0 2376936 4279321:=by
 refine SquareCover.join (j:=2490000) ?_ (costSixTop.assign 264147557326021934 0 13 1 0 2490000 Kq)
 apply SquareCover.gaps
 intro G hG
 interval_cases G
 · exact(n07A.assign 264147557326021934 0 0 1 0 2376936 Kq)
 · exact(n07B.assign 264147557326021934 0 1 1 0 2376936 Kq)
 · exact(n07C.assign 264147557326021934 0 2 1 0 2376936 Kq)
 · exact(n07D.assign 264147557326021934 0 3 1 0 2376936 Kq)
 · exact n07E
 · exact n07G
 · exact(n07I.assign 264147557326021934 0 6 1 0 2376936 Kq)
theorem n2h6:SquareCover 18 6 166100000000000000 1 13 1 0 2376936 4279321:=by
 refine SquareCover.join (j:=2490000) ?_ (costSixTop.assign 166100000000000000 1 13 1 0 2490000 Kq)
 apply SquareCover.gaps
 intro G hG
 interval_cases G
 · exact(n07A.assign 166100000000000000 1 0 1 0 2376936 Kq)
 · exact(n07B.assign 166100000000000000 1 1 1 0 2376936 Kq)
 · exact(n07C.assign 166100000000000000 1 2 1 0 2376936 Kq)
 · exact(n07D.assign 166100000000000000 1 3 1 0 2376936 Kq)
 · exact n07F
 · exact n07H
 · exact(n07I.assign 166100000000000000 1 6 1 0 2376936 Kq)
end Aster71.Swell
end
section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Peak7114Low
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Census Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open Aster71.Step14 Aster71.Swell Aster71.Bevel MvPolynomial
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK

theorem ordinary_finish {f:Family} {D:Polynomial baseK} {S:Banner.Axis baseK}
  {R H:Form baseK} (τ:JetTrace embedK f D S) (g:JetInlet embedK f R extK)
  (hh:MidPrimeCase f (sitesK f) R H) (hd:980<D.natDegree) (hd':D.natDegree≤1042)
  (hgrand:264940000000000000≤f.labels.card) :
  H.totalDegree≤18∧Raw.index H≤7 ∧
   Clipped.endWeight H=2 ∧
   Widespread embedK f extK H:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433 :=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 have hD:131071+D.natDegree≤132125:=by omega
 have fit:Aster71.Contact.Fits f 132125:=fun z hz => (τ.fits z hz).trans hD
 have hL:=(altitude_mono hD H).trans_lt (MidGrid.ordinary_height hh g.table.some fit)
 have hj:=Nat.lt_succ_of_le hL.le
 obtain ⟨hb,hu,hcase,hw⟩:=ordinary_reach τ g hh hd hd' hgrand
 refine ⟨hb,hu,?_,hw⟩
 rcases hcase with hT|⟨he,hi⟩
 · exact hT
 by_contra ht
 have hpos:Clipped.endWeight H≠0:=by
  rw [←Clipped.base_top (E:=extK),Clipped.endWeight_eq]
  exact fun h => hh.full.derivative (pderiv_eq_zero_of_degreeOf_eq_zero h)
 have hT:Clipped.endWeight H=1:=by
  have hle:Clipped.endWeight H≤Raw.index H/3:=by
   refine Finset.sup_le fun x hx => ?_
   have hx':Contact.ord x≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
   rw [Clipped.tag_eq]
   rw [Contact.ord_eq] at hx'
   omega
  omega
 have ho:=hw.no_mixed hh hT.le
 obtain ⟨hl,hr⟩:=Bevel.slope_range H
 have hG:Bevel.topSlope H-H.totalDegree≤Raw.index H:=by omega
 have hW:132052*H.totalDegree≤altitude (131071+D.natDegree) H :=
  (Nat.mul_le_mul_right _ (show 132052≤131071+D.natDegree by omega)).trans
   (altitude_degree _ hh.prime.ne_zero)
 have reject {χ paid:ℕ}
   (hfee:mid_cost χ<(hits f (sitesK f) H).card)
   (hout:paid=1→ SufficientOutside embedK f extK H)
   (hs:SquareCover 18 6 χ paid 13 1 0 2376936 4279321):False:=by
  have hs':SquareCover H.totalDegree (Raw.index H) χ paid 13 1 0
    (132052*H.totalDegree) ((H.totalDegree+Raw.index H)*178305+1):=by
   rw [he,hi]
   exact hs
  have htu:3*1≤Raw.index H:=by omega
  exact τ.square_consume g hh hd hd' (by omega) (Nat.add_sub_of_le hl).symm hG hT htu
   (iff_of_false (not_not.mpr ho) (by decide : ¬(0:ℕ)=1)) hfee hout
   (hs' _ _ _ _ hG le_rfl htu Dp (by omega)
    (.inl rfl) (.inr rfl) (.inr rfl) hW hj)
 by_cases hs:SufficientOutside embedK f extK H
 · have hfee:=hh.raised
   rw [he,hi] at hfee
   exact reject (χ:=166100000000000000) hfee (fun _ => hs) n2h6
 exact reject (square_few_money hgrand hs) (by simp) n2h5

end Peak7114Low
end
end
section
set_option linter.all false
set_option autoImplicit false
section BevelChordProof
/-! Pass a chord to a split divisor of degree exactly equal to the gap. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}

open Koala73.Slices Koala73.Slices.Orbit

variable{B V:Polynomial K}{F:Decoders}{w₀:K}

open Atlas71.Lift.Mixed7112 Paired7101
local notation "k₁" => AlgebraicClosure K
local notation "embed₁" => algebraMap K k₁

theorem exact_jet_trace(h:Chord fam.r fam.g fam.labels B V F a w₀)
  (lo:a+981≤B.natDegree)(hi:B.natDegree≤a+1091)
  (scarce:1060≤B.natDegree+a→distinctRoots B<1000):
  ∃D:Polynomial k₁,D.natDegree=B.natDegree-a ∧
   D.roots.toFinset.card=min D.natDegree (distinctRoots B) ∧
   JetTrace embed₁ fam D (axis embed₁ F V w₀):=by
 let ρ:=embed₁
 have ht:B.natDegree-a≤(extAt 0 B).natDegree:=by
  rw[extdeg]
  exact Nat.sub_le ..
 obtain⟨D,_,he,hD,hr⟩:=trim_distinct (extAt 0 B) _ ht
 change D∣B.map ρ at hD
 change D.roots.toFinset.card=min (B.natDegree-a) (distinctRoots B) at hr
 refine⟨D,he,by rw[he,hr],by omega,by omega,by omega,IsAlgClosed.splits D,?_,?_,?_,?_⟩
 · intro z hz
   exact(h.degree z hz).trans (by omega)
 · intro i
   apply IsCoprime.of_isCoprime_of_dvd_left _ hD
   apply IsCoprime.symm
   refine(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
   intro hx
   have hv:(B.map ρ).eval (grid ρ i)=0:=Polynomial.dvd_iff_isRoot.mp hx
   rw[grid,Polynomial.eval_map_apply] at hv
   exact(h.sites i) (ρ.injective (hv.trans (map_zero ρ).symm))
 · have ha:=(Polynomial.isCoprime_map ρ).mpr (h.clean w₀ h.anchor)
   rw[h.affine w₀,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ha
   exact IsCoprime.of_isCoprime_of_dvd_left
    (((Polynomial.isCoprime_map ρ).mpr h.slope).mul_right ha) hD
 · intro z hz
   have ht:=(Polynomial.map_dvd_map' ρ).mpr (h.residue z hz)
   rw[h.affine z,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_sub ρ,
    Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ht
   unfold Axis.residue Axis.factorAt axis
   dsimp only
   apply hD.trans
   convert dvd_neg.mpr ht using 1
   rw[map_sub]
   ring


theorem jet_packet{r:I→K}{g:Decoders}{t:Finset K}{n:ℕ}
  (h:Chord r g t B V F a w₀)
  (mass:∀z∈t,178305≤(marks r (g z)).card)
  (hn:132973481616967378≤n)(ht:n≤t.card)
  (lo:a+981≤B.natDegree)(hi:B.natDegree≤a+1091)
  (scarce:1060≤B.natDegree+a→distinctRoots B<1000)
  (fits:∀z∈t,(g z).natDegree≤132162):
  ∃(f:Family) (D:Polynomial k₁) (S:Axis k₁),
   f.labels.card=n∧D.natDegree=B.natDegree-a ∧
   D.roots.toFinset.card=min D.natDegree (distinctRoots B) ∧
   JetTrace embed₁ f D S ∧
   (∀z∈f.labels,turn (f.g z)=f.g z) ∧
   (∀i,Koala73.Slices.Soft.Twist.σ (f.r i)=f.r i):=by
 obtain⟨s,hs,hn',c⟩:=GoalPacket7101.restrict h hn ht
 let f:Family:=⟨r,g,s,by omega,fun z hz=>mass z (hs hz),
  fun {z} hz=>fits z (hs hz),c.inj⟩
 obtain⟨D,hD,hr,tr⟩:=exact_jet_trace (fam:=f) c lo hi scarce
 exact⟨f,D,_,hn'.symm,hD,hr,tr,c.fixed,c.prime⟩

end Aster71.Swell
end
end BevelChordProof
end
noncomputable section
namespace Aster71.Swell
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Census Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open Aster71.Contact.Entry Banner Aster71.Bevel MvPolynomial
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK
set_option maxHeartbeats 8500000
structure MidLayer(f:Family) (D:Polynomial baseK) (S:Axis baseK):Prop where
 count:f.labels.card=264940000000000000
 lower:980<D.natDegree
 upper:D.natDegree≤1042
 track:JetTrace embedK f D S
 fixed:∀z∈f.labels,turn (f.g z)=f.g z
 stable:∀i,Koala73.Slices.Soft.Twist.σ (f.r i)=f.r i
 table:Nonempty (MidConcrete baseK f (sitesK f))

variable{f:Family}{D:Polynomial baseK}{S:Axis baseK}

theorem MidLayer.fits(h:MidLayer f D S):Aster71.Contact.Fits f 132125:=
 fun z hz=>(h.track.fits z hz).trans (by have:=h.upper;omega)

theorem MidLayer.opening(h:MidLayer f D S):
  ∃F H,JointSeed.Ordinary.RawSeed embedK f F∧Aster71.Contact.Entry.Leading embedK f extK F H 2069:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 exact pick_leading h.table.some h.fits h.count

theorem MidLayer.gateway(h:MidLayer f D S)(R:Form baseK):
  JetInlet embedK f R extK:=
 ⟨by rw[h.count];decide,h.table⟩

theorem layer_of_chord{r:I→K}{g:Decoders}{t:Finset K}{B V:Polynomial K}
  {F:Decoders}{a:ℕ}{w:K}(c:Chord r g t B V F a w)
  (count:264940000000000000=t.card)
  (agree:∀z∈t,178305≤(marks r (g z)).card)
  (lo:a+981≤B.natDegree)(hi:B.natDegree+a≤1042):
  ∃(f:Family) (D:Polynomial baseK) (S:Axis baseK),MidLayer f D S:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 have fit:∀z∈t,(g z).natDegree≤132162:=
  fun z hz=>(c.degree z hz).trans (by omega)
 obtain⟨f,D,S,hf,hD,_,τ,fix,stable⟩:=jet_packet c agree
  (by decide:132973481616967378≤264940000000000000) count.le lo
  (by omega) (by intro;omega) fit
 refine⟨f,D,S,hf,by omega,by omega,τ,fix,stable,?_⟩
 exact Entry.realized embedK f (fun {z} hz=>(τ.fits z hz).trans (by omega))

end Aster71.Swell
end
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Census Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open Aster71.Contact.Entry Banner Aster71.Bevel MvPolynomial
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK
variable{f:Family}{D:Polynomial baseK}{S:Axis baseK}
def MidLayer.PrincipalLimit(f:Family)(D:Polynomial baseK)(S:Axis baseK):=
 ∀R H:Form baseK,JetTrace embedK f D S →
   (∀z∈f.labels,turn (f.g z)=f.g z) →
   MidPrimeCase f (sitesK f) R H →
   H.totalDegree≤18→Raw.index H≤7 →
   Clipped.endWeight H=2→ Widespread embedK f extK H→False

theorem MidLayer.stock(h:MidLayer f D S)(hlimit:MidLayer.PrincipalLimit f D S):
  ∀R H:Form baseK,MidPrimeCase f (sitesK f) R H→False:=by
 intro R H hh
 obtain⟨hb,hu,ht,hw⟩:=
  Peak7114Low.ordinary_finish h.track (h.gateway R) hh h.lower h.upper h.count.ge
 exact hlimit R H h.track h.fixed hh hb hu ht hw

end Aster71.Swell
end
