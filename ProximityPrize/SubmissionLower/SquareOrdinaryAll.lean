import ProximityPrize.SubmissionLower.Square8D15
import ProximityPrize.SubmissionLower.SquareFew16
import ProximityPrize.SubmissionLower.SquarePairFew15G8
import ProximityPrize.SubmissionLower.SquareTicket
import ProximityPrize.SubmissionLower.SquareCompact
import ProximityPrize.SubmissionLower.SquareConsume
import ProximityPrize.SubmissionLower.SqRack7D6
import ProximityPrize.SubmissionLower.SqBasic8D8
import ProximityPrize.SubmissionLower.SqRack7D21
import ProximityPrize.SubmissionLower.SqRack7D7
import ProximityPrize.SubmissionLower.SqBasic9D29
import ProximityPrize.SubmissionLower.SqRack8D19
import ProximityPrize.SubmissionLower.SqRack8D12
import ProximityPrize.SubmissionLower.SqRack8D13
import ProximityPrize.SubmissionLower.SqRack8D14
import ProximityPrize.SubmissionLower.SqRack8D15
import ProximityPrize.SubmissionLower.SqRack8D16
import ProximityPrize.SubmissionLower.SqRack8D17
import ProximityPrize.SubmissionLower.SqRack9D16
import ProximityPrize.SubmissionLower.SqRack10D23
import ProximityPrize.SubmissionLower.SqRack9D18
import ProximityPrize.SubmissionLower.SqRack9D22
import ProximityPrize.SubmissionLower.SqBasic10D30
import ProximityPrize.SubmissionLower.SqRack11D25
import ProximityPrize.SubmissionLower.SqBasic11D13
import ProximityPrize.SubmissionLower.SqBasic12D22
import ProximityPrize.SubmissionLower.SqRack12D24
import ProximityPrize.SubmissionLower.SqRack12D26
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
noncomputable section
namespace Aster71.Swell
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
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
open Clipped Bevel Aster71.Step14 Deck
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
section
private def n0d5:Nodes:=⟨2841722,[⟨786,2841722⟩,⟨1093,2841722⟩,⟨1624,2967372⟩,⟨2295,3448929⟩,⟨3076,4105707⟩,⟨3951,4914606⟩,⟨4909,5851598⟩,⟨5942,6897302⟩,⟨11884,13328192⟩]⟩
private theorem n0d6:n0ai 6 7 29119 10187 141495 327 5599388079718993814:=by
 refine page67 (N:=n0d5) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n0d4:n0au 1042 6 7 29119 10187 10187 10187 7 7 141495 327 5599388079718993814 792312 1066098 0 7:=
 n2rJ (xs:=[⟨24222,459,1047399,10768654060498351,0⟩,⟨24260,458,1064543,10815746395031696,0⟩,⟨24264,458,1066097,10820132445077912,0⟩]) Kq
private theorem arc6_0:n0aj 6 7 792312 1066098:=
 ⟨_,_,_,_,_,n0d6,n0d4⟩

private def n0ea:Nodes:=⟨2317567,[⟨638,2317567⟩,⟨895,2317567⟩,⟨1340,2431587⟩,⟨1901,2837205⟩,⟨2555,3390822⟩,⟨3287,4071017⟩,⟨4089,4858441⟩,⟨4953,5735548⟩,⟨9906,11115112⟩]⟩
private theorem n0eb:n0ai 6 7 23611 8491 114851 257 2589948635185890540:=by
 refine page67 (N:=n0ea) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n0d7:n0au 1042 6 7 23611 8491 8491 8491 7 7 114851 257 2589948635185890540 1066098 1342826 0 7:=
 n2rJ (xs:=[⟨19788,368,1131022,4997903565207439,0⟩,⟨19893,368,1181759,5063548097344176,0⟩,⟨19966,368,1217034,5109444400619975,0⟩,⟨19968,360,1246017,5146059992162249,0⟩,⟨20026,360,1274664,5182807953355345,0⟩,⟨20079,360,1300842,5216503341413408,0⟩,⟨20125,360,1323562,5245837403561712,0⟩,⟨20164,360,1342825,5270772191304871,0⟩]) Kq
private theorem n0d9:n0au 1042 6 7 23611 8491 8491 8491 7 7 114851 257 2589948635185890540 1342826 1404566 0 7:=
 n2rJ (xs:=[⟨20196,360,1358630,5291275671601335,0⟩,⟨20221,360,1370978,5307321659520432,0⟩,⟨20241,360,1380857,5320175879564672,0⟩,⟨20256,360,1388266,5329826698343705,0⟩,⟨20268,360,1394193,5337553613065899,0⟩,⟨20277,360,1398638,5343352447628096,0⟩,⟨20284,360,1402095,5347864812999091,0⟩,⟨20289,360,1404565,5351089088091168,0⟩]) Kq
private theorem n0d8:n0au 1042 6 7 23611 8491 8491 8491 7 7 114851 257 2589948635185890540 1404566 1410987 0 7:=
 n2rJ (xs:=[⟨20293,360,1406541,5353669202092896,0⟩,⟨20296,360,1408022,5355604692274285,0⟩,⟨20298,360,1409010,5356895211726889,0⟩,⟨20299,360,1409504,5357540529244728,0⟩,⟨20300,360,1409998,5358185885286715,0⟩,⟨20301,360,1410492,5358831279850192,0⟩,⟨20302,360,1410986,5359476712932499,0⟩]) Kq
private theorem arc6_1:n0aj 6 7 1066098 1410987:=
 ⟨_,_,_,_,_,n0eb,((n0d7.join n0d9).join n0d8)⟩

private def n0eh:Nodes:=⟨5494353,[⟨1496,5494353⟩,⟨2139,5494353⟩,⟨3252,5821977⟩,⟨4658,6853963⟩,⟨6294,8257514⟩,⟨8127,9978466⟩,⟨10134,11964099⟩,⟨12297,14172289⟩,⟨24594,27574582⟩]⟩
private theorem n0ei:n0ai 6 7 55374 21081 269289 601 90096031338647605047:=by
 refine page67 (N:=n0eh) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n0ec:n0au 1042 6 7 55374 21081 21081 21081 7 7 269289 601 90096031338647605047 1410987 1617269 0 7:=
 n2rJ (xs:=[⟨47859,859,1437940,181711039975934982,0⟩,⟨47994,859,1465929,182977229615473219,0⟩,⟨48129,859,1493919,184247738138722317,0⟩,⟨48260,859,1521080,185484713227126055,0⟩,⟨48383,859,1546581,186649818290327996,0⟩,⟨48494,859,1569595,187704293674450344,0⟩,⟨48440,841,1592703,188733026344011891,0⟩,⟨48556,841,1617268,189840978016572968,0⟩]) Kq
private theorem n0eg:n0au 1042 6 7 55374 21081 21081 21081 7 7 269289 601 90096031338647605047 1617269 1793879 0 7:=
 n2rJ (xs:=[⟨48676,841,1642679,190990409227071748,0⟩,⟨48797,841,1668303,192152775926977532,0⟩,⟨48916,841,1693502,193299202945103108,0⟩,⟨49030,841,1717644,194400491085374147,0⟩,⟨49137,841,1740302,195436842134085702,0⟩,⟨49235,841,1761055,196389292219901693,0⟩,⟨49319,841,1778843,197211747654405935,0⟩,⟨49390,841,1793878,197908179530187841,0⟩]) Kq
private theorem n0ed:n0au 1042 6 7 55374 21081 21081 21081 7 7 269289 601 90096031338647605047 1793879 1864058 0 7:=
 n2rJ (xs:=[⟨49449,841,1806372,198487781119811717,0⟩,⟨49498,841,1816749,198969748453019950,0⟩,⟨49538,841,1825219,199363596206233135,0⟩,⟨49570,841,1831996,199678936107054811,0⟩,⟨49061,790,1838359,199954151686574177,0⟩,⟨49094,790,1845798,200284380825532717,0⟩,⟨49132,790,1854364,200664963383295425,0⟩,⟨49175,790,1864057,201096033448020469,0⟩]) Kq
private theorem n0ee:n0au 1042 6 7 55374 21081 21081 21081 7 7 269289 601 90096031338647605047 1864058 1990968 0 7:=
 n2rJ (xs:=[⟨49224,790,1875102,201587783733842630,0⟩,⟨49279,790,1887500,202140420752401292,0⟩,⟨49341,790,1901476,202764244345597722,0⟩,⟨49409,790,1916804,203449472516589065,0⟩,⟨49483,790,1933485,204196388504831481,0⟩,⟨49563,790,1951519,205005299054179111,0⟩,⟨49648,790,1970679,205866393527253361,0⟩,⟨49738,790,1990967,206779961401729443,0⟩]) Kq
private theorem n0ef:n0au 1042 6 7 55374 21081 21081 21081 7 7 269289 601 90096031338647605047 1990968 2163337 0 7:=
 n2rJ (xs:=[⟨49831,790,2011931,207725941716204679,0⟩,⟨49927,790,2033571,208704519035964803,0⟩,⟨50024,790,2055436,209695428724516730,0⟩,⟨50121,790,2077302,210688479187789442,0⟩,⟨50216,790,2098716,211663120416187058,0⟩,⟨50309,790,2119680,212619214657733165,0⟩,⟨50196,773,2141221,213574489803049381,0⟩,⟨50292,773,2163336,214573124612199661,0⟩]) Kq
private theorem arc6_2:n0aj 6 7 1410987 2163337:=
 ⟨_,_,_,_,_,n0ei,((((n0ec.join n0eg).join n0ed).join n0ee).join n0ef)⟩

private def n0ek:Nodes:=⟨2663172,[⟨739,2663172⟩,⟨1080,2663172⟩,⟨1671,2878111⟩,⟨2417,3446206⟩,⟨3286,4212910⟩,⟨4259,5144821⟩,⟨5324,6213337⟩,⟨6472,7455280⟩,⟨12945,14510943⟩]⟩
private theorem n0el:n0ai 6 7 23412 11096 133023 268 5161753201444974950:=by
 refine page67 (N:=n0ek) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n0ej:n0au 1042 6 7 23412 11096 11096 11096 7 7 133023 268 5161753201444974950 2163337 2317966 0 7:=
 n2rJ (xs:=[⟨22147,386,2230540,10835204016882211,0⟩,⟨22308,386,2304719,11028374248778287,0⟩,⟨22297,383,2317965,11062329217789761,0⟩]) Kq
private theorem arc6_3:n0aj 6 7 2163337 2317966:=
 ⟨_,_,_,_,_,n0el,n0ej⟩

theorem JetTrace.n40E(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn₀:981≤D.natDegree)(hn₁:D.natDegree≤1042)
  (hb:H.totalDegree=6)(hu:Raw.index H=7)
  (hj:altitude (131071+D.natDegree) H<(H.totalDegree+Raw.index H)*178305+1):
  Widespread ρ fam E H:=by
 have hlow:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 rw[hb] at hlow
 rw[hb,hu] at hj
 by_cases h0:altitude (131071+D.natDegree) H<1066098
 · exact τ.ceiling618 (i:=792312) (j:=1066098) g hh (by omega) hn₀ hn₁
    (by rw[hb,hu];decide+kernel) (by rw[hb,hu];exact arc6_0)
    (by omega) (by omega)
 by_cases h1:altitude (131071+D.natDegree) H<1410987
 · exact τ.ceiling618 (i:=1066098) (j:=1410987) g hh (by omega) hn₀ hn₁
    (by rw[hb,hu];decide+kernel) (by rw[hb,hu];exact arc6_1)
    (by omega) (by omega)
 by_cases h2:altitude (131071+D.natDegree) H<2163337
 · exact τ.ceiling618 (i:=1410987) (j:=2163337) g hh (by omega) hn₀ hn₁
    (by rw[hb,hu];decide+kernel) (by rw[hb,hu];exact arc6_2)
    (by omega) (by omega)
 exact τ.ceiling618 (i:=2163337) (j:=2317966) g hh (by omega) hn₀ hn₁
   (by rw[hb,hu];decide+kernel) (by rw[hb,hu];exact arc6_3)
   (by omega) (by omega)

end
section
private def n0en:Nodes:=⟨8102913,[⟨2438,8102913⟩,⟨3404,8102913⟩,⟨5078,8657093⟩,⟨7190,10270230⟩,⟨9650,12432256⟩,⟨12406,15058598⟩,⟨15422,18070961⟩,⟨18674,21411918⟩,⟨37349,41673128⟩]⟩
private theorem n0eo:n0ai 7 7 90231 32014 438904 1001 519443261710909260665:=by
 refine page67 (N:=n0en) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n0em:n0au 1042 7 7 90231 32014 32014 32014 7 7 438904 1001 519443261710909260665 924364 1217157 0 7:=
 n2rJ (xs:=[⟨75812,1416,1147787,1044905361768886894,0⟩,⟨76086,1401,1195409,1057290646414587770,0⟩,⟨76205,1401,1210543,1061355914681800869,0⟩,⟨76241,1401,1215122,1062587316247613613,0⟩,⟨76252,1401,1216521,1062963723431202974,0⟩,⟨76255,1401,1216902,1063066391761049550,0⟩,⟨76256,1401,1217029,1063100615663805370,0⟩,⟨76257,1401,1217156,1063134840129619297,0⟩]) Kq
private theorem arc7_0:n0aj 7 7 924364 1217157:=
 ⟨_,_,_,_,_,n0eo,n0em⟩

private def n0et:Nodes:=⟨7526083,[⟨2252,7526083⟩,⟨3181,7526083⟩,⟨4789,8097203⟩,⟨6820,9662280⟩,⟨9184,11755757⟩,⟨11832,14293630⟩,⟨14731,17201211⟩,⟨17857,20422508⟩,⟨35714,39853247⟩]⟩
private theorem n0eu:n0ai 7 7 83355 30612 405365 901 412263559216215326400:=by
 refine page67 (N:=n0et) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n0ep:n0au 1042 7 7 83355 30612 30612 30612 7 7 405365 901 412263559216215326400 1217157 1472321 0 7:=
 n2rJ (xs:=[⟨70813,1300,1261858,834430041996658256,0⟩,⟨71041,1288,1305574,843570596717678357,0⟩,⟨71320,1288,1344168,851755136426717206,0⟩,⟨71547,1288,1375568,858443679238426721,0⟩,⟨71721,1288,1399637,863588395591561577,0⟩,⟨71683,1262,1424038,868629726848560757,0⟩,⟨71857,1262,1448602,873804866869840149,0⟩,⟨72025,1262,1472320,878816090181793385,0⟩]) Kq
private theorem n0es:n0au 1042 7 7 83355 30612 30612 30612 7 7 405365 901 412263559216215326400 1472321 1582014 0 7:=
 n2rJ (xs:=[⟨72181,1262,1494343,883482118465889187,0⟩,⟨72321,1262,1514108,887680003135622557,0⟩,⟨72443,1262,1531331,891346178732735897,0⟩,⟨72546,1262,1545872,894447193136450904,0⟩,⟨72631,1262,1557872,897010274438953287,0⟩,⟨72701,1262,1567755,899123753022640247,0⟩,⟨72757,1262,1575661,900816293061141699,0⟩,⟨72802,1262,1582013,902177500449230936,0⟩]) Kq
private theorem n0eq:n0au 1042 7 7 83355 30612 30612 30612 7 7 405365 901 412263559216215326400 1582014 1601779 0 7:=
 n2rJ (xs:=[⟨72838,1262,1587096,903267191054966924,0⟩,⟨72866,1262,1591049,904115173222570264,0⟩,⟨72888,1262,1594155,904781717944666374,0⟩,⟨72905,1262,1596555,905296939711618625,0⟩,⟨72918,1262,1598390,905691029547478844,0⟩,⟨72928,1262,1599802,905994232599597134,0⟩,⟨72936,1262,1600931,906236830736107574,0⟩,⟨72942,1262,1601778,906418800157075716,0⟩]) Kq
private theorem n0er:n0au 1042 7 7 83355 30612 30612 30612 7 7 405365 901 412263559216215326400 1601779 1604461 0 7:=
 n2rJ (xs:=[⟨72947,1262,1602484,906570454970673629,0⟩,⟨72951,1262,1603049,906691787741742247,0⟩,⟨72954,1262,1603472,906782792523063488,0⟩,⟨72956,1262,1603755,906843464854754434,0⟩,⟨72958,1262,1604037,906904139168332404,0⟩,⟨72959,1262,1604178,906934477068303731,0⟩,⟨72960,1262,1604319,906964815463716462,0⟩,⟨72961,1262,1604460,906995154354560477,0⟩]) Kq
private theorem arc7_1:n0aj 7 7 1217157 1604461:=
 ⟨_,_,_,_,_,n0eu,(((n0ep.join n0es).join n0eq).join n0er)⟩

private def n0ez:Nodes:=⟨10388294,[⟨3072,10388294⟩,⟨4446,10388294⟩,⟨6826,11345922⟩,⟨9830,13702520⟩,⟨13329,16847664⟩,⟨17247,20644538⟩,⟨21536,24980687⟩,⟨26161,29799451⟩,⟨52322,58324541⟩]⟩
private theorem n0eA:n0ai 7 7 113682 44848 552981 1236 1707280844038360022135:=by
 refine page67 (N:=n0ez) Kq Dp Dp Dp ?_
 intro q hl hr
 interval_cases q<;>decide+kernel
private theorem n0ev:n0au 1042 7 7 113682 44848 44848 44848 7 7 552981 1236 1707280844038360022135 1604461 1868200 0 7:=
 n2rJ (xs:=[⟨100243,1767,1636087,3628499329170976569,0⟩,⟨100570,1767,1669066,3657736648327178194,0⟩,⟨100899,1767,1702246,3687266057541838761,0⟩,⟨101217,1767,1734316,3715915546754110646,0⟩,⟨101151,1731,1764531,3742496207601822267,0⟩,⟨101472,1731,1797577,3771619853788552924,0⟩,⟨101811,1731,1832477,3802491419767402937,0⟩,⟨102158,1731,1868199,3834212901707613151,0⟩]) Kq
private theorem n0ey:n0au 1042 7 7 113682 44848 44848 44848 7 7 552981 1236 1707280844038360022135 1868200 2099374 0 7:=
 n2rJ (xs:=[⟨102502,1731,1903613,3865780537657705723,0⟩,⟨102832,1731,1937586,3896175340162068984,0⟩,⟨103129,1731,1968161,3923753556509004976,0⟩,⟨103386,1731,1994619,3947751749928277041,0⟩,⟨103604,1731,2017061,3968160393759077731,0⟩,⟨102596,1625,2041034,3988189174942603048,0⟩,⟨102847,1625,2068559,4012137775889699644,0⟩,⟨103128,1625,2099373,4039074920278532612,0⟩]) Kq
private theorem n0ew:n0au 1042 7 7 113682 44848 44848 44848 7 7 552981 1236 1707280844038360022135 2099374 2408933 0 7:=
 n2rJ (xs:=[⟨103436,1625,2133148,4068693962311928966,0⟩,⟨103766,1625,2169335,4100536616351550109,0⟩,⟨104113,1625,2207387,4134139262050018028,0⟩,⟨104469,1625,2246425,4168739894700762734,0⟩,⟨104827,1625,2285683,4203663008942901604,0⟩,⟨104725,1590,2325551,4238425871745851797,0⟩,⟨105094,1590,2366906,4275001207708205640,0⟩,⟨105469,1590,2408932,4312311017393788613,0⟩]) Kq
private theorem n0ex:n0au 1042 7 7 113682 44848 44848 44848 7 7 552981 1236 1707280844038360022135 2408933 2496271 0 7:=
 n2rJ (xs:=[⟨105842,1590,2450735,4349560306913588157,0⟩,⟨102470,1325,2496270,4383432513572420618,0⟩]) Kq
private theorem arc7_2:n0aj 7 7 1604461 2496271:=
 ⟨_,_,_,_,_,n0eA,(((n0ev.join n0ey).join n0ew).join n0ex)⟩

theorem JetTrace.n40F(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn₀:981≤D.natDegree)(hn₁:D.natDegree≤1042)
  (hb:H.totalDegree=7)(hu:Raw.index H=7)
  (hj:altitude (131071+D.natDegree) H<(H.totalDegree+Raw.index H)*178305+1):
  Widespread ρ fam E H:=by
 have hlow:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 rw[hb] at hlow
 rw[hb,hu] at hj
 by_cases h0:altitude (131071+D.natDegree) H<1217157
 · exact τ.ceiling618 (i:=924364) (j:=1217157) g hh (by omega) hn₀ hn₁
    (by rw[hb,hu];decide+kernel) (by rw[hb,hu];exact arc7_0)
    (by omega) (by omega)
 by_cases h1:altitude (131071+D.natDegree) H<1604461
 · exact τ.ceiling618 (i:=1217157) (j:=1604461) g hh (by omega) hn₀ hn₁
    (by rw[hb,hu];decide+kernel) (by rw[hb,hu];exact arc7_1)
    (by omega) (by omega)
 exact τ.ceiling618 (i:=1604461) (j:=2496271) g hh (by omega) hn₀ hn₁
   (by rw[hb,hu];decide+kernel) (by rw[hb,hu];exact arc7_2)
   (by omega) (by omega)

end
end Aster71.Swell
end
namespace Aster71.Swell
section
set_option autoImplicit false
set_option linter.all false
open Bevel Step14
set_option maxHeartbeats 30000000
set_option maxRecDepth 42000
private def c0_0:SquareCard:=⟨201365,79566,20209,1205845,2565,37437620106969238424525,2,0,23586,0,264147557326021934,⟨18860448,[⟨1,18860954⟩,⟨5202,21696585⟩,⟨14213,23940568⟩,⟨25587,32560619⟩,⟨38830,44542346⟩,⟨53665,58928690⟩,⟨69904,75742824⟩,⟨87413,93972395⟩,⟨106088,113421518⟩]⟩⟩
private theorem paid0_0:(c0_0).short 15 264147557326021934 0=true:=Kq
private theorem run0_0_0:c0_0.Runs 15 8 0 1980780 2110000:=
 SquareCard.runs (xs:=[⟨1980780,2093458,23586,180580,2713,42173352060213104782,0,0,0,0⟩,⟨2093459,2109999,23586,180723,2704,42314829093250612145,0,0,0,0⟩]) Kq
private theorem use0:ShortRange 15 264147557326021934 0 0 1980780 2110000:=
 (ShortRange.of_runs c0_0 paid0_0 run0_0_0)
private def c1_0:SquareCard:=⟨70797,27864,6938,425971,897,564072485658459208440,2,1,8334,0,264147557326021934,⟨6638188,[⟨1,6638694⟩,⟨1822,7631178⟩,⟨4977,8410084⟩,⟨8960,11421342⟩,⟨13598,15612293⟩,⟨18794,20647716⟩,⟨24481,26537711⟩,⟨30612,32920911⟩,⟨37152,39731930⟩]⟩⟩
private theorem paid1_0:(c1_0).short 15 264147557326021934 1=true:=Kq
private theorem run1_0_0:c1_0.Runs 15 8 0 1980780 2110000:=
 SquareCard.runs (xs:=[⟨1980780,2081429,8334,63320,945,636304146788276044,0,0,0,0⟩,⟨2081430,2109999,8334,63472,945,640064634962312879,0,0,0,0⟩]) Kq
private theorem use1:ShortRange 15 264147557326021934 0 1 1980780 2110000:=
 (ShortRange.of_runs c1_0 paid1_0 run1_0_0)
private def c2_0:SquareCard:=⟨62182,24484,6096,374824,788,336287783656938278863,2,2,7589,0,264147557326021934,⟨5836653,[⟨1,5837159⟩,⟨1601,6709155⟩,⟨4374,7393302⟩,⟨7873,10037916⟩,⟨11949,13720462⟩,⟨16514,18144011⟩,⟨21511,23319598⟩,⟨26899,28929221⟩,⟨32645,34913327⟩]⟩⟩
private theorem paid2_0:(c2_0).short 15 264147557326021934 2=true:=Kq
private theorem run2_0_0:c2_0.Runs 15 8 0 1980780 2110000:=
 SquareCard.runs (xs:=[⟨1980780,2077420,7589,55644,834,378709073978556543,0,0,0,0⟩,⟨2077421,2109999,7589,55736,829,381226418421972590,0,0,0,0⟩]) Kq
private theorem use2:ShortRange 15 264147557326021934 0 2 1980780 2110000:=
 (ShortRange.of_runs c2_0 paid2_0 run2_0_0)
private def c3_0:SquareCard:=⟨92169,36257,9209,556608,1168,1626024985282688960958,2,3,11828,0,264147557326021934,⟨8656679,[⟨1,8657185⟩,⟨2371,9948664⟩,⟨6476,10958279⟩,⟨11659,14872630⟩,⟨17694,20322922⟩,⟨24454,26872030⟩,⟨31854,34535220⟩,⟨39832,42841345⟩,⟨48342,51703964⟩]⟩⟩
private theorem paid3_0:(c3_0).short 15 264147557326021934 3=true:=Kq
private theorem run3_0_0:c3_0.Runs 15 8 0 1980780 2110000:=
 SquareCard.runs (xs:=[⟨1980780,2073410,11828,82447,1236,1827486569805212597,0,0,0,0⟩,⟨2073411,2109999,11828,82617,1229,1841203781200620612,0,0,0,0⟩]) Kq
private theorem use3:ShortRange 15 264147557326021934 0 3 1980780 2110000:=
 (ShortRange.of_runs c3_0 paid3_0 run3_0_0)
private def c4_0:SquareCard:=⟨96512,37941,9447,583288,1221,1944900225465593881678,2,4,13037,0,264147557326021934,⟨9066188,[⟨1,9066694⟩,⟨2481,10418026⟩,⟨6777,11473290⟩,⟨12201,15568104⟩,⟨18516,21270119⟩,⟨25590,28122668⟩,⟨33334,36143596⟩,⟨41683,44835943⟩,⟨50588,54109904⟩]⟩⟩
private theorem paid4_0:(c4_0).short 15 264147557326021934 4=true:=Kq
private theorem run4_0_0:c4_0.Runs 15 8 0 1980780 2110000:=
 SquareCard.runs (xs:=[⟨1980780,2073410,13037,86306,1292,2189224405364358050,0,0,0,0⟩,⟨2073411,2107140,13037,86466,1285,2204284217362466362,0,0,0,0⟩,⟨2107141,2109999,13037,86438,1281,2205537185291214142,0,0,0,0⟩]) Kq
private theorem use4:ShortRange 15 264147557326021934 0 4 1980780 2110000:=
 (ShortRange.of_runs c4_0 paid4_0 run4_0_0)
private def c5_0:SquareCard:=⟨155283,61221,15917,934785,1972,13248881347414718337023,2,5,23592,0,264147557326021934,⟨14571990,[⟨1,14572496⟩,⟨4003,16753761⟩,⟨10936,18468318⟩,⟨19687,25087315⟩,⟨29878,34298180⟩,⟨41292,45360804⟩,⟨53787,58300354⟩,⟨67259,72326581⟩,⟨81628,87291070⟩]⟩⟩
private theorem paid5_0:(c5_0).short 15 264147557326021934 5=true:=Kq
private theorem run5_0_0:c5_0.Runs 15 8 0 1980780 2110000:=
 SquareCard.runs (xs:=[⟨1980780,2086442,23592,138980,2076,14863366514721270105,0,0,0,0⟩,⟨2086443,2108526,23592,139237,2076,14931005133726654798,0,0,0,0⟩,⟨2108527,2109999,23592,139169,2069,14935221227728652878,0,0,0,0⟩]) Kq
private theorem use5:ShortRange 15 264147557326021934 0 5 1980780 2110000:=
 (ShortRange.of_runs c5_0 paid5_0 run5_0_0)
private def c6_0:SquareCard:=⟨359714,142834,37136,2133325,4394,387538083240405762257233,2,6,67304,0,264147557326021934,⟨33582688,[⟨1,33583195⟩,⟨4148,35755023⟩,⟨11334,35755023⟩,⟨20404,39736703⟩,⟨30965,46452432⟩,⟨42795,55655289⟩,⟨55745,66915133⟩,⟨69707,79848018⟩,⟨84599,94170792⟩,⟨100354,109980460⟩,⟨116919,127215845⟩,⟨134247,145252091⟩,⟨152299,164046841⟩,⟨171042,183564594⟩,⟨190445,203772296⟩]⟩⟩
private theorem paid6_0:(c6_0).short 15 264147557326021934 6=true:=Kq
private theorem run6_0_0:c6_0.Runs 15 8 0 1980780 2110000:=
 SquareCard.runs (xs:=[⟨1980780,2095964,67304,322442,4829,434697019292838082548,0,0,0,0⟩,⟨2095965,2099033,67304,321358,4732,434961933034691787068,0,0,0,0⟩,⟨2099034,2105201,67304,321341,4717,435501950531009383447,0,0,0,0⟩,⟨2105202,2109999,67304,321468,4717,435922927359922213248,0,0,0,0⟩]) Kq
private theorem use6:ShortRange 15 264147557326021934 0 6 1980780 2110000:=
 (ShortRange.of_runs c6_0 paid6_0 run6_0_0)
private def c7_0:SquareCard:=⟨129090,51400,13364,734413,1648,6517052572821433610257,2,7,25696,0,264147557326021934,⟨11813004,[⟨1,11813510⟩,⟨3361,13649842⟩,⟨9181,15173632⟩,⟨16529,20823808⟩,⟨25085,28623492⟩,⟨34668,37954573⟩,⟨45158,48825398⟩,⟨56469,60602914⟩,⟨68533,73167700⟩]⟩⟩
private theorem paid7_0:(c7_0).short 15 264147557326021934 7=true:=Kq
private theorem run7_0_0:c7_0.Runs 15 8 0 1980780 2110000:=
 SquareCard.runs (xs:=[⟨1980780,2109999,25696,115622,1714,7269538613594362719,0,0,0,0⟩]) Kq
private theorem use7:ShortRange 15 264147557326021934 0 7 1980780 2110000:=
 (ShortRange.of_runs c7_0 paid7_0 run7_0_0)
private def c8_0:SquareCard:=⟨112899,44746,11365,615189,1435,3752633951263978591802,2,8,22369,0,264147557326021934,⟨10093936,[⟨1,10094443⟩,⟨2926,11695427⟩,⟨7993,13061969⟩,⟨14389,18022187⟩,⟨21837,24841493⟩,⟨30180,32984225⟩,⟨39312,42447047⟩,⟨49159,52700715⟩,⟨59661,63639030⟩]⟩⟩
private theorem paid8_0:(c8_0).short 15 264147557326021934 8=true:=Kq
private theorem run8_0_0:c8_0.Runs 15 8 0 1980780 2110000:=
 SquareCard.runs (xs:=[⟨1980780,2109999,22369,101036,1492,4205093121136770654,0,0,0,0⟩]) Kq
private theorem use8:ShortRange 15 264147557326021934 0 8 1980780 2110000:=
 (ShortRange.of_runs c8_0 paid8_0 run8_0_0)
theorem n4Th:∀G,G≤8→ ShortRange 15 264147557326021934 0 G 1980780 2110000:=by
 intro G hG
 interval_cases G
 · exact use0
 · exact use1
 · exact use2
 · exact use3
 · exact use4
 · exact use5
 · exact use6
 · exact use7
 · exact use8
end
section
open Step14 Bevel
set_option maxHeartbeats 36000000
set_option maxRecDepth 50000
private def K3a0:SquarePairFewCard:=⟨272148,109500,26827,43800,1623894,3632,135333994474940004563677,31102,⟨25598421,[⟨1,25598927⟩,⟨14153,33854715⟩,⟨38667,47598884⟩,⟨69610,76799816⟩,⟨105641,113842175⟩,⟨146000,155873456⟩]⟩⟩
private theorem K3a1:SquarePairFewCover 15 0 1980780 2110000:=
 SquarePairFewCard.cover (s:=K3a0) (xs:=[⟨1980780,2109999,31102,243978,3632,144489043522119912804,0,0,0,0⟩])
  Kq Kq

theorem n4ZC:SquarePairFewCover 15 0 1980780 2110000:=
 K3a1

end
end Aster71.Swell
noncomputable section
namespace Aster71.Swell
set_option autoImplicit false
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Geometry Koala73.Loom
open Bevel MvPolynomial Tests Layers Raw Census Contact Banner Step14
set_option maxHeartbeats 1800000
private theorem n3fO:∀G≤8,SquarePairFewCover 15 G 1980780 2110000:=by
 intro G hG
 have cases:G=0∨G=1∨G=2∨G=3∨G=4∨G=5∨G=6∨G=7∨G=8:=by omega
 rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · exact n4ZC
 · exact n4ZD
 · exact n4ZE
 · exact n4ZF
 · exact n4ZG
 · exact n4ZH
 · exact n4ZI
 · exact n4ZJ
 · exact n4ZK

variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}
 {R H:Form k}{D:Polynomial k}{S:Axis k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]

local notation "jets" => fieldJet E ρ fam
private theorem n2rI(F:Form k):Bevel.topPair F≤Raw.index F/2:=by
 refine Finset.sup_le fun x hx=> ?_
 rw[DoubleCut.tag_eq]
 have hx':Contact.ord x≤Raw.index F:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
 rw[Contact.ord_eq] at hx'
 omega

theorem JetTrace.n3fV(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn₀:981≤D.natDegree)(hn₁:D.natDegree≤1042)
  (hu:Raw.index H=8)(ht:Clipped.endWeight H=2)(hr:4≤Bevel.topPair H)
  (hj:altitude (131071+D.natDegree) H<2110000)
  (hgrand:264940000000000000≤fam.labels.card)(hfew:¬SufficientOutside ρ fam E H)
  (cards:∀G≤8,SquarePairFewCover H.totalDegree G (132052*H.totalDegree)
   (2110000)):False:=by
 have hpair:Bevel.topPair H=4:=by
  have hh:=n2rI H
  omega
 let G:=Bevel.topSlope H-H.totalDegree
 have hS:=Bevel.slope_range H
 have hG:G≤8:=by dsimp[G];omega
 have hs:Bevel.topSlope H=H.totalDegree+G:=by dsimp[G];omega
 have hi:132052*H.totalDegree≤altitude (131071+D.natDegree) H:=
  (Nat.mul_le_mul_right _ (show 132052≤131071+D.natDegree by omega)).trans
   (altitude_degree _ hh.prime.ne_zero)
 obtain⟨s,x,hgood,hvalid,hlo,hhi⟩:=cards G hG _ hi hj
 rw[SquarePairFewCard.good,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hgood
 rw[SquarePairFewCard.valid,Bool.and_eq_true,decide_eq_true_eq] at hvalid
 obtain⟨⟨⟨hgate,hfuel,hsmall,hl,he⟩,hchain⟩,hready⟩:=hgood
 obtain⟨⟨htrim,hrefund⟩,hwin⟩:=hvalid
 have hfee:=square_few_money hgrand hfew
 rw[←hu] at hgate hfuel hchain hwin
 refine τ.square_pair_finish g hh hn₀ hn₁ le_rfl (by omega) hs.le (Or.inl hs) ht.le (Or.inl ht)
  hpair hgate hfee hfuel hsmall hl he hchain hwin hlo hhi (Or.inl hrefund) ?_
 intro F _ _ ψ hψ hframe
 rw[htrim] at hframe ⊢
 exact pairReady hready hψ (base_ne hh.prime.ne_zero) hframe (base_degree H)
  ((base_index H).trans hu) ((SlopeTrim.base_pair H).trans hpair).le
  ((SlopeTrim.base_slope H).trans hs) hh.full.derivative (Plane.partial_width hh.full.derivative)
  ((Banner.width_bound _).trans ((base_index H).trans hu).le) ((Clipped.base_top H).trans ht)

theorem JetTrace.n40M(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam (fieldJet E ρ fam) R H)(hn₀:981≤D.natDegree)(hn₁:D.natDegree≤1042)
  (hb:H.totalDegree=15)
  (hu:Raw.index H=8)(ht:Clipped.endWeight H=2)(hr:4≤Bevel.topPair H)
  (hj:altitude (131071+D.natDegree) H<2110000)
  (hgrand:264940000000000000≤fam.labels.card)(hfew:¬SufficientOutside ρ fam E H):False:=
 τ.n3fV g hh hn₀ hn₁ hu ht hr hj hgrand hfew (by rw[hb];exact n3fO)

end Aster71.Swell
end
section
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
/- AsterCoastContact71 -/
section
/-! Read the rational-span interpolation output on the regular part of the common factor. -/
set_option maxHeartbeats 1800000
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

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Bevel Step14
variable{χ paid:ℕ}
theorem JetTrace.n40N(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn:981≤D.natDegree)(ht:D.natDegree≤1042)
  (hu:Raw.index H=8)(he:Clipped.endWeight H=2)(hq:Banner.width (toE H)≤7)
  (hj:altitude (131071+D.natDegree) H<2110000)
  (hfee:mid_cost χ<(hits fam jets H).card)
  (hout:paid=1→ SufficientOutside ρ fam E H)(hc:∀G,G≤8→ ShortRange H.totalDegree χ paid G (132052*H.totalDegree) 2110000):
  False:=by
 have hi:132052*H.totalDegree≤altitude (131071+D.natDegree) H:=
  (Nat.mul_le_mul_right _ (show 132052≤131071+D.natDegree by omega)).trans
   (altitude_degree _ hh.prime.ne_zero)
 obtain⟨hl,hr⟩:=Bevel.slope_range H
 have hG:Bevel.topSlope H-H.totalDegree≤8:=by omega
 obtain⟨s,x,hp,hs,hi,hj⟩:=hc _ hG _ hi hj
 rw[SquareCard.short,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hp
 rw[SquareCard.valid,Bool.and_eq_true,decide_eq_true_eq] at hs
 obtain⟨⟨⟨hgate,hfuel,hsmall,hl',he',hcash,hg,hz⟩,hchain⟩,hcheck⟩:=hp
 obtain⟨⟨hy,hpaid⟩,hwin⟩:=hs
 have hbudget:mid_cost s.money<(hits fam jets H).card:=
  lt_of_le_of_lt (Nat.div_le_div_right (Nat.mul_le_mul_left _ hcash)) hfee
 have hslope:topSlope H=H.totalDegree+s.g:=by omega
 rw[hz] at hwin
 rw[←hu] at hgate hfuel hchain hwin
 refine τ.square_finish (x:=x) (xs:=s.xs) g hh hn ht Dp (by omega)
  hslope.le (.inl hslope) he.le (.inl he) hgate hbudget hfuel hsmall hl' he' hchain hwin hi hj
  (hpaid.imp_right hout) ?_
 intro F _ _ ψ hψ hA
 rw[←hy] at hA ⊢
 refine modeShort_ready hcheck hψ (base_ne hh.prime.ne_zero) hA (base_degree H)
  ((base_index H).trans hu)
  ((SlopeTrim.base_pair H).le.trans ((Bevel.index_caps H).2.trans hu.le))
  ((SlopeTrim.base_slope H).trans hslope) hh.full.derivative
  (Plane.partial_width hh.full.derivative) hq ?_
 rw[modeHyp,if_pos rfl,Clipped.base_top]
 exact⟨.inr he,fun h=>by omega⟩
theorem JetTrace.n40L(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn₀:981≤D.natDegree)(hn₁:D.natDegree≤1042)
  (hb:H.totalDegree=15)
  (hu:Raw.index H=8)(ht:Clipped.endWeight H=2)
  (hj:altitude (131071+D.natDegree) H<2110000)
  (hgrand:264940000000000000≤fam.labels.card)(hfew:¬ SufficientOutside ρ fam E H)
  (hw:Widespread ρ fam E H→Banner.width (toE H)=8→Bevel.topPair H≤3→False):
  False:=by
 by_cases h:Banner.width (toE H)≤7
 · refine τ.n40N g hh hn₀ hn₁ hu ht h hj (square_few_money hgrand hfew) (paid:=0) (by simp) ?_
   rw[hb]
   exact n4Th
 by_cases hr:4≤Bevel.topPair H
 · exact τ.n40M g hh hn₀ hn₁ hb hu ht hr hj hgrand hfew
 have hq:Banner.width (toE H)=8:=by
  have hi:=(Banner.width_bound (toE H)).trans hh.full.index.le
  omega
 have hmax:altitude (131071+D.natDegree) H<(H.totalDegree+Raw.index H)*178305+1:=by omega
 exact hw (τ.n40G g hh hn₀ hn₁ hb hu hmax) hq (by omega)

end Aster71.Swell
end
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
/- AsterCoastContact71 -/
section
/-! Read the rational-span interpolation output on the regular part of the common factor. -/
set_option maxHeartbeats 1800000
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

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Bevel Step14
theorem JetTrace.square_leaf(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn:981≤D.natDegree)(ht:D.natDegree≤1042)
  (hu:Raw.index H≤12)(he:SquareLeaf H.totalDegree (Raw.index H))
  (hj:altitude (131071+D.natDegree) H<(H.totalDegree+Raw.index H)*178305+1)
  (hgrand:264940000000000000≤fam.labels.card)
  (hw₇:Raw.index H=7→(H.totalDegree=6∨H.totalDegree=7)→ Clipped.endWeight H=2 →
   Widespread ρ fam E H→False)
  (hw:Clipped.endWeight H=2→ Widespread ρ fam E H→Banner.width (toE H)=8 →
   Bevel.topPair H≤3→False):False:=by
 rcases he with he|⟨h₁,hb,χ,hχ,hmany⟩
 · exact τ.square_entry g hh hn ht hu he hj hgrand hw
 by_cases hs:SufficientOutside ρ fam E H
 · exact τ.square_branch g hh hn ht hu
    (lt_of_le_of_lt (Nat.div_le_div_right (Nat.mul_le_mul_left _ hχ)) hh.raised)
    (fun _=>hs) (by simp) hmany hj hgrand hw
 have hfee:=square_few_money hgrand hs
 have hu':Raw.index H≤8:=by rcases hb with ⟨hu,_⟩|⟨hu,_⟩<;>omega
 have hi:132052*H.totalDegree≤altitude (131071+D.natDegree) H:=
  (Nat.mul_le_mul_right _ (show 132052≤131071+D.natDegree by omega)).trans
   (altitude_degree _ hh.prime.ne_zero)
 have he:Clipped.endWeight H≤Raw.index H/3:=by
  refine Finset.sup_le fun x hx=> ?_
  have hx':Contact.ord x≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
  rw[Clipped.tag_eq]
  rw[Contact.ord_eq] at hx'
  omega
 have hpos:Clipped.endWeight H≠0:=by
  rw[←Clipped.base_top (E:=E),Clipped.endWeight_eq]
  exact fun h=>hh.full.derivative (pderiv_eq_zero_of_degreeOf_eq_zero h)
 have hmx:∃m:ℕ,m≤1∧(pderiv 2 (pderiv 3 (toE H))≠0↔m=1):=by
  by_cases hv:pderiv 2 (pderiv 3 (toE H))≠0
  · exact⟨1,le_rfl,iff_of_true hv rfl⟩
  exact⟨0,by decide,iff_of_false hv Dp⟩
 obtain⟨m,hm₁,hm⟩:=hmx
 obtain⟨hl,hr⟩:=Bevel.slope_range H
 have hG:Bevel.topSlope H-H.totalDegree≤Raw.index H:=by omega
 have hT:3*Clipped.endWeight H≤Raw.index H:=by omega
 by_cases ht₂:Clipped.endWeight H=2
 · rcases hb with ⟨hu₇,hb⟩|⟨hu₈,hb,h₂⟩
   · refine hw₇ hu₇ hb ht₂ ?_
     rcases hb with hb|hb
     · exact τ.n40E g hh hn ht hb hu₇ hj
     · exact τ.n40F g hh hn ht hb hu₇ hj
   by_cases hz:altitude (131071+D.natDegree) H<2110000
   · exact τ.n40L g hh hn ht hb hu₈ ht₂ hz hgrand hs (hw ht₂)
   exact τ.square_consume (paid:=0) g hh hn ht hu (Nat.add_sub_of_le hl).symm hG rfl hT hm hfee (by simp)
    (h₂ _ _ _ _ hG (by omega) hT hm₁ (fun h=>hm.mp (hh.mixed h))
     (.inl rfl) (.inr ht₂) (.inl rfl) (le_of_not_gt hz) hj)
 exact τ.square_consume (paid:=0) g hh hn ht hu (Nat.add_sub_of_le hl).symm hG rfl hT hm hfee (by simp)
  (h₁ _ _ _ _ hG (by omega) hT hm₁ (fun h=>hm.mp (hh.mixed h))
   (.inl rfl) (.inr (by omega)) (.inl rfl) hi hj)

end Aster71.Swell
end
end
end
namespace Aster71.Swell
set_option autoImplicit false
set_option linter.all false
open Bevel Step14
set_option maxHeartbeats 30000000
set_option maxRecDepth 42000
section
theorem n0SK:SquareCover 10 8 117100000000000000 0 13 0 2 1320520 1355277 :=rackCover 0x3c432f04c11326f0000022000003be5b8a9f7404516f03a606510e07d2407d240ad13 0xb0bbb5d36d81dcdd3c5d5817e0a7c738713716182b689d88162265db0001 0x99190f89 Kq
theorem n0SL:SquareCover 10 8 117100000000000000 0 13 0 2 1355277 1367078 :=rackCover 0x33bb2f04e137e47c000022000006024233a317b625dd047e0733b208d4408d440c2ab 0xc6e709de2d9a6d17c84c71d719b450500c76227836faa013262e984f870226fd8c8001 0x8b75c31 Kq
theorem n0SM:SquareCover 10 8 117100000000000000 1 13 0 2 1367078 1675299 :=rackCover 0x26883cf2e80c0c704780000220000011d4b7cba44ea8cec0272047a3e05c9c05c9c07f73 0x20c4f7dedeb032e66cac417ebc3ae052da4d41687e44322fe0c70c60001 0xa380c587a705b14e59fe27d8fe6812bf77d593fe89d724924feee3b624577a8d283b9ebbb8ed78e9c2a1264f9d5ede976a2edf2853ac5731c16d538935a9fb2b4b2aaf60f5a1a65a92211e186b99ad883e20a3dbb0f876e66b620439a7caf224f9b7a65a7e1d6a1800b575afde551ec3728eeab48b3b3bd5c77de4a2fe7980becef771d236a7ed4590d6b5b2db711a8a3813eba4eb78181b60e280eac6de3b99c5869c72a1261c623ecefb71978fa7eb24a59eafd5df61d82a15610937ab78581768928b218f532b5b45a5940aa1484a3b72c72d7552c5a8bbf17645afd6de4ff2ca24b7ef682bf5b792c0b288e3b989fa60fe545df6a270f3dd2aa7e788ffde28dce180eea41be639cbaa288e353ee907198cd63a94703f0f3a228672c9c09f1901e4a280cfa49646a96d0638389c4b6b1d82cb951e5b5a64a0fc4543a34ff79752488bcf80b686 Kq
theorem n0SN:SquareCover 10 8 117100000000000000 1 13 0 2 1675299 1779578 :=rackCover 0x26883c72e28c0c657d00000220000012f01ab90f966ccac026c046a4605f3a05f3a07d9f 0x21a9337fbe317d036def4332673c8a5442fe43407ec75e3138c65fbc001 0xb17975e26334955b2eacb5c27f37eee65b932156b539d5ca0af60186c3f4b19682bc830d7b7665c8b056bb408afdd7820a78b1c3958396e65f91b8a6b16041f9bef607856254b30c115636de8f950d14b21b75466ade9194b3ccb4acfb1076f60b805918 Kq
theorem n0SO:SquareCover 10 8 117100000000000000 0 13 0 2 1779578 2011064 :=rackCover 0x44b2f80c114add4000022000004c64a66b0d23934e203a4061110087a4087a40b0d9 0xbf1061da6d8c4116c16e5ef475ab1d3b975097f32c717308c42296b80001 0x7fe20f4ffa7fa9ff1c5d3fdd8947eb04ccfd4d381fa78603f4b6067e90964fd17309fa1f1c47428ea8e8165d1cfaca239e591473a1f68e6df491ccec2235841f46aca628d5190d1a9317a350187469b7728d2d7ad1a4aec23475c5468b48c8c10f011816f9a301cbc460170c Kq
theorem n0SP:SquareCover 10 8 117100000000000000 0 13 0 2 2011064 3140200 :=rackCover 0x4572f80c1074114000022000003e85822b58b619208036605d0be08240082400a3e7 0xb789d656d586bf193ed45b3fb4a966390bc216ff2a624e086b20e9200001 0x3d89d578f20f43e3b7de80121e123e4772b4f919b415245677bf94d88c8a525cfcd9455e5d250524cc17535c0e5e48abb1750ee9a5c3ecee970e899a6a35f9e1a4c686e692d4961a0a3d566824e329d884e4a761dce21d8689b075168529d44b98a740fae89d03336a830a638a0c1fba68305488a080a550 Kq
theorem n0SQ:SquareCover 10 8 117100000000000000 0 13 0 2 3140200 3209491 :=rackCover 0x4472f0480e71a8000002200000985c084dc88e6d7c5030e03b2440af4e0af4e0af4e 0xf3a9c074de8a011ac0eb3d9bc717c31ce44e0001 0x3821d54 Kq
end
section
theorem n0SR:SquareCover 10 8 264147557326021934 0 13 0 2 1367078 1779578 :=rackCover 0x3cf0e48c08e8fe0000022000001036cd7127bcf1d9a02b00537a405c3605c3607f56 0xff3cd7f5e6e8644ac7b7c63c8753d2c4d31048318e7417d88e97cc001 0x24e4b5349c60609384f7126fc99a45e05a48b989e916e10d4ed3bd29d8f1153ae04aa751dd94a87e4a94c662528d614a4ff07d49c013aeb0eb36045610 Kq
end
section
private def K9a0:SquareCard:=⟨10623,5275,5275,72097,134,196796872686289087,5,5,0,0,117700000000000000,⟨695072,[⟨1,695580⟩,⟨447,962025⟩,⟨1220,1445908⟩,⟨2197,2390168⟩]⟩⟩
private theorem K9a1:K9a0.good 17 5=true:=Kq
private theorem K9a2:K9a0.Runs 17 5 0 2244884 3312983:=
 bareRuns 5 0x416a863d4c8965a95ecb28d56003deabded0e3485d1599aec431003a9b7e024a82a5f9546ab2d870037ad2e64e56c066953aa7e0e40034cea576d9b026a14f4a4c1a7 Kq
private theorem K9a3:K9a0.Runs 17 5 0 3312983 3922711:=
 bareRuns 3 0x49d7e688e0fde4f962f3bdb160048b5f06501a64531654ba8b760044e590274521e5495f536713f Kq
private theorem K9a4:SquareCover 17 5 117700000000000000 0 13 0 2 2244884 3922711:=
 SquareCard.cover K9a1 Kq (K9a2.join K9a3) Dp Kq Kq
theorem n4XG:SquareCover 17 5 117700000000000000 0 13 0 2 2244884 3922711:=
 K9a4
end
section
private def K10a0:SquareCard:=⟨8720,4356,4356,48041,106,91028205517484863,5,5,0,0,118800000000000000,⟨528280,[⟨1,528789⟩,⟨369,751331⟩,⟨1008,1173517⟩,⟨1815,1961996⟩]⟩⟩
private theorem K10a1:K10a0.good 18 5=true:=Kq
private theorem K10a2:K10a0.Runs 18 5 0 2376936 3765631:=
 bareRuns 5 0x20fc1c75a849243922c39757e001f2e64267e156481218b51df0001d6bf83f2190e4c91f9b0e049001bad289e154d84e91a82cd066001a029580e72fe54918da8c0af Kq
private theorem K10a3:K10a0.Runs 18 5 0 3765631 4101016:=
 bareRuns 2 0x2316e89eabebe35115b3e93970022ea43f02289442127a3df650 Kq
private theorem K10a4:SquareCover 18 5 118800000000000000 0 13 0 2 2376936 4101016:=
 SquareCard.cover K10a1 Kq (K10a2.join K10a3) Dp Kq Kq
theorem n4XH:SquareCover 18 5 118800000000000000 0 13 0 2 2376936 4101016:=
 K10a4
end
section
private theorem K11a0:SquareCover 10 8 117100000000000000 1 13 0 2 1320520 3209491:=
 (.join (.join (n0SK.atCut 1320520 Kq) (.join (n0SL.atCut 1355277 Kq) n0SM)) (.join (.join n0SN (n0SO.atCut 1779578 Kq)) (.join (n0SP.atCut 2011064 Kq) (n0SQ.atCut 3140200 Kq))))
private theorem K11a1:SquareCover 10 8 264147557326021934 0 13 0 2 1320520 3209491:=
 (.join (.join (n0SK.atCut 1320520 Kq) (.join (n0SL.atCut 1355277 Kq) n0SR)) (.join (n0SO.atCut 1779578 Kq) (.join (n0SP.atCut 2011064 Kq) (n0SQ.atCut 3140200 Kq))))
theorem n4YI:SquareLeaf 10 8:=
 .inl (.inr ⟨(.inl K11a1),117100000000000000,by decide+kernel,(.inl K11a0)⟩)
end
end Aster71.Swell
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
/- AsterCoastContact71 -/
section
/-! Read the rational-span interpolation output on the regular part of the common factor. -/
set_option maxHeartbeats 18000000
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

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Bevel Step14
private theorem routeAll{b u:ℕ}(hb:SquareBand b u):SquareLeaf b u:=by
 rcases hb with ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,⟨hl,hr⟩ | ⟨hl,hr⟩⟩ |
  ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩
 · interval_cases b
   · exact n4Yz
   · exact .inl (.inl ⟨117700000000000000,by decide+kernel,n4XG⟩)
   · exact .inl (.inl ⟨118800000000000000,by decide+kernel,n4XH⟩)
   · exact .inl (.inl ⟨145000000000000000,by decide+kernel,n4XI⟩)
   · exact .inl (.inl ⟨145000000000000000,by decide+kernel,n4XJ⟩)
 · interval_cases b
   · exact n4YA
   · exact .inl (.inl ⟨116000000000000000,by decide+kernel,n4XK⟩)
   · exact .inl (.inl ⟨116000000000000000,by decide+kernel,n4XL⟩)
   · exact .inl (.inl ⟨116000000000000000,by decide+kernel,n4XM⟩)
 · interval_cases b
   · exact .inl (.inl ⟨109300000000000000,by decide+kernel,n4XQ⟩)
   · exact n4YE
   · exact n4YF
   · exact n4YG
   · exact n4YH
 · interval_cases b
   · exact n4YB
   · exact n4YC
   · exact n4YD
   · exact .inl (.inl ⟨116200000000000000,by decide+kernel,n4XN⟩)
   · exact .inl (.inl ⟨176000000000000000,by decide+kernel,n4XO⟩)
   · exact .inl (.inl ⟨176000000000000000,by decide+kernel,n4XP⟩)
 · interval_cases b
   · exact .inl (.inl ⟨115600000000000000,by decide+kernel,n4XV⟩)
   · exact .inl (.inl ⟨115600000000000000,by decide+kernel,n4XW⟩)
   · exact .inl (.inl ⟨115600000000000000,by decide+kernel,n4XX⟩)
   · exact .inl (.inl ⟨117100000000000000,by decide+kernel,n4XY⟩)
   · exact .inl (.inl ⟨117100000000000000,by decide+kernel,n4XZ⟩)
   · exact .inl (.inl ⟨117100000000000000,by decide+kernel,n4X0⟩)
   · exact .inl (.inl ⟨117100000000000000,by decide+kernel,n4X1⟩)
   · exact n4YI
   · exact n4YJ
   · exact n4YK
   · exact n4YL
   · exact n4YM
   · exact n4YN
   · exact n4YO
   · exact n4YP
   · exact n4YQ
   · exact n4YR
   · exact n4YS
   · exact n4YT
   · exact n4YU
   · exact n4YV
   · exact .inl (.inl ⟨122400000000000000,by decide+kernel,n4XR⟩)
   · exact .inl (.inl ⟨122400000000000000,by decide+kernel,n4XS⟩)
   · exact .inl (.inl ⟨122400000000000000,by decide+kernel,n4XT⟩)
   · exact .inl (.inl ⟨122400000000000000,by decide+kernel,n4XU⟩)
 · interval_cases b
   · exact .inl (.inl ⟨166000000000000000,by decide+kernel,n4Ya⟩)
   · exact .inl (.inl ⟨166000000000000000,by decide+kernel,n4Yb⟩)
   · exact .inl (.inl ⟨166000000000000000,by decide+kernel,n4Yc⟩)
   · exact .inl (.inl ⟨147000000000000000,by decide+kernel,n4Yd⟩)
   · exact .inl (.inl ⟨147000000000000000,by decide+kernel,n4Ye⟩)
   · exact .inl (.inl ⟨147000000000000000,by decide+kernel,n4Yf⟩)
   · exact .inl (.inl ⟨147000000000000000,by decide+kernel,n4Yg⟩)
   · exact .inl (.inl ⟨147000000000000000,by decide+kernel,n4X2⟩)
   · exact .inl (.inl ⟨138000000000000000,by decide+kernel,n4X3⟩)
   · exact .inl (.inl ⟨123200000000000000,by decide+kernel,n4X4⟩)
   · exact .inl (.inl ⟨123200000000000000,by decide+kernel,n4X5⟩)
   · exact n4YW
   · exact n4YX
   · exact n4YY
   · exact n4YZ
   · exact n4Y0
   · exact n4Y1
   · exact n4Y2
   · exact n4Y3
   · exact n4Y4
   · exact n4Y5
   · exact n4Y6
   · exact n4Y7
   · exact .inl (.inl ⟨123200000000000000,by decide+kernel,n4X6⟩)
   · exact .inl (.inl ⟨123200000000000000,by decide+kernel,n4X7⟩)
   · exact .inl (.inl ⟨123200000000000000,by decide+kernel,n4X8⟩)
   · exact .inl (.inl ⟨123200000000000000,by decide+kernel,n4X9⟩)
 · interval_cases b
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4W5⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4W6⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4W7⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4W8⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4W9⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xa⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4WL⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4WM⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4WN⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4WO⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4WP⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4WQ⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4WR⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4WS⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4WT⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4WU⟩)
   · exact n4Yh
   · exact n4Yi
   · exact n4Yj
   · exact n4Yk
   · exact n4Yl
   · exact n4Ym
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4WV⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4WW⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4WX⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4WY⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4WZ⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4W0⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4W1⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4W2⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4W3⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4W4⟩)
 · interval_cases b
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xp⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xq⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xr⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xs⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xt⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xu⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xb⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xc⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xd⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xe⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xf⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xg⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xh⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xi⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xj⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xk⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xl⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xm⟩)
   · exact n4Yn
   · exact n4Yo
   · exact n4Yp
   · exact n4Yq
   · exact n4Yr
   · exact n4Ys
   · exact n4Yt
   · exact n4Yu
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xn⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xo⟩)
 · interval_cases b
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xv⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xw⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xx⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xy⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4Xz⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4XA⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4XB⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4XC⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4XD⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4XE⟩)
   · exact .inl (.inl ⟨175000000000000000,by decide+kernel,n4XF⟩)
   · exact n4Yv
   · exact n4Yw
   · exact n4Yx
   · exact n4Yy

theorem JetTrace.square_ordinary_all(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hn:981≤D.natDegree)(ht:D.natDegree≤1042)
  (hb:SquareBand H.totalDegree (Raw.index H))
  (hj:altitude (131071+D.natDegree) H<(H.totalDegree+Raw.index H)*178305+1)
  (hgrand:264940000000000000≤fam.labels.card)
  (hw₇:Raw.index H=7→(H.totalDegree=6∨H.totalDegree=7)→ Clipped.endWeight H=2 →
   Widespread ρ fam E H→False)
  (hw:Clipped.endWeight H=2→ Widespread ρ fam E H→Banner.width (toE H)=8 →
   Bevel.topPair H≤3→False):False:=by
 have hu:Raw.index H≤12:=by
  unfold SquareBand at hb
  omega
 exact τ.square_leaf g hh hn ht hu (routeAll hb) hj hgrand hw₇ hw

end Aster71.Swell
end
end
