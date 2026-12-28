import ProximityPrize.SubmissionLower.Slateord7_16
import ProximityPrize.SubmissionLower.Slateord9_25
import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.SeventhMeter
import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.QuadraticContact
import ProximityPrize.SubmissionLower.Slateord8_17
import ProximityPrize.SubmissionLower.Slateord9_13
import ProximityPrize.SubmissionLower.AffineSelect
import ProximityPrize.SubmissionLower.Slateord8_12
import ProximityPrize.SubmissionLower.QuadraticFive
import ProximityPrize.SubmissionLower.QuadraticFour
import ProximityPrize.SubmissionLower.QuadraticSeven
import ProximityPrize.SubmissionLower.QuadraticSix
import ProximityPrize.SubmissionLower.QuadraticThree
set_option linter.all false
set_option Elab.async false

section AgMerge_QuadraticTwo
set_option maxRecDepth 38000
set_option maxHeartbeats 6000000
set_option linter.style.longLine false
namespace Aster71.Bevel.Spot
open Swell
private def ns_small6_2_2 : List Node := [⟨1,3940068⟩,⟨37,3957170⟩,⟨74,3988789⟩,⟨111,3988789⟩,⟨148,3988934⟩,⟨185,3989504⟩,⟨222,3990405⟩,⟨444,4002732⟩,⟨666,4026805⟩,⟨888,4062386⟩,⟨1110,4109153⟩,⟨1332,4166716⟩,⟨1554,4234626⟩,⟨1777,4312759⟩,⟨1999,4399889⟩,⟨2221,4495798⟩,⟨2443,4599935⟩,⟨2665,4711752⟩,⟨2887,4830712⟩,⟨3109,4956297⟩,⟨3332,5088618⟩,⟨3554,5226017⟩,⟨3776,5368635⟩,⟨3998,5516061⟩,⟨4220,5667913⟩,⟨4442,5823840⟩,⟨4664,5983518⟩,⟨4886,6146649⟩,⟨5109,6313717⟩,⟨5331,6482973⟩,⟨5553,6654931⟩,⟨5775,6829383⟩,⟨5997,7006140⟩,⟨6219,7185028⟩,⟨6441,7365889⟩,⟨6664,7549405⟩,⟨6886,7733799⟩,⟨7108,7919769⟩,⟨7330,8107203⟩,⟨7552,8296002⟩,⟨7774,8486073⟩,⟨7996,8677330⟩,⟨8218,8869696⟩,⟨8441,9063972⟩,⟨8663,9258350⟩,⟨8885,9453638⟩,⟨9107,9649780⟩,⟨9329,9846724⟩,⟨9551,10044423⟩,⟨9773,10242831⟩,⟨9996,10442807⟩,⟨10218,10642519⟩,⟨10440,10842826⟩,⟨10662,11043695⟩,⟨10884,11245098⟩,⟨11106,11447003⟩,⟨11328,11649387⟩,⟨11550,11852222⟩,⟨11773,12056404⟩,⟨11995,12260079⟩,⟨12217,12464142⟩,⟨12439,12668574⟩,⟨12661,12873356⟩,⟨12883,13078473⟩,⟨13105,13283909⟩,⟨13328,13490576⟩,⟨13550,13696607⟩,⟨13772,13902916⟩,⟨13994,14109489⟩,⟨14216,14316316⟩,⟨14438,14523385⟩,⟨14660,14730686⟩,⟨14882,14938209⟩,⟨15105,15146882⟩,⟨15327,15354824⟩,⟨15549,15562963⟩,⟨15771,15771289⟩,⟨15993,15979797⟩,⟨16215,16193300⟩,⟨16437,16408298⟩,⟨16660,16624268⟩,⟨16882,16839272⟩,⟨17104,17054280⟩,⟨17326,17269291⟩,⟨17548,17484305⟩,⟨17770,17699321⟩,⟨17992,17914340⟩,⟨18214,18129362⟩,⟨18437,18345355⟩,⟨18659,18560381⟩,⟨18881,18775410⟩,⟨19103,18990441⟩,⟨19325,19205474⟩,⟨19547,19420509⟩,⟨19769,19635546⟩,⟨19992,19851554⟩]
theorem card_small6_2_2 : Swell.CardD 2 6 56000 19992 3199 9096 2 297360 678 72080229204420082000 := by
  have hp : Swell.pageMix 2 6 56000 19992 297360 678 0 3939594 ns_small6_2_2=true := by decide +kernel
  exact Swell.cardD (cuts:=[4, 6398, 16793, 18193]) hp (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private theorem pass_small6_2_2_0_p0 : Coverage 2 6 56000 19992 3199 9096 2 2 297360 678 72080229204420082000 262142 1055262 0 6 :=
  agree (xs:=[⟨43997,972,474080,112217589725292278,0,0,0,0⟩,⟨44299,938,550246,114710014391384834,0,3,187943111957183,49183934656092⟩,⟨44473,910,602611,116466151799164047,0,4,184758331587699,137146468138314⟩,⟨44740,910,654977,118236603934187818,0,4,191836261422325,104079133775820⟩,⟨44978,911,700799,119801323904733096,0,4,187869646027784,69088018861276⟩,⟨45154,911,735167,120986197777694127,0,4,194479311635312,46021765205325⟩,⟨45191,883,767388,122055089146230194,0,5,196920383370666,156372560595466⟩,⟨45365,884,801623,123208304436898312,0,5,191787142853501,127249639677628⟩,⟨45540,885,835859,124372460716251035,0,5,187409458779104,99869401337230⟩,⟨45689,885,865817,125396491116072517,0,5,194247425679712,81314581877954⟩,⟨45824,886,892032,126292913163459924,0,5,187950781871702,59883213819459⟩,⟨45655,832,916610,127089621640822991,0,6,554790223376558,502205107256267⟩,⟨45775,833,941189,127921837800140681,0,6,548751751702237,445287228083024⟩,⟨46038,859,965769,128781312762033514,0,6,199528332365805,143199391916800⟩,⟨46162,860,990350,129611416695291985,0,6,192936754098030,120377184639020⟩,⟨46273,860,1013396,130392976899139538,0,6,199735639526182,107059686452725⟩,⟨46384,861,1035003,131134633815876433,0,6,192414174204873,87275752905487⟩,⟨46482,861,1055261,131829258595799273,0,6,198538819149991,74711076179008⟩]) (by decide +kernel)

private theorem pass_small6_2_2_0_p1 : Coverage 2 6 56000 19992 3199 9096 2 2 297360 678 72080229204420082000 1055262 1325577 0 6 :=
  agree (xs:=[⟨46253,810,1074254,132442235782459630,0,7,543279547838975,534703762129755⟩,⟨46339,810,1093248,133080755101854305,0,7,550051102867707,501513726038423⟩,⟨46426,810,1112243,133729045787981716,0,7,556416302425831,466999227946563⟩,⟨46519,811,1131239,134375496251969415,0,7,549765933614442,421579352344927⟩,⟨46613,813,1149049,134980790739487136,0,7,527979552697172,369002005879217⟩,⟨46858,837,1166860,135603012846132871,0,7,194925968429925,122988720620382⟩,⟨46941,837,1184672,136203087053901025,0,7,200917468252104,113117245881620⟩,⟨47027,838,1201372,136775907705345269,0,7,192480761550579,96105277701691⟩,⟨47105,838,1218073,137342614380364010,0,7,198187991864299,86328476818117⟩,⟨47181,839,1232688,137843581643159436,0,7,189034215427670,71802196115737⟩,⟨47246,839,1246391,138317659829803602,0,7,193845370634054,63496811412718⟩,⟨47302,839,1258383,138727251888069541,0,7,198019822416674,55805627520281⟩,⟨47363,840,1269627,139119393806169066,0,7,188157187675750,44955631773739⟩,⟨47409,840,1279467,139456451100803957,0,7,191217978174597,38509257208906⟩,⟨46249,680,1287463,139681521817027332,0,8,1152977501711420,678739502197671⟩,⟨46272,678,1297459,139997977295373209,0,8,1169858772005661,644068517345218⟩,⟨46320,678,1309955,140399337923764290,0,8,1173027773156967,589896794432589⟩,⟨46387,679,1325576,140898012299026349,0,8,1169751837965518,518544585550151⟩]) (by decide +kernel)

private theorem pass_small6_2_2_0_p2 : Coverage 2 6 56000 19992 3199 9096 2 2 297360 678 72080229204420082000 1325577 1426825 0 6 :=
  agree (xs:=[⟨46458,679,1344126,141494100049586470,0,8,1174455362306385,437522076861399⟩,⟨46534,678,1366154,142199638421667576,0,8,1187251549022074,342524137119256⟩,⟨46634,678,1392313,143045325970389732,0,8,1193952133658649,225314377029775⟩,⟨46749,678,1422649,144022876674882429,0,8,1201700812436475,87712643986356⟩,⟨46765,678,1426824,144159001957368569,0,8,1202782557721517,68635651706528⟩]) (by decide +kernel)

theorem plan_small6_2_2 : PlanD 2 6 2 :=
  ⟨56000,19992,3199,9096,297360,678,72080229204420082000,card_small6_2_2,(Coverage.join pass_small6_2_2_0_p0 (Coverage.join pass_small6_2_2_0_p1 pass_small6_2_2_0_p2))⟩

private def ns_small6_2_3 : List Node := [⟨1,3940068⟩,⟨37,3957170⟩,⟨74,3988789⟩,⟨111,3988789⟩,⟨148,3988934⟩,⟨185,3989504⟩,⟨222,3990405⟩,⟨444,4002732⟩,⟨666,4026805⟩,⟨888,4062386⟩,⟨1110,4109153⟩,⟨1332,4166716⟩,⟨1554,4234626⟩,⟨1777,4312759⟩,⟨1999,4399889⟩,⟨2221,4495798⟩,⟨2443,4599935⟩,⟨2665,4711752⟩,⟨2887,4830712⟩,⟨3109,4956297⟩,⟨3332,5088618⟩,⟨3554,5226017⟩,⟨3776,5368635⟩,⟨3998,5516061⟩,⟨4220,5667913⟩,⟨4442,5823840⟩,⟨4664,5983518⟩,⟨4886,6146649⟩,⟨5109,6313717⟩,⟨5331,6482973⟩,⟨5553,6654931⟩,⟨5775,6829383⟩,⟨5997,7006140⟩,⟨6219,7185028⟩,⟨6441,7365889⟩,⟨6664,7549405⟩,⟨6886,7733799⟩,⟨7108,7919769⟩,⟨7330,8107203⟩,⟨7552,8296002⟩,⟨7774,8486073⟩,⟨7996,8677330⟩,⟨8218,8869696⟩,⟨8441,9063972⟩,⟨8663,9258350⟩,⟨8885,9453638⟩,⟨9107,9649780⟩,⟨9329,9846724⟩,⟨9551,10044423⟩,⟨9773,10242831⟩,⟨9996,10442807⟩,⟨10218,10642519⟩,⟨10440,10842826⟩,⟨10662,11043695⟩,⟨10884,11245098⟩,⟨11106,11447003⟩,⟨11328,11649387⟩,⟨11550,11852222⟩,⟨11773,12056404⟩,⟨11995,12260079⟩,⟨12217,12464142⟩,⟨12439,12668574⟩,⟨12661,12873356⟩,⟨12883,13078473⟩,⟨13105,13283909⟩,⟨13328,13490576⟩,⟨13550,13696607⟩,⟨13772,13902916⟩,⟨13994,14109489⟩,⟨14216,14316316⟩,⟨14438,14523385⟩,⟨14660,14730686⟩,⟨14882,14938209⟩,⟨15105,15146882⟩,⟨15327,15354824⟩,⟨15549,15562963⟩,⟨15771,15771289⟩,⟨15993,15979797⟩,⟨16215,16193300⟩,⟨16437,16408298⟩,⟨16660,16624268⟩,⟨16882,16839272⟩,⟨17104,17054280⟩,⟨17326,17269291⟩,⟨17548,17484305⟩,⟨17770,17699321⟩,⟨17992,17914340⟩,⟨18214,18129362⟩,⟨18437,18345355⟩,⟨18659,18560381⟩,⟨18881,18775410⟩,⟨19103,18990441⟩,⟨19325,19205474⟩,⟨19547,19420509⟩,⟨19769,19635546⟩,⟨19992,19851554⟩]
theorem card_small6_2_3 : Swell.CardD 2 6 56000 19992 3199 8517 3 297360 678 73515301567209108092 := by
  have hp : Swell.pageMix 2 6 56000 19992 297360 678 0 3939594 ns_small6_2_3=true := by decide +kernel
  exact Swell.cardD (cuts:=[6, 9597, 17035]) hp (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private theorem pass_small6_2_3_0_p0 : Coverage 2 6 56000 19992 3199 8517 2 3 297360 678 73515301567209108092 262142 1094492 0 6 :=
  agree (xs:=[⟨44058,956,494080,113733557743857379,0,0,0,0⟩,⟨44352,923,570186,116197109338833989,0,3,181814736624978,33750414709643⟩,⟨44546,896,627267,118082489101909671,0,4,179370103481288,116276089343983⟩,⟨44815,896,680782,119885685486859168,0,4,185735895189121,82485913017357⟩,⟨45038,897,724264,121365595329038580,0,4,182045657521752,50651031962066⟩,⟨45093,870,759594,122532917239000417,0,5,182377951374643,150246972575637⟩,⟨45277,870,797133,123791893839089742,0,5,190884482738097,129920197657066⟩,⟨45465,871,834673,125053413083032916,0,5,186218616914416,100077304723815⟩,⟨45631,872,867522,126167890649459534,0,5,182002910522952,75005105703794⟩,⟨45771,872,896266,127140632501853372,0,5,187526076036435,56719083850009⟩,⟨45626,821,923215,128009811148042606,0,6,528955117748595,465491157621989⟩,⟨45750,821,950165,128915208997887730,0,6,537314181631308,417608131385520⟩,⟨46024,847,977116,129845620930696370,0,6,185785135208252,125294265131386⟩,⟨46152,847,1004068,130750807277819187,0,6,193404146248700,110547957877193⟩,⟨46278,848,1029337,131603207757023444,0,6,186736268516207,88736484409576⟩,⟨46391,848,1053028,132408594445094304,0,6,193624308437813,74511057323067⟩,⟨46496,849,1073759,133114383147503030,0,6,185740451391495,56788351814748⟩,⟨46268,798,1094491,133768744626737352,0,7,544474726127038,493847698808668⟩]) (by decide +kernel)

private theorem pass_small6_2_3_0_p1 : Coverage 2 6 56000 19992 3199 8517 2 3 297360 678 73515301567209108092 1094492 1416987 0 6 :=
  agree (xs:=[⟨46367,799,1115224,134462565538262458,0,7,538906210204100,446174805594852⟩,⟨46460,799,1135958,135162597566254519,0,7,544982733014594,408100892853663⟩,⟨46729,825,1156693,135882738050947307,0,7,183698047914542,123029003823136⟩,⟨46825,825,1177429,136579396449223663,0,7,190436908230494,112478397133772⟩,⟨46915,825,1196870,137235008704435608,0,7,196823042472734,101653563386472⟩,⟨47006,826,1215097,137848368705756748,0,7,188539331833654,84266028349404⟩,⟨47086,826,1232186,138434100835296405,0,7,194299274602514,74174139429367⟩,⟨47167,827,1248208,138975161123898666,0,7,185315151450876,59418140830036⟩,⟨47232,827,1262229,139453261501945183,0,7,190052412887976,50771944148856⟩,⟨47289,827,1274499,139873550085205746,0,7,194236477512752,42798207006889⟩,⟨46223,679,1282552,140117778971310488,0,8,1076732972500637,654027053620334⟩,⟨46254,678,1292619,140436929709080168,0,8,1086389201917599,618172298106524⟩,⟨46302,678,1305204,140836557635656615,0,8,1089422287927833,567597223903257⟩,⟨46359,678,1320149,141312035482870144,0,8,1093034184936147,507164459421246⟩,⟨46430,678,1338831,141905970189595433,0,8,1097548647592009,431041062800951⟩,⟨46514,678,1361016,142611003074973341,0,8,1102911955893444,339808997885306⟩,⟨46615,678,1387361,143460206629167953,0,8,1109392873254899,230313792985069⟩,⟨46728,678,1416986,144414656869384253,0,8,1116685793969890,105630713016782⟩]) (by decide +kernel)

private theorem pass_small6_2_3_0_p2 : Coverage 2 6 56000 19992 3199 8517 2 3 297360 678 73515301567209108092 1416987 1426825 0 6 :=
  agree (xs:=[⟨46765,678,1426824,144728618644071934,0,8,1119083444435927,63859440785663⟩]) (by decide +kernel)

theorem plan_small6_2_3 : PlanD 2 6 3 :=
  ⟨56000,19992,3199,8517,297360,678,73515301567209108092,card_small6_2_3,(Coverage.join pass_small6_2_3_0_p0 (Coverage.join pass_small6_2_3_0_p1 pass_small6_2_3_0_p2))⟩

end Aster71.Bevel.Spot
end AgMerge_QuadraticTwo

section AgMerge_PlaneCap
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

theorem edge_four (h : lineX α^m ∣ tube α β H) (hm : n+2 ≤ m) (hn : n+4≤14)
    (ho : Raw.index H ≤ 6) :
    Sharp α β (pd 2 (pd 2 H)) 2 (n+2) ∧
      Sharp α β (pd 3 H) 3 (n+3) := by
  have s11_ : Back α (pd 1 (pd 1 (tube α β (H)))) 2 (n+2) := front (r:=2) (n:=(n+2)) (partial_local 1 (partial_local 1 h)) (by omega)
  have s_ : Sharp α β (H) 6 (n+4) := front (r:=6) (n:=(n+4)) h (by omega)
  have s_0 : Sharp α β (pd 0 (H)) 6 (n+3) := Sharp.down (n:=(n+3)) (r:=6) s_ ho (by omega)
  have s_00 : Sharp α β (pd 0 (pd 0 (H))) 6 (n+2) := Sharp.down (n:=(n+2)) (r:=6) s_0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6)) (by omega)
  have s1_ : Back α (pd 1 (tube α β (H))) 4 (n+3) := front (r:=4) (n:=(n+3)) (partial_local 1 h) (by omega)
  have s_2 : Sharp α β (pd 2 (H)) 4 (n+3) := back2_ (r:=4) (n:=(n+3)) s1_ s_0
  have s_02 : Sharp α β (pd 0 (pd 2 (H))) 4 (n+2) := Sharp.down (n:=(n+2)) (r:=4) s_2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4)) (by omega)
  have s_20 : Sharp α β (pd 2 (pd 0 (H))) 4 (n+2) := by rw [pderiv_comm 2 0 (H)];exact s_02
  have s1_0 : Back α (pd 1 (tube α β (pd 0 (H)))) 4 (n+2) := merge2 (r:=4) (n:=(n+2)) s_00 s_20
  have s1_2 : Back α (pd 1 (tube α β (pd 2 (H)))) 2 (n+2) := back2_1 (r:=2) (n:=(n+2)) s11_ s1_0
  have s_22 : Sharp α β (pd 2 (pd 2 (H))) 2 (n+2) := back2_ (r:=2) (n:=(n+2)) s1_2 s_02
  have s2_ : Back α (pd 2 (tube α β (H))) 3 (n+3) := front (r:=3) (n:=(n+3)) (partial_local 2 h) (by omega)
  have s_3 : Sharp α β (pd 3 (H)) 3 (n+3) := back3_ (r:=3) (n:=(n+3)) s2_ s_0
  exact ⟨s_22,s_3⟩

theorem fourth_extract (h : lineX α^m ∣ tube α β H) (hm : n+2 ≤ m) (hn : n+4≤14)
    (ho : Raw.index H ≤ 6) (hz : fourth H = 0) :
    lineX α ∣ tube α β (iter 0 (n+2) (pd 3 (pd 3 H))) := by
  obtain ⟨ha,hb⟩ := edge_four h hm hn ho
  obtain ⟨hc,hd⟩ := edge (n:=n+1) h hm hn ho
  have h₂ : Raw.index (pd 2 H) ≤ 4 := index_lo 2 ho
  have h₂₂ : Raw.index (pd 2 (pd 2 H)) ≤ 2 := index_lo 2 h₂
  have h₂₂₂ : Raw.index (pd 2 (pd 2 (pd 2 H))) ≤ 0 := index_lo 2 h₂₂
  have h₃ : Raw.index (pd 3 H) ≤ 3 := index_lo 3 ho
  have h₂₃ : Raw.index (pd 2 (pd 3 H)) ≤ 1 := index_lo 2 h₃
  have ea := (at_top h₂₂ (show n+2≤14 by omega) (by omega)).mp (ha _ le_rfl)
  have eb := (at_top h₃ (show n+3≤14 by omega) (by omega)).mp (hb _ le_rfl)
  have ec := (at_top h₂₂₂ (show n+1≤14 by omega) (by omega)).mp (hc _ le_rfl)
  have ed := (at_top h₂₃ (show n+1+1≤14 by omega) (by omega)).mp (hd _ le_rfl)
  rw [Nat.add_sub_cancel] at ea eb ed
  rw [Nat.sub_zero,iter_zero] at ec
  rw [fourth] at hz
  have eq := congrArg (fun P : Form k => tube α β (iter 0 n P)) hz
  simp only [iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0] at eq
  apply strip_unit (small_unit (n:=216) (by decide) (by decide))
  rw [Nat.cast_ofNat,eq_neg_of_add_eq_zero_right eq]
  exact dvd_neg.mpr (dvd_add (dvd_add (dvd_add
    (dvd_mul_of_dvd_right ea _) (dvd_mul_of_dvd_right ec _))
    (dvd_mul_of_dvd_right eb _)) (dvd_mul_of_dvd_right ed _))

theorem fourth_flat (h : lineX α^m ∣ tube α β H) (hm : n≤m) (hm₄ : 4≤m)
    (hn : n+2≤14) (ho : Raw.index H ≤ 6) (hz : fourth H=0)
    (hd : (pd 3 (pd 3 H)).totalDegree ≤ n) :
    lineX α ∣ pd 3 (pd 3 H) := by
  have hr : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 ho)
  rw [←pow_one (lineX α)]
  apply lift_dvd (β:=β) hr hd (by omega)
  intro j hj
  rw [pow_one]
  by_cases he : j<2
  · have ht := (at_top hr (show j≤14 by omega) (Nat.zero_le j)).mp
      (from_order (partial_drop (partial_drop h)) (by omega))
    simpa only [Nat.sub_zero,iter_zero] using ht
  obtain ⟨i,rfl⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
  exact fourth_extract h (hj.trans hm) (by omega) ho hz

end Triple
end Aster71.Contact
end
end AgMerge_PlaneCap

section AgMerge_Reduction7101
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

theorem row11 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+2+2 ≤ 4+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (H))) n 6 + (-4) * pair α β (pd 0 (pd 2 (H))) n 4 + 4 * pair α β (pd 2 (pd 2 (H))) n 2 := by
  have hd : lineX α^(n+2+2) ∣ lineX α^4 * iter 0 n (pd 1 (pd 1 (tube α β H))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 h)))
  obtain ⟨b00,e00⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b02,e02⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 2 (H))) ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  obtain ⟨b22,e22⟩ := twice (α:=α) (β:=β) n 2 (pd 2 (pd 2 (H))) ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))
  apply clean_row (H:=1 * b00 + (-4) * b02 + 4 * b22) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero4 2 2 2 2 ho (by decide) (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 2]
  linear_combination 1 * lineX α^2 * e00 + (-4) * lineX α^2 * e02 + 4 * lineX α^2 * e22

theorem row1111 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+4+2 ≤ 2+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (pd 0 (pd 0 (H))))) n 6 + (-8) * pair α β (pd 0 (pd 0 (pd 0 (pd 2 (H))))) n 4 + 24 * pair α β (pd 0 (pd 0 (pd 2 (pd 2 (H))))) n 2 + (-32) * pair α β (pd 0 (pd 2 (pd 2 (pd 2 (H))))) n 0 := by
  have hd : lineX α^(n+4+2) ∣ lineX α^2 * iter 0 n (pd 1 (pd 1 (pd 1 (pd 1 (tube α β H))))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h)))))
  obtain ⟨b0000,e0000⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (pd 0 (pd 0 (H))))) ((index_lo 0 ((index_lo 0 ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b0002,e0002⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 0 (pd 0 (pd 2 (H))))) ((index_lo 0 ((index_lo 0 ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  obtain ⟨b0022,e0022⟩ := twice (α:=α) (β:=β) n 2 (pd 0 (pd 0 (pd 2 (pd 2 (H))))) ((index_lo 0 ((index_lo 0 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))).trans (by decide : 2 - (0:Coord).val ≤ 2))).trans (by decide : 2 - (0:Coord).val ≤ 2))
  obtain ⟨b0222,e0222⟩ := twice (α:=α) (β:=β) n 0 (pd 0 (pd 2 (pd 2 (pd 2 (H))))) ((index_lo 0 ((index_lo 2 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))).trans (by decide : 2 - (2:Coord).val ≤ 0))).trans (by decide : 0 - (0:Coord).val ≤ 0))
  apply clean_row (H:=1 * b0000 + (-8) * b0002 + 24 * b0022 + (-32) * b0222) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero4 2 2 2 2 ho (by decide) (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 4]
  linear_combination 1 * lineX α^4 * e0000 + (-8) * lineX α^4 * e0002 + 24 * lineX α^4 * e0022 + (-32) * lineX α^4 * e0222

theorem fourth_row9 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 9 ≤ m) (hz : fourth H = 0) :
    lineX α^2 ∣ tube α β (iter 0 7 (pd 3 (pd 3 H))) := by
  obtain ⟨b,e⟩ := rowbase (n:=9) ho h (by omega)
  obtain ⟨b1,e1⟩ := row1 (n:=8) ho h (by omega)
  obtain ⟨b11,e11⟩ := row11 (n:=7) ho h (by omega)
  obtain ⟨b1111,e1111⟩ := row1111 (n:=5) ho h (by omega)
  obtain ⟨b2,e2⟩ := row2 (n:=8) ho h (by omega)
  obtain ⟨b111,e111⟩ := row111 (n:=6) ho h (by omega)
  obtain ⟨b12,e12⟩ := row12 (n:=7) ho h (by omega)
  obtain ⟨b3,e3⟩ := row3 (n:=8) ho h (by omega)
  obtain ⟨b112,e112⟩ := row112 (n:=6) ho h (by omega)
  obtain ⟨b22,e22⟩ := row22 (n:=7) ho h (by omega)
  obtain ⟨b13,e13⟩ := row13 (n:=7) ho h (by omega)

  rw [fourth] at hz
  have ecrest := congrArg (fun P : Form k => tube α β (iter 0 5 P)) hz
  simp only [iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
    Nat.reduceAdd] at ecrest
  rw [show pd 1 (pd 1 (pd 2 (pd 2 H))) = iter 1 2 (pd 2 (pd 2 H)) by rfl,
    show pd 1 (pd 1 (pd 1 (pd 3 H))) = iter 1 3 (pd 3 H) by rfl] at ecrest
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one,show Nat.choose 5 1=5 by decide,
    show Nat.choose 5 2=10 by decide,
    show Nat.choose 5 3=10 by decide,
    show Nat.choose 5 4=5 by decide,
    show Nat.choose 5 5=1 by decide,
    show Nat.choose 5 6=0 by decide,
    show Nat.choose 6 1=6 by decide,
    show Nat.choose 6 2=15 by decide,
    show Nat.choose 6 3=20 by decide,
    show Nat.choose 6 4=15 by decide,
    show Nat.choose 6 5=6 by decide,
    show Nat.choose 6 6=1 by decide,
    show Nat.choose 7 1=7 by decide,
    show Nat.choose 7 2=21 by decide,
    show Nat.choose 7 3=35 by decide,
    show Nat.choose 7 4=35 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 6=7 by decide,
    show Nat.choose 8 2=28 by decide,
    show Nat.choose 8 3=56 by decide,
    show Nat.choose 8 4=70 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 9 5=126 by decide,
    show Nat.choose 9 6=84 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e11 e1111 e2 e111 e12 e3 e112 e22 e13
  apply strip_unit (small_unit (n:=1440) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨9 * b + (-20) * b1 + (-84) * b11 + (-14) * b1111 + (-96) * b2 + 112 * b111 + 336 * b12 + 69 * b3 + (-168) * b112 + (-44) * b22 + (-120) * b13,?_⟩
  linear_combination 9 * e + (-20) * e1 + (-84) * e11 + (-14) * e1111 + (-96) * e2 + 112 * e111 + 336 * e12 + 69 * e3 + (-168) * e112 + (-44) * e22 + (-120) * e13 + 14 * ecrest

theorem twice_fourth (h : lineX α^m ∣ tube α β H) (hm : 9 ≤ m)
    (ho : Raw.index H ≤ 6) (hz : fourth H = 0)
    (hd : (pd 3 (pd 3 H)).totalDegree ≤ 7) :
    lineX α^2 ∣ pd 3 (pd 3 H) := by
  have hr : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 ho)
  refine lift_dvd (β:=β) hr hd (by decide) ?_
  intro j hj
  by_cases hj₁ : j=7
  · rw [hj₁]
    exact fourth_row9 ho h hm hz
  by_cases hj₂ : j=6
  · rw [hj₂]
    exact twice8 ho h hm
  exact twice_low hr (partial_drop (partial_drop h)) (by omega)


end Triple
end Aster71.Contact
end
end AgMerge_Reduction7101

section AgMerge_Slateord9_19
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

theorem floor6w (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 7 ≤ m)  :
    lineX α^2 ∣ tube α β (iter 0 4 (pd 3 (pd 3 H))) := by
  obtain ⟨b22,e22⟩ := row22 (n:=4) ho h (by omega)
  obtain ⟨b23,e23⟩ := row23 (n:=4) ho h (by omega)
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 4 0=1 by decide,
    show Nat.choose 4 2=6 by decide,
    show Nat.choose 4 3=4 by decide,
    show Nat.choose 4 5=0 by decide,
    show Nat.choose 4 6=0 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e22 e23
  apply strip_unit (small_unit (n:=36) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨1 * b22 + (-2) * b23,?_⟩
  linear_combination 1 * e22 + (-2) * e23

theorem floor7t (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 7 ≤ m) (hz : crest H = 0) :
    lineX α^2 ∣ tube α β (iter 0 5 (pd 3 (pd 3 H))) := by
  obtain ⟨b,e⟩ := rowbase (n:=7) ho h (by omega)
  obtain ⟨b1,e1⟩ := row1 (n:=6) ho h (by omega)
  obtain ⟨b2,e2⟩ := row2 (n:=6) ho h (by omega)
  obtain ⟨b111,e111⟩ := row111 (n:=4) ho h (by omega)
  obtain ⟨b12,e12⟩ := row12 (n:=5) ho h (by omega)
  obtain ⟨b3,e3⟩ := row3 (n:=6) ho h (by omega)
  obtain ⟨b112,e112⟩ := row112 (n:=4) ho h (by omega)
  obtain ⟨b22,e22⟩ := row22 (n:=5) ho h (by omega)
  obtain ⟨b13,e13⟩ := row13 (n:=5) ho h (by omega)

  rw [crest,neg_eq_zero] at hz
  have ecrest := congrArg (fun P : Form k => tube α β (iter 0 4 P)) hz
  simp only [iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
    Nat.reduceAdd] at ecrest
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 4 1=4 by decide,
    show Nat.choose 4 2=6 by decide,
    show Nat.choose 4 3=4 by decide,
    show Nat.choose 4 4=1 by decide,
    show Nat.choose 4 5=0 by decide,
    show Nat.choose 4 6=0 by decide,
    show Nat.choose 5 1=5 by decide,
    show Nat.choose 5 2=10 by decide,
    show Nat.choose 5 3=10 by decide,
    show Nat.choose 5 4=5 by decide,
    show Nat.choose 5 5=1 by decide,
    show Nat.choose 5 6=0 by decide,
    show Nat.choose 6 2=15 by decide,
    show Nat.choose 6 3=20 by decide,
    show Nat.choose 6 4=15 by decide,
    show Nat.choose 6 5=6 by decide,
    show Nat.choose 6 6=1 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 6=7 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e2 e111 e12 e3 e112 e22 e13
  apply strip_unit (small_unit (n:=2268) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨2 * b + (-21) * b1 + (-42) * b2 + 35 * b111 + 210 * b12 + 49 * b3 + (-105) * b112 + (-42) * b22 + (-126) * b13,?_⟩
  linear_combination 2 * e + (-21) * e1 + (-42) * e2 + 35 * e111 + 210 * e12 + 49 * e3 + (-105) * e112 + (-42) * e22 + (-126) * e13 + 35 * ecrest

theorem floor7w (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 8 ≤ m)  :
    lineX α^2 ∣ tube α β (iter 0 5 (pd 3 (pd 3 H))) := by
  obtain ⟨b,e⟩ := rowbase (n:=7) ho h (by omega)
  obtain ⟨b3,e3⟩ := row3 (n:=6) ho h (by omega)
  obtain ⟨b22,e22⟩ := row22 (n:=5) ho h (by omega)
  obtain ⟨b23,e23⟩ := row23 (n:=5) ho h (by omega)
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 5 0=1 by decide,
    show Nat.choose 5 2=10 by decide,
    show Nat.choose 5 3=10 by decide,
    show Nat.choose 5 5=1 by decide,
    show Nat.choose 5 6=0 by decide,
    show Nat.choose 6 5=6 by decide,
    show Nat.choose 6 6=1 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 6=7 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e3 e22 e23
  apply strip_unit (small_unit (n:=756) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨(-1) * b + 7 * b3 + 21 * b22 + (-42) * b23,?_⟩
  linear_combination (-1) * e + 7 * e3 + 21 * e22 + (-42) * e23

theorem floor8t (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 8 ≤ m) (hz : crest H = 0) :
    lineX α^2 ∣ tube α β (iter 0 6 (pd 3 (pd 3 H))) := by
  obtain ⟨b,e⟩ := rowbase (n:=8) ho h (by omega)
  obtain ⟨b1,e1⟩ := row1 (n:=7) ho h (by omega)
  obtain ⟨b2,e2⟩ := row2 (n:=7) ho h (by omega)
  obtain ⟨b111,e111⟩ := row111 (n:=5) ho h (by omega)
  obtain ⟨b12,e12⟩ := row12 (n:=6) ho h (by omega)
  obtain ⟨b3,e3⟩ := row3 (n:=7) ho h (by omega)
  obtain ⟨b112,e112⟩ := row112 (n:=5) ho h (by omega)
  obtain ⟨b22,e22⟩ := row22 (n:=6) ho h (by omega)
  obtain ⟨b13,e13⟩ := row13 (n:=6) ho h (by omega)

  rw [crest,neg_eq_zero] at hz
  have ecrest := congrArg (fun P : Form k => tube α β (iter 0 5 P)) hz
  simp only [iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
    Nat.reduceAdd] at ecrest
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one 1,Nat.cast_zero,zero_mul,show Nat.choose 5 1=5 by decide,
    show Nat.choose 5 2=10 by decide,
    show Nat.choose 5 3=10 by decide,
    show Nat.choose 5 4=5 by decide,
    show Nat.choose 5 5=1 by decide,
    show Nat.choose 5 6=0 by decide,
    show Nat.choose 6 1=6 by decide,
    show Nat.choose 6 2=15 by decide,
    show Nat.choose 6 3=20 by decide,
    show Nat.choose 6 4=15 by decide,
    show Nat.choose 6 5=6 by decide,
    show Nat.choose 6 6=1 by decide,
    show Nat.choose 7 2=21 by decide,
    show Nat.choose 7 3=35 by decide,
    show Nat.choose 7 4=35 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 6=7 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 6=28 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e2 e111 e12 e3 e112 e22 e13
  apply strip_unit (small_unit (n:=504) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨1 * b + (-6) * b1 + (-10) * b2 + 7 * b111 + 42 * b12 + 10 * b3 + (-21) * b112 + (-7) * b22 + (-21) * b13,?_⟩
  linear_combination 1 * e + (-6) * e1 + (-10) * e2 + 7 * e111 + 42 * e12 + 10 * e3 + (-21) * e112 + (-7) * e22 + (-21) * e13 + 7 * ecrest

theorem crest_twice7 (h : lineX α^m ∣ tube α β H) (hm : 7 ≤ m)
    (ho : Raw.index H ≤ 6) (hz : crest H = 0)
    (hd : (pd 3 (pd 3 H)).totalDegree ≤ 5) :
    lineX α^2 ∣ pd 3 (pd 3 H) := by
  have hr : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 ho)
  refine lift_dvd (β:=β) hr hd (by decide) ?_
  intro j hj
  by_cases hj₁ : j=5
  · rw [hj₁]
    exact floor7t ho h hm hz
  by_cases hj₂ : j=4
  · rw [hj₂]
    exact floor6w ho h hm
  exact twice_low hr (partial_drop (partial_drop h)) (by omega)


theorem crest_twice8 (h : lineX α^m ∣ tube α β H) (hm : 8 ≤ m)
    (ho : Raw.index H ≤ 6) (hz : crest H = 0)
    (hd : (pd 3 (pd 3 H)).totalDegree ≤ 6) :
    lineX α^2 ∣ pd 3 (pd 3 H) := by
  have hr : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 ho)
  refine lift_dvd (β:=β) hr hd (by decide) ?_
  intro j hj
  by_cases hj₁ : j=6
  · rw [hj₁]
    exact floor8t ho h hm hz
  by_cases hj₂ : j=5
  · rw [hj₂]
    exact floor7w ho h hm
  exact twice_low hr (partial_drop (partial_drop h)) (by omega)


end Triple
end Aster71.Contact
end
end AgMerge_Slateord9_19

section AgMerge_Slateord6_2
set_option autoImplicit false

section SlopeEuler
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel

def residual (P : Polynomial k) (F : Form k) : Form k :=
  cc 12 * F - (xx 0 * pd 0 F + xx 1 * pd 1 F + xx 2 * pd 2 F + xx 3 * pd 3 F)
    + cc P * pd 0 F

theorem residual_order (h : lineX α^m ∣ tube α β H) :
    lineX α^m ∣ tube α β (residual (Polynomial.C β) H) := by
  have he : tube α β (residual (Polynomial.C β) H) =
      cc 12 * tube α β H - (xx 0 * pd 0 (tube α β H) + xx 1 * pd 1 (tube α β H) +
        xx 2 * pd 2 (tube α β H) + xx 3 * pd 3 (tube α β H)) := by
    simp [residual,tube_X,jet0,jet1,jet2,jet3,lead]
    ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right h _)
    (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 h) _)
    (dvd_mul_of_dvd_right (partial_local 1 h) _)) (dvd_mul_of_dvd_right (partial_local 2 h) _))
    (dvd_mul_of_dvd_right (partial_local 3 h) _))

theorem scale_coeff (i : Coord) (F : Form k) (x : Shape) :
    (xx i * pd i F).coeff x = (x i : Polynomial k)*F.coeff x := by
  simp only [coeff_X_mul',Finsupp.mem_support_iff]
  by_cases hx : x i = 0
  · simp [hx]
  have hv : Finsupp.single i 1 ≤ x := Finsupp.single_le_iff.mpr (by omega)
  rw [if_pos hx,coeff_pderiv,tsub_add_cancel_of_le hv,Finsupp.tsub_apply,
    Finsupp.single_eq_same,←Nat.cast_add_one,show x i-1+1=x i by omega,mul_comm]

theorem residual_coeff (P : Polynomial k) (F : Form k) (x : Shape) :
    (residual P F).coeff x =
      (12-(x.degree:Polynomial k))*F.coeff x+P*(pd 0 F).coeff x := by
  simp only [residual,MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_C_mul,scale_coeff,deg_eq,Nat.cast_add]
  ring

theorem residual_lower (hs : topSlope H=15)
    (ht : ∀ x∈H.support,Finsupp.weight Bevel.slope x=15 → x.degree=12)
    (P : Polynomial k) : topSlope (residual P H) ≤ 14 := by
  apply Finset.sup_le
  intro x hx
  have hm := mem_support_iff.mp hx
  rw [residual_coeff] at hm
  by_contra! he
  have hd := (weightedTotalDegree_pderiv_le_sub slope 0 H).trans (Nat.sub_le_sub_right hs.le _)
  rw [show slope 0=1 by decide] at hd
  have hz : (pd 0 H).coeff x = 0 := by
    apply MvPolynomial.notMem_support_iff.mp
    intro hh
    exact he.not_ge ((Finset.le_sup (f:=Finsupp.weight Bevel.slope) hh).trans hd)
  rw [hz,mul_zero,add_zero] at hm
  have hv := mem_support_iff.mpr (right_ne_zero_of_mul hm)
  have hw : Finsupp.weight Bevel.slope x ≤ 15 :=
    (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hv).trans hs.le
  rw [ht x hv (by omega),Nat.cast_ofNat,sub_self,zero_mul] at hm
  exact hm rfl

theorem residual_root {P : Polynomial k} (hs : topSlope H=15)
    (ht : ∀ x∈H.support,Finsupp.weight Bevel.slope x=15 → x.degree=12)
    (hy : y.degree=11) (hw : Finsupp.weight Bevel.slope y=14)
    (hp : P.eval α=β) (hm : 9≤m) (h : lineX α^m ∣ tube α β H) :
    localX α ∣ H.coeff y+P*(pd 0 H).coeff y := by
  have hv : localX α ∣ (residual (Polynomial.C β) H).coeff y := by
    by_cases hx : y∈(residual (Polynomial.C β) H).support
    · apply peak_zero (residual_order h) hx
      · exact le_antisymm (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hx)
          ((residual_lower hs ht _).trans hw.ge)
      rw [slope_eq,deg_eq] at hw
      rw [deg_eq] at hy
      omega
    rw [MvPolynomial.notMem_support_iff.mp hx]
    exact dvd_zero _
  rw [residual_coeff,hy,Nat.cast_ofNat,show (12:Polynomial k)-11=1 by ring,one_mul] at hv
  rw [localX,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def] at hv ⊢
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,hp] using hv

end Triple
end Aster71.Contact
end
end SlopeEuler

section ElevenEuler
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple.Eleven
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel

def residual (P : Polynomial k) (F : Form k) : Form k :=
  cc 11 * F - (xx 0 * pd 0 F + xx 1 * pd 1 F + xx 2 * pd 2 F + xx 3 * pd 3 F)
    + cc P * pd 0 F

theorem residual_order (h : lineX α^m ∣ tube α β H) :
    lineX α^m ∣ tube α β (residual (Polynomial.C β) H) := by
  have he : tube α β (residual (Polynomial.C β) H) =
      cc 11 * tube α β H - (xx 0 * pd 0 (tube α β H) + xx 1 * pd 1 (tube α β H) +
        xx 2 * pd 2 (tube α β H) + xx 3 * pd 3 (tube α β H)) := by
    simp [residual,tube_X,jet0,jet1,jet2,jet3,lead]
    ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right h _)
    (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 h) _)
    (dvd_mul_of_dvd_right (partial_local 1 h) _)) (dvd_mul_of_dvd_right (partial_local 2 h) _))
    (dvd_mul_of_dvd_right (partial_local 3 h) _))

theorem residual_coeff (P : Polynomial k) (F : Form k) (x : Shape) :
    (residual P F).coeff x =
      (11-(x.degree:Polynomial k))*F.coeff x+P*(pd 0 F).coeff x := by
  simp only [residual,MvPolynomial.coeff_add,MvPolynomial.coeff_sub,MvPolynomial.coeff_C_mul,scale_coeff,deg_eq,Nat.cast_add]
  ring

theorem residual_lower (hs : topSlope H=14)
    (ht : ∀ x∈H.support,Finsupp.weight Bevel.slope x=14 → x.degree=11)
    (P : Polynomial k) : topSlope (residual P H) ≤ 13 := by
  apply Finset.sup_le
  intro x hx
  have hm := mem_support_iff.mp hx
  rw [residual_coeff] at hm
  by_contra! he
  have hd := (weightedTotalDegree_pderiv_le_sub slope 0 H).trans (Nat.sub_le_sub_right hs.le _)
  rw [show slope 0=1 by decide] at hd
  have hz : (pd 0 H).coeff x = 0 := by
    apply MvPolynomial.notMem_support_iff.mp
    intro hh
    exact he.not_ge ((Finset.le_sup (f:=Finsupp.weight Bevel.slope) hh).trans hd)
  rw [hz,mul_zero,add_zero] at hm
  have hv := mem_support_iff.mpr (right_ne_zero_of_mul hm)
  have hw : Finsupp.weight Bevel.slope x ≤ 14 :=
    (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hv).trans hs.le
  rw [ht x hv (by omega),Nat.cast_ofNat,sub_self,zero_mul] at hm
  exact hm rfl

theorem residual_root {P : Polynomial k} (hs : topSlope H=14)
    (ht : ∀ x∈H.support,Finsupp.weight Bevel.slope x=14 → x.degree=11)
    (hy : y.degree=10) (hw : Finsupp.weight Bevel.slope y=13)
    (hp : P.eval α=β) (hm : 8≤m) (h : lineX α^m ∣ tube α β H) :
    localX α ∣ H.coeff y+P*(pd 0 H).coeff y := by
  have hv : localX α ∣ (residual (Polynomial.C β) H).coeff y := by
    by_cases hx : y∈(residual (Polynomial.C β) H).support
    · apply peak_zero (residual_order h) hx
      · exact le_antisymm (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hx)
          ((residual_lower hs ht _).trans hw.ge)
      rw [slope_eq,deg_eq] at hw
      rw [deg_eq] at hy
      omega
    rw [MvPolynomial.notMem_support_iff.mp hx]
    exact dvd_zero _
  rw [residual_coeff,hy,Nat.cast_ofNat,show (11:Polynomial k)-10=1 by ring,one_mul] at hv
  rw [localX,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def] at hv ⊢
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,hp] using hv

end Triple.Eleven
end Aster71.Contact
end
end ElevenEuler
end AgMerge_Slateord6_2

section AgMerge_Slateord6_20
set_option autoImplicit false

section SlopeJet
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv
def triad (α β : k) (H : Form k) (n : ℕ) : ℕ → Form k
  | 0 => term α β H n 0
  | 1 => term α β H n 1 + lineX α * term α β H n 0
  | r+2 => term α β H n (r+2) + lineX α * term α β H n (r+1) + lineX α^2 * term α β H n r

theorem triad_step :
    triad α β (pd 0 H) n (r+1) + triad α β (pd 1 H) n r =
      triad α β H (n+1) (r+1) := by
  cases r with
  | zero => rw [triad,triad,triad,←term_step,term_base];ring
  | succ r =>
    cases r with
    | zero => rw [triad,triad,triad,←term_step,←term_step,term_base];ring
    | succ r =>
      rw [triad,triad,triad,←term_step,←term_step,←term_step]
      ring

theorem thrice (n r : ℕ) (H : Form k) (ho : Raw.index H ≤ r) :
    ∃ B : Form k, lineX α^r * iter 0 n (tube α β H) =
      lineX α^n * (triad α β H n r + lineX α^3 * B) := by
  induction n generalizing r H with
  | zero =>
    cases r with
    | zero => exact ⟨0,by simp [triad,term]⟩
    | succ r =>
      cases r with
      | zero => exact ⟨0,by simp [triad,term]⟩
      | succ r =>
        cases r with
        | zero => exact ⟨0,by simp [triad,term]⟩
        | succ r =>
          refine ⟨lineX α^r * tube α β H,?_⟩
          simp [triad,term,Nat.choose_eq_zero_of_lt,pow_succ]
          ring
  | succ n ih =>
    have h0 : Raw.index (pd 0 H) ≤ r := index_lo 0 ho
    rw [iter_jet]
    cases r with
    | zero =>
      have h1 : pd 1 H = 0 := gone (show Raw.index H < (1:Coord).val by exact lt_of_le_of_lt ho (by decide))
      obtain ⟨B,hB⟩ := ih 0 _ h0
      refine ⟨B,?_⟩
      simp only [h1,map_zero,iter_null,pow_zero,one_mul,add_zero,triad,term_base] at hB ⊢
      rw [hB,pow_succ' (lineX α) n,mul_assoc]
    | succ r =>
      have h1 : Raw.index (pd 1 H) ≤ r := (index_lo 1 ho).trans (by simp)
      obtain ⟨B,hB⟩ := ih (r+1) _ h0
      obtain ⟨C',hC⟩ := ih r _ h1
      refine ⟨B+C',?_⟩
      rw [mul_add,show lineX α^(r+1)*(lineX α * iter 0 n (tube α β (pd 0 H))) =
        lineX α * (lineX α^(r+1)*iter 0 n (tube α β (pd 0 H))) by ring,
        hB,pow_succ' (lineX α) r,mul_assoc,hC,←triad_step,pow_succ' (lineX α) n]
      ring

theorem wide_clean (h : lineX α^(n+3) ∣ F)
    (e : F = lineX α^n * (G + lineX α^3 * H)) : lineX α^3 ∣ G := by
  rw [e,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))] at h
  exact (dvd_add_left (dvd_mul_right _ _)).mp h

theorem widebase (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+0+3 ≤ 6+m) : lineX α^3 ∣
      1 * triad α β (H) n 6 := by
  have hd : lineX α^(n+0+3) ∣ lineX α^6 * iter 0 n (tube α β H) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ h)
  obtain ⟨b,e⟩ := thrice (α:=α) (β:=β) n 6 (H) ho
  apply wide_clean (H:=1 * b) hd
  linear_combination 1 * lineX α^0 * e
theorem wide3 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+1+3 ≤ 3+m) : lineX α^3 ∣
      1 * triad α β (pd 0 (H)) n 6 := by
  have hd : lineX α^(n+1+3) ∣ lineX α^3 * iter 0 n (pd 3 (tube α β H)) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 3 h))
  obtain ⟨b0,e0⟩ := thrice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))
  apply wide_clean (H:=1 * b0) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 1]
  linear_combination 1 * lineX α^1 * e0

end Triple
end Aster71.Contact
end
end SlopeJet

section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
theorem five_double (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 9 ≤ m) (hz : iter 0 3 (iter 1 6 H)=0) :
    lineX α^2 ∣ tube α β (iter 0 4 (iter 1 5 H)) := by
  obtain ⟨B,hB⟩ := widebase (n:=9) ho h (by omega)
  obtain ⟨G,hG⟩ := wide3 (n:=8) ho h (by omega)
  simp only [triad,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 9 6=84 by decide,
    show Nat.choose 9 5=126 by decide,
    show Nat.choose 9 4=126 by decide,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 4=70 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG
  apply strip_unit (small_unit (n:=126) (by decide) (by decide))
  refine ⟨5*B-9*G,?_⟩
  apply mul_left_cancel₀ (lineX_ne α)
  linear_combination 5*hB-9*hG

theorem mixed_double (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 9 ≤ m) (hz : iter 0 3 (iter 1 6 H)=0) :
    lineX α^2 ∣ tube α β (iter 0 4 (iter 1 4 (pd 2 H))) := by
  obtain ⟨B,hB⟩ := rowbase (n:=9) ho h (by omega)
  obtain ⟨G,hG⟩ := row1 (n:=8) ho h (by omega)
  obtain ⟨U,hU⟩ := row13 (n:=7) ho h (by omega)
  simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 9 6=84 by decide,
    show Nat.choose 9 5=126 by decide,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 4=70 by decide,
    show Nat.choose 8 3=56 by decide,
    show Nat.choose 7 6=7 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 4=35 by decide,
    show Nat.choose 7 3=35 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG hU
  apply strip_unit (small_unit (n:=1260) (by decide) (by decide))
  refine ⟨8*B-45*G+72*U,?_⟩
  linear_combination 8*hB-45*hG+72*hU

theorem five_single (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 8 ≤ m) (hz₀ : iter 0 3 (iter 1 6 H)=0) (hj : j≤1) :
    lineX α ∣ tube α β (iter 0 j (iter 0 4 (iter 1 5 H))) := by
  have hz' : iter 0 4 (iter 1 6 H)=0 := by rw [iter_more,hz₀,map_zero]
  interval_cases j
  · rw [iter_zero]
    have hz := hz₀
    obtain ⟨B,hB⟩ := rowbase (n:=9) ho h (by omega)
    simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
      show Nat.choose 9 6=84 by decide,
      show Nat.choose 9 5=126 by decide,
      Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
    apply strip_unit (small_unit (n:=126) (by decide) (by decide))
    refine ⟨B,?_⟩
    apply mul_left_cancel₀ (lineX_ne α)
    linear_combination hB
  · rw [iter_one,←iter_more]
    have hz := hz'
    obtain ⟨B,hB⟩ := rowbase (n:=10) ho h (by omega)
    simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
      show Nat.choose 10 6=210 by decide,
      show Nat.choose 10 5=252 by decide,
      Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
    apply strip_unit (small_unit (n:=252) (by decide) (by decide))
    refine ⟨B,?_⟩
    apply mul_left_cancel₀ (lineX_ne α)
    linear_combination hB

theorem mixed_single (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 8 ≤ m) (hz₀ : iter 0 3 (iter 1 6 H)=0) (hj : j≤1) :
    lineX α ∣ tube α β (iter 0 j (iter 0 4 (iter 1 4 (pd 2 H)))) := by
  have hz' : iter 0 4 (iter 1 6 H)=0 := by rw [iter_more,hz₀,map_zero]
  interval_cases j
  · rw [iter_zero]
    have hz := hz₀
    obtain ⟨B,hB⟩ := row1 (n:=8) ho h (by omega)
    simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
      show Nat.choose 8 6=28 by decide,
      show Nat.choose 8 5=56 by decide,
      show Nat.choose 8 4=70 by decide,
      show Nat.choose 8 3=56 by decide,
      Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
    apply strip_unit (small_unit (n:=140) (by decide) (by decide))
    refine ⟨56*tube α β (iter 0 4 (iter 1 5 H)) -
      112*tube α β (iter 0 5 (iter 1 3 (pd 2 H))) - lineX α*B,?_⟩
    linear_combination -hB
  · rw [iter_one,←iter_more]
    have hz := hz'
    obtain ⟨B,hB⟩ := row1 (n:=9) ho h (by omega)
    simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
      show Nat.choose 9 6=84 by decide,
      show Nat.choose 9 5=126 by decide,
      show Nat.choose 9 4=126 by decide,
      show Nat.choose 9 3=84 by decide,
      Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
    apply strip_unit (small_unit (n:=252) (by decide) (by decide))
    refine ⟨126*tube α β (iter 0 5 (iter 1 5 H)) -
      168*tube α β (iter 0 6 (iter 1 3 (pd 2 H))) - lineX α*B,?_⟩
    linear_combination -hB


end Triple
end Aster71.Contact
end
end SlopeRows
end AgMerge_Slateord6_20

section AgMerge_QuadraticHigh
set_option maxHeartbeats 6200000
set_option maxRecDepth 38000
set_option linter.style.longLine false
set_option autoImplicit false

namespace Aster71.Bevel
open Swell Finset Banner

section FastCardC

private def polySum60 (c0 c1 c2 c3 c4 : ℤ) (n : ℕ) : ℤ :=
  let N : ℤ := n
  60 * c0 * N
  + 30 * c1 * N * (N - 1)
  + 10 * c2 * N * (N - 1) * (2 * N - 1)
  + 15 * c3 * N * (N - 1) * N * (N - 1)
  + 2 * c4 * N * (N - 1) * (2 * N - 1) * (3 * N * N - 3 * N - 1)

private theorem polySum60_eq (c0 c1 c2 c3 c4 : ℤ) (n : ℕ) :
    60 * ∑ k ∈ range n, (c0 + c1 * (k : ℤ) + c2 * (k : ℤ) ^ 2 + c3 * (k : ℤ) ^ 3 + c4 * (k : ℤ) ^ 4) =
      polySum60 c0 c1 c2 c3 c4 n := by
  induction n with
  | zero => simp [polySum60]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    simp only [polySum60, Nat.cast_succ]
    ring

private theorem polySum60_Ico (c0 c1 c2 c3 c4 : ℤ) {k0 k1 : ℕ} (h : k0 ≤ k1) :
    60 * ∑ k ∈ Ico k0 k1, (c0 + c1 * (k : ℤ) + c2 * (k : ℤ) ^ 2 + c3 * (k : ℤ) ^ 3 + c4 * (k : ℤ) ^ 4) =
      polySum60 c0 c1 c2 c3 c4 k1 - polySum60 c0 c1 c2 c3 c4 k0 := by
  have h1 := polySum60_eq c0 c1 c2 c3 c4 k1
  have h0 := polySum60_eq c0 c1 c2 c3 c4 k0
  have hsplit : ∑ k ∈ range k1, (c0 + c1 * (k : ℤ) + c2 * (k : ℤ) ^ 2 + c3 * (k : ℤ) ^ 3 + c4 * (k : ℤ) ^ 4) =
      ∑ k ∈ range k0, (c0 + c1 * (k : ℤ) + c2 * (k : ℤ) ^ 2 + c3 * (k : ℤ) ^ 3 + c4 * (k : ℤ) ^ 4) +
      ∑ k ∈ Ico k0 k1, (c0 + c1 * (k : ℤ) + c2 * (k : ℤ) ^ 2 + c3 * (k : ℤ) ^ 3 + c4 * (k : ℤ) ^ 4) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (sum_Ico_consecutive _ (Nat.zero_le k0) h).symm
  linarith

private theorem vol_mul_two_nat {a w t : ℕ} (ha : w ≤ a) (ht : t ≤ w) :
    2 * vol a w t = (w + 1 - t) * ((t + 6 - 3 * (t % 2)) / 6) *
      (2 * a + 1 + t % 2 + (t + 6 - 3 * (t % 2)) / 6 - w) := by
  unfold vol
  set r := t % 2
  set m := (t + 6 - 3 * r) / 6
  have heven : 2 ∣ (w + 1 - t) * m * (2 * a + 1 + r + m - w) := by
    by_cases hm : m % 2 = 0
    · refine ⟨(w + 1 - t) * (m / 2) * (2 * a + 1 + r + m - w), ?_⟩
      have : m = 2 * (m / 2) := by omega
      calc (w + 1 - t) * m * (2 * a + 1 + r + m - w)
          = (w + 1 - t) * (2 * (m / 2)) * (2 * a + 1 + r + m - w) := by rw [← this]
        _ = 2 * ((w + 1 - t) * (m / 2) * (2 * a + 1 + r + m - w)) := by ring
    · by_cases hw : (w + 1 - t) % 2 = 0
      · refine ⟨((w + 1 - t) / 2) * m * (2 * a + 1 + r + m - w), ?_⟩
        have : w + 1 - t = 2 * ((w + 1 - t) / 2) := by omega
        calc (w + 1 - t) * m * (2 * a + 1 + r + m - w)
            = (2 * ((w + 1 - t) / 2)) * m * (2 * a + 1 + r + m - w) := by rw [← this]
          _ = 2 * (((w + 1 - t) / 2) * m * (2 * a + 1 + r + m - w)) := by ring
      · have h3 : (2 * a + 1 + r + m - w) % 2 = 0 := by omega
        refine ⟨(w + 1 - t) * m * ((2 * a + 1 + r + m - w) / 2), ?_⟩
        have : 2 * a + 1 + r + m - w = 2 * ((2 * a + 1 + r + m - w) / 2) := by omega
        calc (w + 1 - t) * m * (2 * a + 1 + r + m - w)
            = (w + 1 - t) * m * (2 * ((2 * a + 1 + r + m - w) / 2)) := by rw [← this]
          _ = 2 * ((w + 1 - t) * m * ((2 * a + 1 + r + m - w) / 2)) := by ring
  exact Nat.mul_div_cancel' heven

private theorem vol_mul_two_int {a w t : ℕ} (ha : w ≤ a) (ht : t ≤ w) :
    2 * (vol a w t : ℤ) =
      ((w : ℤ) + 1 - t) * (((t + 6 - 3 * (t % 2)) / 6 : ℕ) : ℤ) *
      (2 * (a : ℤ) + 1 + ((t % 2 : ℕ) : ℤ) + (((t + 6 - 3 * (t % 2)) / 6 : ℕ) : ℤ) - w) := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (vol_mul_two_nat ha ht)
  set r : ℕ := t % 2
  set m : ℕ := (t + 6 - 3 * r) / 6
  have h1 : t ≤ w + 1 := by omega
  have h2 : w ≤ 2 * a + 1 + r + m := by omega
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub h1, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub h2, Nat.cast_add, Nat.cast_add, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  exact h

private def volRemSum120 (a w shift : ℕ) (A B : ℤ) (lo0 hi0 rem : ℕ) : ℤ :=
  let k0 := if lo0 > rem then (lo0 - rem + 5) / 6 else 0
  let k1 := if hi0 > rem then (hi0 - rem + 5) / 6 else 0
  if k0 < k1 then
    let r0 : ℕ := rem % 2
    let m0 : ℕ := (rem + 6 - 3 * r0) / 6
    let p0 : ℤ := (w : ℤ) + 1 - (rem : ℤ)
    let q0 : ℤ := 2 * (a : ℤ) + 1 + (r0 : ℤ) + (m0 : ℤ) - (w : ℤ)
    let d0 : ℤ := p0 * (m0 : ℤ) * q0
    let d1 : ℤ := p0 * ((m0 : ℤ) + q0) - 6 * (m0 : ℤ) * q0
    let d2 : ℤ := p0 - 6 * ((m0 : ℤ) + q0)
    let d3 : ℤ := -6
    let L0 : ℤ := A + B * ((shift : ℤ) + (rem : ℤ))
    let L1 : ℤ := 6 * B
    let c0 := d0 * L0
    let c1 := d0 * L1 + d1 * L0
    let c2 := d1 * L1 + d2 * L0
    let c3 := d2 * L1 + d3 * L0
    let c4 := d3 * L1
    polySum60 c0 c1 c2 c3 c4 k1 - polySum60 c0 c1 c2 c3 c4 k0
  else 0

private def volLinSum120 (a w shift : ℕ) (A B : ℤ) (r s : ℕ) : ℤ :=
  let lo := max r shift
  let hi := min s (w + 1 + shift)
  if lo < hi then
    let lo0 := lo - shift
    let hi0 := hi - shift
    volRemSum120 a w shift A B lo0 hi0 0
    + volRemSum120 a w shift A B lo0 hi0 1
    + volRemSum120 a w shift A B lo0 hi0 2
    + volRemSum120 a w shift A B lo0 hi0 3
    + volRemSum120 a w shift A B lo0 hi0 4
    + volRemSum120 a w shift A B lo0 hi0 5
  else 0

private theorem sum_Ico_mod6 (f : ℕ → ℤ) (lo0 hi0 : ℕ) :
    ∑ u ∈ Ico lo0 hi0, f u =
      ∑ rem ∈ range 6,
        ∑ k ∈ Ico (if lo0 > rem then (lo0 - rem + 5) / 6 else 0)
                  (if hi0 > rem then (hi0 - rem + 5) / 6 else 0),
          f (6 * k + rem) := by
  have hbij : ∑ u ∈ Ico lo0 hi0, f u =
      ∑ rem ∈ range 6, ∑ u ∈ (Ico lo0 hi0).filter (fun u => u % 6 = rem), f u := by
    rw [← sum_fiberwise_of_maps_to (g := fun u => u % 6) (t := range 6)]
    intro u _; exact mem_range.mpr (Nat.mod_lt u (by decide))
  rw [hbij]
  refine sum_congr rfl fun rem hrem => ?_
  rw [mem_range] at hrem
  refine sum_nbij' (fun u => u / 6) (fun k => 6 * k + rem) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_filter, mem_Ico] at hu
    rw [mem_Ico]
    split_ifs <;> omega
  · intro k hk
    rw [mem_Ico] at hk
    rw [mem_filter, mem_Ico]
    split_ifs at hk <;> omega
  · intro u hu
    rw [mem_filter] at hu
    omega
  · intro k _; omega
  · intro u hu
    rw [mem_filter] at hu
    congr 1; omega

private theorem volRemSum120_eq {a w shift : ℕ} (ha : w ≤ a) (A B : ℤ)
    {lo0 hi0 rem : ℕ} (hhi : hi0 ≤ w + 1) (hrem : rem < 6) :
    120 * ∑ k ∈ Ico (if lo0 > rem then (lo0 - rem + 5) / 6 else 0)
                    (if hi0 > rem then (hi0 - rem + 5) / 6 else 0),
        (vol a w (6 * k + rem) : ℤ) * (A + B * ((shift : ℤ) + (6 * k + rem : ℕ))) =
      volRemSum120 a w shift A B lo0 hi0 rem := by
  set k0 := if lo0 > rem then (lo0 - rem + 5) / 6 else 0
  set k1 := if hi0 > rem then (hi0 - rem + 5) / 6 else 0
  unfold volRemSum120
  change 120 * ∑ k ∈ Ico k0 k1, _ = if k0 < k1 then _ else 0
  by_cases hlt : k0 < k1
  · rw [if_pos hlt]
    dsimp only
    rw [← polySum60_Ico _ _ _ _ _ (le_of_lt hlt)]
    rw [show (120 : ℤ) = 60 * 2 by norm_num, mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    have hu : 6 * k + rem ≤ w := by
      have hk1 : k < k1 := hk.2
      dsimp only [k1] at hk1
      split_ifs at hk1 <;> omega
    have hmod2 : (6 * k + rem) % 2 = rem % 2 := by omega
    have hdiv6 : (6 * k + rem + 6 - 3 * (rem % 2)) / 6 =
        k + (rem + 6 - 3 * (rem % 2)) / 6 := by omega
    have hv := vol_mul_two_int ha hu
    rw [hmod2, hdiv6] at hv
    have hcast1 : ((6 * k + rem : ℕ) : ℤ) = 6 * (k : ℤ) + (rem : ℤ) := by push_cast; ring
    have hcast2 : ((k + (rem + 6 - 3 * (rem % 2)) / 6 : ℕ) : ℤ) =
        (k : ℤ) + (((rem + 6 - 3 * (rem % 2)) / 6 : ℕ) : ℤ) := Nat.cast_add _ _
    rw [hcast1, hcast2] at hv
    rw [hcast1]
    calc 2 * ((vol a w (6 * k + rem) : ℤ) * (A + B * ((shift : ℤ) + (6 * (k : ℤ) + (rem : ℤ)))))
        = (2 * (vol a w (6 * k + rem) : ℤ)) * (A + B * ((shift : ℤ) + (6 * (k : ℤ) + (rem : ℤ)))) := by ring
      _ = _ := by rw [hv]; ring
  · rw [if_neg hlt]
    have hempty : Ico k0 k1 = ∅ := Ico_eq_empty hlt
    rw [hempty, sum_empty, mul_zero]

private theorem volLinSum120_eq {a w shift : ℕ} (ha : w ≤ a) (A B : ℤ) {r s : ℕ}
    (hs : s ≤ w + 1 + shift) :
    120 * ∑ t ∈ Ico r s, (if shift ≤ t then (vol a w (t - shift) : ℤ) else 0) * (A + B * (t : ℤ)) =
      volLinSum120 a w shift A B r s := by
  unfold volLinSum120
  set lo := max r shift
  set hi := min s (w + 1 + shift)
  have hhi_eq : hi = s := min_eq_left hs
  by_cases hlt : lo < hi
  · rw [if_pos hlt]
    have hsplit : ∑ t ∈ Ico r s,
        (if shift ≤ t then (vol a w (t - shift) : ℤ) else 0) * (A + B * (t : ℤ)) =
        ∑ t ∈ Ico lo s, (vol a w (t - shift) : ℤ) * (A + B * (t : ℤ)) := by
      have hsub : Ico lo s ⊆ Ico r s := Ico_subset_Ico (le_max_left _ _) le_rfl
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun t ht => ?_
        rw [mem_Ico] at ht
        have : shift ≤ t := le_trans (le_max_right _ _) ht.1
        rw [if_pos this]
      · intro t ht hnot
        rw [mem_Ico] at ht hnot
        have : ¬ shift ≤ t := by omega
        rw [if_neg this, zero_mul]
    rw [hsplit]
    have hshift : ∑ t ∈ Ico lo s, (vol a w (t - shift) : ℤ) * (A + B * (t : ℤ)) =
        ∑ u ∈ Ico (lo - shift) (hi - shift),
          (vol a w u : ℤ) * (A + B * ((shift : ℤ) + (u : ℤ))) := by
      refine sum_nbij' (fun t => t - shift) (fun u => u + shift) ?_ ?_ ?_ ?_ ?_
      · intro t ht; rw [mem_Ico] at ht ⊢; omega
      · intro u hu; rw [mem_Ico] at hu ⊢; omega
      · intro t ht; rw [mem_Ico] at ht; omega
      · intro u _; omega
      · intro t ht
        rw [mem_Ico] at ht
        have hst : shift ≤ t := le_trans (le_max_right _ _) ht.1
        have : (shift : ℤ) + ((t - shift : ℕ) : ℤ) = (t : ℤ) := by omega
        rw [this]
    rw [hshift, sum_Ico_mod6]
    have hhi0 : hi - shift ≤ w + 1 := by omega
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [mul_add, mul_add, mul_add, mul_add, mul_add]
    rw [volRemSum120_eq ha A B hhi0 (by decide : 0 < 6),
        volRemSum120_eq ha A B hhi0 (by decide : 1 < 6),
        volRemSum120_eq ha A B hhi0 (by decide : 2 < 6),
        volRemSum120_eq ha A B hhi0 (by decide : 3 < 6),
        volRemSum120_eq ha A B hhi0 (by decide : 4 < 6),
        volRemSum120_eq ha A B hhi0 (by decide : 5 < 6)]
  · rw [if_neg hlt]
    have hzero : ∑ t ∈ Ico r s,
        (if shift ≤ t then (vol a w (t - shift) : ℤ) else 0) * (A + B * (t : ℤ)) = 0 := by
      refine sum_eq_zero fun t ht => ?_
      rw [mem_Ico] at ht
      have : ¬ shift ≤ t := by omega
      rw [if_neg this, zero_mul]
    rw [hzero, mul_zero]

private theorem countC_le_int {a w z t : ℕ}
    (ha : Clipped.Fits a w z) (hfits : Clipped.Fits (a - 16) (w - 6) (z - 2))
    (hz : 2 ≤ z) (hwt : t ≤ w) (h27 : w + 27 ≤ 2 * a) :
    (countC a w z 16 6 6 t : ℤ) ≤
      (vol a w t : ℤ)
      - (if 3 * (z + 1) ≤ t then (vol (a - (z + 1)) (w - 3 * (z + 1)) (t - 3 * (z + 1)) : ℤ) else 0)
      - (if 6 ≤ t then (vol (a - 16) (w - 6) (t - 6) : ℤ) else 0)
      + (if 3 * (z + 1) ≤ t then (vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) : ℤ) else 0) := by
  have h12 : (if 3 * (z + 1) ≤ t then vol (a - (z + 1)) (w - 3 * (z + 1)) (t - 3 * (z + 1)) else 0) ≤ vol a w t := by
    have hsz := row_size ha 0 t
    rw [slices, slices, Aster71.Swell.volume ha.tall, Aster71.Swell.volume ha.small] at hsz
    simp only [Nat.zero_le, if_true, Nat.sub_zero, Nat.zero_add] at hsz ⊢
    omega
  have hc1_eq : (volumeC a w z 0 t : ℤ) = (vol a w t : ℤ) -
      (if 3 * (z + 1) ≤ t then (vol (a - (z + 1)) (w - 3 * (z + 1)) (t - 3 * (z + 1)) : ℤ) else 0) := by
    unfold volumeC
    simp only [Nat.zero_le, if_true, Nat.sub_zero, Nat.zero_add]
    have := Nat.cast_sub (R := ℤ) h12
    split_ifs at this ⊢ <;> omega
  have hc2_le_c1 : volumeC (a - 16) (w - 6) (z - 2) 6 t ≤ volumeC a w z 0 t := by
    have h34 : (if 3 * (z + 1) ≤ t then vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) else 0) ≤
        (if 6 ≤ t then vol (a - 16) (w - 6) (t - 6) else 0) := by
      have hsz := row_size hfits 6 t
      rw [slices, slices, Aster71.Swell.volume hfits.tall, Aster71.Swell.volume hfits.small] at hsz
      rw [show z - 2 + 1 = z - 1 by omega, show 6 + 3 * (z - 1) = 3 * (z + 1) by omega] at hsz
      omega
    have hc2_eq : (volumeC (a - 16) (w - 6) (z - 2) 6 t : ℤ) =
        (if 6 ≤ t then (vol (a - 16) (w - 6) (t - 6) : ℤ) else 0) -
        (if 3 * (z + 1) ≤ t then (vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) : ℤ) else 0) := by
      unfold volumeC
      rw [show z - 2 + 1 = z - 1 by omega, show 6 + 3 * (z - 1) = 3 * (z + 1) by omega]
      have := Nat.cast_sub (R := ℤ) h34
      split_ifs at this ⊢ <;> omega
    suffices h2 : 2 * (volumeC (a - 16) (w - 6) (z - 2) 6 t : ℤ) ≤ 2 * (volumeC a w z 0 t : ℤ) by omega
    rw [hc1_eq, hc2_eq]
    by_cases h6 : 6 ≤ t
    · by_cases h3z : 3 * (z + 1) ≤ t
      · rw [if_pos h6, if_pos h3z, if_pos h3z]
        have hv1 := vol_mul_two_int (t := t) ha.tall hwt
        have hv2 := vol_mul_two_int (t := t - 3 * (z + 1)) ha.small (by have := ha.deep; omega)
        have hv3 := vol_mul_two_int (t := t - 6) hfits.tall (by omega)
        have hv4 := vol_mul_two_int (t := t - 3 * (z + 1)) hfits.small (by have := hfits.deep; omega)
        rw [show z - 2 + 1 = z - 1 by omega] at hv4
        have hmod3 : (t - 6) % 2 = t % 2 := by omega
        set m1n : ℕ := (t + 6 - 3 * (t % 2)) / 6
        set m2n : ℕ := (t - 3 * (z + 1) + 6 - 3 * ((t - 3 * (z + 1)) % 2)) / 6
        have hm3_eq : (((t - 6 + 6 - 3 * (t % 2)) / 6 : ℕ) : ℤ) = (m1n : ℤ) - 1 := by omega
        have hm_ge : (m2n : ℤ) ≤ (m1n : ℤ) := by
          have : m2n ≤ m1n := by omega
          exact_mod_cast this
        have hwf : (0 : ℤ) ≤ (w : ℤ) + 1 - t := by omega
        have ha1 : ((a - (z + 1) : ℕ) : ℤ) = (a : ℤ) - (z + 1) := by have := ha.tall; have := ha.deep; omega
        have hw1 : ((w - 3 * (z + 1) : ℕ) : ℤ) = (w : ℤ) - 3 * (z + 1) := by have := ha.deep; omega
        have ha3 : ((a - 16 : ℕ) : ℤ) = (a : ℤ) - 16 := by have := hfits.tall; omega
        have hw3 : ((w - 6 : ℕ) : ℤ) = (w : ℤ) - 6 := by omega
        have ha4 : ((a - 16 - (z - 1) : ℕ) : ℤ) = (a : ℤ) - (z + 1) - 14 := by have := hfits.tall; have := hfits.deep; omega
        have hw4 : ((w - 6 - 3 * (z - 1) : ℕ) : ℤ) = (w : ℤ) - 3 * (z + 1) := by have := ha.deep; omega
        have ht3 : ((t - 6 : ℕ) : ℤ) = (t : ℤ) - 6 := by omega
        have ht2 : ((t - 3 * (z + 1) : ℕ) : ℤ) = (t : ℤ) - 3 * (z + 1) := by omega
        have hdiff : 2 * (vol a w t : ℤ) - 2 * (vol (a - (z + 1)) (w - 3 * (z + 1)) (t - 3 * (z + 1)) : ℤ) -
            (2 * (vol (a - 16) (w - 6) (t - 6) : ℤ) - 2 * (vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) : ℤ)) =
            ((w : ℤ) + 1 - t) * (27 * (m1n : ℤ) + (2 * (a : ℤ) + 1 + ((t % 2 : ℕ) : ℤ) + (m1n : ℤ) - w - 27) - 28 * (m2n : ℤ)) := by
          rw [hv1, hv2, hv3, hv4, ha1, hw1, ha3, hw3, ha4, hw4, ht3, ht2, hmod3, hm3_eq]
          ring
        have hY : (28 : ℤ) * (m2n : ℤ) ≤ 27 * (m1n : ℤ) + (2 * (a : ℤ) + 1 + ((t % 2 : ℕ) : ℤ) + (m1n : ℤ) - w - 27) := by
          have : (2 * (a : ℤ) + 1 + ((t % 2 : ℕ) : ℤ) - w - 27) ≥ 0 := by omega
          nlinarith
        have hprod : 0 ≤ ((w : ℤ) + 1 - t) * (27 * (m1n : ℤ) + (2 * (a : ℤ) + 1 + ((t % 2 : ℕ) : ℤ) + (m1n : ℤ) - w - 27) - 28 * (m2n : ℤ)) :=
          mul_nonneg hwf (by linarith)
        linarith
      · rw [if_pos h6, if_neg h3z, if_neg h3z]
        have hv1 := vol_mul_two_int (t := t) ha.tall hwt
        have hv3 := vol_mul_two_int (t := t - 6) hfits.tall (by omega)
        have hmod3 : (t - 6) % 2 = t % 2 := by omega
        set m1n : ℕ := (t + 6 - 3 * (t % 2)) / 6
        have hm3_eq : (((t - 6 + 6 - 3 * (t % 2)) / 6 : ℕ) : ℤ) = (m1n : ℤ) - 1 := by omega
        have hwf : (0 : ℤ) ≤ (w : ℤ) + 1 - t := by omega
        have ha3 : ((a - 16 : ℕ) : ℤ) = (a : ℤ) - 16 := by have := hfits.tall; omega
        have hw3 : ((w - 6 : ℕ) : ℤ) = (w : ℤ) - 6 := by omega
        have ht3 : ((t - 6 : ℕ) : ℤ) = (t : ℤ) - 6 := by omega
        have hdiff : 2 * (vol a w t : ℤ) - 2 * (vol (a - 16) (w - 6) (t - 6) : ℤ) =
            ((w : ℤ) + 1 - t) * (27 * (m1n : ℤ) + (2 * (a : ℤ) + 1 + ((t % 2 : ℕ) : ℤ) + (m1n : ℤ) - w - 27)) := by
          rw [hv1, hv3, ha3, hw3, ht3, hmod3, hm3_eq]
          ring
        have hinner : 0 ≤ 27 * (m1n : ℤ) + (2 * (a : ℤ) + 1 + ((t % 2 : ℕ) : ℤ) + (m1n : ℤ) - w - 27) := by
          have : (0 : ℤ) ≤ (m1n : ℤ) := Nat.cast_nonneg _
          have : (2 * (a : ℤ) + 1 + ((t % 2 : ℕ) : ℤ) - w - 27) ≥ 0 := by omega
          nlinarith
        have hprod := mul_nonneg hwf hinner
        linarith
    · have h3z : ¬ 3 * (z + 1) ≤ t := by omega
      rw [if_neg h6, if_neg h3z, if_neg h3z]
      omega
  have hc2_ge : (if 6 ≤ t then (vol (a - 16) (w - 6) (t - 6) : ℤ) else 0) -
      (if 3 * (z + 1) ≤ t then (vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) : ℤ) else 0) ≤
      (volumeC (a - 16) (w - 6) (z - 2) 6 t : ℤ) := by
    unfold volumeC
    rw [show z - 2 + 1 = z - 1 by omega, show 6 + 3 * (z - 1) = 3 * (z + 1) by omega]
    split_ifs <;> omega
  unfold countC
  rw [Nat.cast_sub hc2_le_c1, hc1_eq]
  linarith

private def countCLinSum120 (a w z : ℕ) (A B : ℤ) (r s : ℕ) : ℤ :=
  volLinSum120 a w 0 A B r s
  - volLinSum120 (a - (z + 1)) (w - 3 * (z + 1)) (3 * (z + 1)) A B r s
  - volLinSum120 (a - 16) (w - 6) 6 A B r s
  + volLinSum120 (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (3 * (z + 1)) A B r s

private def rowSeriesUB (a w z r i x : ℕ) : List Node → ℤ
  | [] => 0
  | ⟨j, y⟩ :: xs =>
    let s := max r (min (w + 1) (j + 1))
    let A : ℤ := (x : ℤ) * ((j : ℤ) - (i : ℤ)) - (i : ℤ) * ((y : ℤ) - (x : ℤ))
    let B : ℤ := (y : ℤ) - (x : ℤ)
    let num := countCLinSum120 a w z A B r s
    (num / 120) / ((j : ℤ) - (i : ℤ)) + rowSeriesUB a w z s j y xs

private theorem rowSeriesUB_ok {a w z : ℕ}
    (ha : Clipped.Fits a w z) (hfits : Clipped.Fits (a - 16) (w - 6) (z - 2))
    (hz : 2 ≤ z) (h27 : w + 27 ≤ 2 * a) :
    ∀ (r i x : ℕ) (xs : List Node),
      r ≤ w + 1 →
      (xs = [] → r = w + 1) →
      (∀ p ∈ xs, p.1 ≤ w) →
      (match xs with | [] => True | ⟨j, y⟩ :: _ => i < j ∧ x ≤ y ∧ i ≤ r) →
      (∀ k, ∀ (p q : Node), xs[k]? = some p → xs[k+1]? = some q → p.1 < q.1 ∧ p.2 ≤ q.2) →
      (match xs.getLast? with | none => True | some p => p.1 = w) →
      ((∑ t ∈ Ico r (w + 1), countC a w z 16 6 6 t * bdr 6 6 i x xs t : ℕ) : ℤ) ≤
        rowSeriesUB a w z r i x xs := by
  intro r i x xs
  induction xs generalizing r i x with
  | nil =>
    intro hr hnil _ _ _ _
    have hrew := hnil rfl
    subst hrew
    simp [rowSeriesUB]
  | cons p xs ih =>
    rcases p with ⟨j, y⟩
    intro hr _ hmem hhead hchain hlast
    obtain ⟨hij, hxy, hir⟩ := hhead
    have hjw : j ≤ w := hmem ⟨j, y⟩ (by simp)
    set s := max r (min (w + 1) (j + 1))
    have hstop : stop w 6 6 j = min (w + 1) (j + 1) := by
      unfold stop radius; simp; omega
    have hrs : r ≤ s := le_max_left _ _
    have hsw : s ≤ w + 1 := max_le hr (min_le_left _ _)
    have hsplit : ∑ t ∈ Ico r (w + 1), countC a w z 16 6 6 t * bdr 6 6 i x (⟨j, y⟩ :: xs) t =
        ∑ t ∈ Ico r s, countC a w z 16 6 6 t * bdr 6 6 i x (⟨j, y⟩ :: xs) t +
        ∑ t ∈ Ico s (w + 1), countC a w z 16 6 6 t * bdr 6 6 i x (⟨j, y⟩ :: xs) t :=
      (sum_Ico_consecutive _ hrs hsw).symm
    have htail_eq : ∑ t ∈ Ico s (w + 1), countC a w z 16 6 6 t * bdr 6 6 i x (⟨j, y⟩ :: xs) t =
        ∑ t ∈ Ico s (w + 1), countC a w z 16 6 6 t * bdr 6 6 j y xs t := by
      refine sum_congr rfl fun t ht => ?_
      rw [mem_Ico] at ht
      have hgt : ¬ t < stop w 6 6 j := by omega
      have hnot : ¬ 6 * t / (6 * radius 6) ≤ j := by
        rw [← stop_iff (w := w) (by decide) ht.2]; exact hgt
      unfold bdr
      rw [march, if_neg hnot]
    have hhead_bound : ((∑ t ∈ Ico r s, countC a w z 16 6 6 t * bdr 6 6 i x (⟨j, y⟩ :: xs) t : ℕ) : ℤ) ≤
        (countCLinSum120 a w z ((x : ℤ) * ((j : ℤ) - (i : ℤ)) - (i : ℤ) * ((y : ℤ) - (x : ℤ)))
          ((y : ℤ) - (x : ℤ)) r s / 120) / ((j : ℤ) - (i : ℤ)) := by
      set A : ℤ := (x : ℤ) * ((j : ℤ) - (i : ℤ)) - (i : ℤ) * ((y : ℤ) - (x : ℤ))
      set B : ℤ := (y : ℤ) - (x : ℤ)
      set S : ℤ := ((∑ t ∈ Ico r s, countC a w z 16 6 6 t * bdr 6 6 i x (⟨j, y⟩ :: xs) t : ℕ) : ℤ)
      have hji_pos : (0 : ℤ) < (j : ℤ) - (i : ℤ) := by omega
      suffices hmul : 120 * (((j : ℤ) - (i : ℤ)) * S) ≤ countCLinSum120 a w z A B r s by
        have h1 : ((j : ℤ) - (i : ℤ)) * S ≤ countCLinSum120 a w z A B r s / 120 :=
          Int.le_ediv_of_mul_le (by decide) (by linarith)
        exact Int.le_ediv_of_mul_le hji_pos (by linarith)
      have hpoint : ((j : ℤ) - (i : ℤ)) * S ≤
          ∑ t ∈ Ico r s, (countC a w z 16 6 6 t : ℤ) * (A + B * (t : ℤ)) := by
        dsimp only [S]
        push_cast
        rw [mul_sum]
        refine sum_le_sum fun t ht => ?_
        rw [mem_Ico] at ht
        have hts : t < stop w 6 6 j := by omega
        have hle : 6 * t / (6 * radius 6) ≤ j := (stop_iff (w := w) (by decide) (by omega)).mp hts
        have hrad : 6 * t / (6 * radius 6) = t := by unfold radius; simp
        have hbdr : bdr 6 6 i x (⟨j, y⟩ :: xs) t = x + (t - i) * (y - x) / (j - i) := by
          unfold bdr march; rw [if_pos hle, hrad]
        rw [hbdr]
        set q := (t - i) * (y - x) / (j - i)
        have hdiv : (j - i) * (x + q) ≤ (j - i) * x + (t - i) * (y - x) := by
          rw [Nat.mul_add]
          exact Nat.add_le_add_left (Nat.mul_div_le _ _) _
        have hdivZ : ((j : ℤ) - (i : ℤ)) * ((x + q : ℕ) : ℤ) ≤ A + B * (t : ℤ) := by
          have hcast := Nat.cast_le (α := ℤ).mpr hdiv
          have hti : i ≤ t := by omega
          push_cast [le_of_lt hij, hxy, hti] at hcast
          rw [Nat.cast_add]
          dsimp only [A, B]; linarith
        have hc0 : (0 : ℤ) ≤ (countC a w z 16 6 6 t : ℤ) := Nat.cast_nonneg _
        nlinarith
      have hterm : ∑ t ∈ Ico r s, (countC a w z 16 6 6 t : ℤ) * (A + B * (t : ℤ)) ≤
          ∑ t ∈ Ico r s, ((if 0 ≤ t then (vol a w (t - 0) : ℤ) else 0)
            - (if 3 * (z + 1) ≤ t then (vol (a - (z + 1)) (w - 3 * (z + 1)) (t - 3 * (z + 1)) : ℤ) else 0)
            - (if 6 ≤ t then (vol (a - 16) (w - 6) (t - 6) : ℤ) else 0)
            + (if 3 * (z + 1) ≤ t then (vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) : ℤ) else 0)) *
            (A + B * (t : ℤ)) := by
        refine sum_le_sum fun t ht => ?_
        rw [mem_Ico] at ht
        have hL0 : 0 ≤ A + B * (t : ℤ) := by
          dsimp only [A, B]
          have : (0 : ℤ) ≤ (t : ℤ) - (i : ℤ) := by omega
          have : (0 : ℤ) ≤ (y : ℤ) - (x : ℤ) := by omega
          have : (0 : ℤ) ≤ (x : ℤ) * ((j : ℤ) - (i : ℤ)) := by positivity
          nlinarith
        have hcc := countC_le_int (t := t) ha hfits (by omega) (by omega) h27
        simp only [Nat.zero_le, if_true, Nat.sub_zero]
        exact mul_le_mul_of_nonneg_right hcc hL0
      have h120 : 120 * ∑ t ∈ Ico r s, ((if 0 ≤ t then (vol a w (t - 0) : ℤ) else 0)
            - (if 3 * (z + 1) ≤ t then (vol (a - (z + 1)) (w - 3 * (z + 1)) (t - 3 * (z + 1)) : ℤ) else 0)
            - (if 6 ≤ t then (vol (a - 16) (w - 6) (t - 6) : ℤ) else 0)
            + (if 3 * (z + 1) ≤ t then (vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) : ℤ) else 0)) *
            (A + B * (t : ℤ)) = countCLinSum120 a w z A B r s := by
        have h1 := volLinSum120_eq (shift := 0) (r := r) (s := s) ha.tall A B (by omega)
        have h2 := volLinSum120_eq (shift := 3 * (z + 1)) (r := r) (s := s) ha.small A B (by have := ha.deep; omega)
        have h3 := volLinSum120_eq (shift := 6) (r := r) (s := s) hfits.tall A B (by have := hfits.deep; omega)
        have h4 := volLinSum120_eq (shift := 3 * (z + 1)) (r := r) (s := s) hfits.small A B (by have := ha.deep; have := hfits.deep; omega)
        rw [show z - 2 + 1 = z - 1 by omega] at h4
        have hsplit4 : ∑ t ∈ Ico r s, ((if 0 ≤ t then (vol a w (t - 0) : ℤ) else 0)
            - (if 3 * (z + 1) ≤ t then (vol (a - (z + 1)) (w - 3 * (z + 1)) (t - 3 * (z + 1)) : ℤ) else 0)
            - (if 6 ≤ t then (vol (a - 16) (w - 6) (t - 6) : ℤ) else 0)
            + (if 3 * (z + 1) ≤ t then (vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) : ℤ) else 0)) *
            (A + B * (t : ℤ)) =
            (∑ t ∈ Ico r s, (if 0 ≤ t then (vol a w (t - 0) : ℤ) else 0) * (A + B * (t : ℤ)))
            - (∑ t ∈ Ico r s, (if 3 * (z + 1) ≤ t then (vol (a - (z + 1)) (w - 3 * (z + 1)) (t - 3 * (z + 1)) : ℤ) else 0) * (A + B * (t : ℤ)))
            - (∑ t ∈ Ico r s, (if 6 ≤ t then (vol (a - 16) (w - 6) (t - 6) : ℤ) else 0) * (A + B * (t : ℤ)))
            + (∑ t ∈ Ico r s, (if 3 * (z + 1) ≤ t then (vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) : ℤ) else 0) * (A + B * (t : ℤ))) := by
          rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun t _ => by ring
        rw [hsplit4]
        unfold countCLinSum120
        linarith
      linarith
    have htail_bound : ((∑ t ∈ Ico s (w + 1), countC a w z 16 6 6 t * bdr 6 6 j y xs t : ℕ) : ℤ) ≤
        rowSeriesUB a w z s j y xs := by
      apply ih s j y hsw
      · intro hnil
        subst hnil
        simp at hlast
        omega
      · intro q hq; exact hmem q (by simp [hq])
      · cases xs with
        | nil => trivial
        | cons q qs =>
          have hc := hchain 0 ⟨j, y⟩ q rfl rfl
          exact ⟨hc.1, hc.2, by omega⟩
      · intro k p1 p2 hp1 hp2
        exact hchain (k + 1) p1 p2 hp1 hp2
      · cases xs with
        | nil => trivial
        | cons q qs => simpa using hlast
    rw [hsplit, htail_eq, Nat.cast_add]
    unfold rowSeriesUB
    exact add_le_add hhead_bound htail_bound

private def nodesOk (w i x : ℕ) : List Node → Bool
  | [] => false
  | [⟨j, y⟩] => decide (i < j ∧ x ≤ y ∧ j = w)
  | ⟨j, y⟩ :: q :: qs => decide (i < j ∧ x ≤ y ∧ j ≤ w) && nodesOk w j y (q :: qs)

private theorem nodesOk_sound {w i x : ℕ} {xs : List Node} (h : nodesOk w i x xs = true) :
    xs ≠ [] ∧
    (∀ p ∈ xs, p.1 ≤ w) ∧
    (match xs with | [] => True | ⟨j, y⟩ :: _ => i < j ∧ x ≤ y) ∧
    (∀ k (p q : Node), xs[k]? = some p → xs[k+1]? = some q → p.1 < q.1 ∧ p.2 ≤ q.2) ∧
    (match xs.getLast? with | none => True | some p => p.1 = w) := by
  induction xs generalizing i x with
  | nil => simp [nodesOk] at h
  | cons p xs ih =>
    rcases p with ⟨j, y⟩
    cases xs with
    | nil =>
      simp [nodesOk] at h
      refine ⟨by simp, by intro q hq; simp at hq; subst hq; exact le_of_eq h.2.2, ⟨h.1, h.2.1⟩, ?_, by simp [h.2.2]⟩
      intro k p1 p2 hp1 hp2
      cases k <;> simp at hp1 hp2
    | cons q qs =>
      simp only [nodesOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hij, hxy, hjw⟩, hrest⟩ := h
      obtain ⟨_, hmem, hhead, hch, hlast⟩ := ih hrest
      refine ⟨by simp, ?_, ⟨hij, hxy⟩, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hjw
        · exact hmem r hr
      · intro k p1 p2 hp1 hp2
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp1
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp2
          subst hp1; subst hp2
          exact hhead
        | succ k =>
          exact hch k p1 p2 hp1 hp2
      · simpa using hlast

private theorem cardC_fast {χ a w z l e c x : ℕ} {xs : List Node}
    (hp : Affine.pageMix (Affine.lane χ) 16 6 a w l e 0 x xs = true)
    (hf₁ : fitsTest a w z = true)
    (hf₂ : fitsTest (a - 16) (w - 6) (z - 2) = true)
    (hz : 2 ≤ z) (h27 : w + 27 ≤ 2 * a)
    (hn : nodesOk w 0 x xs = true)
    (hub : rowSeriesUB a w z 0 0 x xs ≤ c) :
    Affine.CardC χ 16 6 a w z l e c := by
  obtain ⟨ha, hc⟩ := Affine.page_basic hp
  obtain ⟨hne, hmem, hhead, hchain, hlast⟩ := nodesOk_sound hn
  refine ⟨ha, bdr 6 6 0 x xs, ?_, ?_⟩
  · rw [totalC_eq (fits_sound hf₁) (fits_sound hf₂), totalC, Contact.loop_eq]
    have hle := rowSeriesUB_ok (fits_sound hf₁) (fits_sound hf₂) hz h27 0 0 x xs
      (Nat.zero_le _) (fun h => absurd h hne) hmem
      (by cases xs with | nil => exact absurd rfl hne | cons p ps => exact ⟨hhead.1, hhead.2, Nat.zero_le _⟩)
      hchain hlast
    rw [Nat.Ico_zero_eq_range] at hle
    exact_mod_cast le_trans hle hub
  · intro t ht
    simpa only [bdr, radius, if_neg (by decide : (6 : ℕ) ≠ 5), Affine.laneStride] using
      Affine.bdr_mix ha.positive le_rfl ht hc

end FastCardC

private def ns_crop6_16_31 : List Node := [⟨1,36171520⟩,⟨359,36341196⟩,⟨719,36621383⟩,⟨1078,36621383⟩,⟨1438,36623913⟩,⟨1797,36630266⟩,⟨2157,36640037⟩,⟨4314,36769547⟩,⟨6472,37019458⟩,⟨8629,37386832⟩,⟨10786,37868146⟩,⟨12944,38459308⟩,⟨15101,39154757⟩,⟨17258,39949260⟩,⟨19416,40837469⟩,⟨21573,41812618⟩,⟨23730,42869134⟩,⟨25888,44001683⟩,⟨28045,45203517⟩,⟨30202,46469691⟩,⟨32360,47795674⟩,⟨34517,49175398⟩,⟨36674,50604961⟩,⟨38832,52080895⟩,⟨40989,53597999⟩,⟨43146,55153436⟩,⟨45304,56744744⟩,⟨47461,58367523⟩,⟨49618,60019841⟩,⟨51776,61700065⟩,⟨53933,63404440⟩,⟨56090,65131745⟩,⟨58248,66880984⟩,⟨60405,68648892⟩,⟨62562,70434779⟩,⟨64720,72238126⟩,⟨66877,74056027⟩,⟨69035,75889040⟩,⟨71192,77734439⟩,⟨73349,79592134⟩,⟨75507,81462139⟩,⟨77664,83341938⟩,⟨79821,85231678⟩,⟨81979,87131585⟩,⟨84136,89039294⟩,⟨86293,90955129⟩,⟨88451,92879473⟩,⟨90608,94810072⟩,⟨92765,96747383⟩,⟨94923,98691908⟩,⟨97080,100641473⟩,⟨99237,102596635⟩,⟨101395,104557987⟩,⟨103552,106523415⟩,⟨105709,108493553⟩,⟨107867,110469062⟩,⟨110024,112447874⟩,⟨112181,114430683⟩,⟨114339,116418203⟩,⟨116496,118408400⟩,⟨118653,120402013⟩,⟨120811,122399802⟩,⟨122968,124399755⟩,⟨125125,126402650⟩,⟨127283,128409278⟩,⟨129440,130417650⟩,⟨131598,132429504⟩,⟨133755,134442861⟩,⟨135912,136458544⟩,⟨138070,138514726⟩,⟨140227,140603234⟩,⟨142384,142691795⟩,⟨144542,144781373⟩,⟨146699,146870031⟩,⟨148856,148958733⟩,⟨151014,151048447⟩,⟨153171,153137234⟩,⟨155328,155226060⟩,⟨157486,157315893⟩,⟨159643,159404793⟩,⟨161800,161493727⟩,⟨163958,163583663⟩,⟨166115,165672663⟩,⟨168272,167761693⟩,⟨170430,169851721⟩,⟨172587,171940808⟩,⟨174744,174029923⟩,⟨176902,176120032⟩,⟨179059,178209197⟩,⟨181216,180298387⟩,⟨183374,182388568⟩,⟨185531,184477804⟩,⟨187688,186567061⟩,⟨189846,188657307⟩,⟨192003,190746605⟩,⟨194161,192836890⟩]
theorem card_crop6_16_31 : Affine.CardC 31 16 6 465000 194161 34755 2790000 5812 779043722468764332830619 := by
  have hp : Affine.pageMix (Affine.lane 31) 16 6 465000 194161 2790000 5812 0 36171048 ns_crop6_16_31=true := by decide +kernel
  exact cardC_fast hp (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pass_crop6_16_31_0_p0 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 2097136 2188467 6 6 :=
  Tilt.agree (xs:=[⟨425891,6714,2188466,1138013298071710689885,38832,11,8669459868689419403,5649052116433389609,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_31_1_p0 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 2097136 2188467 5 5 :=
  Tilt.agree (xs:=[⟨425733,6826,2147640,1131184598515528112783,38832,12,4216181375680038312,1295827931431446101,0,0,0⟩,⟨429978,7040,2188466,1142115258153223070825,0,13,27691189914462928,13745348759611738,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_31_2_p0 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 2097136 2188467 4 4 :=
  Tilt.agree (xs:=[⟨428650,7035,2117640,1133743931066081119630,0,12,1559229169533730251,134400719889771151,0,0,0⟩,⟨428805,7036,2122767,1134700320858096083239,0,12,1559219030735487614,103904713622734959,0,0,0⟩,⟨429034,7038,2127575,1136057074702590139829,0,12,1555540856641006590,75129328864791047,0,0,0⟩,⟨426250,6919,2131482,1127435428563839909539,36660,13,708920943188386870,505996974629018791,0,0,0⟩,⟨426642,6934,2136855,1128847393231719255141,30144,13,620895668147800426,430442250652970743,0,0,0⟩,⟨426980,6959,2137653,1129118056972402032541,0,13,456453327471662517,315051419294024388,0,0,0⟩,⟨426847,6939,2140529,1129857855564313713525,0,13,592067095473837802,402158611374174343,0,0,0⟩,⟨427210,6939,2149877,1132232283157356918977,0,13,610413527434091775,392853115236131635,0,0,0⟩,⟨430078,7048,2188466,1142127298511395992320,0,0,0,0,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_31_3_p0 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 2097136 2188467 3 3 :=
  Tilt.agree (xs:=[⟨428650,7035,2117640,1133743931066081119630,0,12,1559229169533730251,134400719889771151,0,0,0⟩,⟨428805,7036,2122767,1134700320858096083239,0,12,1559219030735487614,103904713622734959,0,0,0⟩,⟨425855,6900,2127255,1126292502567759398852,38832,13,832582171225998865,607686146352215831,0,0,0⟩,⟨425061,6827,2129780,1126963315697360365681,38832,13,1311434181352149104,944559388530418091,0,0,0⟩,⟨425303,6827,2136093,1128560187774989967816,38832,13,1324172394808391899,921845113231476928,0,0,0⟩,⟨426890,6953,2137227,1129012801008411230781,0,13,494607194877608548,342189598378726354,0,0,0⟩,⟨426786,6939,2138978,1129459254705439944422,0,13,588982138181348757,403547938617287565,0,0,0⟩,⟨427020,6939,2144979,1130988996893864965981,0,13,600813195543974237,397900310052449673,0,0,0⟩,⟨430141,7053,2188466,1142146788351481422460,0,0,0,0,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_31_4_p0 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 2097136 2188467 2 2 :=
  Tilt.agree (xs:=[⟨428650,7035,2117640,1133743931066081119630,0,12,1559229169533730251,134400719889771151,0,0,0⟩,⟨425243,6880,2117736,1123828609600423100217,38832,13,951727107262600546,729207018566189222,0,0,0⟩,⟨425256,6880,2118049,1123913631950696280720,38832,13,952401271020627700,728586391031176296,0,0,0⟩,⟨425314,6881,2119237,1124213254227749258845,38832,13,948287754603719266,721142045805971691,0,0,0⟩,⟨425558,6886,2123988,1125410074769670736055,38832,13,925323740632618112,686908436778442829,0,0,0⟩,⟨425010,6827,2128444,1126564814868096719776,38832,13,1317075922950987507,955335240819990232,0,0,0⟩,⟨425437,6827,2139585,1129382786213731672836,38832,13,1339550559007961702,914706833895344453,0,0,0⟩,⟨427094,6939,2146897,1131473127594432653897,0,13,604552923004217785,395953752351532592,0,0,0⟩,⟨430204,7058,2188466,1142166278354928794565,0,0,0,0,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_31_5_p0 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 2097136 2188467 1 1 :=
  Tilt.agree (xs:=[⟨428650,7035,2117640,1133743931066081119630,0,12,1559229169533730251,134400719889771151,0,0,0⟩,⟨425396,6887,2119482,1124256364632146668253,36660,13,914019098846518421,694227602821478817,0,0,0⟩,⟨424873,6829,2124233,1125438155570146754877,38832,13,1303931755015512243,966747132025889959,0,0,0⟩,⟨425328,6829,2136111,1128438258004509840691,38832,13,1327871264192520937,924328966321269361,0,0,0⟩,⟨426954,6958,2137317,1129028829230412994763,0,13,462259861086183908,319651678233393590,0,0,0⟩,⟨426799,6939,2139318,1129544214984786337910,0,13,589639634829475582,403233669187602680,0,0,0⟩,⟨427053,6939,2145822,1131204845665424698748,0,13,602481014206124429,397067403340719220,0,0,0⟩,⟨430254,7062,2188466,1142179271781316755776,0,0,0,0,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_31_6_p0 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 2097136 2188467 0 0 :=
  Tilt.agree (xs:=[⟨423980,6791,2112932,1122491126271113505838,41004,13,1541699815045410518,1209493098689247096,0,0,0⟩,⟨423979,6788,2113858,1122726416185980646527,41004,13,1563030494363726486,1220706162039108609,0,0,0⟩,⟨424572,6829,2116359,1123394684771375493199,38832,13,1296405610325987126,1000107218079469209,0,0,0⟩,⟨424835,6829,2123237,1125125776690386016791,38832,13,1310260646355910778,976417685649566201,0,0,0⟩,⟨425494,6829,2140433,1129471889330555986154,38832,13,1344927644770438890,914027898718728297,0,0,0⟩,⟨427198,6939,2149569,1132153732974394768497,0,13,609807352863091526,393179469226530951,0,0,0⟩,⟨430291,7065,2188466,1142185768521737593033,0,0,0,0,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_31_7_p0 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 2188467 3823741 0 6 :=
  Tilt.agree (xs:=[⟨433578,7074,2268467,1162930549940632947641,0,0,0,0,0,0,0⟩,⟨436355,7074,2338469,1181289347910063850078,0,0,0,0,0,0,0⟩,⟨437250,6864,2434722,1205600880102023890013,0,14,109694048197152351,26035933223063733,0,0,0⟩,⟨441418,6896,2530976,1230930162823597467346,0,0,0,0,0,0,0⟩,⟨442653,6700,2639262,1258347470172581039319,0,15,98181109462173332,13495483082773176,0,0,0⟩,⟨444107,6549,2740782,1284373206146668997075,0,0,0,0,0,0,0⟩,⟨448068,6549,2848648,1312406137740532348390,0,16,69461478332250220,1324872557301525,0,0,0⟩,⟨449256,6370,2963256,1341598036070785254667,0,17,70320588194369912,18440966931999052,0,0,0⟩,⟨454051,6410,3077865,1371771148113242747964,0,0,0,0,0,0,0⟩,⟨455351,6241,3199638,1402692470107084552418,0,18,59772204951486369,2443385880508910,0,0,0⟩,⟨456534,6078,3321412,1433766003300408890887,0,19,58817907372125015,15099148088863956,0,0,0⟩,⟨461546,6122,3443187,1465854568043129824351,0,0,0,0,0,0,0⟩,⟨462608,5968,3564963,1496766482155461145538,0,20,26207775712913603,209647009544295,0,0,0⟩,⟨463854,5821,3694351,1529804752492347356276,0,21,14257068467962851,2777078361935116,0,0,0⟩,⟨467904,5813,3823740,1563719415854249929764,0,0,0,0,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_31_7_p1 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 3823741 3923767 0 6 :=
  Tilt.agree (xs:=[⟨471142,5812,3923766,1590104219569598405739,0,0,0,0,0,0,0⟩]) (by decide +kernel)

theorem plan_crop6_16_31 : GapC 16 6 31 :=
  ⟨465000,194161,34755,2790000,5812,779043722468764332830619,card_crop6_16_31,(Tilt.Coverage.join (Tilt.Coverage.stack (Tilt.Coverage.stack pass_crop6_16_31_6_p0 (Tilt.Coverage.stack pass_crop6_16_31_5_p0 pass_crop6_16_31_4_p0)) (Tilt.Coverage.stack (Tilt.Coverage.stack pass_crop6_16_31_3_p0 pass_crop6_16_31_2_p0) (Tilt.Coverage.stack pass_crop6_16_31_1_p0 pass_crop6_16_31_0_p0))) (Tilt.Coverage.join pass_crop6_16_31_7_p0 pass_crop6_16_31_7_p1))⟩

private def ns_crop6_16_30 : List Node := [⟨1,59422236⟩,⟨605,59708555⟩,⟨1211,60161488⟩,⟨1817,60161488⟩,⟨2423,60166632⟩,⟨3029,60178024⟩,⟨3635,60195289⟩,⟨7270,60421472⟩,⟨10906,60855507⟩,⟨14541,61492248⟩,⟨18176,62325246⟩,⟨21812,63346876⟩,⟨25447,64547548⟩,⟨29082,65917690⟩,⟨32718,67447414⟩,⟨36353,69125313⟩,⟨39988,70941231⟩,⟨43624,72885373⟩,⟨47259,74946681⟩,⟨50894,77116165⟩,⟨54530,79385505⟩,⟨58165,81745094⟩,⟨61801,84188482⟩,⟨65436,86707194⟩,⟨69071,89295356⟩,⟨72707,91947742⟩,⟨76342,94657459⟩,⟨79977,97420296⟩,⟨83613,100232556⟩,⟨87248,103088637⟩,⟨90883,105985631⟩,⟨94519,108921024⟩,⟨98154,111890186⟩,⟨101789,114891189⟩,⟨105425,117922394⟩,⟨109060,120979886⟩,⟨112696,124063305⟩,⟨116331,127169099⟩,⟨119966,130296422⟩,⟨123602,133444605⟩,⟨127237,136610510⟩,⟨130872,139793718⟩,⟨134508,142993936⟩,⟨138143,146208329⟩,⟨141778,149436789⟩,⟨145414,152679305⟩,⟨149049,155933259⟩,⟨152684,159198775⟩,⟨156320,162476050⟩,⟨159955,165762628⟩,⟨163591,169059714⟩,⟨167226,172364937⟩,⟨170861,175678687⟩,⟨174497,179001398⟩,⟨178132,182330798⟩,⟨181767,185667386⟩,⟨185403,189011698⟩,⟨189038,192361536⟩,⟨192673,195717484⟩,⟨196309,199080155⟩,⟨199944,202447409⟩,⟨203579,205819896⟩,⟨207215,209198291⟩,⟨210850,212580496⟩,⟨214485,215967214⟩,⟨218121,219359169⟩,⟨221756,222754295⟩,⟨225392,226156905⟩,⟨229027,229676461⟩,⟨232662,233196109⟩,⟨236298,236716811⟩,⟨239933,240236627⟩,⟨243568,243756523⟩,⟨247204,247277461⟩,⟨250839,250797503⟩,⟨254474,254317614⟩,⟨258110,257838758⟩,⟨261745,261358996⟩,⟨265380,264879295⟩,⟨269016,268400618⟩,⟨272651,271921029⟩,⟨276287,275442460⟩,⟨279922,278962974⟩,⟨283557,282483536⟩,⟨287193,286005113⟩,⟨290828,289525766⟩,⟨294463,293046462⟩,⟨298099,296568168⟩,⟨301734,300088945⟩,⟨305369,303609761⟩,⟨309005,307131582⟩,⟨312640,310652470⟩,⟨316275,314173392⟩,⟨319911,317695316⟩,⟨323546,321216303⟩,⟨327182,324738290⟩]
theorem card_crop6_16_30 : Affine.CardC 30 16 6 790078 327182 51786 6347657 9563 6152042079760813666928093 := by
  have hp : Affine.pageMix (Affine.lane 30) 16 6 790078 327182 6347657 9563 0 59421763 ns_crop6_16_30=true := by decide +kernel
  exact cardC_fast hp (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pass_crop6_16_30_0_p0 : Tilt.Coverage 16 6 790078 327182 51786 327182 2 6 6347657 9563 6152042079760813666928093 30 2097136 3707649 0 6 :=
  Tilt.agree (xs:=[⟨719931,11417,2128890,9029338166659333087470,0,0,0,0,0,0,0⟩,⟨725836,11543,2196370,9164457033206015353596,0,0,0,0,0,0,0⟩,⟨732114,11543,2293373,9359581358451134051289,0,0,0,0,0,0,0⟩,⟨733771,11177,2396439,9560832493254907671679,0,0,0,0,0,0,0⟩,⟨740634,11177,2505947,9781615324638161144741,0,0,0,0,0,0,0⟩,⟨744750,10993,2615456,9999183561679245752510,0,0,0,0,0,0,0⟩,⟨748656,10810,2724966,10216992980424448251993,0,0,0,0,0,0,0⟩,⟨753312,10662,2841321,10447659102526956171336,0,0,0,0,0,0,0⟩,⟨757185,10479,2957677,10679092195979053493770,0,0,0,0,0,0,0⟩,⟨760820,10296,3074034,10910444202369559621374,0,0,0,0,0,0,0⟩,⟨764609,10112,3197664,11155593342653774919005,0,0,0,0,0,0,0⟩,⟨768163,9929,3321295,11400243257514163738476,0,0,0,0,0,0,0⟩,⟨775047,9929,3444927,11649892650649400630329,0,0,0,0,0,0,0⟩,⟨778642,9746,3576287,11909677586070458469914,0,0,0,0,0,0,0⟩,⟨781968,9563,3707648,12169906026387402606535,0,0,0,0,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_30_0_p1 : Tilt.Coverage 16 6 790078 327182 51786 327182 2 6 6347657 9563 6152042079760813666928093 30 3707649 3923767 0 6 :=
  Tilt.agree (xs:=[⟨789013,9563,3839010,12436420667308329313592,0,0,0,0,0,0,0⟩,⟨793558,9563,3923766,12609955057005848269433,0,0,0,0,0,0,0⟩]) (by decide +kernel)

theorem plan_crop6_16_30 : GapC 16 6 30 :=
  ⟨790078,327182,51786,6347657,9563,6152042079760813666928093,card_crop6_16_30,(Tilt.Coverage.join pass_crop6_16_30_0_p0 pass_crop6_16_30_0_p1)⟩


end Aster71.Bevel
end AgMerge_QuadraticHigh

section AgMerge_Slateord6_3
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel

theorem iter_source (i : Coord) (hn : iter i n F ≠ 0) : F ≠ 0 := by
  induction n with
  | zero => exact hn
  | succ n ih =>
    apply ih
    intro he
    rw [iter_more,he,map_zero] at hn
    exact hn rfl

theorem iter_cost (i : Coord) (hn : iter i n F ≠ 0) (d : ℕ) :
    altitude d (iter i n F)+n*d ≤ altitude d F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iter_more] at hn ⊢
    have h := ih (fun he => hn (by rw [he,map_zero]))
    rw [Nat.succ_mul]
    have := partial_height i hn d
    omega

theorem iter_slope (i : Coord) (n : ℕ) (H : Form k) :
    topSlope (iter i n H) ≤ topSlope H-n*Bevel.slope i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iter_more,Nat.succ_mul,←Nat.sub_sub]
    exact (weightedTotalDegree_pderiv_le_sub Bevel.slope i _).trans (Nat.sub_le_sub_right ih _)

theorem linear_shape (hs : topSlope F ≤ 1) : Raw.index F ≤ 0 ∧ F.totalDegree ≤ 1 := by
  refine ⟨?_, (slope_range F).1.trans hs⟩
  apply Finset.sup_le
  intro x hx
  have h : Finsupp.weight Bevel.slope x ≤ 1 := (Finset.le_sup (f:=Finsupp.weight Bevel.slope) hx).trans hs
  change ord x ≤ 0
  rw [ord_eq]
  rw [slope_eq,deg_eq] at h
  omega

theorem nonzero_after (i : Coord) (hh : y i + n < 2130706433)
    (h : H.coeff (y + Finsupp.single i n) ≠ 0) :
    (iter i n H).coeff y ≠ 0 := by
  induction n generalizing H with
  | zero => simpa only [iter_zero,Finsupp.single_zero,add_zero] using h
  | succ n ih =>
    rw [iter_next]
    apply ih (by omega)
    rw [coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,←Finsupp.single_add]
    apply mul_ne_zero h
    have hv : ((y i+n+1:ℕ):k)≠0 := (CharP.cast_eq_zero_iff k 2130706433 _).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    simpa only [map_natCast,Nat.cast_add_one,map_add,map_one,Polynomial.C_ne_zero] using
      (Polynomial.C_ne_zero.mpr hv)

theorem six_left (hx : x∈H.support) (h₀ : x 0=3) (h₁ : x 1=6) (h₂ : x 2=0) (h₃ : x 3=0) :
    iter 0 3 (iter 1 6 H) ≠ 0 := by
  have he : x = (0:Shape) + Finsupp.single 0 3 + Finsupp.single 1 6 := by
    ext i;fin_cases i <;> simp [h₀,h₁,h₂,h₃]
  have hn := mem_support_iff.mp hx
  rw [he] at hn
  have hh := nonzero_after 0 (by simp) (nonzero_after 1 (by simp) hn)
  intro hz
  exact hh (by simp [hz])

theorem five_left (hx : x∈H.support) (h₀ : x 0=5) (h₁ : x 1=5) (h₂ : x 2=0) (h₃ : x 3=0) :
    iter 0 4 (iter 1 5 H) ≠ 0 := by
  have he : x = Finsupp.single 0 1 + Finsupp.single 0 4 + Finsupp.single 1 5 := by
    ext i;fin_cases i <;> simp [h₀,h₁,h₂,h₃]
  have hn := mem_support_iff.mp hx
  rw [he] at hn
  have hh := nonzero_after 0 (by simp) (nonzero_after 1 (by simp) hn)
  intro hz
  exact hh (by simp [hz])

theorem mixed_left (hx : x∈H.support) (h₀ : x 0=5) (h₁ : x 1=4) (h₂ : x 2=1) (h₃ : x 3=0) :
    iter 0 4 (iter 1 4 (pd 2 H)) ≠ 0 := by
  have he : x = Finsupp.single 0 1 + Finsupp.single 0 4 +
      Finsupp.single 1 4 + Finsupp.single 2 1 := by
    ext i;fin_cases i <;> simp [h₀,h₁,h₂,h₃]
  have hn := mem_support_iff.mp hx
  rw [he] at hn
  have hh := nonzero_after 0 (by simp) (nonzero_after 1 (by simp) (nonzero_after 2 (by simp) hn))
  rw [iter_one] at hh
  intro hz
  exact hh (by simp [hz])

end Triple
end Aster71.Contact
end
end AgMerge_Slateord6_3

section AgMerge_OrdinaryBank
set_option autoImplicit false

section QuadCost
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

theorem flat_fourth (hu : Raw.index H ≤ 6) (hd : H.totalDegree ≤ 229) :
    (fourth H).totalDegree ≤ 229 ∧ Raw.index (fourth H) ≤ 0 := by
  have drop (i : Coord) (F : Form k) : (pd i F).totalDegree ≤ F.totalDegree := by
    apply Finset.sup_le
    intro x hx
    have he := mem_support_iff.mp hx
    rw [coeff_pderiv] at he
    have hl : (x+Finsupp.single i 1).degree ≤ F.totalDegree :=
      le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul he))
    rw [map_add Finsupp.degree] at hl
    exact (Nat.le_add_right _ _).trans hl

  have hd' (i j q o : Coord) : (pd i (pd j (pd q (pd o H)))).totalDegree ≤ 229 :=
    (drop i _).trans ((drop j _).trans ((drop q _).trans ((drop o _).trans hd)))
  have hb (i j q o : Coord) (hv : i.val+j.val+q.val+o.val=6) :
      pd i (pd j (pd q (pd o H))) ∈ box k 229 0 0 := by
    have ht := index_lo i (index_lo j (index_lo q (index_lo o hu)))
    exact full_box.mpr ⟨hd' _ _ _ _,by omega⟩
  apply full_box.mp
  unfold fourth
  have step (i j q o : Coord) (hv : i.val+j.val+q.val+o.val=6) (t : ℕ) :
      (t:Form k)* pd i (pd j (pd q (pd o H))) ∈ box k 229 0 0 := by
    induction t with
    | zero => rw [Nat.cast_zero,zero_mul];exact Submodule.zero_mem _
    | succ t ih => rw [Nat.cast_succ,add_mul,one_mul];exact Submodule.add_mem _ ih (hb i j q o hv)
  exact (Submodule.add_mem _
    (Submodule.add_mem _
    (Submodule.add_mem _
    (Submodule.add_mem _
    (by simpa only [Nat.cast_ofNat] using step 1 1 2 2 (by decide) 24)
    (by simpa only [Nat.cast_ofNat] using step 0 2 2 2 (by decide) 32))
    (by simpa only [Nat.cast_ofNat] using step 1 1 1 3 (by decide) 24))
    (by simpa only [Nat.cast_ofNat] using step 0 1 2 3 (by decide) 288))
    (by simpa only [Nat.cast_ofNat] using step 0 0 3 3 (by decide) 216))

theorem fourth_height {P : Polynomial k} (hp : P.natDegree≤d)
    (hn : eval (state P) (fourth H) ≠ 0) :
    (eval (state P) (fourth H)).natDegree+4*d ≤ altitude d H := by
  have drop (i j q o : Coord) (hh : pd i (pd j (pd q (pd o H))) ≠ 0) :
      altitude d (pd i (pd j (pd q (pd o H)))) + 4*d ≤ altitude d H := by
    have he : pd j (pd q (pd o H)) ≠ 0 := fun h => hh (by rw [h,map_zero])
    have he' : pd q (pd o H)≠0 := fun h => he (by rw [h,map_zero])
    have he'' : pd o H≠0 := fun h => he' (by rw [h,map_zero])
    have h₀ := partial_height i hh d
    have h₁ := partial_height j he d
    have h₂ := partial_height q he' d
    have h₃ := partial_height o he'' d
    omega
  have term (i j q o : Coord) (n : ℕ) :
      (eval (state P) ((n:Form k)*pd i (pd j (pd q (pd o H))))).natDegree ≤ altitude d H-4*d := by
    by_cases he : pd i (pd j (pd q (pd o H)))=0
    · simp [he]
    have ht := drop i j q o he
    have h₃ := read_degree hp (pd i (pd j (pd q (pd o H))))
    rw [map_mul,map_natCast]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [←map_natCast (Polynomial.C (R:=k)),Polynomial.natDegree_C]
    omega
  have hm : 4*d ≤ altitude d H := by
    by_contra! he
    have hz (i j q o : Coord) : pd i (pd j (pd q (pd o H)))=0 := by
      by_contra hv
      have := drop i j q o hv
      omega
    exact hn (by simp only [fourth,hz,mul_zero,add_zero,map_zero])
  apply (Nat.le_sub_iff_add_le hm).mp
  rw [fourth,map_add,map_add,map_add,map_add]
  exact ((Polynomial.natDegree_add_le ..).trans <| max_le
    ((Polynomial.natDegree_add_le ..).trans <| max_le
    ((Polynomial.natDegree_add_le ..).trans <| max_le
    ((Polynomial.natDegree_add_le ..).trans <| max_le
    (by simpa only [Nat.cast_ofNat] using term 1 1 2 2 24)
    (by simpa only [Nat.cast_ofNat] using term 0 2 2 2 32))
    (by simpa only [Nat.cast_ofNat] using term 1 1 1 3 24))
    (by simpa only [Nat.cast_ofNat] using term 0 1 2 3 288))
    (by simpa only [Nat.cast_ofNat] using term 0 0 3 3 216))
end Triple
end Aster71.Contact
end
end QuadCost

section QuadReserve
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple

theorem Trace.fourth_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (hn : fourth H≠0)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (M : ℕ) (hM : M≤9) :
    (M-3)*178353+4*(131071+D.natDegree) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  obtain ⟨hb,hw⟩ := flat_fourth hu.le (hh.toAtom.degree g.seed)
  have hd : ¬ H ∣ fourth H := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) (fourth H) ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb,hw.trans (by decide : 0≤98)⟩) hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hdeg := fourth_height ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
  have hr := roots_bound (J:=J) (μ:=fun i => min (μ i) 9-3) (grid_inj ρ) hne
    (fun i hi => read_order (hs i hi) (fourth_drop hu.le (hp i).divides))
  have hsum : (M-3)*178353 ≤ (∑ i∈J,(M-μ i)) + ∑ i∈J,(min (μ i) 9-3) := by
    rw [←hc,mul_comm (M-3),←smul_eq_mul,←sum_const,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by omega)
  have hfull := sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i => M-μ i) (fun _ => Nat.zero_le _)
  refine (Nat.add_le_add_right hsum _).trans ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add hfull ((Nat.add_le_add_right hr _).trans hdeg)

end Aster71.Swell
end
end QuadReserve
end AgMerge_OrdinaryBank

section AgMerge_Slateord9_18
set_option autoImplicit false

section TripleCost
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

theorem flat_crest (hu : Raw.index H ≤ 6) (hd : H.totalDegree ≤ 229) :
    (crest H).totalDegree ≤ 229 ∧ Raw.index (crest H) ≤ 0 := by
  have drop (i : Coord) (F : Form k) : (pd i F).totalDegree ≤ F.totalDegree := by
    apply Finset.sup_le
    intro x hx
    have he := mem_support_iff.mp hx
    rw [coeff_pderiv] at he
    have hl : (x+Finsupp.single i 1).degree ≤ F.totalDegree :=
      le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul he))
    rw [map_add Finsupp.degree] at hl
    exact (Nat.le_add_right _ _).trans hl
  have hd' (i j q : Coord) : (pd i (pd j (pd q H))).totalDegree ≤ 229 :=
    (drop i _).trans ((drop j _).trans ((drop q H).trans hd))
  have hb (i j q : Coord) (hv : i.val+j.val+q.val=6) :
      pd i (pd j (pd q H)) ∈ box k 229 0 0 := by
    have ht := index_lo i (index_lo j (index_lo q hu))
    exact full_box.mpr ⟨hd' _ _ _,by omega⟩
  apply full_box.mp
  unfold crest
  have step (i j q : Coord) (hv : i.val+j.val+q.val=6) (t : ℕ) :
      (t:Form k)* pd i (pd j (pd q H)) ∈ box k 229 0 0 := by
    induction t with
    | zero => rw [Nat.cast_zero,zero_mul];exact Submodule.zero_mem _
    | succ t ih => rw [Nat.cast_succ,add_mul,one_mul];exact Submodule.add_mem _ ih (hb i j q hv)
  exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (by simpa only [Nat.cast_ofNat] using step 2 2 2 (by decide) 8)
    (by simpa only [Nat.cast_ofNat] using step 1 2 3 (by decide) 72))
    (by simpa only [Nat.cast_ofNat] using step 0 3 3 (by decide) 108))

theorem crest_height {P : Polynomial k} (hp : P.natDegree≤d)
    (hn : eval (state P) (crest H) ≠ 0) :
    (eval (state P) (crest H)).natDegree+3*d ≤ altitude d H := by
  have term (i j q : Coord) (n : ℕ) :
      (eval (state P) ((n:Form k)*pd i (pd j (pd q H)))).natDegree ≤ altitude d H-3*d := by
    by_cases he : pd i (pd j (pd q H))=0
    · simp [he]
    have he' : pd j (pd q H)≠0 := fun h => he (by rw [h,map_zero])
    have he'' : pd q H≠0 := fun h => he' (by rw [h,map_zero])
    have h₀ := partial_height i he d
    have h₁ := partial_height j he' d
    have h₂ := partial_height q he'' d
    have h₃ := read_degree hp (pd i (pd j (pd q H)))
    rw [map_mul,map_natCast]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [←map_natCast (Polynomial.C (R:=k)),Polynomial.natDegree_C]
    omega
  have hm : 3*d ≤ altitude d H := by
    by_contra! he
    have hz (i j q : Coord) : pd i (pd j (pd q H))=0 := by
      by_contra hv
      have h₁ : pd j (pd q H)≠0 := fun h => hv (by rw [h,map_zero])
      have h₂ : pd q H≠0 := fun h => h₁ (by rw [h,map_zero])
      have := partial_height i hv d
      have ha := partial_height j h₁ d
      have hb := partial_height q h₂ d
      omega
    exact hn (by simp only [crest,hz,mul_zero,add_zero,neg_zero,map_zero])
  apply (Nat.le_sub_iff_add_le hm).mp
  rw [crest,map_neg,Polynomial.natDegree_neg,map_add,map_add]
  exact (Polynomial.natDegree_add_le ..).trans (max_le
    ((Polynomial.natDegree_add_le ..).trans (max_le
      (by simpa only [Nat.cast_ofNat] using term 2 2 2 8)
      (by simpa only [Nat.cast_ofNat] using term 1 2 3 72)))
    (by simpa only [Nat.cast_ofNat] using term 0 3 3 108))

end Triple
end Aster71.Contact
end
end TripleCost

section TripleReserve
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple

theorem Trace.crest_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (hn : crest H≠0)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (M : ℕ) (hM : M≤8) :
    (M-2)*178353+3*(131071+D.natDegree) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  obtain ⟨hb,hw⟩ := flat_crest hu.le (hh.toAtom.degree g.seed)
  have hd : ¬ H ∣ crest H := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) (crest H) ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb,hw.trans (by decide : 0≤98)⟩) hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hdeg := crest_height ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
  have hr := roots_bound (J:=J) (μ:=fun i => min (μ i) 8-2) (grid_inj ρ) hne
    (fun i hi => read_order (hs i hi) (crest_drop hu.le (hp i).divides))
  have hsum : (M-2)*178353 ≤ (∑ i∈J,(M-μ i)) + ∑ i∈J,(min (μ i) 8-2) := by
    rw [←hc,mul_comm (M-2),←smul_eq_mul,←sum_const,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by omega)
  have hfull := sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i => M-μ i) (fun _ => Nat.zero_le _)
  refine (Nat.add_le_add_right hsum _).trans ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add hfull ((Nat.add_le_add_right hr _).trans hdeg)

end Aster71.Swell
end
end TripleReserve
end AgMerge_Slateord9_18

section AgMerge_Slateord8_11
set_option autoImplicit false

section TiltContact
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple Bevel Sprig
variable {ξ : ℕ}

theorem paid_points (hs : (∑ i∈J,μ i)+δ = n+γ)
    (hr : ξ≠0 → 36449 ≤ (∑ i∈J,(μ i-9))+δ)
    (hb : b+e*(n+γ)=m*J.card+h*a)
    (hc : J.card=178353) (hξe : 5*ξ≤e) :
    b+(e-5*ξ)*δ ≤ h*a+∑ i∈J, payAt m e ξ (μ i) := by
  have hh : 5*ξ*36449 ≤ 5*ξ*((∑ i∈J,(μ i-9))+δ) := by
    by_cases he : ξ=0
    · simp [he]
    exact Nat.mul_le_mul_left _ (hr he)
  have hsum : (∑ _i∈J,(m-ξ))+(∑ i∈J,5*ξ*(μ i-9)) ≤
      (∑ i∈J,payAt m e ξ (μ i))+∑ i∈J,e*μ i := by
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold payAt supplement;omega)
  rw [sum_const,smul_eq_mul,hc,Nat.mul_sub,←mul_sum,←mul_sum] at hsum
  rw [mul_add] at hh
  rw [←hs,mul_add,hc] at hb
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right δ hξe
  omega

theorem Trace.further_paid (τ : Trace ρ fam D S)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H = 6)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hφ : principal φ (toE H))
    (ha : Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
    (hy : y ∈ towerSpace φ (grid ρ) (word ρ fam) (fun i => payAt m e ξ (μ i)) H D
      (S.swap l) l a w (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
    (hz : z ∈ clearSet (toE H) jets (hits fam jets H))
    (hn : ξ≠0 → eval (jets z) (toE (fourth H))≠0) (hξe : 5*ξ≤e)
    (h₁ : 47282*j+D.natDegree*i≤r) (h₂ : hazard (Raw.index H)*j≤e-5*ξ) :
    y ∈ Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) := by
  obtain ⟨hz',hr⟩ := mem_filter.mp hz
  obtain ⟨hl,hv⟩ := mem_filter.mp hz'
  rw [pderiv_map] at hr
  obtain ⟨J,δ,hc,ctx⟩ := τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
  have hε : hazard (Raw.index H)=1 ∧ Raw.index H≤5 ∨ hazard (Raw.index H)=2 := by
    unfold hazard
    split <;> omega
  have hzero : φ (toE H)=0 := (hφ _).mpr dvd_rfl
  have hne := mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
  have hh8 : Raw.index H ≤ 8 := by omega
  have hf (hξ : ξ≠0) : 36449 ≤ (∑ i∈J,(μ i-9))+δ := by
    have hn' := mt read_zero.mpr (hn hξ)
    have hd := fourth_height ctx.degree hn'
    have hroot := roots_bound (J:=J) (μ:=fun i => min (μ i) 9-3) (grid_inj ρ) hn'
      (fun i hi => read_order (ctx.hits i hi) (fourth_drop hu.le (hμ i).divides))
    have he := τ.short
    exact excess_count ctx.mass ((Nat.add_le_add_right hroot _).trans hd) hc (by omega) (by omega)
  have hb := paid_points ctx.mass hf (τ.cost_eq ha hc a) hc hξe
  exact ctx.triangle_paid (v:=5*ξ) (σ:=fun i => payAt m e ξ (μ i)) hne hzero hh8 hε τ.nonzero
    (dvd_mul_left ..) (fun i _ => τ.sites i) τ.clean (τ.residue z hl)
    hb h₁ h₂ hy

end Aster71.Swell
end
end TiltContact

section TiltSample
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple Bevel
variable {ξ : ℕ}

theorem Trace.select_sample (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : ξ≠0 → 9≤H.totalDegree ∧ H.totalDegree≤14 ∧ fourth H≠0) :
    ∃ A : Finset K, A ⊆ hits fam jets H ∧
      Tilt.budget H.totalDegree (Raw.index H)<A.card ∧
      ∀ z ∈ A, ξ≠0 → eval (jets z) (toE (fourth H))≠0 := by
  by_cases he : ξ=0
  · exact ⟨_,Finset.Subset.refl _,lt_of_le_of_lt (Nat.sub_le ..) hh.large,
      fun z _ hz => (hz he).elim⟩
  obtain ⟨hl,hr,hn⟩ := ht he
  obtain ⟨table⟩ := g.table
  let bad := fun z : K => eval (jets z) (toE (fourth H))=0
  let A := hits fam jets H
  let B := A.filter bad
  have hbad : B.card ≤ 160000000000000 := by
    by_cases hnB : B.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hnB,card_empty]
      exact Nat.zero_le _
    have hv : toE (fourth H) ∈ flat.frame E 229 0 := by
      rw [flat_mem,base_degree,base_index]
      exact flat_fourth hu.le (hh.toAtom.degree g.seed)
    have hd : ¬toE H ∣ toE (fourth H) := by
      intro hd
      have h := (local_dvd hh.prime hh.degree_pos).mp hd
      have hx := Raw.index_factor hn h
      have := (flat_fourth hu.le (hh.toAtom.degree g.seed)).2
      omega
    have hh' := hh.full.restrict (show B ⊆ A from filter_subset ..) hnB
    have hroot := hh'.intersection table.toSetup hv hd (fun z hz => (mem_filter.mp hz).2)
    rw [hu] at hroot
    have Hpay : Below H.totalDegree 6 229 0 160000000000000 := by
      generalize H.totalDegree = b at hl hr ⊢
      interval_cases b <;> decide
    exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
  refine ⟨A.filter (fun z => ¬bad z),filter_subset ..,?_,fun z hz _ => (mem_filter.mp hz).2⟩
  have hsum : B.card+(A.filter (fun z => ¬bad z)).card=A.card :=
    card_filter_add_card_filter_not bad
  have hlo : income H.totalDegree (Raw.index H) < A.card := hh.large
  rw [Tilt.budget,hu,if_pos ⟨hl,hr,rfl⟩]
  rw [hu] at hlo
  have hc : 160000000000000 ≤ income H.totalDegree 6 := by
    generalize H.totalDegree = b at hl hr ⊢
    interval_cases b <;> decide
  omega

end Aster71.Swell
end
end TiltSample
end AgMerge_Slateord8_11

section AgMerge_Slateord9_20
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

theorem twice_ne (ht : Clipped.endWeight H=2) :
    pd 3 (pd 3 H) ≠ 0 := by
  rw [Clipped.endWeight_eq] at ht
  have hx : ∃ x ∈ H.support, 1 < x 3 := by
    by_contra! h
    have := (degreeOf_le_iff.mpr h : H.degreeOf 3 ≤ 1)
    omega
  obtain ⟨x,hx,h⟩ := hx
  have h₂ := (le_degreeOf_of_mem_support 3 hx).trans ht.le
  obtain ⟨y,rfl⟩ := lower_term (show 0<x 3 by omega)
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h h₂
  obtain ⟨z,rfl⟩ := lower_term (show 0<y 3 by omega)
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h₂
  have hz : z 3=0 := by omega
  intro he
  have hzero := congrArg (fun f : Form k => f.coeff z) he
  have hunit : (1:Polynomial k)+1 ≠ 0 := by
    have h₀ : (2:k)≠0 := by
      exact_mod_cast (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr (by decide)
    rw [one_add_one_eq_two,←map_ofNat (Polynomial.C (R:=k))]
    exact Polynomial.C_ne_zero.mpr h₀
  simp only [coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,hz,zero_add,Nat.cast_one,
    Nat.cast_zero,mul_one] at hzero
  exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero

theorem twice_height (hn : pd 3 (pd 3 H) ≠ 0) (d : ℕ) :
    altitude d (pd 3 (pd 3 H))+2*d ≤ altitude d H := by
  have hn' : pd 3 H≠0 := fun he => hn (by rw [he,map_zero])
  have := partial_height 3 hn d
  have := partial_height 3 hn' d
  omega

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem twice_high (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H=2) (hz : crest H=0)
    (hd : (pd 3 (pd 3 H)).totalDegree=n) (hl : 8≤n) (hr : n≤9) (d : ℕ) :
    262144 + d*(n+2) ≤ (∑ i,(n-μ i)) + altitude d H := by
  have hn := twice_ne ht
  obtain ⟨x,hx,he⟩ := (pd 3 (pd 3 H)).support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => y.degree)
  have hx' : x.degree=n := he.symm.trans hd
  let v := fun i => if n ≤ μ i then 1 else (0:ℕ)
  have hv : 262144 ≤ (∑ i,(n-μ i)) + ∑ i,v i := by
    have he : 262144 = ∑ _i : ι,(1:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have bound := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    next hii =>
      apply line_coeff.mp _ x
      rw [pow_one]
      exact crest_flat (hp i).divides hii (by omega) (by omega) hu.le hz hd.le
    rw [pow_zero];exact one_dvd _)
  have he' := Raw.ceiling d _ x hx
  rw [hx'] at he'
  have hs := twice_height hn d
  rw [mul_add,mul_comm d 2]
  omega

end Triple
end Aster71.Contact
end
end AgMerge_Slateord9_20

section AgMerge_PlaneTrace
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem fourth_high (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H=2) (hz : fourth H=0)
    (hd : (pd 3 (pd 3 H)).totalDegree=n) (hl : 8≤n) (hr : n≤9) (d : ℕ) :
    262144 + d*(n+2) ≤ (∑ i,(n-μ i)) + altitude d H := by
  have hn := twice_ne ht
  obtain ⟨x,hx,he⟩ := (pd 3 (pd 3 H)).support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => y.degree)
  have hx' : x.degree=n := he.symm.trans hd
  let v := fun i => if n ≤ μ i then 1 else (0:ℕ)
  have hv : 262144 ≤ (∑ i,(n-μ i)) + ∑ i,v i := by
    have he : 262144 = ∑ _i : ι,(1:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have bound := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    next hii =>
      apply line_coeff.mp _ x
      rw [pow_one]
      exact fourth_flat (hp i).divides hii (by omega) (by omega) hu.le hz hd.le
    rw [pow_zero];exact one_dvd _)
  have he' := Raw.ceiling d _ x hx
  rw [hx'] at he'
  have hs := twice_height hn d
  rw [mul_add,mul_comm d 2]
  omega

end Triple
end Aster71.Contact
end

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv

theorem Trace.fourth_low_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2) (hz : fourth H=0)
    (hl : (pd 3 (pd 3 H)).totalDegree ≤ 7)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    2*262144+5*178353+2*(131071+D.natDegree) ≤
      (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  let F := pd 3 (pd 3 H)
  have hn : F ≠ 0 := twice_ne ht
  have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hl.trans (by decide : 7≤229),hw.trans (by decide : 0≤98)⟩)
      hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz',hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz'
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
  let v := fun i => if i ∈ J then μ i-2 else min (μ i-7) 2
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi =>
      apply read_order (hs i hi)
      simpa only [Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
    have hdiv : lineX (grid ρ i)^min (μ i-7) 2 ∣ F := by
      by_cases h9 : 9 ≤ μ i
      · rw [min_eq_right (by omega : 2≤μ i-7)]
        exact twice_fourth (hp i).divides h9 hu.le hz hl
      by_cases h8 : 8 ≤ μ i
      · rw [show min (μ i-7) 2 = 1 by omega,pow_one]
        exact fourth_flat (hp i).divides (by omega : 7≤μ i) (by omega) (by decide) hu.le hz hl
      rw [show min (μ i-7) 2 = 0 by omega,pow_zero]
      exact one_dvd _
    obtain ⟨G,hG⟩ := hdiv
    rw [hG,map_mul,map_pow,lineX,eval_C]
    exact dvd_mul_right _ _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans hdeg
  have hsum : 2*262144+5*178353 ≤ (∑ i,(9-μ i)) + ∑ i,v i := by
    have hu' : (∑ _ : I,(2:ℕ)) = 2*262144 := by simp [IRSProfile.card_index]
    have hj : (∑ i : I, if i∈J then 5 else (0:ℕ)) = 5*178353 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc];decide
    rw [←hu',←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have he : altitude (131071+D.natDegree) F + 2*(131071+D.natDegree) ≤
      altitude (131071+D.natDegree) H := twice_height hn _
  omega

end Aster71.Swell
end
end AgMerge_PlaneTrace

section AgMerge_Slateord6_21
set_option autoImplicit false

section SlopePay
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv

open Bevel
variable {x : Shape} {F : Form k}

theorem Trace.linear_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hn : F≠0) (hl : topSlope F ≤ 1)
    (hcost : altitude (131071+D.natDegree) F+9*(131071+D.natDegree) ≤ altitude (131071+D.natDegree) H)
    (h8 : ∀ {α β : k} {m : ℕ},lineX α^m ∣ tube α β H → 8≤m →
      ∀ j≤1,lineX α ∣ tube α β (iter 0 j F))
    (h9 : ∀ {α β : k} {m : ℕ},lineX α^m ∣ tube α β H → 9≤m →
      lineX α^2 ∣ tube α β F) :
    min (262144+178353+9*(131071+D.natDegree)) (178353+11*(131071+D.natDegree)) ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  obtain ⟨hw,hb⟩ := linear_shape hl
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb.trans (by decide : 1≤229),hw.trans (by decide : 0≤98)⟩)
      hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) F
  let v := fun i => if i∈J ∧ 9≤μ i then 2 else if 8≤μ i then 1 else (0:ℕ)
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi => exact read_order (hs i hi.1) (h9 (hp i).divides hi.2)
    split
    next hi =>
      have hdiv : lineX (grid ρ i)^1 ∣ F := by
        apply lift_dvd (β:=word ρ fam i) hw hb (by decide)
        intro j hj
        rw [pow_one]
        exact h8 (hp i).divides hi j hj
      obtain ⟨G,hG⟩ := hdiv
      rw [hG,map_mul,map_pow,lineX,eval_C]
      exact dvd_mul_right _ _
    rw [pow_zero]
    exact one_dvd _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans hdeg
  have hsum : 262144+178353 ≤ (∑ i,(9-μ i)) + ∑ i,v i := by
    have hu' : (∑ _ : I,(1:ℕ)) = 262144 := by simp [IRSProfile.card_index]
    have hj : (∑ i : I, if i∈J then 1 else (0:ℕ)) = 178353 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc];decide
    rw [←hu',←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;by_cases hi : i∈J <;> simp only [hi,true_and,false_and,if_true,if_false] <;> split_ifs <;> omega)
  omega

theorem Trace.residual_reserve (τ : Trace ρ fam D S)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : topSlope H=15)
    (ht : ∀ x∈H.support,Finsupp.weight Bevel.slope x=15 → x.degree=12)
    (hx : x∈H.support) (hw : Finsupp.weight Bevel.slope x=15) :
    min (262144+178353+9*(131071+D.natDegree)) (178353+11*(131071+D.natDegree)) ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  have hdeg := ht x hx hw
  have h₀ : x 0=9 := by rw [slope_eq,deg_eq] at hw;rw [deg_eq] at hdeg;omega
  obtain ⟨x,rfl⟩ := lower_term (by omega : 0<x 0)
  have hy : x.degree=11 := by rw [map_add Finsupp.degree,Finsupp.degree_single] at hdeg;omega
  have hs' : Finsupp.weight Bevel.slope x=14 := by
    rw [map_add (Finsupp.weight Bevel.slope),Finsupp.weight_single,show Bevel.slope 0=1 by decide] at hw
    simp at hw;omega
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h₀
  have hn := nonzero_after 0 (by omega) (mem_support_iff.mp hx)
  rw [iter_one] at hn
  have he : ∃ z∈fam.labels,H.coeff x+((fam.g z).map ρ)*(pd 0 H).coeff x ≠ 0 := by
    obtain ⟨z,hz,z',hz',hne⟩ := Finset.one_lt_card.mp fam.many
    by_contra! hh
    exact fam.distinct hz hz' hne (Polynomial.map_injective _ ρ.injective
      (mul_right_cancel₀ hn (add_left_cancel ((hh z hz).trans (hh z' hz').symm))))
  obtain ⟨z,hz,hne⟩ := he
  obtain ⟨J,hc,hJ⟩ := chosen ρ fam hz
  let d := 131071+D.natDegree
  have hL := Raw.ceiling d H _ hx
  rw [hdeg] at hL
  have h₁ : (H.coeff x).natDegree + d*11 ≤ altitude d H := by
    by_cases h : x∈H.support
    · simpa only [hy] using Raw.ceiling d H x h
    rw [MvPolynomial.notMem_support_iff.mp h,Polynomial.natDegree_zero]
    omega
  have h₂ := Raw.ceiling d (pd 0 H) x (mem_support_iff.mpr hn)
  rw [hy] at h₂
  have h₃ := partial_height (F:=H) 0 (by intro h;exact hn (by simp [h])) d
  have h₄ : ((fam.g z).map ρ).natDegree ≤ d := (Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
  have h₅ := Polynomial.natDegree_mul_le (p:=((fam.g z).map ρ)) (q:=(pd 0 H).coeff x)
  have h₆ := Polynomial.natDegree_add_le (H.coeff x) (((fam.g z).map ρ)*(pd 0 H).coeff x)
  let v := fun i => if 9≤μ i then 1 else (0:ℕ)
  have hr := roots_bound (J:=J) (μ:=v) (grid_inj ρ) hne (fun i hi => by
    unfold v
    split
    · rw [pow_one]
      exact residual_root hs ht hy hs' (hJ i hi) ‹_› (hp i).divides
    rw [pow_zero];exact one_dvd _)
  have hsum : 178353 ≤ (∑ i∈J,(9-μ i)) + ∑ i∈J,v i := by
    have hv : 178353 = ∑ _i∈J,(1:ℕ) := by simp [hc]
    rw [hv,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have hfull := sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i => 9-μ i) (fun _ => Nat.zero_le _)
  have hd : 131071≤d := by unfold d;omega
  change min (262144+178353+9*(131071+D.natDegree)) (178353+11*(131071+D.natDegree)) ≤ _ + altitude d H
  omega

end Aster71.Swell
end
end SlopePay

section SlopeThree
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv

open Bevel
variable {x : Shape} {F : Form k}

theorem Trace.slope_three (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (hb : H.totalDegree=12)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (hs : 15≤topSlope H) :
    min (262144+178353+9*(131071+D.natDegree)) (178353+11*(131071+D.natDegree)) ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  let d := 131071+D.natDegree
  have hd : d ≤ 262144 := by unfold d;have := τ.short;omega
  have he : 131071 ≤ d := by unfold d;omega
  change min (262144+178353+9*(131071+D.natDegree)) (178353+11*(131071+D.natDegree)) ≤ _ + altitude d H
  by_cases h4 : 16≤topSlope H
  · have hv := slope_four (m:=9) (grid_inj ρ) IRSProfile.card_index hp hb hu h4
      (by decide) (by decide) (by decide) d hd
    exact le_trans (by omega) hv
  have hs' : topSlope H=15 := by omega
  by_cases hn : iter 0 3 (iter 1 6 H) = 0
  case neg =>
    have hdiv {α β : k} {m : ℕ} (h : lineX α^m ∣ tube α β H) (hm : 8≤m) :
        lineX α^2 ∣ iter 0 3 (iter 1 6 H) :=
      iter_clean 0 3 (six_coord (n:=3) hu.le hs'.le (by decide) h hm)
    apply τ.linear_reserve g hh hu hp hn
    · have ha := iter_slope 0 3 (iter 1 6 H)
      have hc := iter_slope 1 6 H
      rw [show Bevel.slope 0=1 by decide] at ha
      rw [show Bevel.slope 1=2 by decide] at hc
      omega
    · have ha := iter_cost 0 hn d
      have hc := iter_cost 1 (iter_source 0 hn) d
      change altitude d _ + 9*d ≤ altitude d H
      omega
    · intro α β m h hm j _
      have hv := carries (tube α β) (iter_clean 0 j (hdiv h hm))
      exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hv
    · intro α β m h hm
      exact carries (tube α β) (hdiv h (by omega))
  by_cases hn' : iter 0 4 (iter 1 5 H) = 0
  case neg =>
    apply τ.linear_reserve g hh hu hp hn'
    · have ha := iter_slope 0 4 (iter 1 5 H)
      have hc := iter_slope 1 5 H
      rw [show Bevel.slope 0=1 by decide] at ha
      rw [show Bevel.slope 1=2 by decide] at hc
      omega
    · have ha := iter_cost 0 hn' d
      have hc := iter_cost 1 (iter_source 0 hn') d
      change altitude d _ + 9*d ≤ altitude d H
      omega
    · exact fun h hm j hj => five_single hu.le h hm hn hj
    · exact fun h hm => five_double hu.le h hm hn
  by_cases hm : iter 0 4 (iter 1 4 (pd 2 H)) = 0
  case neg =>
    apply τ.linear_reserve g hh hu hp hm
    · have ha := iter_slope 0 4 (iter 1 4 (pd 2 H))
      have hc := iter_slope 1 4 (pd 2 H)
      have hf : topSlope (pd 2 H) ≤ topSlope H-2 :=
        weightedTotalDegree_pderiv_le_sub Bevel.slope 2 H
      rw [show Bevel.slope 0=1 by decide] at ha
      rw [show Bevel.slope 1=2 by decide] at hc
      omega
    · have ha := iter_cost 0 hm d
      have hc := iter_cost 1 (iter_source 0 hm) d
      have hf := partial_height 2 (iter_source 1 (iter_source 0 hm)) d
      change altitude d _ + 9*d ≤ altitude d H
      omega
    · exact fun h hx j hj => mixed_single hu.le h hx hn hj
    · exact fun h hx => mixed_double hu.le h hx hn
  by_cases hel : ∃ x∈H.support,Finsupp.weight Bevel.slope x=15 ∧ x.degree=11
  · obtain ⟨x,hx,hx',hdeg⟩ := hel
    have ha : x 0<9 := by
      rw [slope_eq,deg_eq] at hx'
      rw [deg_eq] at hdeg
      omega
    have hc := crest_bound (grid_inj ρ) IRSProfile.card_index hp hx (hx'.trans hs'.symm) ha d
    rw [hdeg] at hc
    exact le_trans (by omega) hc
  have ht (x : Shape) (hx : x∈H.support) (hx' : Finsupp.weight Bevel.slope x=15) :
      x.degree=12 := by
    have hl : x.degree ≠ 11 := fun h => hel ⟨x,hx,hx',h⟩
    have hdeg : x.degree≤12 := (le_totalDegree hx).trans hb.le
    have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    rw [ord_eq] at hw
    rw [slope_eq] at hx'
    have he' := deg_eq x
    by_contra hc
    by_cases hx₁ : x 1=6
    · exact six_left hx (by omega) hx₁ (by omega) (by omega) hn
    by_cases hx₂ : x 1=5
    · exact five_left hx (by omega) hx₂ (by omega) (by omega) hn'
    exact mixed_left hx (by omega) (by omega) (by omega) (by omega) hm
  obtain ⟨x,hx,hx'⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hh.prime.ne_zero)
    (fun y => Finsupp.weight Bevel.slope y)
  exact τ.residual_reserve hp hs' ht hx (hx'.symm.trans hs')



end Aster71.Swell
end
end SlopeThree
end AgMerge_Slateord6_21

section AgMerge_Slateord9_15
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem high_floor (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H=2) (hz : crest H=0)
    (hd : (pd 3 (pd 3 H)).totalDegree=n) (hl : 3≤n) (hr : n≤9) (d : ℕ) :
    262144 + d*(n+2) ≤ (∑ i,(n-μ i)) + altitude d H := by
  have hn := twice_ne ht
  obtain ⟨x,hx,he⟩ := (pd 3 (pd 3 H)).support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => y.degree)
  have hx' : x.degree=n := he.symm.trans hd
  let v := fun i => if n ≤ μ i then 1 else (0:ℕ)
  have hv : 262144 ≤ (∑ i,(n-μ i)) + ∑ i,v i := by
    have he : 262144 = ∑ _i : ι,(1:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have bound := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    next hii =>
      apply line_coeff.mp _ x
      rw [pow_one]
      exact crest_flat (hp i).divides hii (by omega) (by omega) hu.le hz hd.le
    rw [pow_zero];exact one_dvd _)
  have he' := Raw.ceiling d _ x hx
  rw [hx'] at he'
  have hs := twice_height hn d
  rw [mul_add,mul_comm d 2]
  omega

end Triple
end Aster71.Contact
end

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv


theorem Trace.floor_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (M : ℕ) (hm : 7≤M) (hu' : M≤8) (hb : H.totalDegree ≤ M+2) :
    (if M=7 then 1284978+3*D.natDegree else 1441783+9*D.natDegree) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  have short := τ.short
  by_cases hz : crest H = 0
  case neg =>
    have := τ.crest_reserve g hh hu hz hp M hu'
    split <;> omega
  let F := pd 3 (pd 3 H)
  have hd : F.totalDegree ≤ M := (degree_step 3 (degree_step 3 hb)).trans (by omega)
  by_cases hhigh : M-1≤F.totalDegree
  · have hh' := high_floor (grid_inj ρ) IRSProfile.card_index hp hu ht hz
      (show (pd 3 (pd 3 H)).totalDegree=F.totalDegree by rfl) (by omega) (by omega)
      (131071+D.natDegree)
    have ha := sum_le_sum (s:=univ) (fun i _ => Nat.sub_le_sub_right hd (μ i))
    refine le_trans ?_ (hh'.trans (Nat.add_le_add_right ha _))
    have hv := Nat.mul_le_mul (le_refl (131071+D.natDegree))
      (show M+1≤F.totalDegree+2 by omega)
    rw [Nat.mul_add, mul_comm _ M] at hv
    interval_cases M <;> split <;> omega
  have hl : F.totalDegree ≤ M-2 := by omega
  have hn : F ≠ 0 := twice_ne ht
  have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hl.trans (by omega : M-2≤229),hw.trans (by decide : 0≤98)⟩)
      hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz',hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz'
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
  let v := fun i => if i ∈ J then μ i-2 else min (μ i-(M-2)) 2
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi =>
      apply read_order (hs i hi)
      simpa only [Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
    have hdiv : lineX (grid ρ i)^min (μ i-(M-2)) 2 ∣ F := by
      by_cases h9 : M ≤ μ i
      · rw [min_eq_right (by omega : 2≤μ i-(M-2))]
        interval_cases M
        · exact crest_twice7 (hp i).divides h9 hu.le hz hl
        exact crest_twice8 (hp i).divides h9 hu.le hz hl
      by_cases h8 : M-1 ≤ μ i
      · rw [show min (μ i-(M-2)) 2 = 1 by omega,pow_one]
        exact crest_flat (hp i).divides (by omega : M-2≤μ i) (by omega) (by omega) hu.le hz hl
      rw [show min (μ i-(M-2)) 2 = 0 by omega,pow_zero]
      exact one_dvd _
    obtain ⟨G,hG⟩ := hdiv
    rw [hG,map_mul,map_pow,lineX,eval_C]
    exact dvd_mul_right _ _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans hdeg
  have hsum : 2*262144+(M-4)*178353 ≤ (∑ i,(M-μ i)) + ∑ i,v i := by
    have hu' : (∑ _ : I,(2:ℕ)) = 2*262144 := by simp [IRSProfile.card_index]
    have hj : (∑ i : I, if i∈J then M-4 else (0:ℕ)) = (M-4)*178353 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
    rw [←hu',←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have he : altitude (131071+D.natDegree) F + 2*(131071+D.natDegree) ≤
      altitude (131071+D.natDegree) H := twice_height hn _
  split <;> omega

end Aster71.Swell
end
end AgMerge_Slateord9_15

section AgMerge_AffineTrace
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv

variable {χ ξ : ℕ} {fast cut : Bool} {rm : ℕ}

theorem Trace.affine_sample (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (htop : Clipped.endWeight H = 2)
    (hl : 8 ≤ H.totalDegree) (hr : H.totalDegree ≤ 15)
    (hξ : ξ≠0 → 9≤H.totalDegree ∧ H.totalDegree≤14)
    (ht : ξ≠0 → fourth H≠0)
    (hχ : χ<30) (hplus : χ<20 ∨ 250580000000000000 < (hits fam jets H).card) :
    ∃ B : Finset K, B ⊆ hits fam jets H ∧
      Affine.budget ((χ,rm,cut),fast) H.totalDegree (Raw.index H)<B.card ∧
      (∀ z ∈ B, ξ≠0 → eval (jets z) (toE (fourth H))≠0) ∧
      (∀ z ∈ B,eval (jets z) (pd 3 (pd 3 (toE H)))≠0) := by
  obtain ⟨A,hA,hlo,hvalid⟩ : ∃ A : Finset K, A ⊆ hits fam jets H ∧
      Affine.amount ((χ,rm,cut),fast) H.totalDegree (Raw.index H)<A.card+160000000000000 ∧
      (∀ z ∈ A, ξ≠0 → eval (jets z) (toE (fourth H))≠0) := by
    have hbase : Affine.amount ((χ,rm,cut),fast) H.totalDegree (Raw.index H) < (hits fam jets H).card := by
      unfold Affine.amount
      split
      · exact hh.large
      next h => exact hplus.resolve_left h
    by_cases hz : ξ=0
    · exact ⟨_,Finset.Subset.refl _,hbase.trans_le (Nat.le_add_right ..),fun _ _ h => (h hz).elim⟩
    obtain ⟨hl',hr'⟩ := hξ hz
    have hn := ht hz
    obtain ⟨table⟩ := g.table
    let bad := fun z : K => eval (jets z) (toE (fourth H))=0
    let A := hits fam jets H
    let B := A.filter bad
    have hbad : B.card ≤ 160000000000000 := by
      by_cases hnB : B.Nonempty
      case neg =>
        rw [not_nonempty_iff_eq_empty.mp hnB,card_empty]
        exact Nat.zero_le _
      have hv : toE (fourth H) ∈ flat.frame E 229 0 := by
        rw [flat_mem,base_degree,base_index]
        exact flat_fourth hu.le (hh.toAtom.degree g.seed)
      have hd : ¬toE H ∣ toE (fourth H) := by
        intro hd
        have h := (local_dvd hh.prime hh.degree_pos).mp hd
        have hx := Raw.index_factor hn h
        have := (flat_fourth hu.le (hh.toAtom.degree g.seed)).2
        omega
      have hh' := hh.full.restrict (show B ⊆ A from filter_subset ..) hnB
      have hroot := hh'.intersection table.toSetup hv hd (fun z hz => (mem_filter.mp hz).2)
      rw [hu] at hroot
      have Hpay : Below H.totalDegree 6 229 0 160000000000000 := by
        generalize H.totalDegree = b at hl' hr' ⊢
        interval_cases b <;> decide
      exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
    refine ⟨A.filter (fun z => ¬bad z),filter_subset ..,?_,fun z hz _ => (mem_filter.mp hz).2⟩
    have hsum : B.card+(A.filter (fun z => ¬bad z)).card=A.card :=
      card_filter_add_card_filter_not bad
    unfold A at hsum ⊢
    omega
  obtain ⟨table⟩ := g.table
  let F := pd 3 (pd 3 H)
  have hn : F≠0 := second_ne htop
  have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  let bad := fun z : K => eval (jets z) (toE F)=0
  let B := A.filter bad
  have hbad : B.card ≤ 10000000000000 := by
    by_cases hnB : B.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hnB,card_empty]
      exact Nat.zero_le _
    have hv : toE F ∈ flat.frame E 14 0 := by
      rw [flat_mem,base_degree,base_index]
      exact ⟨(degree_step 3 (degree_step 3 hr)).trans (by decide),hw⟩
    have hd : ¬toE H ∣ toE F := by
      intro hd
      have h := (local_dvd hh.prime hh.degree_pos).mp hd
      have hx := Raw.index_factor hn h
      omega
    have hh' := hh.full.restrict ((show B ⊆ A from filter_subset ..).trans hA) hnB
    have hroot := hh'.intersection table.toSetup hv hd (fun z hz => (mem_filter.mp hz).2)
    rw [hu] at hroot
    have Hpay : Below H.totalDegree 6 14 0 10000000000000 := by
      generalize H.totalDegree = b at hl hr ⊢
      interval_cases b <;> decide
    exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
  refine ⟨A.filter (fun z => ¬bad z),(filter_subset ..).trans hA,?_,
    fun z hz => hvalid z (mem_filter.mp hz).1,fun z hz => ?_⟩
  · have hsum : B.card+(A.filter (fun z => ¬bad z)).card=A.card :=
      card_filter_add_card_filter_not bad
    have hn' : 170000000000000≤Affine.amount ((χ,rm,cut),fast) H.totalDegree (Raw.index H) := by
      unfold Affine.amount
      rw [hu]
      split
      · generalize H.totalDegree = b at hl hr ⊢
        interval_cases b <;> decide
      decide
    rw [Affine.budget,if_neg (show ¬30≤χ by omega)]
    omega
  rw [pderiv_map,pderiv_map]
  exact (mem_filter.mp hz).2

theorem Trace.affine {r₂ χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight H = 2)
    (hpair : DoubleCut.topPair H=r₂)
    (hbl : 8 ≤ H.totalDegree) (hbr : H.totalDegree ≤ 15)
    (hact : (χ=10 ∨ χ=20) → fourth H≠0)
    (hχ : χ<30) (h14 : χ=14 → H.totalDegree+3 ≤ topSlope H)
    (hlow : r₂=2 → χ=15 → H.totalDegree=12 → topSlope H≤14) (hplus : χ<20 ∨ 250580000000000000 < (hits fam jets H).card)
    (hreserve : ∀ μ : I → ℕ, (∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) →
      ∀ L₀ L₁ y, (topSlope H=L₁ ∨ y≤L₀-L₁) →
      Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
        D.natDegree L₁ (L₀-L₁) y μ)
    (hp : Affine.Plan H.totalDegree (Raw.index H) r₂ χ) : False := by
  have hsz := τ.short
  let d := 131071+D.natDegree
  have hd : d≤132040 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178353 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  have hdeg := altitude_degree d hh.prime.ne_zero
  obtain ⟨a,w,z₀,p₀,l,d₀,c,p,hfund⟩ := hp (altitude d H)
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hdeg) (Nat.lt_succ_of_le hL)
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := Bevel.Tilt.choose_funds_at hfund
    hsz (altitude_degree d hh.prime.ne_zero) hL H rfl rfl h14
  have hq := DoubleCut.span_width (E:=E) htop hu₆ hpair
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  obtain ⟨table⟩ := g.table
  have hc : (toE H).degreeOf 3=2 := (Clipped.endWeight_eq _).symm.trans
    ((DoubleCut.base_top H).trans htop)
  have hn : pd 3 (pd 3 (toE H)) ≠ 0 := by
    rw [pderiv_map,pderiv_map]
    exact base_ne (second_ne htop)
  have hfull := hh.full
  rw [hu₆] at hfull
  have hLowE : r₂=2 → χ=15 → H.totalDegree=12 → WeightCap Bevel.slope 14 (toE H) := by
    intro h₁ h₂ h₃
    apply Finset.sup_le_iff.mp
    rw [base_support]
    exact hlow h₁ h₂ h₃
  obtain ⟨fast,cut,δ',hpath⟩ := Affine.choice χ hχ ((DoubleCut.base_pair H).trans hpair) hfull table hφ hf hc hn hbl hbr hLowE
  specialize p fast cut
  have ho : OrderedD H.totalDegree a w z₀ p₀ r₂ := by
    intro t
    have hv := (DoubleCut.view_incrementC hφ (base_ne hh.prime.ne_zero)
      ((base_degree _).le.trans hF.meter.size) ((base_index _).le.trans hF.meter.width)
      ((DoubleCut.base_top H).trans htop) hF.meter.cap ((DoubleCut.base_pair H).trans hpair) hF.meter.joint t).2
    simpa only [base_degree,base_index,hu₆,hq] using hv
  obtain ⟨r,hr,hs⟩ := p.supply ho
  have hr' : ∑ t ∈ range (w+1), DoubleCut.incrementC a w z₀ p₀ r₂ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₂ (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  have funded : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ := hreserve μ hμ _ _ _ hS'
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateSliding hh.toAtom τ.positive htop hpair hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index funded hφ hF hr'
  obtain ⟨A,hA,hcard,hvalid,hsecond⟩ := τ.affine_sample (ξ:=ξ) (fast:=fast) (rm:=r₂) (cut:=if fast=true ∧ r₂=2 then cut else false) g hh hu₆ htop
    hbl hbr (fun hn => ⟨(hopt.resolve_left hn).1,(hopt.resolve_left hn).2.1⟩) (fun hn => hact (hopt.resolve_left hn).2.2) hχ hplus
  have hh' := hh.full.restrict hA (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
  apply Affine.rejectD (m:=e-5*ξ) hh' table hcard hh.band (hh.toAtom.short g.seed) hpath hsecond hφ hf
    ρ h₀ hroof hq hu₆ p (hs n hn) hsz (by omega)
  intro z hz i j h₁ h₂
  obtain ⟨hz',hr⟩ := mem_filter.mp hz
  exact τ.further_paid hh hu₆ hμ hφ hallow hy (mem_filter.mpr ⟨hA hz',hr⟩)
    (hvalid z hz') (by omega) h₁ h₂

end Aster71.Swell

end
end
end AgMerge_AffineTrace

section AgMerge_Slateord7_10
set_option autoImplicit false

section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv


theorem Trace.spot_balance (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    ∀ s≤Bevel.topSlope H, Bevel.Spot.Balance H.totalDegree s (altitude (131071+D.natDegree) H) μ := by
  intro s hs M
  unfold Bevel.Spot.quota
  split
  next hl =>
    exact (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))).trans
      (τ.second_reserve g hh hu ht hp M hl)
  split
  next hM =>
    obtain ⟨rfl,hb⟩ := hM
    have := τ.floor_reserve g hh hu ht hp 8 (by decide) (by decide) hb
    norm_num at this
    omega
  exact Nat.zero_le _

end Aster71.Swell
end
end SpotBalance

section SpotHalt
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

theorem Trace.spotD {r₂ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight H = 2)
    (hpair : DoubleCut.topPair H=r₂)
    (hp : Bevel.Spot.PlanD H.totalDegree (Raw.index H) r₂) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132040 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178353 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,z₀,p₀,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := Bevel.Spot.choose_funds hfund
    τ.short (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hq := DoubleCut.span_width (E:=E) htop hu₆ hpair
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  have ho : OrderedD H.totalDegree a w z₀ p₀ r₂ := by
    intro t
    have hv := (DoubleCut.view_incrementC hφ (base_ne hh.prime.ne_zero)
      ((base_degree _).le.trans hF.meter.size) ((base_index _).le.trans hF.meter.width)
      ((DoubleCut.base_top H).trans htop) hF.meter.cap ((DoubleCut.base_pair H).trans hpair) hF.meter.joint t).2
    simpa only [base_degree,base_index,hu₆,hq] using hv
  obtain ⟨r,hr,hs⟩ := p.supply ho
  have hr' : ∑ t ∈ range (w+1), DoubleCut.incrementC a w z₀ p₀ r₂ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₂ (toE H)) t*r t ≤ c := by
    rw [hq];exact hr
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.Spot.interpolateSliding hh.toAtom τ.positive htop hpair hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index (τ.spot_balance g hh hu₆ htop hμ) hφ hF hr'
  obtain ⟨table⟩ := g.table
  exact rejectD hh.full table hh.large hh.band (hh.toAtom.short g.seed) hφ hf
    ρ h₀ hroof hq hu₆ p (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)



end Aster71.Swell
end
end
end SpotHalt
end AgMerge_Slateord7_10

section AgMerge_QuadraticComplete
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel


theorem small_cases (hc : 2≤b) (hr : b≤7) :
    Bevel.Spot.PlanD b 6 2 ∧ Bevel.Spot.PlanD b 6 3 := by
  interval_cases b
  · exact ⟨Bevel.Spot.plan_small6_2_2,Bevel.Spot.plan_small6_2_3⟩
  · exact ⟨Bevel.Spot.plan_small6_3_2,Bevel.Spot.plan_small6_3_3⟩
  · exact ⟨Bevel.Spot.plan_small6_4_2,Bevel.Spot.plan_small6_4_3⟩
  · exact ⟨Bevel.Spot.plan_small6_5_2,Bevel.Spot.plan_small6_5_3⟩
  · exact ⟨Bevel.Spot.plan_small6_6_2,Bevel.Spot.plan_small6_6_3⟩
  · exact ⟨Bevel.Spot.plan_small6_7_2,Bevel.Spot.plan_small6_7_3⟩

theorem Trace.quadratic_center (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) :
    Raw.index H=6 ∧ 8≤H.totalDegree ∧ H.totalDegree≤15 ∧ endWeight H=2 := by
  have hu := (bounds hh.band).2.2.2.1
  obtain ⟨hi,hb,hr,ht⟩ := τ.quadratic_six g hh
  refine ⟨hi,?_,?_,ht⟩
  · by_contra! hsmall
    obtain ⟨h₂,h₃⟩ := small_cases hb (by omega : H.totalDegree≤7)
    rcases topPair_cases hi ht with hv|hv
    · exact τ.spotD g hh hu hi ht hv (by rw [hi];exact h₂)
    exact τ.spotD g hh hu hi ht hv (by rw [hi];exact h₃)
  by_contra! hlarge
  obtain ⟨χ,hm,hinc,hg⟩ := τ.split_labels g hh (Or.inl hi)
  have hq : Banner.width (toE H)=Raw.index H := (top_width ht hi).trans hi.symm
  have he : H.totalDegree=16 := by omega
  refine τ.gapCrop g hh hu hq ht (Or.inl hi) (by omega) ?_ hm hinc hg ?_
  · rw [hi,he];decide
  rw [hi,he]
  have hχ : χ=30 ∨ χ=31 := by omega
  rcases hχ with rfl|rfl
  · exact plan_crop6_16_30
  · exact plan_crop6_16_31

end Aster71.Swell
end
end
end AgMerge_QuadraticComplete

set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv


section
variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} [Fintype ι]
theorem slope_crest (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=u) (hs : b+j ≤ topSlope H)
    (hl : 1≤b) (hm : b < m+j) (d : ℕ) :
    262144 + (b+j-u)*d ≤ (∑ i,(m-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  rw [Nat.mul_comm]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left d (by omega : b+j-u≤x.degree)) _).trans
    (crest_bound hi hc hp hx ht (by omega : x 0 < m) _)

theorem slope_strong_5 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=6) (hs : b+5 ≤ topSlope H)
    (hl : 8≤b) (hr : b≤12) (hm : b≤m+2) (d : ℕ) (hd : d≤262144) :
    262144 + b*d ≤ (∑ i,(m-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  rw [Nat.mul_comm b]
  by_cases hdeg : b ≤ x.degree
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
      (crest_bound hi hc hp hx ht (by omega : x 0 < m) _)
  have hx₁ : x 1 = 6 := by omega
  have ht' : topSlope H ≤ (b-7)+12 := by omega
  let v := fun i => if m ≤ μ i then 2 else if m-1 ≤ μ i then 1 else (0:ℕ)
  have hv : 2*262144 ≤ (∑ i,(m-μ i)) + ∑ i,v i := by
    have he : 2*262144 = ∑ _i : ι,(2:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split_ifs <;> omega)
  have hh := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    · exact six_coeff hu.le ht' (by omega) (hp i).divides (by omega) hx₁
    split
    · rw [pow_one];exact peak_zero (hp i).divides hx ht (by omega)
    rw [pow_zero];exact one_dvd _)
  have hh' := Raw.ceiling d H x hx
  rw [show b=x.degree+1 by omega,mul_add,mul_one]
  omega

theorem slope_strong_6 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=6) (hs : b+6 ≤ topSlope H)
    (hl : 8≤b) (hr : b≤11) (hm : b≤m+1) (d : ℕ) (hd : d≤262144) :
    2*262144 + b*d ≤ (∑ i,(m-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  rw [Nat.mul_comm b]
  have hx₁ : x 1 = 6 := by omega
  have ht' : topSlope H ≤ (b-6)+12 := by omega
  let v := fun i => if m ≤ μ i then 2 else if m-1 ≤ μ i then 1 else (0:ℕ)
  have hv : 2*262144 ≤ (∑ i,(m-μ i)) + ∑ i,v i := by
    have he : 2*262144 = ∑ _i : ι,(2:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split_ifs <;> omega)
  have hh := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    · exact six_coeff hu.le ht' (by omega) (hp i).divides (by omega) hx₁
    split
    · rw [pow_one];exact peak_zero (hp i).divides hx ht (by omega)
    rw [pow_zero];exact one_dvd _)
  have hh' := Raw.ceiling d H x hx
  rw [show b=x.degree by omega]
  omega

end

theorem pure_iter {F : Form k} (hi : Raw.index F≤0)
    (he : F.totalDegree=n) (hn : F≠0) (hj : j≤n) (hc : n<2130706433) :
    iter 0 j F ≠ 0 := by
  obtain ⟨x,hx,he'⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => y.degree)
  have hdeg : x.degree=n := he'.symm.trans he
  have hw := (Finset.le_sup (f:=fun x : Shape => ord x) hx).trans hi
  rw [ord_eq] at hw
  rw [deg_eq] at hdeg
  have hx' : x = Finsupp.single 0 (n-j) + Finsupp.single 0 j := by
    ext i
    fin_cases i <;> simp <;> omega
  have hh := mem_support_iff.mp hx
  rw [hx'] at hh
  have hd := nonzero_after 0 (by rw [Finsupp.single_eq_same];omega) hh
  intro hz
  exact hd (by simp [hz])

theorem iter_eight_short {F : Form k} (hs : topSlope F≤7) : iter 0 8 F=0 := by
  have ha := iter_slope 0 7 F
  rw [show Bevel.slope 0=1 by decide] at ha
  have hb := (degreeOf_le_totalDegree (iter 0 7 F) 0).trans (slope_range _).1
  rw [iter_more]
  apply pderiv_eq_zero_of_notMem_vars
  rw [mem_vars_iff_degreeOf_ne_zero]
  omega

theorem fourth_top_short (hs : topSlope H≤14) (hz : fourth H=0) :
    iter 0 10 (pd 3 (pd 3 H))=0 := by
  have he := congrArg (iter 0 8) hz
  have hcut (a b c d : Coord)
      (ht : 7 ≤ Bevel.slope a + Bevel.slope b + Bevel.slope c + Bevel.slope d) :
      iter 0 8 (pd a (pd b (pd c (pd d H))))=0 := by
    apply iter_eight_short
    have ha := weightedTotalDegree_pderiv_le_sub Bevel.slope a (pd b (pd c (pd d H)))
    have hb := weightedTotalDegree_pderiv_le_sub Bevel.slope b (pd c (pd d H))
    have hc := weightedTotalDegree_pderiv_le_sub Bevel.slope c (pd d H)
    have hd := weightedTotalDegree_pderiv_le_sub Bevel.slope d H
    unfold topSlope at hs ⊢
    omega
  simp only [Aster71.Contact.Triple.fourth,iter_plus,iter_scalar,iter_null,
    hcut 1 1 2 2 (by decide),hcut 0 2 2 2 (by decide),
    hcut 1 1 1 3 (by decide),hcut 0 1 2 3 (by decide),mul_zero,zero_add] at he
  have h216 : (216 : Form k) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (small_unit (k:=k) (n:=216) (by decide) (by decide)).ne_zero
  rw [iter_next,iter_next]
  exact (mul_eq_zero.mp he).resolve_left h216

theorem Trace.fourth_twelve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6) (hb : H.totalDegree=12)
    (ht : Clipped.endWeight H=2) (hz : fourth H=0)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    min (262144+178353+9*(131071+D.natDegree)) (178353+11*(131071+D.natDegree)) ≤
      (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  by_cases hs : 15 ≤ topSlope H
  · exact τ.slope_three g hh hu hb hp hs
  let F := pd 3 (pd 3 H)
  have hn : F≠0 := twice_ne ht
  have hi : Raw.index F≤0 := index_lo 3 (index_lo 3 hu.le)
  have hd : F.totalDegree ≤ 10 := degree_step 3 (degree_step 3 hb.le)
  have hx : F.totalDegree≠10 :=
    fun he => pure_iter hi he hn le_rfl (by decide) (fourth_top_short (by omega) hz)
  have hsz := τ.short
  by_cases hl : F.totalDegree≤7
  · exact le_trans (by omega) (τ.fourth_low_reserve g hh hu ht hz hl hp)
  let d := 131071+D.natDegree
  by_cases hr : F.totalDegree=9
  · have hv := fourth_high (grid_inj ρ) IRSProfile.card_index hp hu ht hz hr (by decide) (by decide) d
    exact le_trans (by unfold d;omega) hv
  have hf : F.totalDegree=8 := by omega
  have hne := pure_iter (j:=7) hi hf hn (by decide) (by decide)
  apply τ.linear_reserve g hh hu hp hne
  · have ha := iter_slope 0 7 F
    rw [show Bevel.slope 0=1 by decide] at ha
    have := (slope_range F).2
    omega
  · have ha := iter_cost 0 hne d
    have hc : altitude d F+2*d≤altitude d H := twice_height hn d
    change altitude d _ + 9*d ≤ altitude d H
    omega
  · intro α β m h hm j _
    have hdiv : lineX α^1 ∣ F := by
      rw [pow_one]
      exact fourth_flat h hm (by omega) (by decide) hu.le hz hf.le
    simpa only [pow_one] using carries (tube α β) (iter_clean 0 j (iter_clean 0 7 hdiv))
  · exact fun h hm => fourth_row9 hu.le h hm hz

def Affine.Uses (b χ : ℕ) :=
  if b=11 then χ=10 ∨ χ=11 ∨ χ=13 ∨ χ=20 ∨ χ=21 ∨ χ=23 else if b=12 then χ=15 ∨ χ=20 ∨ χ=25 else χ=15 ∨ χ=25

def Affine.All : Prop := Affine.Plan 12 6 2 14 ∧ ∀ b r χ, 8 ≤ b → b ≤ 15 → (r=2 ∨ r=3) → Affine.Uses b χ → Affine.Plan b 6 r χ

theorem Trace.reject_affine (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (plans : Affine.All) : False := by
  obtain ⟨hu₆,hl,hr,htop⟩ := τ.quadratic_center g hh
  have hp := topPair_cases hu₆ htop
  let F := pd 3 (pd 3 H)
  let corner := H.totalDegree=12 ∧ DoubleCut.topPair H=2 ∧ 15≤topSlope H
  let baseMode : ℕ := if H.totalDegree=11 then
    (if fourth H≠0 then 0 else if F.totalDegree=8 then 1 else 3) else if corner then 4 else 5
  let gap := ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0
  let mode := if H.totalDegree=12 ∧ ¬gap ∧ fourth H≠0 then 0 else if ¬gap ∧ corner then 5 else baseMode
  let χ : ℕ := if gap then 10+mode else 20+mode
  have h14 : χ=14 → corner := by
    intro ht
    unfold χ mode baseMode at ht
    split_ifs at ht <;> first | assumption | omega
  have hlow : DoubleCut.topPair H=2 → χ=15 → H.totalDegree=12 → topSlope H≤14 := by
    intro ha hb hc
    by_contra! hd
    have hx : corner := ⟨hc,ha,hd⟩
    by_cases hg : gap <;> simp [χ,mode,baseMode,hg,hc,hx] at hb <;> omega
  have hc : Affine.Plan H.totalDegree 6 (DoubleCut.topPair H) χ := by
    by_cases hx : χ=14
    · obtain ⟨hb,hr,_⟩ := h14 hx
      rw [hb,hr,hx]
      exact plans.1
    apply plans.2 _ _ _ hl hr hp
    unfold Affine.Uses χ mode baseMode
    unfold χ mode baseMode at hx
    split_ifs at * <;> first | solve | simp | omega | grind
  have hs : 10≤χ ∧ χ%10=mode ∧ (χ<20 ↔ gap) := by
    have hm : mode≤5 := by unfold mode baseMode;split_ifs <;> decide
    unfold χ
    by_cases h : gap
    · rw [if_pos h];exact ⟨by omega,by omega,iff_of_true (by omega) h⟩
    rw [if_neg h];exact ⟨by omega,by omega,iff_of_false (by omega) h⟩
  have ha : mode=0 → fourth H≠0 := by
    intro he hn
    by_cases hC : corner <;> by_cases h₀ : gap <;> by_cases h₁ : H.totalDegree=11 <;> by_cases h₂ : F.totalDegree=8 <;> simp [mode,baseMode,hC,h₀,h₁,h₂,hn] at he
  have hχ : χ<30 := by
    have hm : mode≤5 := by unfold mode baseMode;split_ifs <;> decide
    unfold χ
    split <;> omega
  apply τ.affine (χ:=χ) g hh (by omega) hu₆ htop rfl hl hr (fun h => ha (by omega)) hχ (fun h => by obtain ⟨h₁,_,h₂⟩ := h14 h;omega) hlow _ _
    (by rw [hu₆];exact hc)
  · by_cases hg : gap
    · exact Or.inl (hs.2.2.mpr hg)
    unfold gap at hg
    push Not at hg
    right
    refine lt_of_lt_of_le (show 250580000000000000 < fam.labels.card by
      rw [←g.seed.count];decide) (Finset.card_le_card ?_)
    intro z hz
    exact mem_filter.mpr ⟨hz,hg z hz⟩
  intro μ hμ L₀ L₁ y hS M
  let d := 131071+D.natDegree
  have hd : d≤262144 := by have := τ.short;unfold d;omega
  have hv : ∀ n : ℕ, 1 ≤ n → n ≤ (if L₀-L₁<y then L₁-H.totalDegree else 0) →
      H.totalDegree+n≤topSlope H := by
    intro n hn hx
    split at hx <;> omega
  rw [Bevel.credit,if_neg (by omega : ¬ χ<10),if_neg (Nat.not_le_of_lt hχ),enhanced]
  try dsimp only
  rw [hs.2.1]
  generalize (if L₀-L₁<y then L₁-H.totalDegree else 0) = G at hv ⊢
  simp only [max_le_iff]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · split
    next ht =>
      obtain ⟨z,hz,hz'⟩ := hs.2.2.mp ht
      obtain ⟨J,hc,hs'⟩ := chosen ρ fam hz
      exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
        hs' hc hμ (fun he => hz' (read_zero.mpr he)) M
    exact Nat.zero_le _
  · split
    next h =>
      have hin := τ.second_reserve g hh hu₆ htop hμ M h.2
      exact le_trans (by omega) hin
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hb⟩ := h
      have hin := τ.floor_reserve g hh hu₆ htop hμ 8 (by decide) (by decide) hb
      norm_num at hin
      exact le_trans (by unfold d at *;omega) hin
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨hs',hm,hb⟩ := h
      have hin := slope_four (m:=M) (grid_inj ρ) IRSProfile.card_index hμ rfl hu₆
        (hv 4 (by decide) hs') (by omega) hb (by omega) d hd
      rw [Nat.mul_comm (H.totalDegree-1)]
      exact hin
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hb,hs'⟩ := h
      rcases hs' with hs'|hc'
      · have h₃ := hv 3 (by decide) hs'
        exact τ.slope_three g hh hu₆ hb hμ (by omega)
      have hn : fourth H=0 := by
        by_contra hn
        have hng : ¬gap := fun he => by have := hs.2.2.mpr he;omega
        have hm : mode=0 := if_pos ⟨hb,hng,hn⟩
        omega
      exact τ.fourth_twelve g hh hu₆ hb htop hn hμ
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hm⟩ := h
      have ha' : fourth H=0 ∧ F.totalDegree=8 := by
        unfold mode baseMode at hm
        split_ifs at hm <;> simp_all
      exact le_trans (by unfold d; omega) (fourth_high (grid_inj ρ) IRSProfile.card_index hμ hu₆ htop ha'.1
        ha'.2 (by decide) (by decide) d)
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hm⟩ := h
      have ha' : fourth H=0 ∧ F.totalDegree≠8 ∧ H.totalDegree=11 := by
        unfold mode baseMode at hm
        split_ifs at hm <;> simp_all
      have hdeg : F.totalDegree ≤ 9 := degree_step 3 (degree_step 3 ha'.2.2.le)
      by_cases hmin : F.totalDegree ≤ 7
      · exact le_trans (by omega) (τ.fourth_low_reserve g hh hu₆ htop ha'.1 hmin hμ)
      have he : F.totalDegree=9 := by omega
      exact le_trans (by unfold d;omega) (fourth_high (grid_inj ρ) IRSProfile.card_index hμ hu₆ htop ha'.1
        he (by decide) (by decide) d)
    exact Nat.zero_le _
  · split
    next h =>
      obtain ⟨rfl,hm⟩ := h
      exact le_trans (by omega) (τ.fourth_reserve g hh hu₆ (ha hm) hμ 9 (by decide))
    exact Nat.zero_le _
  · split
    next h =>
      have hj := hv 5 (by decide) h.1
      have hh' := slope_crest (m:=M) (j:=5) (grid_inj ρ) IRSProfile.card_index hμ rfl hu₆ hj
        (by omega) (by omega) d
      rw [show H.totalDegree+5-6=H.totalDegree-1 by omega] at hh'
      exact hh'
    exact Nat.zero_le _
  · split
    next h =>
      have hj := hv 6 (by decide) h.1
      have hh' := slope_crest (m:=M) (j:=6) (grid_inj ρ) IRSProfile.card_index hμ rfl hu₆ hj
        (by omega) (by omega) d
      rw [show H.totalDegree+6-6=H.totalDegree by omega] at hh'
      exact hh'
    exact Nat.zero_le _
  · split
    next h =>
      have hj := hv 5 (by decide) (by omega)
      exact slope_strong_5 (m:=M) (grid_inj ρ) IRSProfile.card_index hμ rfl hu₆ hj
        hl (by omega) (by omega) d hd
    exact Nat.zero_le _
  · split
    next h =>
      have hj := hv 6 (by decide) (by omega)
      exact slope_strong_6 (m:=M) (grid_inj ρ) IRSProfile.card_index hμ rfl hu₆ hj
        hl (by omega) (by omega) d hd
    exact Nat.zero_le _
end Aster71.Swell
end
end
