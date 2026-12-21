import ProximityPrize.SubmissionLower.AnchorStatsTail7034
import ProximityPrize.SubmissionLower.Tickets7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 24000
namespace Koala7049
open Koala7000.Anchor25QCert
noncomputable section

open Koala7000.Anchor25QCert.BTree renaming node → n, leaf → l
private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private def base124_62 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3968 7997 12086) (quad 20139 28311 36600 48846)) (n (quad 61266 73857 90395 107159) (quad 124145 145065 166260 187725))) (n (n (quad 213108 238812 264831 294749) (quad 325031 355670 390186 425106)) (n (quad 460422 499590 539199 579240) (quad 623105 667445 712250 760848)))) (n (n (n (quad 809952 859551 912909 966801) (quad 1021215 1079351 1138046 1197287)) (n (quad 1260210 1323714 1387785 1455495) (quad 1523805 1592700 1665188 1738292))) (n (n (quad 1811996 1889244 1967121 2045610) (quad 2127591 2210211 2293452 2380130)) (n (quad 2467454 2555405 2646735 2738715) (quad 2831325 2927253 3023832 3121041))))) (n (n (n (n (quad 3221505 3322620 3424365 3529302) (quad 3634890 3741108 3850455 3960453)) (n (quad 4071081 4184775 4299120 4414095) (quad 4532073 4650702 4769961 4892160))) (n (n (quad 5015010 5138490 5264847 5391855) (quad 5519493 5649945 5781048 5912781)) (n (quad 6047265 6182400 6318165 6456618) (quad 6595722 6735456 6877815 7020825)))) (n (n (n (quad 7164465 7310667 7457520 7605003) (quad 7754985 7905618 8056881 8210580)) (n (quad 8364930 8519910 8677263 8835267) (quad 8993901 9154845 9316440 9478665))) (n (n (quad 9643137 9808260 9974013 10141950) (quad 10310538 10479756 10651095 10823085)) (n (quad 10995705 11170383 11345712 11521671) (quad 11699625 11878230 12057465 12238632)))))) (n (n (n (n (n (quad 12420450 12602898 12787215 12972183) (quad 13157781 13345185 13533240 13721925)) (n (quad 13912353 14103432 14295141 14488530) (quad 14682570 14877240 15073527 15270465))) (n (n (quad 15468033 15667155 15866928 16067331) (quad 16269225 16471770 16674945 16879548)) (n (quad 17084802 17290686 17497935 17705835) (quad 17914365 18124197 18334680 18545793)))) (n (n (n (quad 18758145 18971148 19184781 19399590) (quad 19615050 19831140 20048343 20266197)) (n (quad 20484681 20704215 20924400 21145215) (quad 21367017 21589470 21812553 22036560))) (n (n (quad 22261218 22486506 22712655 22939455) (quad 23166885 23395113 23623992 23853501)) (n (quad 24083745 24314640 24546165 24778362) (quad 25011210 25244688 25478776 25713454))))) (n (n (n (n (quad 25948702 26184501 26420832 26657676) (quad 26895015 27132831 27371106 27609823)) (n (quad 27848965 28088515 28328457 28568775) (quad 28809453 29050476 29291829 29533497))) (n (n (quad 29775466 30017722 30260251 30503040) (quad 30746076 30989346 31232838 31476540)) (n (quad 31720440 31964527 32208790 32453218) (quad 32697801 32942529 33187392 33432381)))) (n (n (n (quad 33677487 33922701 34168015 34413421) (quad 34658911 34904478 35150115 35395815)) (n (quad 35641572 35887380 36133233 36379126) (quad 36625054 36871012 37116996 37363002))) (n (n (quad 37609026 37855065 38101116 38347176) (quad 38593243 38839315 39085390 39331467)) (n (quad 39577545 39823623 40069701 40315779) (quad 40561857 40807935 41054013 41300091))))))) (quadraticTree 8 41546169 246078 0)) (quadraticTree 9 104542137 246078 0))
private def tail124_62 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271215 287910 305361 323589) (quad 342615 362460 383145 404691)) (n (quad 427119 450450 474705 499905) (quad 526071 553224 581385 610575))) (n (n (quad 640815 672126 704529 738045) (quad 772695 808500 845481 883659)) (n (quad 923055 963690 1005585 1048761) (quad 1093239 1139040 1186185 1234695)))) (n (n (n (quad 1284591 1335894 1388625 1442805) (quad 1498455 1555596 1614249 1674435)) (n (quad 1736175 1799490 1864401 1930929) (quad 1999095 2068920 2140425 2213631))) (n (n (quad 2288559 2365230 2443665 2523885) (quad 2605911 2689764 2775465 2863035)) (n (quad 2952495 3043866 3137169 3232425) (quad 3329655 3428880 3530121 3633399)))))) (n (n (n (n (n (quad 3738735 3846150 3955665 4067301) (quad 4181079 4297020 4415145 4535475)) (n (quad 4658031 4782834 4909905 5039265) (quad 5170935 5304936 5441289 5580015))) (n (n (quad 5721135 5864670 6010641 6159069) (quad 6309975 6463380 6619305 6777771)) (n (quad 6938799 7102410 7268625 7437465) (quad 7608951 7783104 7959945 8139495)))) (n (n (n (quad 8321775 8506806 8694609 8885205) (quad 9078615 9274860 9473961 9675939)) (n (quad 9880815 10088610 10299345 10513041) (quad 10729719 10949400 11172105 11397855))) (n (n (quad 11626671 11858574 12093585 12331725) (quad 12573015 12817476 13065129 13315995)) (n (quad 13570095 13827450 14088081 14352009) (quad 14619255 14889840 15163784 15441107))))) (n (n (n (n (quad 15721829 16005969 16293546 16584579) (quad 16879086 17177085 17478594 17783630)) (n (quad 18092210 18404351 18720069 19039380) (quad 19362300 19688844 20019027 20352864))) (n (n (quad 20690369 21031556 21376439 21725031) (quad 22077345 22433394 22793190 23156745)) (n (quad 23524071 23895179 24270080 24648785) (quad 25031304 25417647 25807824 26201844)))) (n (n (n (quad 26599716 27001449 27407051 27816530) (quad 28229894 28647150 29068305 29493366)) (n (quad 29922339 30355230 30792045 31232789) (quad 31677467 32126084 32578644 33035151))) (n (n (quad 33495609 33960021 34428390 34900719) (quad 35377010 35857265 36341486 36829674)) (n (quad 37321830 37817955 38318049 38822112) (quad 39330144 39842145 40358115 40878054))))))) (quadraticTree 8 41401962 527877 3969)) (quadraticTree 9 306086634 1543941 3969))
private theorem ranks124_62 : buildWUTables 124 62 = (base124_62, tail124_62) := by decide +kernel
private theorem start124_62 : tailBase 124 62 = (246078, 21449799, 17677254, 2022884199) := by decide +kernel
private theorem plate124_62 : tailPlate 124 62 = (3969, 327453) := by decide +kernel
def c320_124_62 : Capacity 320 124 62 :=
  ⟨(base124_62, tail124_62),(1027971, 195030045, 82185495, 43086340773),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c323_124_62 : Capacity 323 124 62 :=
  ⟨(base124_62, tail124_62),(1039878, 198864099, 83167854, 44320914099),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c324_124_62 : Capacity 324 124 62 :=
  ⟨(base124_62, tail124_62),(1043847, 200150055, 83495307, 44737563843),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c326_124_62 : Capacity 326 124 62 :=
  ⟨(base124_62, tail124_62),(1051785, 202733874, 84150213, 45578598912),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c328_124_62 : Capacity 328 124 62 :=
  ⟨(base124_62, tail124_62),(1059723, 205333569, 84805119, 46430001009),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c334_124_62 : Capacity 334 124 62 :=
  ⟨(base124_62, tail124_62),(1083537, 213227910, 86769837, 49047044508),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c335_124_62 : Capacity 335 124 62 :=
  ⟨(base124_62, tail124_62),(1087506, 214557525, 87097290, 49492465533),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c336_124_62 : Capacity 336 124 62 :=
  ⟨(base124_62, tail124_62),(1091475, 215891109, 87424743, 49940549757),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c337_124_62 : Capacity 337 124 62 :=
  ⟨(base124_62, tail124_62),(1095444, 217228662, 87752196, 50391305118),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c338_124_62 : Capacity 338 124 62 :=
  ⟨(base124_62, tail124_62),(1099413, 218570184, 88079649, 50844739554),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c340_124_62 : Capacity 340 124 62 :=
  ⟨(base124_62, tail124_62),(1107351, 221265135, 88734555, 51759677403),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c341_124_62 : Capacity 341 124 62 :=
  ⟨(base124_62, tail124_62),(1111320, 222618564, 89062008, 52221196692),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c342_124_62 : Capacity 342 124 62 :=
  ⟨(base124_62, tail124_62),(1115289, 223975962, 89389461, 52685426808),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c343_124_62 : Capacity 343 124 62 :=
  ⟨(base124_62, tail124_62),(1119258, 225337329, 89716914, 53152375689),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c344_124_62 : Capacity 344 124 62 :=
  ⟨(base124_62, tail124_62),(1123227, 226702665, 90044367, 53622051273),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c346_124_62 : Capacity 346 124 62 :=
  ⟨(base124_62, tail124_62),(1131165, 229445244, 90699273, 54569614302),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c352_124_62 : Capacity 352 124 62 :=
  ⟨(base124_62, tail124_62),(1154979, 237768237, 92663991, 57478569813),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c353_124_62 : Capacity 353 124 62 :=
  ⟨(base124_62, tail124_62),(1158948, 239169294, 92991444, 57973142934),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c354_124_62 : Capacity 354 124 62 :=
  ⟨(base124_62, tail124_62),(1162917, 240574320, 93318897, 58470522138),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c355_124_62 : Capacity 355 124 62 :=
  ⟨(base124_62, tail124_62),(1166886, 241983315, 93646350, 58970715363),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c356_124_62 : Capacity 356 124 62 :=
  ⟨(base124_62, tail124_62),(1170855, 243396279, 93973803, 59473730547),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c357_124_62 : Capacity 357 124 62 :=
  ⟨(base124_62, tail124_62),(1174824, 244813212, 94301256, 59979575628),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c358_124_62 : Capacity 358 124 62 :=
  ⟨(base124_62, tail124_62),(1178793, 246234114, 94628709, 60488258544),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c359_124_62 : Capacity 359 124 62 :=
  ⟨(base124_62, tail124_62),(1182762, 247658985, 94956162, 60999787233),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c360_124_62 : Capacity 360 124 62 :=
  ⟨(base124_62, tail124_62),(1186731, 249087825, 95283615, 61514169633),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c362_124_62 : Capacity 362 124 62 :=
  ⟨(base124_62, tail124_62),(1194669, 251957412, 95938521, 62551527318),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c363_124_62 : Capacity 363 124 62 :=
  ⟨(base124_62, tail124_62),(1198638, 253398159, 96265974, 63074518479),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c364_124_62 : Capacity 364 124 62 :=
  ⟨(base124_62, tail124_62),(1202607, 254842875, 96593427, 63600395103),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c366_124_62 : Capacity 366 124 62 :=
  ⟨(base124_62, tail124_62),(1210545, 257744214, 97248333, 64660836492),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c372_124_62 : Capacity 372 124 62 :=
  ⟨(base124_62, tail124_62),(1234359, 266543487, 99213051, 67912237323),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c373_124_62 : Capacity 373 124 62 :=
  ⟨(base124_62, tail124_62),(1238328, 268023924, 99540504, 68464440324),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c376_124_62 : Capacity 376 124 62 :=
  ⟨(base124_62, tail124_62),(1250235, 272489049, 100522863, 70138870137),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c382_124_62 : Capacity 382 124 62 :=
  ⟨(base124_62, tail124_62),(1274049, 281526462, 102487581, 73568637828),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c383_124_62 : Capacity 383 124 62 :=
  ⟨(base124_62, tail124_62),(1278018, 283046589, 102815034, 74150846469),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c387_124_62 : Capacity 387 124 62 :=
  ⟨(base124_62, tail124_62),(1293894, 289166787, 104124846, 76510202643),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c389_124_62 : Capacity 389 124 62 :=
  ⟨(base124_62, tail124_62),(1301832, 292250700, 104779752, 77708304828),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c390_124_62 : Capacity 390 124 62 :=
  ⟨(base124_62, tail124_62),(1305801, 293798610, 105107205, 78311989728),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c393_124_62 : Capacity 393 124 62 :=
  ⟨(base124_62, tail124_62),(1317708, 298466154, 106089564, 80141674914),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c396_124_62 : Capacity 396 124 62 :=
  ⟨(base124_62, tail124_62),(1329615, 303169419, 107071923, 81999472527),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c400_124_62 : Capacity 400 124 62 :=
  ⟨(base124_62, tail124_62),(1345491, 309496005, 108381735, 84520636893),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c401_124_62 : Capacity 401 124 62 :=
  ⟨(base124_62, tail124_62),(1349460, 311087574, 108709188, 85158856062),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c404_124_62 : Capacity 404 124 62 :=
  ⟨(base124_62, tail124_62),(1361367, 315886095, 109691547, 87092667963),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c405_124_62 : Capacity 405 124 62 :=
  ⟨(base124_62, tail124_62),(1365336, 317493540, 110019000, 87743683188),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c406_124_62 : Capacity 406 124 62 :=
  ⟨(base124_62, tail124_62),(1369305, 319104954, 110346453, 88397917272),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c407_124_62 : Capacity 407 124 62 :=
  ⟨(base124_62, tail124_62),(1373274, 320720337, 110673906, 89055378153),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c408_124_62 : Capacity 408 124 62 :=
  ⟨(base124_62, tail124_62),(1377243, 322339689, 111001359, 89716073769),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c409_124_62 : Capacity 409 124 62 :=
  ⟨(base124_62, tail124_62),(1381212, 323963010, 111328812, 90380012058),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c410_124_62 : Capacity 410 124 62 :=
  ⟨(base124_62, tail124_62),(1385181, 325590300, 111656265, 91047200958),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c412_124_62 : Capacity 412 124 62 :=
  ⟨(base124_62, tail124_62),(1393119, 328856787, 112311171, 92391362343),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c414_124_62 : Capacity 414 124 62 :=
  ⟨(base124_62, tail124_62),(1401057, 332139150, 112966077, 93748621428),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c415_124_62 : Capacity 415 124 62 :=
  ⟨(base124_62, tail124_62),(1405026, 333786285, 113293530, 94432182453),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c416_124_62 : Capacity 416 124 62 :=
  ⟨(base124_62, tail124_62),(1408995, 335437389, 113620983, 95119041717),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c418_124_62 : Capacity 418 124 62 :=
  ⟨(base124_62, tail124_62),(1416933, 338751504, 114275889, 96502686714),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c419_124_62 : Capacity 419 124 62 :=
  ⟨(base124_62, tail124_62),(1420902, 340414515, 114603342, 97199488323),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c420_124_62 : Capacity 420 124 62 :=
  ⟨(base124_62, tail124_62),(1424871, 342081495, 114930795, 97899619923),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c421_124_62 : Capacity 421 124 62 :=
  ⟨(base124_62, tail124_62),(1428840, 343752444, 115258248, 98603089452),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c423_124_62 : Capacity 423 124 62 :=
  ⟨(base124_62, tail124_62),(1436778, 347106249, 115913154, 100020074049),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c426_124_62 : Capacity 426 124 62 :=
  ⟨(base124_62, tail124_62),(1448685, 352166724, 116895513, 102170783862),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c428_124_62 : Capacity 428 124 62 :=
  ⟨(base124_62, tail124_62),(1456623, 355560219, 117550419, 103621504959),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c429_124_62 : Capacity 429 124 62 :=
  ⟨(base124_62, tail124_62),(1460592, 357262920, 117877872, 104351963688),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c430_124_62 : Capacity 430 124 62 :=
  ⟨(base124_62, tail124_62),(1464561, 358969590, 118205325, 105085831788),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c433_124_62 : Capacity 433 124 62 :=
  ⟨(base124_62, tail124_62),(1476468, 364113414, 119187684, 107307971694),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c434_124_62 : Capacity 434 124 62 :=
  ⟨(base124_62, tail124_62),(1480437, 365835960, 119515137, 108055556658),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c435_124_62 : Capacity 435 124 62 :=
  ⟨(base124_62, tail124_62),(1484406, 367562475, 119842590, 108806590683),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c436_124_62 : Capacity 436 124 62 :=
  ⟨(base124_62, tail124_62),(1488375, 369292959, 120170043, 109561081707),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c437_124_62 : Capacity 437 124 62 :=
  ⟨(base124_62, tail124_62),(1492344, 371027412, 120497496, 110319037668),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c438_124_62 : Capacity 438 124 62 :=
  ⟨(base124_62, tail124_62),(1496313, 372765834, 120824949, 111080466504),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c439_124_62 : Capacity 439 124 62 :=
  ⟨(base124_62, tail124_62),(1500282, 374508225, 121152402, 111845376153),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c440_124_62 : Capacity 440 124 62 :=
  ⟨(base124_62, tail124_62),(1504251, 376254585, 121479855, 112613774553),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c441_124_62 : Capacity 441 124 62 :=
  ⟨(base124_62, tail124_62),(1508220, 378004914, 121807308, 113385669642),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c442_124_62 : Capacity 442 124 62 :=
  ⟨(base124_62, tail124_62),(1512189, 379759212, 122134761, 114161069358),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c443_124_62 : Capacity 443 124 62 :=
  ⟨(base124_62, tail124_62),(1516158, 381517479, 122462214, 114939981639),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c445_124_62 : Capacity 445 124 62 :=
  ⟨(base124_62, tail124_62),(1524096, 385045920, 123117120, 116508375648),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c446_124_62 : Capacity 446 124 62 :=
  ⟨(base124_62, tail124_62),(1528065, 386816094, 123444573, 117297873252),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩
def c450_124_62 : Capacity 450 124 62 :=
  ⟨(base124_62, tail124_62),(1543941, 393936480, 124754385, 120491386218),ranks124_62,
    statsWU_of_cached (by decide) start124_62 plate124_62 (by decide +kernel),by decide⟩

private def base123_60 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3903 7865 11888) (quad 19808 27845 36000 48044)) (n (quad 60260 72648 88914 105404) (quad 122117 142694 163544 184665))) (n (n (quad 209633 234920 260523 289953) (quad 319745 349895 383849 418205)) (n (quad 452958 491489 530459 569862) (quad 613014 656639 700730 748538)))) (n (n (n (quad 796850 845658 898148 951170) (quad 1004715 1061904 1119650 1177943)) (n (quad 1239839 1302314 1365357 1431959) (quad 1499159 1566945 1638243 1710155))) (n (n (quad 1782668 1858643 1935245 2012460) (quad 2093084 2174345 2256228 2341464)) (n (quad 2427344 2513852 2603654 2694104) (quad 2785185 2879498 2974461 3070056))))) (n (n (n (n (quad 3168821 3268236 3368285 3471439) (quad 3575245 3679684 3787166 3895299)) (n (quad 4004067 4115813 4228212 4341245) (quad 4457194 4573795 4691032 4811120))) (n (n (quad 4931862 5053239 5177405 5302224) (quad 5427680 5555860 5684695 5814166)) (n (quad 5946299 6079086 6212511 6348533) (quad 6485211 6622526 6762376 6902881)))) (n (n (n (quad 7044025 7187639 7331910 7476819) (quad 7624136 7772109 7920722 8071678)) (n (quad 8223292 8375545 8530079 8685270) (quad 8841102 8999150 9157857 9317204))) (n (n (quad 9478705 9640864 9803665 9968555) (quad 10134105 10300296 10468514 10637391)) (n (quad 10806911 10978393 11150536 11323321) (quad 11498006 11673351 11849340 12027164)))))) (n (n (n (n (n (quad 12205650 12384779 12565681 12747244) (quad 12929452 13113368 13297947 13483170)) (n (quad 13670039 13857570 14045747 14235505) (quad 14425927 14616994 14809580 15002829))) (n (n (quad 15196725 15392075 15588090 15784751) (quad 15982804 16181521 16380886 16581578)) (n (quad 16782936 16984941 17188211 17392146) (quad 17596730 17802514 18008965 18216064)))) (n (n (n (quad 18424301 18633204 18842757 19053383) (quad 19264677 19476620 19689574 19903195)) (n (quad 20117467 20332685 20548572 20765109) (quad 20982530 21200619 21419360 21638920))) (n (n (quad 21859150 22080031 22301669 22523976) (quad 22746936 22970588 23194911 23419886)) (n (quad 23645491 23871767 24098633 24326129) (quad 24554235 24782931 25012197 25242014))))) (n (n (n (n (quad 25472363 25703225 25934582 26166416) (quad 26398709 26631444 26864604 27098172)) (n (quad 27332132 27566468 27801164 28036205) (quad 28271576 28507262 28743249 28979523))) (n (n (quad 29216070 29452877 29689931 29927219) (quad 30164729 30402449 30640367 30878472)) (n (quad 31116753 31355199 31593800 31832546) (quad 32071427 32310434 32549558 32788790)))) (n (n (n (quad 33028122 33267546 33507054 33746639) (quad 33986294 34226012 34465787 34705613)) (n (quad 34945484 35185395 35425341 35665317) (quad 35905319 36145343 36385385 36625442))) (n (n (quad 36865511 37105589 37345674 37585764) (quad 37825857 38065952 38306048 38546144)) (n (quad 38786240 39026336 39266432 39506528) (quad 39746624 39986720 40226816 40466912))))))) (quadraticTree 8 40707008 240096 0)) (quadraticTree 9 102171584 240096 0))
private def tail123_60 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240008 255252))))) (n (n (n (n (quad 271208 287898 305341 323560) (quad 342574 362405 383073 404600)) (n (quad 427005 450311 474537 499705) (quad 525835 552949 581066 610209))) (n (n (quad 640397 671652 703994 737445) (quad 772024 807754 844654 882746)) (n (quad 922050 962588 1004379 1047446) (quad 1091808 1137487 1184503 1232878)))) (n (n (n (quad 1282631 1333785 1386359 1440375) (quad 1495853 1552815 1611280 1671271)) (n (quad 1732807 1795910 1860600 1926899) (quad 1994826 2064404 2135652 2208592))) (n (n (quad 2283244 2359630 2437769 2517684) (quad 2599394 2682921 2768285 2855508)) (n (quad 2944609 3035611 3128533 3223397) (quad 3320223 3419033 3519846 3622685)))))) (n (n (n (n (n (quad 3727569 3834520 3943558 4054705) (quad 4167980 4283406 4401002 4520790)) (n (quad 4642790 4767024 4893511 5022274) (quad 5153332 5286707 5422419 5560490))) (n (n (quad 5700939 5843789 5989059 6136771) (quad 6286945 6439603 6594764 6752451)) (n (quad 6912683 7075482 7240868 7408863) (quad 7579486 7752760 7928704 8107340)))) (n (n (n (quad 8288688 8472770 8659605 8849216) (quad 9041622 9236845 9434905 9635824)) (n (quad 9839621 10046319 10255937 10468497) (quad 10684019 10902525 11124034 11348569))) (n (n (quad 11576149 11806796 12040530 12277373) (quad 12517344 12760466 13006758 13256242)) (n (quad 13508938 13764867 14024049 14286505) (quad 14552255 14821319 15093717 15369468))))) (n (n (n (n (quad 15648591 15931105 16217028 16506378) (quad 16799173 17095430 17395166 17698398)) (n (quad 18005142 18315414 18629230 18946605) (quad 19267554 19592092 19920233 20251991))) (n (n (quad 20587380 20926413 21269103 21615463) (quad 21965505 22319241 22676683 23037842)) (n (quad 23402729 23771355 24143730 24519864) (quad 24899767 25283448 25670916 26062180)))) (n (n (n (quad 26457248 26856128 27258828 27665355) (quad 28075716 28489918 28907967 29329869)) (n (quad 29755630 30185255 30618749 31056117) (quad 31497363 31942491 32391505 32844408))) (n (n (quad 33301203 33761893 34226480 34694966) (quad 35167353 35643642 36123834 36607930)) (n (quad 37095930 37587834 38083642 38583354) (quad 39086970 39594490 40105914 40621242))))))) (quadraticTree 8 41140474 523136 3904)) (quadraticTree 9 302489850 1522560 3904))
private theorem ranks123_60 : buildWUTables 123 60 = (base123_60, tail123_60) := by decide +kernel
private theorem start123_60 : tailBase 123 60 = (240096, 20757568, 17100374, 1941707104) := by decide +kernel
private theorem plate123_60 : tailPlate 123 60 = (3904, 319396) := by decide +kernel
def c320_123_60 : Capacity 320 123 60 :=
  ⟨(base123_60, tail123_60),(1013088, 191975296, 80340782, 42391734304),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c323_123_60 : Capacity 323 123 60 :=
  ⟨(base123_60, tail123_60),(1024800, 195746560, 81298970, 43606089120),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c327_123_60 : Capacity 327 123 60 :=
  ⟨(base123_60, tail123_60),(1040416, 200829568, 82576554, 45260627744),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c335_123_60 : Capacity 335 123 60 :=
  ⟨(base123_60, tail123_60),(1071648, 211182976, 85131722, 48692946464),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c336_123_60 : Capacity 336 123 60 :=
  ⟨(base123_60, tail123_60),(1075552, 212494720, 85451118, 49133692448),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c337_123_60 : Capacity 337 123 60 :=
  ⟨(base123_60, tail123_60),(1079456, 213810368, 85770514, 49577065824),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c338_123_60 : Capacity 338 123 60 :=
  ⟨(base123_60, tail123_60),(1083360, 215129920, 86089910, 50023074400),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c339_123_60 : Capacity 339 123 60 :=
  ⟨(base123_60, tail123_60),(1087264, 216453376, 86409306, 50471725984),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c340_123_60 : Capacity 340 123 60 :=
  ⟨(base123_60, tail123_60),(1091168, 217780736, 86728702, 50923028384),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c341_123_60 : Capacity 341 123 60 :=
  ⟨(base123_60, tail123_60),(1095072, 219112000, 87048098, 51376989408),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c342_123_60 : Capacity 342 123 60 :=
  ⟨(base123_60, tail123_60),(1098976, 220447168, 87367494, 51833616864),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c346_123_60 : Capacity 346 123 60 :=
  ⟨(base123_60, tail123_60),(1114592, 225826880, 88645078, 53686947168),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c353_123_60 : Capacity 353 123 60 :=
  ⟨(base123_60, tail123_60),(1141920, 235391680, 90880850, 57034736480),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c357_123_60 : Capacity 357 123 60 :=
  ⟨(base123_60, tail123_60),(1157536, 240943168, 92158434, 59008309984),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c359_123_60 : Capacity 359 123 60 :=
  ⟨(base123_60, tail123_60),(1165344, 243742336, 92797226, 60011813664),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c360_123_60 : Capacity 360 123 60 :=
  ⟨(base123_60, tail123_60),(1169248, 245147776, 93116622, 60517772064),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c363_123_60 : Capacity 363 123 60 :=
  ⟨(base123_60, tail123_60),(1180960, 249387520, 94074810, 62052567200),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c370_123_60 : Capacity 370 123 60 :=
  ⟨(base123_60, tail123_60),(1208288, 259416896, 96310582, 65733457504),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c371_123_60 : Capacity 371 123 60 :=
  ⟨(base123_60, tail123_60),(1212192, 260865280, 96629978, 66270807968),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c372_123_60 : Capacity 372 123 60 :=
  ⟨(base123_60, tail123_60),(1216096, 262317568, 96949374, 66811059104),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c375_123_60 : Capacity 375 123 60 :=
  ⟨(base123_60, tail123_60),(1227808, 266697856, 97907562, 68449294624),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c380_123_60 : Capacity 380 123 60 :=
  ⟨(base123_60, tail123_60),(1247328, 274076416, 99504542, 71238429344),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c388_123_60 : Capacity 388 123 60 :=
  ⟨(base123_60, tail123_60),(1278560, 286085120, 102059710, 75855940000),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c389_123_60 : Capacity 389 123 60 :=
  ⟨(base123_60, tail123_60),(1282464, 287603776, 102379106, 76446697184),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c390_123_60 : Capacity 390 123 60 :=
  ⟨(base123_60, tail123_60),(1286368, 289126336, 102698502, 77040495584),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c391_123_60 : Capacity 391 123 60 :=
  ⟨(base123_60, tail123_60),(1290272, 290652800, 103017898, 77637343008),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c395_123_60 : Capacity 395 123 60 :=
  ⟨(base123_60, tail123_60),(1305888, 296797696, 104295482, 80055379104),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c398_123_60 : Capacity 398 123 60 :=
  ⟨(base123_60, tail123_60),(1317600, 301447360, 105253670, 81901303520),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c399_123_60 : Capacity 399 123 60 :=
  ⟨(base123_60, tail123_60),(1321504, 303005056, 105573066, 82522824224),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c400_123_60 : Capacity 400 123 60 :=
  ⟨(base123_60, tail123_60),(1325408, 304566656, 105892462, 83147464224),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c401_123_60 : Capacity 401 123 60 :=
  ⟨(base123_60, tail123_60),(1329312, 306132160, 106211858, 83775231328),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c403_123_60 : Capacity 403 123 60 :=
  ⟨(base123_60, tail123_60),(1337120, 309274880, 106850650, 85040178080),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c404_123_60 : Capacity 404 123 60 :=
  ⟨(base123_60, tail123_60),(1341024, 310852096, 107170046, 85677373344),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c405_123_60 : Capacity 405 123 60 :=
  ⟨(base123_60, tail123_60),(1344928, 312433216, 107489442, 86317726944),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c406_123_60 : Capacity 406 123 60 :=
  ⟨(base123_60, tail123_60),(1348832, 314018240, 107808838, 86961246688),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c407_123_60 : Capacity 407 123 60 :=
  ⟨(base123_60, tail123_60),(1352736, 315607168, 108128234, 87607940384),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c409_123_60 : Capacity 409 123 60 :=
  ⟨(base123_60, tail123_60),(1360544, 318796736, 108767026, 88910880864),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c410_123_60 : Capacity 410 123 60 :=
  ⟨(base123_60, tail123_60),(1364448, 320397376, 109086422, 89567143264),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c411_123_60 : Capacity 411 123 60 :=
  ⟨(base123_60, tail123_60),(1368352, 322001920, 109405818, 90226610848),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c412_123_60 : Capacity 412 123 60 :=
  ⟨(base123_60, tail123_60),(1372256, 323610368, 109725214, 90889291424),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c413_123_60 : Capacity 413 123 60 :=
  ⟨(base123_60, tail123_60),(1376160, 325222720, 110044610, 91555192800),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c414_123_60 : Capacity 414 123 60 :=
  ⟨(base123_60, tail123_60),(1380064, 326838976, 110364006, 92224322784),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c415_123_60 : Capacity 415 123 60 :=
  ⟨(base123_60, tail123_60),(1383968, 328459136, 110683402, 92896689184),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c416_123_60 : Capacity 416 123 60 :=
  ⟨(base123_60, tail123_60),(1387872, 330083200, 111002798, 93572299808),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c417_123_60 : Capacity 417 123 60 :=
  ⟨(base123_60, tail123_60),(1391776, 331711168, 111322194, 94251162464),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c418_123_60 : Capacity 418 123 60 :=
  ⟨(base123_60, tail123_60),(1395680, 333343040, 111641590, 94933284960),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c421_123_60 : Capacity 421 123 60 :=
  ⟨(base123_60, tail123_60),(1407392, 338262080, 112599778, 96999289568),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c423_123_60 : Capacity 423 123 60 :=
  ⟨(base123_60, tail123_60),(1415200, 341560960, 113238570, 98393068320),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c432_123_60 : Capacity 432 123 60 :=
  ⟨(base123_60, tail123_60),(1450336, 356599168, 116113134, 104829655584),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c433_123_60 : Capacity 433 123 60 :=
  ⟨(base123_60, tail123_60),(1454240, 358289600, 116432530, 105561612640),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c434_123_60 : Capacity 434 123 60 :=
  ⟨(base123_60, tail123_60),(1458144, 359983936, 116751926, 106296954464),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c435_123_60 : Capacity 435 123 60 :=
  ⟨(base123_60, tail123_60),(1462048, 361682176, 117071322, 107035688864),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c436_123_60 : Capacity 436 123 60 :=
  ⟨(base123_60, tail123_60),(1465952, 363384320, 117390718, 107777823648),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c437_123_60 : Capacity 437 123 60 :=
  ⟨(base123_60, tail123_60),(1469856, 365090368, 117710114, 108523366624),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c438_123_60 : Capacity 438 123 60 :=
  ⟨(base123_60, tail123_60),(1473760, 366800320, 118029510, 109272325600),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c439_123_60 : Capacity 439 123 60 :=
  ⟨(base123_60, tail123_60),(1477664, 368514176, 118348906, 110024708384),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c441_123_60 : Capacity 441 123 60 :=
  ⟨(base123_60, tail123_60),(1485472, 371953600, 118987698, 111539776608),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩
def c450_123_60 : Capacity 450 123 60 :=
  ⟨(base123_60, tail123_60),(1520608, 387624256, 121862262, 118529123424),ranks123_60,
    statsWU_of_cached (by decide) start123_60 plate123_60 (by decide +kernel),by decide⟩

private def base126_64 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4095 8252 12470) (quad 20779 29209 37758 50391)) (n (quad 63201 76185 93243 110531) (quad 128045 149620 171475 193605))) (n (n (quad 219780 246282 273105 303954) (quad 335174 366758 402346 438346)) (n (quad 474750 515133 555966 597240) (quad 642465 688175 734360 784465)))) (n (n (n (quad 835087 886215 941229 996789) (quad 1052883 1112826 1173341 1234415)) (n (quad 1299298 1364776 1430835 1500660) (quad 1571100 1642140 1716900 1792292))) (n (n (quad 1868300 1947979 2028304 2109258) (quad 2193831 2279061 2364930 2454363)) (n (quad 2544461 2635205 2729455 2824375) (quad 2919945 3018960 3118647 3218985))))) (n (n (n (n (quad 3322704 3427095 3532137 3640496) (quad 3749527 3859209 3972144 4085751)) (n (quad 4200009 4317456 4435575 4554345) (quad 4676240 4798807 4922025 5048304))) (n (n (quad 5175255 5302857 5433456 5564727) (quad 5696649 5831504 5967031 6103209)) (n (quad 6242256 6381975 6522345 6665520) (quad 6809367 6953865 7101104 7249015)))) (n (n (n (quad 7397577 7548816 7700727 7853289) (quad 8008464 8164311 8320809 8479856)) (n (quad 8639575 8799945 8962800 9126327) (quad 9290505 9457104 9624375 9792297))) (n (n (quad 9962576 10133527 10305129 10479024) (quad 10653591 10828809 11006256 11184375)) (n (quad 11363145 11544080 11725687 11907945) (quad 12092304 12277335 12463017 12650736)))))) (n (n (n (n (n (quad 12839127 13028169 13219184 13410871) (quad 13603209 13797456 13992375 14187945)) (n (quad 14385360 14583447 14782185 14982704) (quad 15183895 15385737 15589296 15793527))) (n (n (quad 15998409 16204944 16412151 16620009) (quad 16829456 17039575 17250345 17462640)) (n (quad 17675607 17889225 18104304 18320055) (quad 18536457 18754256 18972727 19191849)))) (n (n (n (quad 19412304 19633431 19855209 20078256) (quad 20301975 20526345 20751920 20978167)) (n (quad 21205065 21433104 21661815 21891177) (quad 22121616 22352727 22584489 22817264))) (n (n (quad 23050711 23284809 23519856 23755575) (quad 23991945 24229200 24467127 24705705)) (n (quad 24945104 25185175 25425897 25667376) (quad 25909527 26152329 26395824 26639991))))) (n (n (n (n (quad 26884809 27130257 27376315 27622963) (quad 27870181 28117950 28366251 28615065)) (n (quad 28864374 29114160 29364405 29615092) (quad 29866204 30117724 30369636 30621924))) (n (n (quad 30874572 31127565 31380888 31634526) (quad 31888465 32142691 32397190 32651949)) (n (quad 32906955 33162195 33417657 33673329) (quad 33929199 34185256 34441489 34697887)))) (n (n (n (quad 34954440 35211138 35467971 35724930) (quad 35982006 36239190 36496474 36753850)) (n (quad 37011310 37268847 37526454 37784124) (quad 38041851 38299629 38557452 38815315))) (n (n (quad 39073213 39331141 39589095 39847071) (quad 40105065 40363074 40621095 40879125)) (n (quad 41137162 41395204 41653249 41911296) (quad 42169344 42427392 42685440 42943488))))))) (quadraticTree 8 43201536 258048 0)) (quadraticTree 9 109261824 258048 0))
private def tail126_64 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287913 305367 323600) (quad 342633 362487 383184 404745)) (n (quad 427191 450544 474825 500055) (quad 526256 553449 581655 610896))) (n (n (quad 641193 672567 705040 738633) (quad 773367 809264 846345 884631)) (n (quad 924144 964905 1006935 1050256) (quad 1094889 1140855 1188176 1236873)))) (n (n (n (quad 1286967 1338480 1391433 1445847) (quad 1501744 1559145 1618071 1678544)) (n (quad 1740585 1804215 1869456 1936329) (quad 2004855 2075056 2146953 2220567))) (n (n (quad 2295920 2373033 2451927 2532624) (quad 2615145 2699511 2785744 2873865)) (n (quad 2963895 3055856 3149769 3245655) (quad 3343536 3443433 3545367 3649360)))))) (n (n (n (n (n (quad 3755433 3863607 3973904 4086345) (quad 4200951 4317744 4436745 4557975)) (n (quad 4681456 4807209 4935255 5065616) (quad 5198313 5333367 5470800 5610633))) (n (n (quad 5752887 5897584 6044745 6194391) (quad 6346544 6501225 6658455 6818256)) (n (quad 6980649 7145655 7313296 7483593) (quad 7656567 7832240 8010633 8191767)))) (n (n (n (quad 8375664 8562345 8751831 8944144) (quad 9139305 9337335 9538256 9742089)) (n (quad 9948855 10158576 10371273 10586967) (quad 10805680 11027433 11252247 11480144))) (n (n (quad 11711145 11945271 12182544 12422985) (quad 12666615 12913456 13163529 13416855)) (n (quad 13673456 13933353 14196567 14463120) (quad 14733033 15006327 15283024 15563145))))) (n (n (n (n (quad 15846711 16133743 16424261 16718285) (quad 17015835 17316930 17621589 17929831)) (n (quad 18241674 18557136 18876235 19198988) (quad 19525412 19855524 20189340 20526876))) (n (n (quad 20868148 21213171 21561960 21914530) (quad 22270895 22631069 22995066 23362899)) (n (quad 23734581 24110125 24489543 24872847) (quad 25260049 25651160 26046191 26445153)))) (n (n (n (quad 26848056 27254910 27665725 28080510) (quad 28499274 28922026 29348774 29779526)) (n (quad 30214290 30653073 31095882 31542724) (quad 31993605 32448531 32907508 33370541))) (n (n (quad 33837635 34308795 34784025 35263329) (quad 35746711 36234174 36725721 37221355)) (n (quad 37721078 38224892 38732799 39244800) (quad 39760896 40281088 40805376 41333760))))))) (quadraticTree 8 41866240 536576 4096)) (quadraticTree 9 312923136 1585152 4096))
private theorem ranks126_64 : buildWUTables 126 64 = (base126_64, tail126_64) := by decide +kernel
private theorem start126_64 : tailBase 126 64 = (258048, 22858752, 18838176, 2190720000) := by decide +kernel
private theorem plate126_64 : tailPlate 126 64 = (4096, 343392) := by decide +kernel
def c328_126_64 : Capacity 328 126 64 :=
  ⟨(base126_64, tail126_64),(1089536, 211606528, 88546752, 47891794944),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c338_126_64 : Capacity 338 126 64 :=
  ⟨(base126_64, tail126_64),(1130496, 225266688, 91980672, 52447796224),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c347_126_64 : Capacity 347 126 64 :=
  ⟨(base126_64, tail126_64),(1167360, 237911040, 95071200, 56785054720),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c350_126_64 : Capacity 350 126 64 :=
  ⟨(base126_64, tail126_64),(1179648, 242199552, 96101376, 58281753600),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c354_126_64 : Capacity 354 126 64 :=
  ⟨(base126_64, tail126_64),(1196032, 247974912, 97474944, 60317588480),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c359_126_64 : Capacity 359 126 64 :=
  ⟨(base126_64, tail126_64),(1216512, 255286272, 99191904, 62927784960),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c362_126_64 : Capacity 362 126 64 :=
  ⟨(base126_64, tail126_64),(1228800, 259722240, 100222080, 64529177600),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c368_126_64 : Capacity 368 126 64 :=
  ⟨(base126_64, tail126_64),(1253376, 268704768, 102282432, 67812363264),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c369_126_64 : Capacity 369 126 64 :=
  ⟨(base126_64, tail126_64),(1257472, 270216192, 102625824, 68370078720),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c385_126_64 : Capacity 385 126 64 :=
  ⟨(base126_64, tail126_64),(1323008, 294956032, 108120096, 77710760960),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c390_126_64 : Capacity 390 126 64 :=
  ⟨(base126_64, tail126_64),(1343488, 302902272, 109837056, 80793943040),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c391_126_64 : Capacity 391 126 64 :=
  ⟨(base126_64, tail126_64),(1347584, 304503808, 110180448, 81420143616),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c392_126_64 : Capacity 392 126 64 :=
  ⟨(base126_64, tail126_64),(1351680, 306109440, 110523840, 82049551360),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c393_126_64 : Capacity 393 126 64 :=
  ⟨(base126_64, tail126_64),(1355776, 307719168, 110867232, 82682174464),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c399_126_64 : Capacity 399 126 64 :=
  ⟨(base126_64, tail126_64),(1380352, 317463552, 112927584, 86545894400),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c400_126_64 : Capacity 400 126 64 :=
  ⟨(base126_64, tail126_64),(1384448, 319101952, 113270976, 87201254400),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c405_126_64 : Capacity 405 126 64 :=
  ⟨(base126_64, tail126_64),(1404928, 327355392, 114987936, 90527431680),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c406_126_64 : Capacity 406 126 64 :=
  ⟨(base126_64, tail126_64),(1409024, 329018368, 115331328, 91202599936),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c407_126_64 : Capacity 407 126 64 :=
  ⟨(base126_64, tail126_64),(1413120, 330685440, 115674720, 91881098240),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c410_126_64 : Capacity 410 126 64 :=
  ⟨(base126_64, tail126_64),(1425408, 335711232, 116704896, 93936655360),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c411_126_64 : Capacity 411 126 64 :=
  ⟨(base126_64, tail126_64),(1429504, 337394688, 117048288, 94628555776),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c426_126_64 : Capacity 426 126 64 :=
  ⟨(base126_64, tail126_64),(1490944, 363138048, 122199168, 105416170496),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c427_126_64 : Capacity 427 126 64 :=
  ⟨(base126_64, tail126_64),(1495040, 364887040, 122542560, 106162990080),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c428_126_64 : Capacity 428 126 64 :=
  ⟨(base126_64, tail126_64),(1499136, 366640128, 122885952, 106913311744),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c429_126_64 : Capacity 429 126 64 :=
  ⟨(base126_64, tail126_64),(1503232, 368397312, 123229344, 107667143680),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c430_126_64 : Capacity 430 126 64 :=
  ⟨(base126_64, tail126_64),(1507328, 370158592, 123572736, 108424494080),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c431_126_64 : Capacity 431 126 64 :=
  ⟨(base126_64, tail126_64),(1511424, 371923968, 123916128, 109185371136),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c432_126_64 : Capacity 432 126 64 :=
  ⟨(base126_64, tail126_64),(1515520, 373693440, 124259520, 109949783040),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c433_126_64 : Capacity 433 126 64 :=
  ⟨(base126_64, tail126_64),(1519616, 375467008, 124602912, 110717737984),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c434_126_64 : Capacity 434 126 64 :=
  ⟨(base126_64, tail126_64),(1523712, 377244672, 124946304, 111489244160),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c436_126_64 : Capacity 436 126 64 :=
  ⟨(base126_64, tail126_64),(1531904, 380812288, 125633088, 113042942976),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩
def c437_126_64 : Capacity 437 126 64 :=
  ⟨(base126_64, tail126_64),(1536000, 382602240, 125976480, 113825152000),ranks126_64,
    statsWU_of_cached (by decide) start126_64 plate126_64 (by decide +kernel),by decide⟩

private def base129_64 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4289 8641 13056) (quad 21756 30579 39525 52749)) (n (quad 66153 79737 97589 115675) (quad 133995 156570 179430 202575))) (n (n (quad 229959 257676 285726 317996) (quad 350644 383670 420894 458538)) (n (quad 496602 538839 581535 624690) (quad 671990 719785 768075 820479)))) (n (n (n (quad 873411 926871 984411 1042509) (quad 1101165 1163864 1227148 1291017)) (n (quad 1358889 1427370 1496460 1569510) (quad 1643190 1717500 1795724 1874596))) (n (n (quad 1954116 2037501 2121549 2206260) (quad 2294784 2383983 2473857 2567489)) (n (quad 2661805 2756805 2855505 2954895) (quad 3054975 3158694 3263106 3368211))))) (n (n (n (n (quad 3476891 3586264 3696331 3809907) (quad 3924176 4039139 4157546 4276645)) (n (quad 4396439 4519611 4643475 4768034) (quad 4895906 5024469 5153728 5286234))) (n (n (quad 5419431 5553324 5690399 5828164) (quad 5966626 6108204 6250472 6393437)) (n (quad 6539453 6686158 6833561 6983949) (quad 7135026 7286801 7441496 7596879)))) (n (n (n (quad 7752961 7911897 8071521 8231844) (quad 8394956 8558755 8723254 8890476)) (n (quad 9058385 9226994 9398261 9570214) (quad 9742868 9918114 10094046 10270679))) (n (n (quad 10449839 10629684 10810231 10993239) (quad 11176932 11361327 11548118 11735593)) (n (quad 11923771 12114279 12305471 12497366) (quad 12691526 12886369 13081916 13279662)))))) (n (n (n (n (n (quad 13478091 13677224 13878491 14080440) (quad 14283094 14487816 14693220 14899329)) (n (quad 15107441 15316234 15525733 15737169) (quad 15949286 16162109 16376804 16592179))) (n (n (quad 16808261 17026149 17244717 17463992) (quad 17685008 17906703 18129106 18353184)) (n (quad 18577941 18803406 19030481 19258234) (quad 19486696 19716702 19947386 20178779)))) (n (n (n (quad 20411651 20645200 20879459 21115131) (quad 21351480 21588539 21826946 22066029)) (n (quad 22305823 22546899 22788651 23031114) (quad 23274794 23519149 23764216 24010434))) (n (n (quad 24257327 24504932 24753623 25002988) (quad 25253066 25504164 25755936 26008421)) (n (quad 26261861 26515974 26770801 27026517) (quad 27282906 27540009 27797936 28056535))))) (n (n (n (n (quad 28315849 28575921 28836665 29098124) (quad 29360276 29623100 29886575 30150680)) (n (quad 30415395 30680700 30946575 31213001) (quad 31479959 31747430 32015396 32283839))) (n (n (quad 32552741 32822085 33091854 33362031) (quad 33632600 33903545 34174850 34446500)) (n (quad 34718480 34990775 35263371 35536254) (quad 35809410 36082826 36356489 36630386)))) (n (n (n (quad 36904505 37178834 37453361 37728075) (quad 38002965 38278020 38553230 38828585)) (n (quad 39104075 39379691 39655424 39931265) (quad 40207206 40483239 40759356 41035550))) (n (n (quad 41311814 41588141 41864525 42140960) (quad 42417440 42693960 42970515 43247100)) (n (quad 43523711 43800344 44076995 44353661) (quad 44630339 44907026 45183720 45460419))))))) (n (n (n (n (n (n (quad 45737121 46013825 46290530 46567235) (quad 46843940 47120645 47397350 47674055)) (n (quad 47950760 48227465 48504170 48780875) (quad 49057580 49334285 49610990 49887695))) (quadraticTree 4 50164400 276705 0)) (quadraticTree 5 54591680 276705 0)) (quadraticTree 6 63446240 276705 0)) (quadraticTree 7 81155360 276705 0))) (quadraticTree 9 116573600 276705 0))
private def tail129_64 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305370 323607) (quad 342646 362509 383218 404795)) (n (quad 427261 450639 474950 500216) (quad 526459 553701 581963 611268))) (n (n (quad 641637 673092 705655 739348) (quad 774192 810210 847423 885853)) (n (quad 925522 966452 1008664 1052181) (quad 1097024 1143215 1190776 1239729)))) (n (n (n (quad 1290095 1341897 1395156 1449894) (quad 1506133 1563895 1623201 1684074)) (n (quad 1746535 1810606 1876309 1943666) (quad 2012698 2083428 2155877 2230067))) (n (n (quad 2306020 2383758 2463302 2544675) (quad 2627898 2712993 2799982 2888887)) (n (quad 2979729 3072531 3167314 3264100) (quad 3362911 3463769 3566695 3671712)))))) (n (n (n (n (n (quad 3778841 3888104 3999523 4113120) (quad 4228916 4346934 4467195 4589721)) (n (quad 4714534 4841656 4971108 5102913) (quad 5237092 5373667 5512660 5654093))) (n (n (quad 5797987 5944365 6093248 6244658) (quad 6398617 6555147 6714269 6876006)) (n (quad 7040379 7207410 7377121 7549534) (quad 7724670 7902552 8083201 8266639)))) (n (n (n (quad 8452888 8641970 8833906 9028719) (quad 9226430 9427061 9630634 9837171)) (n (quad 10046693 10259223 10474782 10693392) (quad 10915075 11139853 11367747 11598780))) (n (n (quad 11832973 12070348 12310927 12554732) (quad 12801784 13052106 13305719 13562645)) (n (quad 13822906 14086524 14353520 14623917) (quad 14897736 15174999 15455728 15739945))))) (n (n (n (n (quad 16027671 16318929 16613740 16912126) (quad 17214109 17519710 17828950 18141850)) (n (quad 18458430 18778710 19102710 19430449) (quad 19761946 20097220 20436289 20779171))) (n (n (quad 21125884 21476445 21830871 22189179) (quad 22551385 22917505 23287555 23661550)) (n (quad 24039505 24421435 24807354 25197276) (quad 25591215 25989184 26391196 26797264)))) (n (n (n (quad 27207400 27621616 28039924 28462335) (quad 28888860 29319510 29754295 30193225)) (n (quad 30636310 31083559 31534981 31990585) (quad 32450379 32914371 33382569 33854980))) (n (n (quad 34331611 34812469 35297560 35786890) (quad 36280465 36778290 37280370 37786710)) (n (quad 38297314 38812186 39331330 39854749) (quad 40382446 40914424 41450685 41991231))))))) (n (n (n (n (n (n (quad 42536064 43085185 43638595 44196295) (quad 44758285 45324565 45895135 46469995)) (n (quad 47049145 47632585 48220315 48812335) (quad 49408645 50009245 50614135 51223315))) (quadraticTree 4 51836785 617760 4290)) (quadraticTree 5 62235745 686400 4290)) (quadraticTree 6 86328385 823680 4290)) (quadraticTree 7 147692545 1098240 4290))) (quadraticTree 9 323136385 1647360 4290))
private theorem ranks129_64 : buildWUTables 129 64 = (base129_64, tail129_64) := by decide +kernel
private theorem start129_64 : tailBase 129 64 = (276705, 25099360, 20683520, 2463032000) := by decide +kernel
private theorem plate129_64 : tailPlate 129 64 = (4290, 368225) := by decide +kernel
def c342_129_64 : Capacity 342 129 64 :=
  ⟨(base129_64, tail129_64),(1194765, 241302490, 99483670, 56882415590),ranks129_64,
    statsWU_of_cached (by decide) start129_64 plate129_64 (by decide +kernel),by decide⟩
def c345_129_64 : Capacity 345 129 64 :=
  ⟨(base129_64, tail129_64),(1207635, 245729770, 100588345, 58405408490),ranks129_64,
    statsWU_of_cached (by decide) start129_64 plate129_64 (by decide +kernel),by decide⟩
def c348_129_64 : Capacity 348 129 64 :=
  ⟨(base129_64, tail129_64),(1220505, 250195660, 101693020, 59955080900),ranks129_64,
    statsWU_of_cached (by decide) start129_64 plate129_64 (by decide +kernel),by decide⟩
def c350_129_64 : Capacity 350 129 64 :=
  ⟨(base129_64, tail129_64),(1229085, 253194370, 102429470, 61003132190),ranks129_64,
    statsWU_of_cached (by decide) start129_64 plate129_64 (by decide +kernel),by decide⟩
def c379_129_64 : Capacity 379 129 64 :=
  ⟨(base129_64, tail129_64),(1353495, 298604020, 113107995, 77586363140),ranks129_64,
    statsWU_of_cached (by decide) start129_64 plate129_64 (by decide +kernel),by decide⟩
def c390_129_64 : Capacity 390 129 64 :=
  ⟨(base129_64, tail129_64),(1400685, 316772170, 117158470, 84581572790),ranks129_64,
    statsWU_of_cached (by decide) start129_64 plate129_64 (by decide +kernel),by decide⟩
def c416_129_64 : Capacity 416 129 64 :=
  ⟨(base129_64, tail129_64),(1512225, 361778560, 126732320, 102747925280),ranks129_64,
    statsWU_of_cached (by decide) start129_64 plate129_64 (by decide +kernel),by decide⟩
def c417_129_64 : Capacity 417 129 64 :=
  ⟨(base129_64, tail129_64),(1516515, 363567490, 127100545, 103493909090),ranks129_64,
    statsWU_of_cached (by decide) start129_64 plate129_64 (by decide +kernel),by decide⟩
def c418_129_64 : Capacity 418 129 64 :=
  ⟨(base129_64, tail129_64),(1520805, 365360710, 127468770, 104243475050),ranks129_64,
    statsWU_of_cached (by decide) start129_64 plate129_64 (by decide +kernel),by decide⟩
def c419_129_64 : Capacity 419 129 64 :=
  ⟨(base129_64, tail129_64),(1525095, 367158220, 127836995, 104996631740),ranks129_64,
    statsWU_of_cached (by decide) start129_64 plate129_64 (by decide +kernel),by decide⟩
def c420_129_64 : Capacity 420 129 64 :=
  ⟨(base129_64, tail129_64),(1529385, 368960020, 128205220, 105753387740),ranks129_64,
    statsWU_of_cached (by decide) start129_64 plate129_64 (by decide +kernel),by decide⟩
def c421_129_64 : Capacity 421 129 64 :=
  ⟨(base129_64, tail129_64),(1533675, 370766110, 128573445, 106513751630),ranks129_64,
    statsWU_of_cached (by decide) start129_64 plate129_64 (by decide +kernel),by decide⟩
def c450_129_64 : Capacity 450 129 64 :=
  ⟨(base129_64, tail129_64),(1658085, 425008870, 139251970, 130172303690),ranks129_64,
    statsWU_of_cached (by decide) start129_64 plate129_64 (by decide +kernel),by decide⟩

private def base110_58 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3135 6324 9566) (quad 15939 22417 28998 38703)) (n (quad 48561 58569 71691 85011) (quad 98525 115140 131995 149085))) (n (n (quad 169260 189714 210441 234234) (quad 258342 282758 310218 338026)) (n (quad 366174 397341 428886 460800) (quad 495705 531015 566720 605385)))) (n (n (n (quad 644479 683991 726429 769317) (quad 812643 858858 905541 952679)) (n (quad 1002666 1053136 1104075 1157820) (quad 1212060 1266780 1324260 1382244))) (n (n (quad 1440716 1501899 1563592 1625778) (quad 1690623 1755981 1821834 1890291)) (n (quad 1959261 2028726 2100739 2173265) (quad 2246286 2321799 2397825 2474346))))) (n (n (n (n (quad 2553303 2632773 2712738 2795083) (quad 2877941 2961294 3046971 3133161)) (n (quad 3219846 3308799 3398265 3488226) (quad 3580399 3673085 3766266 3861603))) (n (n (quad 3957453 4053798 4152243 4251201) (quad 4350654 4452151 4554161 4656666)) (n (quad 4761159 4866165 4971666 5079099) (quad 5187045 5295486 5405803 5516633)))) (n (n (n (quad 5627958 5741103 5854761 5968914) (quad 6084831 6201261 6318186 6436819)) (n (quad 6555965 6675606 6796899 6918705) (quad 7041006 7164903 7289313 7414218))) (n (n (quad 7540663 7667621 7795074 7924011) (quad 8053461 8183406 8314779 8446665)) (n (quad 8579046 8712799 8847065 8981826) (quad 9117903 9254493 9391578 9529923)))))) (n (n (n (n (n (quad 9668781 9808134 9948691 10089761) (quad 10231326 10374039 10517265 10660986)) (n (quad 10805799 10951125 11096946 11243803) (quad 11391173 11539038 11687883 11837241))) (n (n (quad 11987094 12137871 12289161 12440946) (quad 12593599 12746765 12900426 13054899)) (n (quad 13209885 13365366 13521603 13678353) (quad 13835598 13993543 14152001 14310954)))) (n (n (n (quad 14470551 14630661 14791266 14952459) (quad 15114165 15276366 15439099 15602345)) (n (quad 15766086 15930304 16094981 16260100) (quad 16425644 16591596 16757940 16924660))) (n (n (quad 17091740 17259165 17426920 17594990) (quad 17763361 17932019 18100950 18270141)) (n (quad 18439579 18609251 18779145 18949249) (quad 19119551 19290040 19460705 19631535))))) (n (n (n (n (quad 19802520 19973650 20144915 20316306) (quad 20487814 20659430 20831146 21002954)) (n (quad 21174846 21346815 21518854 21690956) (quad 21863115 22035325 22207580 22379875))) (n (n (quad 22552205 22724565 22896951 23069359) (quad 23241785 23414226 23586679 23759141)) (n (quad 23931610 24104084 24276561 24449040) (quad 24621520 24794000 24966480 25138960)))) (quadraticTree 5 25311440 172480 0)))) (quadraticTree 8 30830800 172480 0)) (quadraticTree 9 74985680 172480 0))
private def tail110_58 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173754 185741 198335) (quad 211554 225417 239943 255150))))) (n (n (n (n (quad 271057 287683 305046 323165) (quad 342059 361746 382245 403575)) (n (quad 425754 448801 472735 497574) (quad 523337 550043 577710 606357))) (n (n (quad 636003 666666 698365 731119) (quad 764946 799865 835895 873054)) (n (quad 911361 950835 991494 1033357) (quad 1076443 1120770 1166357 1213223)))) (n (n (n (quad 1261386 1310865 1361679 1413846) (quad 1467385 1522315 1578654 1636421)) (n (quad 1695635 1756314 1818477 1882143) (quad 1947330 2014057 2082343 2152206))) (n (n (quad 2223665 2296739 2371446 2447805) (quad 2525835 2605554 2686981 2770135)) (n (quad 2855034 2941697 3030143 3120390) (quad 3212457 3306363 3402126 3499765)))))) (n (n (n (n (n (quad 3599299 3700746 3804125 3909455) (quad 4016754 4126041 4237335 4350654)) (n (quad 4466017 4583443 4702950 4824557) (quad 4948283 5074146 5202165 5332359))) (n (n (quad 5464746 5599345 5736175 5875254) (quad 6016601 6160235 6306174 6454437)) (n (quad 6605043 6758010 6913357 7071103) (quad 7231266 7393865 7558919 7726446)))) (n (n (n (quad 7896465 8068995 8244054 8421661) (quad 8601835 8784594 8969957 9157943)) (n (quad 9348570 9541856 9737819 9936476) (quad 10137844 10341940 10548780 10758380))) (n (n (quad 10970756 11185923 11403896 11624690) (quad 11848319 12074797 12304138 12536355)) (n (quad 12771461 13009469 13250391 13494239) (quad 13741025 13990760 14243455 14499121))))) (n (n (n (n (quad 14757768 15019406 15284045 15551694) (quad 15822362 16096058 16372790 16652566)) (n (quad 16935394 17221281 17510234 17802260) (quad 18097365 18395555 18696836 19001213))) (n (n (quad 19308691 19619275 19932969 20249777) (quad 20569703 20892750 21218921 21548219)) (n (quad 21880646 22216204 22554895 22896720) (quad 23241680 23589776 23941008 24295376)))) (quadraticTree 5 24652880 360640 3136)))) (quadraticTree 8 37748816 460992 3136)) (quadraticTree 9 258121808 1263808 3136))
private theorem ranks110_58 : buildWUTables 110 58 = (base110_58, tail110_58) := by decide +kernel
private theorem start110_58 : tailBase 110 58 = (172480, 13324080, 10981740, 1113918960) := by decide +kernel
private theorem plate110_58 : tailPlate 110 58 = (3136, 229460) := by decide +kernel
def c296_110_58 : Capacity 296 110 58 :=
  ⟨(base110_58, tail110_58),(758912, 132369776, 53890760, 26989058096),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c297_110_58 : Capacity 297 110 58 :=
  ⟨(base110_58, tail110_58),(762048, 133301168, 54120220, 27265681520),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c312_110_58 : Capacity 312 110 58 :=
  ⟨(base110_58, tail110_58),(809088, 147648368, 57562120, 31642455600),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c317_110_58 : Capacity 317 110 58 :=
  ⟨(base110_58, tail110_58),(824768, 152587568, 58709420, 33198334960),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c318_110_58 : Capacity 318 110 58 :=
  ⟨(base110_58, tail110_58),(827904, 153584816, 58938880, 33515459824),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c325_110_58 : Capacity 325 110 58 :=
  ⟨(base110_58, tail110_58),(849856, 160653360, 60545100, 35791618800),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c326_110_58 : Capacity 326 110 58 :=
  ⟨(base110_58, tail110_58),(852992, 161675696, 60774560, 36124900336),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c334_110_58 : Capacity 334 110 58 :=
  ⟨(base110_58, tail110_58),(878080, 169967280, 62610240, 38865400560),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c335_110_58 : Capacity 335 110 58 :=
  ⟨(base110_58, tail110_58),(881216, 171017840, 62839700, 39217338160),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c336_110_58 : Capacity 336 110 58 :=
  ⟨(base110_58, tail110_58),(884352, 172071536, 63069160, 39571380016),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c339_110_58 : Capacity 339 110 58 :=
  ⟨(base110_58, tail110_58),(893760, 175251440, 63757540, 40646193840),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c341_110_58 : Capacity 341 110 58 :=
  ⟨(base110_58, tail110_58),(900032, 177387056, 64216460, 41373372656),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c342_110_58 : Capacity 342 110 58 :=
  ⟨(base110_58, tail110_58),(903168, 178459568, 64445920, 41740171760),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c347_110_58 : Capacity 347 110 58 :=
  ⟨(base110_58, tail110_58),(918848, 183869168, 65593220, 43606515120),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c348_110_58 : Capacity 348 110 58 :=
  ⟨(base110_58, tail110_58),(921984, 184960496, 65822680, 43986297264),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c352_110_58 : Capacity 352 110 58 :=
  ⟨(base110_58, tail110_58),(934528, 189357168, 66740520, 45527346480),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c353_110_58 : Capacity 353 110 58 :=
  ⟨(base110_58, tail110_58),(937664, 190464176, 66969980, 45918120304),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c355_110_58 : Capacity 355 110 58 :=
  ⟨(base110_58, tail110_58),(943936, 192687600, 67428900, 46706325680),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c356_110_58 : Capacity 356 110 58 :=
  ⟨(base110_58, tail110_58),(947072, 193804016, 67658360, 47103769776),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c357_110_58 : Capacity 357 110 58 :=
  ⟨(base110_58, tail110_58),(950208, 194923568, 67887820, 47503449840),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c358_110_58 : Capacity 358 110 58 :=
  ⟨(base110_58, tail110_58),(953344, 196046256, 68117280, 47905372144),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c364_110_58 : Capacity 364 110 58 :=
  ⟨(base110_58, tail110_58),(972160, 202848240, 69494040, 50364344240),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c366_110_58 : Capacity 366 110 58 :=
  ⟨(base110_58, tail110_58),(978432, 205140656, 69952960, 51202223856),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c369_110_58 : Capacity 369 110 58 :=
  ⟨(base110_58, tail110_58),(987840, 208602800, 70641340, 52476299120),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c371_110_58 : Capacity 371 110 58 :=
  ⟨(base110_58, tail110_58),(994112, 210926576, 71100260, 53337259696),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c374_110_58 : Capacity 374 110 58 :=
  ⟨(base110_58, tail110_58),(1003520, 214435760, 71788640, 54646191600),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c376_110_58 : Capacity 376 110 58 :=
  ⟨(base110_58, tail110_58),(1009792, 216790896, 72247560, 55530546736),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c377_110_58 : Capacity 377 110 58 :=
  ⟨(base110_58, tail110_58),(1012928, 217973168, 72477020, 55976263280),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c381_110_58 : Capacity 381 110 58 :=
  ⟨(base110_58, tail110_58),(1025472, 222733616, 73394860, 57782868976),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c382_110_58 : Capacity 382 110 58 :=
  ⟨(base110_58, tail110_58),(1028608, 223931568, 73624320, 58240486640),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c383_110_58 : Capacity 383 110 58 :=
  ⟨(base110_58, tail110_58),(1031744, 225132656, 73853780, 58700503344),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c384_110_58 : Capacity 384 110 58 :=
  ⟨(base110_58, tail110_58),(1034880, 226336880, 74083240, 59162925360),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c392_110_58 : Capacity 392 110 58 :=
  ⟨(base110_58, tail110_58),(1059968, 236083568, 75918920, 62949645360),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c396_110_58 : Capacity 396 110 58 :=
  ⟨(base110_58, tail110_58),(1072512, 241032176, 76836760, 64901886896),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c407_110_58 : Capacity 407 110 58 :=
  ⟨(base110_58, tail110_58),(1107008, 254899568, 79360820, 70476923440),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c408_110_58 : Capacity 408 110 58 :=
  ⟨(base110_58, tail110_58),(1110144, 256179056, 79590280, 70998954544),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c412_110_58 : Capacity 412 110 58 :=
  ⟨(base110_58, tail110_58),(1122688, 261328368, 80508120, 73112762800),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c413_110_58 : Capacity 413 110 58 :=
  ⟨(base110_58, tail110_58),(1125824, 262623536, 80737580, 73647667184),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c414_110_58 : Capacity 414 110 58 :=
  ⟨(base110_58, tail110_58),(1128960, 263921840, 80967040, 74185165040),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c419_110_58 : Capacity 419 110 58 :=
  ⟨(base110_58, tail110_58),(1144640, 270460400, 82114340, 76911775920),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c420_110_58 : Capacity 420 110 58 :=
  ⟨(base110_58, tail110_58),(1147776, 271777520, 82343800, 77464966320),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩
def c425_110_58 : Capacity 425 110 58 :=
  ⟨(base110_58, tail110_58),(1163456, 278410160, 83491100, 80270604400),ranks110_58,
    statsWU_of_cached (by decide) start110_58 plate110_58 (by decide +kernel),by decide⟩

private def base105_57 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2861 5773 8736) (quad 14556 20475 26493 35361)) (n (quad 44373 53529 65525 77707) (quad 90075 105270 120690 136335))) (n (n (quad 154791 173508 192486 214256) (quad 236320 258678 283806 309258)) (n (quad 335034 363555 392427 421650) (quad 453590 485905 518595 553971)))) (n (n (n (quad 589743 625911 664731 703965) (quad 743613 785876 828568 871689)) (n (quad 917385 963522 1010100 1059210) (quad 1108770 1158780 1211276 1264228))) (n (n (quad 1317636 1373481 1429785 1486548) (quad 1545696 1605303 1665370 1727768)) (n (quad 1790625 1853942 1919537 1985590) (quad 2052104 2120842 2190038 2259695))))) (n (n (n (n (quad 2331523 2403808 2476555 2551419) (quad 2626740 2702523 2780370 2858673)) (n (quad 2937439 3018215 3099447 3181142) (quad 3264794 3348901 3433472 3519946))) (n (n (quad 3606875 3694268 3783511 3873208) (quad 3963370 4055328 4147740 4240617)) (n (quad 4335237 4430310 4525849 4623077) (quad 4720758 4818905 4918688 5018923)))) (n (n (n (quad 5119625 5221909 5324645 5427848) (quad 5532580 5637763 5743414 5850540)) (n (quad 5958117 6066162 6175629 6285546) (quad 6395932 6507686 6619890 6732563))) (n (n (quad 6846551 6960988 7075895 7192063) (quad 7308680 7425767 7544062 7662805)) (n (quad 7782019 7902387 8023203 8144490) (quad 8266878 8389713 8513020 8637374)))))) (n (n (n (n (n (quad 8762175 8887448 9013715 9140428) (quad 9267614 9395740 9524312 9653357)) (n (quad 9783289 9913666 10044517 10176201) (quad 10308330 10440933 10574316 10708143))) (n (n (quad 10842445 10977473 11112945 11248892) (quad 11385512 11522575 11660114 11798272)) (n (quad 11936873 12075950 12215593 12355678) (quad 12496240 12637314 12778830 12920823)))) (n (n (n (quad 13063275 13206169 13349488 13493215) (quad 13637334 13781829 13926684 14071884)) (n (quad 14217414 14363259 14509405 14655838) (quad 14802544 14949510 15096723 15244170))) (n (n (quad 15391839 15539718 15687795 15836059) (quad 15984499 16133104 16281864 16430769)) (n (quad 16579809 16728975 16878258 17027649) (quad 17177140 17326723 17476390 17626134))))) (n (n (n (n (quad 17775948 17925825 18075759 18225744) (quad 18375774 18525844 18675949 18826084)) (n (quad 18976245 19126428 19276629 19426845) (quad 19577073 19727310 19877554 20027803))) (n (n (quad 20178055 20328309 20478564 20628819) (quad 20779074 20929329 21079584 21229839)) (n (quad 21380094 21530349 21680604 21830859) (quad 21981114 22131369 22281624 22431879)))) (quadraticTree 5 22582134 150255 0)))) (quadraticTree 8 27390294 150255 0)) (quadraticTree 9 65855574 150255 0))
private def tail105_57 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141245 151522)) (n (quad 162347 173738 185713 198290) (quad 211486 225320 239809 254971))))) (n (n (n (n (quad 270824 287386 304674 322707) (quad 341502 361077 381450 402639)) (n (quad 424661 447535 471278 495908) (quad 521443 547901 575299 603656))) (n (n (quad 632989 663316 694655 727024) (quad 760440 794922 830487 867153)) (n (quad 904938 943860 983936 1025185) (quad 1067624 1111271 1156144 1202261)))) (n (n (n (quad 1249639 1298297 1348252 1399522) (quad 1452125 1506079 1561401 1618110)) (n (quad 1676223 1735758 1796733 1859166) (quad 1923074 1988476 2055389 2123831))) (n (n (quad 2193820 2265374 2338510 2413247) (quad 2489602 2567593 2647238 2728555)) (n (quad 2811561 2896275 2982714 3070896) (quad 3160839 3252561 3346079 3441412)))))) (n (n (n (n (n (quad 3538577 3637592 3738475 3841244) (quad 3945916 4052510 4161043 4271533)) (n (quad 4383998 4498456 4614924 4733421) (quad 4853964 4976571 5101260 5228049))) (n (n (quad 5356955 5487997 5621192 5756558) (quad 5894113 6033875 6175861 6320090)) (n (quad 6466579 6615346 6766409 6919786) (quad 7075494 7233552 7393977 7556787)))) (n (n (n (quad 7722000 7889633 8059703 8232227) (quad 8407221 8584701 8764683 8947182)) (n (quad 9132213 9319791 9509930 9702644) (quad 9897947 10095852 10296372 10499520))) (n (n (quad 10705308 10913748 11124852 11338631) (quad 11555096 11774258 11996127 12220713)) (n (quad 12448026 12678075 12910869 13146417) (quad 13384727 13625807 13869665 14116308))))) (n (n (n (n (quad 14365743 14617977 14873016 15130866) (quad 15391533 15655022 15921338 16190486)) (n (quad 16462470 16737294 17014962 17295477) (quad 17578842 17865060 18154133 18446063))) (n (n (quad 18740852 19038501 19339011 19642383) (quad 19948617 20257713 20569671 20884491)) (n (quad 21202173 21522717 21846123 22172391) (quad 22501521 22833513 23168367 23506083)))) (quadraticTree 5 23846661 343440 2862)))) (quadraticTree 8 36256293 435024 2862)) (quadraticTree 9 241038117 1167696 2862))
private theorem ranks105_57 : buildWUTables 105 57 = (base105_57, tail105_57) := by decide +kernel
private theorem start105_57 : tailBase 105 57 = (150255, 11074986, 9127872, 883543284) := by decide +kernel
private theorem plate105_57 : tailPlate 105 57 = (2862, 199863) := by decide +kernel
def c308_105_57 : Capacity 308 105 57 :=
  ⟨(base105_57, tail105_57),(734103, 131639598, 49899924, 27804871872),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c309_105_57 : Capacity 309 105 57 :=
  ⟨(base105_57, tail105_57),(736965, 132523956, 50099787, 28078138494),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c310_105_57 : Capacity 310 105 57 :=
  ⟨(base105_57, tail105_57),(739827, 133411176, 50299650, 28353176694),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c311_105_57 : Capacity 311 105 57 :=
  ⟨(base105_57, tail105_57),(742689, 134301258, 50499513, 28629992196),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c312_105_57 : Capacity 312 105 57 :=
  ⟨(base105_57, tail105_57),(745551, 135194202, 50699376, 28908590724),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c313_105_57 : Capacity 313 105 57 :=
  ⟨(base105_57, tail105_57),(748413, 136090008, 50899239, 29188978002),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c314_105_57 : Capacity 314 105 57 :=
  ⟨(base105_57, tail105_57),(751275, 136988676, 51099102, 29471159754),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c372_105_57 : Capacity 372 105 57 :=
  ⟨(base105_57, tail105_57),(917271, 194008302, 62691156, 49103921664),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c373_105_57 : Capacity 373 105 57 :=
  ⟨(base105_57, tail105_57),(920133, 195075828, 62891019, 49502108862),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c381_105_57 : Capacity 381 105 57 :=
  ⟨(base105_57, tail105_57),(943029, 203719068, 64489923, 52765052166),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c382_105_57 : Capacity 382 105 57 :=
  ⟨(base105_57, tail105_57),(945891, 204812352, 64689786, 53182686654),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c385_105_57 : Capacity 385 105 57 :=
  ⟨(base105_57, tail105_57),(954477, 208109376, 65289375, 54448749594),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c387_105_57 : Capacity 387 105 57 :=
  ⟨(base105_57, tail105_57),(960201, 210321702, 65689101, 55303815024),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c391_105_57 : Capacity 391 105 57 :=
  ⟨(base105_57, tail105_57),(971649, 214780698, 66488553, 57040608276),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c399_105_57 : Capacity 399 105 57 :=
  ⟨(base105_57, tail105_57),(994545, 223836066, 68087457, 60622126524),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c402_105_57 : Capacity 402 105 57 :=
  ⟨(base105_57, tail105_57),(1003131, 227279052, 68687046, 62002769634),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c403_105_57 : Capacity 403 105 57 :=
  ⟨(base105_57, tail105_57),(1005993, 228432438, 68886909, 62467584192),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c404_105_57 : Capacity 404 105 57 :=
  ⟨(base105_57, tail105_57),(1008855, 229588686, 69086772, 62934708384),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c405_105_57 : Capacity 405 105 57 :=
  ⟨(base105_57, tail105_57),(1011717, 230747796, 69286635, 63404147934),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c406_105_57 : Capacity 406 105 57 :=
  ⟨(base105_57, tail105_57),(1014579, 231909768, 69486498, 63875908566),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c407_105_57 : Capacity 407 105 57 :=
  ⟨(base105_57, tail105_57),(1017441, 233074602, 69686361, 64349996004),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c408_105_57 : Capacity 408 105 57 :=
  ⟨(base105_57, tail105_57),(1020303, 234242298, 69886224, 64826415972),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c409_105_57 : Capacity 409 105 57 :=
  ⟨(base105_57, tail105_57),(1023165, 235412856, 70086087, 65305174194),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c412_105_57 : Capacity 412 105 57 :=
  ⟨(base105_57, tail105_57),(1031751, 238941702, 70685676, 66755535624),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c413_105_57 : Capacity 413 105 57 :=
  ⟨(base105_57, tail105_57),(1034613, 240123708, 70885539, 67243704102),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c414_105_57 : Capacity 414 105 57 :=
  ⟨(base105_57, tail105_57),(1037475, 241308576, 71085402, 67734239454),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c415_105_57 : Capacity 415 105 57 :=
  ⟨(base105_57, tail105_57),(1040337, 242496306, 71285265, 68227147404),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c420_105_57 : Capacity 420 105 57 :=
  ⟨(base105_57, tail105_57),(1054647, 248477886, 72284580, 70727476464),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩
def c422_105_57 : Capacity 422 105 57 :=
  ⟨(base105_57, tail105_57),(1060371, 250890552, 72684306, 71744416614),ranks105_57,
    statsWU_of_cached (by decide) start105_57 plate105_57 (by decide +kernel),by decide⟩

private def base96_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2400 4847 7340) (quad 12229 17209 22278 29736)) (n (quad 37326 45045 55143 65411) (quad 75845 88645 101650 114855))) (n (n (quad 130410 146202 162225 180579) (quad 199199 218078 239266 260746)) (n (quad 282510 306558 330921 355590) (quad 382515 409775 437360 467170)))) (n (n (n (quad 497332 527835 560529 593589) (quad 627003 662571 698516 734825)) (n (quad 773248 812056 851235 892485) (quad 934125 976140 1020180 1064612))) (n (n (quad 1109420 1156204 1203380 1250932) (quad 1300411 1350282 1400529 1452654)) (n (quad 1505171 1558064 1612786 1667900) (quad 1723390 1780660 1838322 1896360))))) (n (n (n (n (quad 1956129 2016290 2076827 2139046) (quad 2201657 2264644 2329264 2394276)) (n (quad 2459664 2526636 2594000 2661740) (quad 2731015 2800682 2870725 2942254))) (n (n (quad 3014175 3086472 3160206 3234332) (quad 3308834 3384724 3461006 3537664)) (n (quad 3615661 3694050 3772815 3852870) (quad 3933317 4014140 4096204 4178660)))) (n (n (n (quad 4261492 4345516 4429932 4514724) (quad 4600659 4686986 4773689 4861486)) (n (quad 4949675 5038240 5127850 5217852) (quad 5308230 5399604 5491370 5583512))) (n (n (quad 5676601 5770082 5863939 5958694) (quad 6053841 6149364 6245736 6342500)) (n (quad 6439640 6537580 6635912 6734620) (quad 6834079 6933930 7034157 7135086)))))) (n (n (n (n (n (quad 7236407 7338104 7440454 7543196) (quad 7646314 7750036 7854150 7958640)) (n (quad 8063685 8169122 8274935 8381254) (quad 8487965 8595052 8702596 8810532))) (n (n (quad 8918844 9027564 9136676 9246164) (quad 9356012 9466205 9576728 9687566)) (n (quad 9798705 9910131 10021830 10133789) (quad 10245995 10358435 10471097 10583969)))) (n (n (n (quad 10697039 10810296 10923729 11037327) (quad 11151080 11264978 11379011 11493170)) (n (quad 11607446 11721830 11836314 11950890) (quad 12065550 12180287 12295094 12409964))) (n (n (quad 12524891 12639869 12754892 12869955) (quad 12985053 13100181 13215335 13330511)) (n (quad 13445705 13560914 13676135 13791365) (quad 13906602 14021844 14137089 14252336))))) (quadraticTree 6 14367584 115248 0))) (quadraticTree 8 21743456 115248 0)) (quadraticTree 9 51246944 115248 0))
private def tail96_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105263 113522) (quad 122255 131478 141207 151459)) (n (quad 162250 173596 185514 198020) (quad 211130 224861 239229 254250))))) (n (n (n (n (quad 269941 286318 303397 321195) (quad 339728 359012 379064 399900)) (n (quad 421536 443989 467275 491410) (quad 516411 542294 569075 596771))) (n (n (quad 625398 654972 685510 717028) (quad 749542 783069 817625 853226)) (n (quad 889889 927630 966465 1006411) (quad 1047484 1089700 1133076 1177628)))) (n (n (n (quad 1223372 1270325 1318503 1367922) (quad 1418599 1470550 1523791 1578339)) (n (quad 1634210 1691420 1749986 1809924) (quad 1871250 1933981 1998133 2063722))) (n (n (quad 2130765 2199278 2269277 2340779) (quad 2413800 2488356 2564464 2642140)) (n (quad 2721400 2802261 2884739 2968850) (quad 3054611 3142038 3231147 3321955)))))) (n (n (n (n (n (quad 3414478 3508732 3604734 3702500) (quad 3802046 3903389 4006545 4111530)) (n (quad 4218361 4327054 4437625 4550091) (quad 4664468 4780772 4899020 5019228))) (n (n (quad 5141412 5265589 5391775 5519986) (quad 5650238 5782546 5916925 6053390)) (n (quad 6191955 6332634 6475441 6620389) (quad 6767491 6916760 7068208 7221847)))) (n (n (n (quad 7377689 7535745 7696026 7858543) (quad 8023306 8190325 8359610 8531170)) (n (quad 8705014 8881151 9059589 9240336) (quad 9423400 9608788 9796507 9986564))) (n (n (quad 10178965 10373716 10570823 10770291) (quad 10972125 11176330 11382910 11591869)) (n (quad 11803211 12016939 12233056 12451565) (quad 12672468 12895767 13121464 13349560))))) (quadraticTree 6 13580056 232897 2401))) (quadraticTree 8 33325880 386561 2401)) (quadraticTree 9 210654136 1001217 2401))
private theorem ranks96_53 : buildWUTables 96 53 = (base96_53, tail96_53) := by decide +kernel
private theorem start96_53 : tailBase 96 53 = (115248, 7760032, 6396656, 565675600) := by decide +kernel
private theorem plate96_53 : tailPlate 96 53 = (2401, 153272) := by decide +kernel
def c273_96_53 : Capacity 273 96 53 :=
  ⟨(base96_53, tail96_53),(542626, 86611273, 33679072, 16242114329),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c274_96_53 : Capacity 274 96 53 :=
  ⟨(base96_53, tail96_53),(545027, 87269147, 33832344, 16422371805),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c275_96_53 : Capacity 275 96 53 :=
  ⟨(base96_53, tail96_53),(547428, 87929422, 33985616, 16603947430),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c276_96_53 : Capacity 276 96 53 :=
  ⟨(base96_53, tail96_53),(549829, 88592098, 34138888, 16786846006),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c277_96_53 : Capacity 277 96 53 :=
  ⟨(base96_53, tail96_53),(552230, 89257175, 34292160, 16971072335),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c278_96_53 : Capacity 278 96 53 :=
  ⟨(base96_53, tail96_53),(554631, 89924653, 34445432, 17156631219),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c279_96_53 : Capacity 279 96 53 :=
  ⟨(base96_53, tail96_53),(557032, 90594532, 34598704, 17343527460),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c280_96_53 : Capacity 280 96 53 :=
  ⟨(base96_53, tail96_53),(559433, 91266812, 34751976, 17531765860),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c281_96_53 : Capacity 281 96 53 :=
  ⟨(base96_53, tail96_53),(561834, 91941493, 34905248, 17721351221),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c282_96_53 : Capacity 282 96 53 :=
  ⟨(base96_53, tail96_53),(564235, 92618575, 35058520, 17912288345),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c283_96_53 : Capacity 283 96 53 :=
  ⟨(base96_53, tail96_53),(566636, 93298058, 35211792, 18104582034),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c336_96_53 : Capacity 336 96 53 :=
  ⟨(base96_53, tail96_53),(693889, 132746488, 43335208, 30363372536),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c344_96_53 : Capacity 344 96 53 :=
  ⟨(base96_53, tail96_53),(713097, 139286812, 44561384, 32590453700),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c345_96_53 : Capacity 345 96 53 :=
  ⟨(base96_53, tail96_53),(715498, 140115157, 44714656, 32876232725),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c346_96_53 : Capacity 346 96 53 :=
  ⟨(base96_53, tail96_53),(717899, 140945903, 44867928, 33163670841),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c347_96_53 : Capacity 347 96 53 :=
  ⟨(base96_53, tail96_53),(720300, 141779050, 45021200, 33452772850),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c348_96_53 : Capacity 348 96 53 :=
  ⟨(base96_53, tail96_53),(722701, 142614598, 45174472, 33743543554),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c349_96_53 : Capacity 349 96 53 :=
  ⟨(base96_53, tail96_53),(725102, 143452547, 45327744, 34035987755),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c350_96_53 : Capacity 350 96 53 :=
  ⟨(base96_53, tail96_53),(727503, 144292897, 45481016, 34330110255),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c351_96_53 : Capacity 351 96 53 :=
  ⟨(base96_53, tail96_53),(729904, 145135648, 45634288, 34625915856),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c360_96_53 : Capacity 360 96 53 :=
  ⟨(base96_53, tail96_53),(751513, 152828452, 47013736, 37364698140),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c361_96_53 : Capacity 361 96 53 :=
  ⟨(base96_53, tail96_53),(753914, 153695213, 47167008, 37677598861),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c364_96_53 : Capacity 364 96 53 :=
  ⟨(base96_53, tail96_53),(761117, 156309902, 47626824, 38626735770),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c365_96_53 : Capacity 365 96 53 :=
  ⟨(base96_53, tail96_53),(763518, 157186267, 47780096, 38946608995),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c366_96_53 : Capacity 366 96 53 :=
  ⟨(base96_53, tail96_53),(765919, 158065033, 47933368, 39268237351),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c367_96_53 : Capacity 367 96 53 :=
  ⟨(base96_53, tail96_53),(768320, 158946200, 48086640, 39591625640),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c368_96_53 : Capacity 368 96 53 :=
  ⟨(base96_53, tail96_53),(770721, 159829768, 48239912, 39916778664),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c369_96_53 : Capacity 369 96 53 :=
  ⟨(base96_53, tail96_53),(773122, 160715737, 48393184, 40243701225),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c370_96_53 : Capacity 370 96 53 :=
  ⟨(base96_53, tail96_53),(775523, 161604107, 48546456, 40572398125),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c393_96_53 : Capacity 393 96 53 :=
  ⟨(base96_53, tail96_53),(830746, 182699293, 52071712, 48633188989),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c394_96_53 : Capacity 394 96 53 :=
  ⟨(base96_53, tail96_53),(833147, 183645287, 52224984, 49005910625),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c395_96_53 : Capacity 395 96 53 :=
  ⟨(base96_53, tail96_53),(835548, 184593682, 52378256, 49380526650),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c396_96_53 : Capacity 396 96 53 :=
  ⟨(base96_53, tail96_53),(837949, 185544478, 52531528, 49757041866),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c400_96_53 : Capacity 400 96 53 :=
  ⟨(base96_53, tail96_53),(847553, 189371672, 53144616, 51282190680),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c401_96_53 : Capacity 401 96 53 :=
  ⟨(base96_53, tail96_53),(849954, 190334473, 53297888, 51668273881),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c402_96_53 : Capacity 402 96 53 :=
  ⟨(base96_53, tail96_53),(852355, 191299675, 53451160, 52056285085),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩
def c403_96_53 : Capacity 403 96 53 :=
  ⟨(base96_53, tail96_53),(854756, 192267278, 53604432, 52446229094),ranks96_53,
    statsWU_of_cached (by decide) start96_53 plate96_53 (by decide +kernel),by decide⟩

private def base94_48 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2303 4652 7046) (quad 11739 16521 21390 28551)) (n (quad 35841 43257 52955 62819) (quad 72845 85140 97635 110325))) (n (n (quad 125268 140442 155841 173474) (quad 191366 209510 229866 250506)) (n (quad 271422 294525 317934 341640) (quad 367505 393695 420200 448833)))) (n (n (n (quad 477807 507111 538509 570261) (quad 602355 636506 671021 705887)) (n (quad 742770 780024 817635 857220) (quad 897180 937500 979748 1022372))) (n (n (quad 1065356 1110220 1155460 1201060) (quad 1248492 1296300 1344468 1394420)) (n (quad 1444748 1495436 1547860 1600660) (quad 1653820 1708668 1763892 1819476))))) (n (n (n (n (quad 1876700 1934300 1992260 2051812) (quad 2111740 2172028 2233860 2296068)) (n (quad 2358636 2422700 2487140 2551940) (quad 2618188 2684812 2751796 2820180))) (n (n (quad 2888940 2958060 3028532 3099380) (quad 3170588 3243100 3315988 3389236)) (n (quad 3463740 3538620 3613860 3690308) (quad 3767132 3844316 3922660 4001380)))) (n (n (n (quad 4080460 4160652 4241220 4322148) (quad 4404140 4486508 4569236 4652980)) (n (quad 4737100 4821580 4907028 4992852) (quad 5079036 5166140 5253620 5341460))) (n (n (quad 5430172 5519260 5608708 5698980) (quad 5789628 5880636 5972420 6064580)) (n (quad 6157100 6250348 6343972 6437956) (quad 6532620 6627660 6723060 6819092)))))) (n (n (n (n (n (quad 6915500 7012268 7109620 7207348) (quad 7305436 7404060 7503060 7602420)) (n (quad 7702268 7802492 7903076 8004100) (quad 8105500 8207260 8309412 8411940))) (n (n (quad 8514828 8618061 8721624 8825502) (quad 8929681 9034147 9138886 9243885)) (n (quad 9349131 9454611 9560313 9666225) (quad 9772335 9878632 9985105 10091743)))) (n (n (n (quad 10198536 10305474 10412547 10519746) (quad 10627062 10734486 10842010 10949626)) (n (quad 11057326 11165103 11272950 11380860) (quad 11488827 11596845 11704908 11813011))) (n (n (quad 11921149 12029317 12137511 12245727) (quad 12353961 12462210 12570471 12678741)) (n (quad 12787018 12895300 13003585 13111872) (quad 13220160 13328448 13436736 13545024))))) (quadraticTree 6 13653312 108288 0))) (quadraticTree 8 20583744 108288 0)) (quadraticTree 9 48305472 108288 0))
private def tail94_48 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97460 105260 113516) (quad 122244 131460 141180 151420)) (n (quad 162196 173524 185420 197900) (quad 210980 224676 239004 253980))))) (n (n (n (n (quad 269620 285940 302956 320684) (quad 339140 358340 378300 399036)) (n (quad 420564 442900 466060 490060) (quad 514916 540644 567260 594780))) (n (n (quad 623220 652596 682924 714220) (quad 746500 779780 814076 849404)) (n (quad 885780 923220 961740 1001356) (quad 1042084 1083940 1126940 1171100)))) (n (n (n (quad 1216436 1262964 1310700 1359660) (quad 1409860 1461316 1514044 1568060)) (n (quad 1623380 1680020 1737996 1797324) (quad 1858020 1920100 1983580 2048476))) (n (n (quad 2114804 2182580 2251820 2322540) (quad 2394756 2468484 2543740 2620540)) (n (quad 2698900 2778836 2860364 2943500) (quad 3028260 3114660 3202716 3292444)))))) (n (n (n (n (n (quad 3383860 3476980 3571820 3668396) (quad 3766724 3866820 3968700 4072380)) (n (quad 4177876 4285204 4394380 4505420) (quad 4618340 4733156 4849884 4968540))) (n (n (quad 5089140 5211699 5336232 5462754) (quad 5591279 5721821 5854394 5989011)) (n (quad 6125685 6264429 6405255 6548175) (quad 6693201 6840344 6989615 7141025)))) (n (n (n (quad 7294584 7450302 7608189 7768254) (quad 7930506 8094954 8261606 8430470)) (n (quad 8601554 8774865 8950410 9128196) (quad 9308229 9490515 9675060 9861869))) (n (n (quad 10050947 10242299 10435929 10631841) (quad 10830039 11030526 11233305 11438379)) (n (quad 11645750 11855420 12067391 12281664) (quad 12498240 12717120 12938304 13161792))))) (quadraticTree 6 13387584 228096 2304))) (quadraticTree 8 32630592 375552 2304)) (quadraticTree 9 203974464 965376 2304))
private theorem ranks94_48 : buildWUTables 94 48 = (base94_48, tail94_48) := by decide +kernel
private theorem start94_48 : tailBase 94 48 = (108288, 7137984, 5884024, 509413824) := by decide +kernel
private theorem plate94_48 : tailPlate 94 48 = (2304, 144008) := by decide +kernel
def c289_94_48 : Capacity 289 94 48 :=
  ⟨(base94_48, tail94_48),(559872, 93616320, 34109592, 18515648448),ranks94_48,
    statsWU_of_cached (by decide) start94_48 plate94_48 (by decide +kernel),by decide⟩
def c291_94_48 : Capacity 291 94 48 :=
  ⟨(base94_48, tail94_48),(564480, 94954944, 34397608, 18904519872),ranks94_48,
    statsWU_of_cached (by decide) start94_48 plate94_48 (by decide +kernel),by decide⟩
def c293_94_48 : Capacity 293 94 48 :=
  ⟨(base94_48, tail94_48),(569088, 96302784, 34685624, 19298764224),ranks94_48,
    statsWU_of_cached (by decide) start94_48 plate94_48 (by decide +kernel),by decide⟩
def c297_94_48 : Capacity 297 94 48 :=
  ⟨(base94_48, tail94_48),(578304, 99026112, 35261656, 20103519168),ranks94_48,
    statsWU_of_cached (by decide) start94_48 plate94_48 (by decide +kernel),by decide⟩
def c321_94_48 : Capacity 321 94 48 :=
  ⟨(base94_48, tail94_48),(633600, 116140224, 38717848, 25402986432),ranks94_48,
    statsWU_of_cached (by decide) start94_48 plate94_48 (by decide +kernel),by decide⟩
def c322_94_48 : Capacity 322 94 48 :=
  ⟨(base94_48, tail94_48),(635904, 116882112, 38861856, 25641874368),ranks94_48,
    statsWU_of_cached (by decide) start94_48 plate94_48 (by decide +kernel),by decide⟩
def c356_94_48 : Capacity 356 94 48 :=
  ⟨(base94_48, tail94_48),(714240, 143477184, 43758128, 34678441152),ranks94_48,
    statsWU_of_cached (by decide) start94_48 plate94_48 (by decide +kernel),by decide⟩
def c358_94_48 : Capacity 358 94 48 :=
  ⟨(base94_48, tail94_48),(718848, 145124544, 44046144, 35267373504),ranks94_48,
    statsWU_of_cached (by decide) start94_48 plate94_48 (by decide +kernel),by decide⟩
def c359_94_48 : Capacity 359 94 48 :=
  ⟨(base94_48, tail94_48),(721152, 145951680, 44190152, 35564315328),ranks94_48,
    statsWU_of_cached (by decide) start94_48 plate94_48 (by decide +kernel),by decide⟩
def c360_94_48 : Capacity 360 94 48 :=
  ⟨(base94_48, tail94_48),(723456, 146781120, 44334160, 35862913728),ranks94_48,
    statsWU_of_cached (by decide) start94_48 plate94_48 (by decide +kernel),by decide⟩
def c362_94_48 : Capacity 362 94 48 :=
  ⟨(base94_48, tail94_48),(728064, 148446912, 44622176, 36465098688),ranks94_48,
    statsWU_of_cached (by decide) start94_48 plate94_48 (by decide +kernel),by decide⟩
def c363_94_48 : Capacity 363 94 48 :=
  ⟨(base94_48, tail94_48),(730368, 149283264, 44766184, 36768694464),ranks94_48,
    statsWU_of_cached (by decide) start94_48 plate94_48 (by decide +kernel),by decide⟩
def c409_94_48 : Capacity 409 94 48 :=
  ⟨(base94_48, tail94_48),(836352, 190246080, 51390552, 52619502528),ranks94_48,
    statsWU_of_cached (by decide) start94_48 plate94_48 (by decide +kernel),by decide⟩
def c411_94_48 : Capacity 411 94 48 :=
  ⟨(base94_48, tail94_48),(840960, 192137664, 51678568, 53395998912),ranks94_48,
    statsWU_of_cached (by decide) start94_48 plate94_48 (by decide +kernel),by decide⟩
def c413_94_48 : Capacity 413 94 48 :=
  ⟨(base94_48, tail94_48),(845568, 194038464, 51966584, 54180080064),ranks94_48,
    statsWU_of_cached (by decide) start94_48 plate94_48 (by decide +kernel),by decide⟩
def c417_94_48 : Capacity 417 94 48 :=
  ⟨(base94_48, tail94_48),(854784, 197867712, 52542616, 55771144128),ranks94_48,
    statsWU_of_cached (by decide) start94_48 plate94_48 (by decide +kernel),by decide⟩
private def base181_91 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 8371 16831 25380) (quad 42296 59387 76653 102279)) (n (quad 128163 154305 188797 223627) (quad 258795 302300 346220 390555))) (n (n (quad 443211 496356 549990 611926) (quad 674422 737478 808814 880778)) (n (quad 953370 1034217 1115757 1197990) (quad 1288450 1379665 1471635 1571801)))) (n (n (n (quad 1672781 1774575 1884531 1995357) (quad 2107053 2226874 2347618 2469285)) (n (quad 2599037 2729762 2861460 3001200) (quad 3141960 3283740 3433516 3584356))) (n (n (quad 3736260 3896111 4057067 4219128) (quad 4389084 4560183 4732425 4912507)) (n (quad 5093767 5276205 5466425 5657855) (quad 5850495 6050856 6252456 6455295))))) (n (n (n (n (quad 6665791 6877552 7090578 7311194) (quad 7533098 7756290 7987002 8219022)) (n (quad 8452350 8693125 8935225 9178650) (quad 9429446 9681581 9935055 10195821))) (n (n (quad 10457937 10721403 10992079 11264113) (quad 11537505 11818022 12099902 12383145)) (n (quad 12673425 12965070 13258080 13558036) (quad 13859357 14162043 14471584 14782489)))) (n (n (n (quad 15094760 15413794 15734192 16055956) (quad 16384392 16714191 17045357 17383103)) (n (quad 17722212 18062688 18409653 18757980) (quad 19107675 19463767 19821221 20180043))) (n (n (quad 20545171 20911660 21279518 21653590) (quad 22029023 22405825 22788750 23173035)) (n (quad 23558690 23950376 24343422 24737838) (quad 25138194 25539909 25942995 26351929)))))) (n (n (n (n (n (quad 26762222 27173886 27591307 28010086) (quad 28430237 28856053 29283227 29711773)) (n (quad 30145893 30581370 31018220 31460552) (quad 31904241 32349303 32799756 33251565))) (n (n (quad 33704748 34163230 34623068 35084280) (quad 35550700 36018475 36487625 36961891)) (n (quad 37437512 37914508 38396529 38879904) (quad 39364655 39854339 40345377 40837791)))) (n (n (n (quad 41335047 41833656 42333642 42838378) (quad 43344467 43851933 44364058 44877535)) (n (quad 45392390 45911812 46432586 46954738) (quad 47481366 48009345 48538703 49072445))) (n (n (quad 49607538 50144010 50684775 51226890) (quad 51770385 52318081 52867127 53417553)) (n (quad 53972089 54527974 55085240 55646524) (quad 56209157 56773171 57341112 57910401))))) (n (n (n (n (quad 58481072 59055578 59631432 60208668) (quad 60789648 61371975 61955685 62543047)) (n (quad 63131756 63721848 64315501 64910500) (quad 65506883 66106735 66707933 67310515))) (n (n (quad 67916475 68523780 69132470 69744446) (quad 70357767 70972473 71590374 72209619)) (n (quad 72830250 73453984 74079062 74705526) (quad 75335002 75965821 76598027 77233153)))) (n (n (n (quad 77869622 78507478 79148163 79790190) (quad 80433605 81079757 81727251 82376133)) (n (quad 83027661 83680530 84334788 84991600) (quad 85649753 86309295 86971300 87634645))) (n (n (quad 88299380 88966486 89634932 90304768) (quad 90976884 91650339 92325185 93002219)) (n (quad 93680592 94360356 95042217 95725416) (quad 96410007 97096603 97784537 98473863))))))) (n (n (n (n (n (n (quad 99165103 99857680 100551650 101247442) (quad 101944571 102643093 103343346 104044935)) (n (quad 104747918 105452540 106158498 106865850) (quad 107574750 108284985 108996615 109709701))) (n (n (quad 110424122 111139938 111857119 112575635) (quad 113295456 114016553 114738897 115462459)) (n (quad 116187211 116913125 117640173 118368328) (quad 119097563 119827851 120559166 121291482)))) (n (n (n (quad 122024773 122759014 123494180 124230246) (quad 124967188 125704982 126443604 127183031)) (n (quad 127923240 128664208 129405913 130148333) (quad 130891446 131635231 132379667 133124733))) (n (n (quad 133870409 134616675 135363511 136110898) (quad 136858817 137607249 138356176 139105580)) (n (quad 139855443 140605748 141356478 142107616) (quad 142859146 143611052 144363318 145115929))))) (n (n (n (n (quad 145868870 146622126 147375683 148129527) (quad 148883644 149638021 150392645 151147503)) (n (quad 151902583 152657873 153413361 154169036) (quad 154924887 155680903 156437074 157193390))) (n (n (quad 157949841 158706418 159463112 160219914) (quad 160976816 161733810 162490888 163248043)) (n (quad 164005268 164762556 165519901 166277297) (quad 167034738 167792219 168549735 169307281)))) (n (n (n (quad 170064853 170822447 171580059 172337686) (quad 173095325 173852973 174610628 175368288)) (n (quad 176125951 176883616 177641282 178398948) (quad 179156614 179914280 180671946 181429612))) (quadraticTree 4 182187278 757666 0)))) (quadraticTree 7 194309934 757666 0))) (quadraticTree 9 291291182 757666 0))
private def tail181_91 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305371 323610) (quad 342654 362526 383250 404850)) (n (quad 427350 450775 475150 500500) (quad 526851 554229 582660 612171))) (n (n (quad 642789 674541 707455 741559) (quad 776881 813450 851295 890445)) (n (quad 930930 972780 1016025 1060696) (quad 1106823 1154437 1203568 1254247)))) (n (n (n (quad 1306504 1360370 1415875 1473050) (quad 1531925 1592531 1654898 1719057)) (n (quad 1785038 1852872 1922589 1994220) (quad 2067795 2143345 2220900 2300491))) (n (n (quad 2382148 2465902 2551783 2639822) (quad 2730049 2822495 2917190 3014165)) (n (quad 3113450 3215076 3319073 3425472) (quad 3534303 3645597 3759384 3875695)))))) (n (n (n (n (n (quad 3994560 4116010 4240075 4366786) (quad 4496173 4628267 4763098 4900697)) (n (quad 5041094 5184320 5330405 5479380) (quad 5631275 5786121 5943948 6104787))) (n (n (quad 6268668 6435622 6605679 6778870) (quad 6955225 7134775 7317550 7503581)) (n (quad 7692898 7885532 8081513 8280872) (quad 8483639 8689845 8899520 9112695)))) (n (n (n (quad 9329400 9549666 9773523 10001002) (quad 10232133 10466947 10705474 10947745)) (n (quad 11193790 11443640 11697325 11954876) (quad 12216323 12481697 12751028 13024347))) (n (n (quad 13301684 13583070 13868535 14158110) (quad 14451825 14749711 15051798 15358117)) (n (quad 15668698 15983572 16302769 16626320) (quad 16954255 17286605 17623400 17964671))))) (n (n (n (n (quad 18310448 18660762 19015643 19375122) (quad 19739229 20107995 20481450 20859625)) (n (quad 21242550 21630256 22022773 22420132) (quad 22822363 23229497 23641564 24058595))) (n (n (quad 24480620 24907670 25339775 25776966) (quad 26219273 26666727 27119358 27577197)) (n (quad 28040274 28508620 28982265 29461240) (quad 29945575 30435301 30930448 31431047)))) (n (n (n (quad 31937128 32448722 32965859 33488570) (quad 34016885 34550835 35090450 35635761)) (n (quad 36186798 36743592 37306173 37874572) (quad 38448819 39028945 39614980 40206955))) (n (n (quad 40804900 41408846 42018823 42634862) (quad 43256993 43885247 44519654 45160245)) (n (quad 45807050 46460100 47119425 47785056) (quad 48457023 49135357 49820088 50511247))))))) (n (n (n (n (n (n (quad 51208864 51912970 52623595 53340770) (quad 54064525 54794891 55531898 56275577)) (n (quad 57025958 57783072 58546949 59317620) (quad 60095115 60879465 61670700 62468851))) (n (n (quad 63273948 64086022 64905103 65731221) (quad 66564406 67404687 68252093 69106653)) (n (quad 69968395 70837347 71713537 72596992) (quad 73487739 74385805 75291216 76203998)))) (n (n (n (quad 77124177 78051778 78986826 79929346) (quad 80879362 81836898 82801978 83774625)) (n (quad 84754862 85742712 86738197 87741339) (quad 88752160 89770681 90796923 91830907))) (n (n (quad 92872653 93922181 94979511 96044662) (quad 97117653 98198503 99287230 100383852)) (n (quad 101488387 102600852 103721264 104849640) (quad 105985996 107130348 108282712 109443103))))) (n (n (n (n (quad 110611536 111788026 112972587 114165233) (quad 115365978 116574835 117791817 119016937)) (n (quad 120250207 121491639 122741245 123999036) (quad 125265023 126539217 127821628 129112266))) (n (n (quad 130411141 131718262 133033638 134357278) (quad 135689190 137029382 138377862 139734637)) (n (quad 141099714 142473100 143854801 145244823) (quad 146643172 148049853 149464871 150888231)))) (n (n (n (quad 152319937 153759993 155208403 156665170) (quad 158130297 159603787 161085642 162575864)) (n (quad 164074455 165581416 167096748 168620452) (quad 170152528 171692976 173241796 174798988))) (quadraticTree 4 176364552 1573936 8372)))) (quadraticTree 7 202552168 1707888 8372))) (quadraticTree 9 489209448 2779504 8372))
private theorem ranks181_91 : buildWUTables 181 91 = (base181_91, tail181_91) := by decide +kernel
private theorem start181_91 : tailBase 181 91 = (757666, 96633810, 79617720, 13325419380) := by decide +kernel
private theorem plate181_91 : tailPlate 181 91 = (8372, 1008826) := by decide +kernel
def c556_181_91 : Capacity 556 181 91 :=
  ⟨(base181_91, tail181_91),(3905538, 1256624642, 458936296, 477867907972),ranks181_91,
    statsWU_of_cached (by decide) start181_91 plate181_91 (by decide +kernel),by decide⟩

end
end Koala7049
