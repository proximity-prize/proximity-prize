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

private def base127_63 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4159 8380 12663) (quad 21101 29660 38340 51168)) (n (quad 64173 77355 94675 112225) (quad 130005 151910 174095 196560))) (n (n (quad 223134 250035 277263 308581) (quad 340270 372330 408458 444998)) (n (quad 481950 522945 564390 606285) (quad 652195 698590 745470 796334)))) (n (n (n (quad 847715 899613 955461 1011855) (quad 1068795 1129648 1191073 1253070)) (n (quad 1318940 1385405 1452465 1523355) (quad 1594860 1666980 1742884 1819420))) (n (n (quad 1896588 1977491 2059040 2141235) (quad 2227113 2313648 2400840 2491660)) (n (quad 2583145 2675295 2771015 2867405) (quad 2964465 3065034 3166275 3268188))))) (n (n (n (n (quad 3373546 3479576 3586278 3696361) (quad 3807115 3918542 4033285 4148699)) (n (quad 4264786 4384125 4504134 4624817) (quad 4748687 4873227 4998441 5126778))) (n (n (quad 5255784 5385465 5518204 5651612) (quad 5785695 5922772 6060517 6198938)) (n (quad 6340288 6482306 6625000 6770559) (quad 6916785 7063688 7213391 7363761)))) (n (n (n (quad 7514808 7668591 7823040 7978167) (quad 8135965 8294429 8453571 8615320)) (n (quad 8777734 8940827 9106462 9272762) (quad 9439741 9609198 9779319 9950120))) (n (n (quad 10123334 10297212 10471770 10648677) (quad 10826247 11004498 11185033 11366231)) (n (quad 11548110 11732209 11916970 12102413) (quad 12290011 12478271 12667213 12858246)))))) (n (n (n (n (n (quad 13049940 13242317 13436720 13631784) (quad 13827531 14025240 14223609 14422662)) (n (quad 14623612 14825222 15027516 15231643) (quad 15436429 15641900 15849139 16057037))) (n (n (quad 16265620 16475907 16686852 16898483) (quad 17111753 17325681 17540295 17756484)) (n (quad 17973330 18190863 18409906 18629606) (quad 18849993 19071826 19294315 19517492)))) (n (n (n (quad 19742050 19967264 20193166 20420385) (quad 20648259 20876822 21106637 21337107)) (n (quad 21568266 21800613 22033614 22267305) (quad 22502119 22737587 22973745 23210962))) (n (n (quad 23448832 23687393 23926948 24167156) (quad 24408055 24649884 24892365 25135538)) (n (quad 25379576 25624266 25869648 26115831) (quad 26362665 26610192 26858455 27107369))))) (n (n (n (n (quad 27356976 27607255 27858185 28109745) (quad 28361915 28614675 28868005 29121886)) (n (quad 29376299 29631225 29886646 30142544) (quad 30398901 30655700 30912924 31170556))) (n (n (quad 31428580 31686980 31945740 32204845) (quad 32464280 32724030 32984081 33244419)) (n (quad 33505030 33765901 34027019 34288371) (quad 34549945 34811729 35073711 35335880)))) (n (n (n (quad 35598225 35860735 36123400 36386210) (quad 36649155 36912226 37175414 37438710)) (n (quad 37702106 37965594 38229166 38492815) (quad 38756534 39020316 39284155 39548045))) (n (n (quad 39811980 40075955 40339965 40604005) (quad 40868071 41132159 41396265 41660386)) (n (quad 41924519 42188661 42452810 42716964) (quad 42981121 43245280 43509440 43773600))))))) (quadraticTree 8 44037760 264160 0)) (quadraticTree 9 111662720 264160 0))
private def tail127_63 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287913 305368 323602) (quad 342637 362494 383195 404761)) (n (quad 427214 450575 474866 500108) (quad 526323 553532 581757 611019))) (n (n (quad 641340 672741 705244 738870) (quad 773641 809578 846703 885037)) (n (quad 924602 965419 1007510 1050896) (quad 1095599 1141640 1189041 1237823)))) (n (n (n (quad 1288008 1339617 1392672 1447194) (quad 1503205 1560726 1619779 1680385)) (n (quad 1742566 1806343 1871738 1938772) (quad 2007467 2077844 2149925 2223731))) (n (n (quad 2299284 2376605 2455716 2536638) (quad 2619393 2704002 2790487 2878869)) (n (quad 2969170 3061411 3155614 3251800) (quad 3349991 3450208 3552473 3656807)))))) (n (n (n (n (n (quad 3763232 3871769 3982440 4095266) (quad 4210269 4327470 4446891 4568553)) (n (quad 4692478 4818687 4947202 5078044) (quad 5211235 5346796 5484749 5625115))) (n (n (quad 5767916 5913173 6060908 6211142) (quad 6363897 6519194 6677055 6837501)) (n (quad 7000554 7166235 7334566 7505568) (quad 7679263 7855672 8034817 8216719)))) (n (n (n (quad 8401400 8588881 8779184 8972330) (quad 9168341 9367238 9569043 9773777)) (n (quad 9981462 10192119 10405770 10622436) (quad 10842139 11064900 11290741 11519683))) (n (n (quad 11751748 11986957 12225332 12466894) (quad 12711665 12959666 13210919 13465445)) (n (quad 13723266 13984403 14248878 14516712) (quad 14787927 15062544 15340585 15622071))))) (n (n (n (n (quad 15907024 16195465 16487415 16782895) (quad 17081925 17384525 17690715 18000514)) (n (quad 18313941 18631015 18951754 19276176) (quad 19604299 19936140 20271716 20611044))) (n (n (quad 20954140 21301020 21651700 22006195) (quad 22364520 22726690 23092719 23462621)) (n (quad 23836410 24214099 24595701 24981229) (quad 25370695 25764111 26161489 26562840)))) (n (n (n (quad 26968175 27377505 27790840 28208190) (quad 28629565 29054974 29484426 29917930)) (n (quad 30355494 30797126 31242834 31692625) (quad 32146506 32604484 33066565 33532755))) (n (n (quad 34003060 34477485 34956035 35438715) (quad 35925529 36416481 36911575 37410814)) (n (quad 37914201 38421739 38933430 39449276) (quad 39969279 40493440 41021760 41554240))))))) (quadraticTree 8 42090880 540800 4160)) (quadraticTree 9 316318080 1605760 4160))
private theorem ranks127_63 : buildWUTables 127 63 = (base127_63, tail127_63) := by decide +kernel
private theorem start127_63 : tailBase 127 63 = (264160, 23587200, 19437600, 2278567200) := by decide +kernel
private theorem plate127_63 : tailPlate 127 63 = (4160, 351520) := by decide +kernel
def c318_127_63 : Capacity 318 127 63 :=
  ⟨(base127_63, tail127_63),(1062880, 201302400, 86929440, 44273800480),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c319_127_63 : Capacity 319 127 63 :=
  ⟨(base127_63, tail127_63),(1067040, 202629440, 87280960, 44697126240),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c322_127_63 : Capacity 322 127 63 :=
  ⟨(base127_63, tail127_63),(1079520, 206635520, 88335520, 45983086240),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c323_127_63 : Capacity 323 127 63 :=
  ⟨(base127_63, tail127_63),(1083680, 207979200, 88687040, 46417094880),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c325_127_63 : Capacity 325 127 63 :=
  ⟨(base127_63, tail127_63),(1092000, 210679040, 89390080, 47293195040),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c327_127_63 : Capacity 327 127 63 :=
  ⟨(base127_63, tail127_63),(1100320, 213395520, 90093120, 48180127840),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c328_127_63 : Capacity 328 127 63 :=
  ⟨(base127_63, tail127_63),(1104480, 214760000, 90444640, 48627677280),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c329_127_63 : Capacity 329 127 63 :=
  ⟨(base127_63, tail127_63),(1108640, 216128640, 90796160, 49077959840),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c330_127_63 : Capacity 330 127 63 :=
  ⟨(base127_63, tail127_63),(1112800, 217501440, 91147680, 49530983840),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c331_127_63 : Capacity 331 127 63 :=
  ⟨(base127_63, tail127_63),(1116960, 218878400, 91499200, 49986757600),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c332_127_63 : Capacity 332 127 63 :=
  ⟨(base127_63, tail127_63),(1121120, 220259520, 91850720, 50445289440),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c333_127_63 : Capacity 333 127 63 :=
  ⟨(base127_63, tail127_63),(1125280, 221644800, 92202240, 50906587680),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c334_127_63 : Capacity 334 127 63 :=
  ⟨(base127_63, tail127_63),(1129440, 223034240, 92553760, 51370660640),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c335_127_63 : Capacity 335 127 63 :=
  ⟨(base127_63, tail127_63),(1133600, 224427840, 92905280, 51837516640),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c337_127_63 : Capacity 337 127 63 :=
  ⟨(base127_63, tail127_63),(1141920, 227227520, 93608320, 52779611040),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c340_127_63 : Capacity 340 127 63 :=
  ⟨(base127_63, tail127_63),(1154400, 231458240, 94662880, 54213833440),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c345_127_63 : Capacity 345 127 63 :=
  ⟨(base127_63, tail127_63),(1175200, 238592640, 96420480, 56660974240),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c346_127_63 : Capacity 346 127 63 :=
  ⟨(base127_63, tail127_63),(1179360, 240032000, 96772000, 57158992800),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c347_127_63 : Capacity 347 127 63 :=
  ⟨(base127_63, tail127_63),(1183520, 241475520, 97123520, 57659894240),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c348_127_63 : Capacity 348 127 63 :=
  ⟨(base127_63, tail127_63),(1187680, 242923200, 97475040, 58163686880),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c349_127_63 : Capacity 349 127 63 :=
  ⟨(base127_63, tail127_63),(1191840, 244375040, 97826560, 58670379040),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c352_127_63 : Capacity 352 127 63 :=
  ⟨(base127_63, tail127_63),(1204320, 248755520, 98881120, 60207935840),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c353_127_63 : Capacity 353 127 63 :=
  ⟨(base127_63, tail127_63),(1208480, 250224000, 99232640, 60726309280),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c354_127_63 : Capacity 354 127 63 :=
  ⟨(base127_63, tail127_63),(1212640, 251696640, 99584160, 61247623840),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c355_127_63 : Capacity 355 127 63 :=
  ⟨(base127_63, tail127_63),(1216800, 253173440, 99935680, 61771887840),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c358_127_63 : Capacity 358 127 63 :=
  ⟨(base127_63, tail127_63),(1229280, 257628800, 100990240, 63362459680),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c360_127_63 : Capacity 360 127 63 :=
  ⟨(base127_63, tail127_63),(1237600, 260619840, 101693280, 64437740640),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c361_127_63 : Capacity 361 127 63 :=
  ⟨(base127_63, tail127_63),(1241760, 262121600, 102044800, 64979876000),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c364_127_63 : Capacity 364 127 63 :=
  ⟨(base127_63, tail127_63),(1254240, 266651840, 103099360, 66624361440),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c365_127_63 : Capacity 365 127 63 :=
  ⟨(base127_63, tail127_63),(1258400, 268170240, 103450880, 67178577440),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c367_127_63 : Capacity 367 127 63 :=
  ⟨(base127_63, tail127_63),(1266720, 271219520, 104153920, 68296140640),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c369_127_63 : Capacity 369 127 63 :=
  ⟨(base127_63, tail127_63),(1275040, 274285440, 104856960, 69425934240),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c370_127_63 : Capacity 370 127 63 :=
  ⟨(base127_63, tail127_63),(1279200, 275824640, 105208480, 69995438240),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c377_127_63 : Capacity 377 127 63 :=
  ⟨(base127_63, tail127_63),(1308320, 286715520, 107669120, 74068743840),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c378_127_63 : Capacity 378 127 63 :=
  ⟨(base127_63, tail127_63),(1312480, 288288000, 108020640, 74663141280),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c383_127_63 : Capacity 383 127 63 :=
  ⟨(base127_63, tail127_63),(1333280, 296212800, 109778240, 77682531680),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c384_127_63 : Capacity 384 127 63 :=
  ⟨(base127_63, tail127_63),(1337440, 297810240, 110129760, 78295948640),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c387_127_63 : Capacity 387 127 63 :=
  ⟨(base127_63, tail127_63),(1349920, 302627520, 111184320, 80155427040),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c389_127_63 : Capacity 389 127 63 :=
  ⟨(base127_63, tail127_63),(1358240, 305859840, 111887360, 81411185440),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c390_127_63 : Capacity 390 127 63 :=
  ⟨(base127_63, tail127_63),(1362400, 307482240, 112238880, 82043921440),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c391_127_63 : Capacity 391 127 63 :=
  ⟨(base127_63, tail127_63),(1366560, 309108800, 112590400, 82679906400),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c392_127_63 : Capacity 392 127 63 :=
  ⟨(base127_63, tail127_63),(1370720, 310739520, 112941920, 83319148640),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c393_127_63 : Capacity 393 127 63 :=
  ⟨(base127_63, tail127_63),(1374880, 312374400, 113293440, 83961656480),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c399_127_63 : Capacity 399 127 63 :=
  ⟨(base127_63, tail127_63),(1399840, 322271040, 115402560, 87885747040),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c404_127_63 : Capacity 404 127 63 :=
  ⟨(base127_63, tail127_63),(1420640, 330632640, 117160160, 91247151840),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c405_127_63 : Capacity 405 127 63 :=
  ⟨(base127_63, tail127_63),(1424800, 332317440, 117511680, 91929495840),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c406_127_63 : Capacity 406 127 63 :=
  ⟨(base127_63, tail127_63),(1428960, 334006400, 117863200, 92615213600),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c408_127_63 : Capacity 408 127 63 :=
  ⟨(base127_63, tail127_63),(1437280, 337396800, 118566240, 93996803680),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c412_127_63 : Capacity 412 127 63 :=
  ⟨(base127_63, tail127_63),(1453920, 344227520, 119972320, 96800835040),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c413_127_63 : Capacity 413 127 63 :=
  ⟨(base127_63, tail127_63),(1458080, 345945600, 120323840, 97510402080),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c419_127_63 : Capacity 419 127 63 :=
  ⟨(base127_63, tail127_63),(1483040, 356341440, 122432960, 101840342240),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c420_127_63 : Capacity 420 127 63 :=
  ⟨(base127_63, tail127_63),(1487200, 358088640, 122784480, 102574166240),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c423_127_63 : Capacity 423 127 63 :=
  ⟨(base127_63, tail127_63),(1499680, 363355200, 123839040, 104796662880),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c424_127_63 : Capacity 424 127 63 :=
  ⟨(base127_63, tail127_63),(1503840, 365119040, 124190560, 105544531040),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c427_127_63 : Capacity 427 127 63 :=
  ⟨(base127_63, tail127_63),(1516320, 370435520, 125245120, 107809359840),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c428_127_63 : Capacity 428 127 63 :=
  ⟨(base127_63, tail127_63),(1520480, 372216000, 125596640, 108571405280),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c430_127_63 : Capacity 430 127 63 :=
  ⟨(base127_63, tail127_63),(1528800, 375789440, 126299680, 110106199840),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c431_127_63 : Capacity 431 127 63 :=
  ⟨(base127_63, tail127_63),(1532960, 377582400, 126651200, 110878965600),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c432_127_63 : Capacity 432 127 63 :=
  ⟨(base127_63, tail127_63),(1537120, 379379520, 127002720, 111655321440),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c433_127_63 : Capacity 433 127 63 :=
  ⟨(base127_63, tail127_63),(1541280, 381180800, 127354240, 112435275680),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c434_127_63 : Capacity 434 127 63 :=
  ⟨(base127_63, tail127_63),(1545440, 382986240, 127705760, 113218836640),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c435_127_63 : Capacity 435 127 63 :=
  ⟨(base127_63, tail127_63),(1549600, 384795840, 128057280, 114006012640),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c436_127_63 : Capacity 436 127 63 :=
  ⟨(base127_63, tail127_63),(1553760, 386609600, 128408800, 114796812000),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c437_127_63 : Capacity 437 127 63 :=
  ⟨(base127_63, tail127_63),(1557920, 388427520, 128760320, 115591243040),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c438_127_63 : Capacity 438 127 63 :=
  ⟨(base127_63, tail127_63),(1562080, 390249600, 129111840, 116389314080),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c439_127_63 : Capacity 439 127 63 :=
  ⟨(base127_63, tail127_63),(1566240, 392075840, 129463360, 117191033440),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c440_127_63 : Capacity 440 127 63 :=
  ⟨(base127_63, tail127_63),(1570400, 393906240, 129814880, 117996409440),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c441_127_63 : Capacity 441 127 63 :=
  ⟨(base127_63, tail127_63),(1574560, 395740800, 130166400, 118805450400),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
def c442_127_63 : Capacity 442 127 63 :=
  ⟨(base127_63, tail127_63),(1578720, 397579520, 130517920, 119618164640),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩

def c418_127_63 : Capacity 418 127 63 :=
  ⟨(base127_63, tail127_63),(1478880, 354598400, 122081440, 101110008480),ranks127_63,
    statsWU_of_cached (by decide) start127_63 plate127_63 (by decide +kernel),by decide⟩
private def base123_62 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3905 7870 11895) (quad 19821 27864 36024 48078)) (n (quad 60303 72699 88979 105481) (quad 122205 142800 163665 184800))) (n (n (quad 209790 235095 260715 290171) (quad 319984 350154 384138 418518)) (n (quad 453294 491859 530856 570285) (quad 613475 657130 701250 749100)))) (n (n (n (quad 797445 846285 898821 951879) (quad 1005459 1062698 1120483 1178814)) (n (quad 1240764 1303281 1366365 1433025) (quad 1500270 1568100 1639460 1711420))) (n (n (quad 1783980 1860021 1936674 2013939) (quad 2094633 2175948 2257884 2343194)) (n (quad 2429131 2515695 2605575 2696085) (quad 2787225 2881620 2976645 3072301))))) (n (n (n (n (quad 3171149 3270627 3370736 3473975) (quad 3577843 3682343 3789910 3898106)) (n (quad 4006934 4118767 4231228 4344322) (quad 4460358 4577022 4694319 4814496))) (n (n (quad 4935300 5056738 5180993 5305875) (quad 5431391 5559662 5688559 5818091)) (n (quad 5950315 6083165 6216650 6352765) (quad 6489505 6626881 6766824 6907392)))) (n (n (n (quad 7048596 7192305 7336638 7481608) (quad 7629020 7777056 7925729 8076782)) (n (quad 8228458 8380772 8535403 8690657) (quad 8846549 9004696 9163465 9322873))) (n (n (quad 9484473 9646695 9809556 9974547) (quad 10140159 10306411 10474730 10643670)) (n (quad 10813250 10984835 11157040 11329886) (quad 11504674 11680082 11856131 12034060)))))) (n (n (n (n (n (quad 12212608 12391798 12572805 12754431) (quad 12936699 13120722 13305363 13490647)) (n (quad 13677623 13865217 14053454 14243321) (quad 14433805 14624933 14817628 15010940))) (n (n (quad 15204896 15400357 15596434 15793156) (quad 15991320 16190100 16389525 16590330)) (n (quad 16791750 16993816 17197199 17401197) (quad 17605841 17811740 18018253 18225413)))) (n (n (n (quad 18433765 18642731 18852344 19063087) (quad 19274443 19486447 19699518 19913202)) (n (quad 20127534 20342871 20558820 20775418) (quad 20992958 21211110 21429911 21649592))) (n (n (quad 21869884 22090826 22312585 22534955) (quad 22757975 22981750 23206135 23431171)) (n (quad 23656899 23883237 24110226 24337845) (quad 24566074 24794893 25024282 25254222))))) (n (n (n (n (quad 25484694 25715679 25947159 26179116) (quad 26411532 26644390 26877673 27111364)) (n (quad 27345447 27579906 27814725 28049889) (quad 28285383 28521192 28757302 28993699))) (n (n (quad 29230369 29467299 29704476 29941887) (quad 30179520 30417363 30655404 30893632)) (n (quad 31132036 31370605 31609329 31848198) (quad 32087202 32326332 32565579 32804934)))) (n (n (n (quad 33044389 33283936 33523567 33763275) (quad 34003053 34242894 34482792 34722741)) (n (quad 34962735 35202769 35442838 35682937) (quad 35923062 36163209 36403374 36643554))) (n (n (quad 36883746 37123947 37364155 37604368) (quad 37844584 38084802 38325021 38565240)) (n (quad 38805459 39045678 39285897 39526116) (quad 39766335 40006554 40246773 40486992))))))) (quadraticTree 8 40727211 240219 0)) (quadraticTree 9 102223275 240219 0))
private def tail123_62 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255254))))) (n (n (n (n (quad 271213 287906 305354 323578) (quad 342599 362437 383114 404650)) (n (quad 427066 450383 474622 499803) (quad 525948 553077 581211 610371))) (n (n (quad 640578 671852 704215 737687) (quad 772289 808042 844967 883084)) (n (quad 922415 962980 1004800 1047896) (quad 1092289 1137999 1185048 1233456)))) (n (n (n (quad 1283244 1334433 1387044 1441097) (quad 1496614 1553615 1612121 1672153)) (n (quad 1733732 1796878 1861613 1927957) (quad 1995931 2065556 2136853 2209842))) (n (n (quad 2284545 2360982 2439174 2519142) (quad 2600907 2684489 2769910 2857190)) (n (quad 2946350 3037411 3130394 3225319) (quad 3322208 3421081 3521959 3624863)))))) (n (n (n (n (n (quad 3729814 3836832 3945939 4057155) (quad 4170501 4285998 4403667 4523528)) (n (quad 4645603 4769912 4896476 5025316) (quad 5156453 5289907 5425700 5563852))) (n (n (quad 5704384 5847317 5992672 6140469) (quad 6290730 6443475 6598725 6756501)) (n (quad 6916824 7079714 7245193 7413281) (quad 7583999 7757368 7933409 8112142)))) (n (n (n (quad 8293589 8477770 8664706 8854418) (quad 9046927 9242253 9440418 9641442)) (n (quad 9845346 10052151 10261878 10474547) (quad 10690180 10908797 11130419 11355067))) (n (n (quad 11582762 11813524 12047375 12284335) (quad 12524425 12767666 13014079 13263684)) (n (quad 13516503 13772556 14031864 14294448) (quad 14560328 14829524 15102056 15377943))))) (n (n (n (n (quad 15657204 15939858 16225923 16515417) (quad 16808358 17104763 17404649 17708033)) (n (quad 18014931 18325359 18639333 18956868) (quad 19277979 19602681 19930988 20262914))) (n (n (quad 20598473 20937678 21280542 21627078) (quad 21977298 22331214 22688838 23050181)) (n (quad 23415254 23784068 24156633 24532959) (quad 24913056 25296933 25684599 26076063)))) (n (n (n (quad 26471333 26870417 27273323 27680058) (quad 28090629 28505043 28923306 29345424)) (n (quad 29771403 30201248 30634964 31072556) (quad 31514028 31959384 32408628 32861763))) (n (n (quad 33318792 33779718 34244543 34713269) (quad 35185898 35662431 36142869 36627213)) (n (quad 37115463 37607619 38103681 38603649) (quad 39107523 39615303 40126989 40642581))))))) (quadraticTree 8 41162079 523404 3906)) (quadraticTree 9 302645343 1523340 3906))
private theorem ranks123_62 : buildWUTables 123 62 = (base123_62, tail123_62) := by decide +kernel
private theorem start123_62 : tailBase 123 62 = (240219, 20768853, 17115441, 1942781253) := by decide +kernel
private theorem plate123_62 : tailPlate 123 62 = (3906, 319641) := by decide +kernel
def c315_123_62 : Capacity 315 123 62 :=
  ⟨(base123_62, tail123_62),(994077, 185863755, 78806154, 40438540023),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c320_123_62 : Capacity 320 123 62 :=
  ⟨(base123_62, tail123_62),(1013607, 192074295, 80404359, 42413530803),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c322_123_62 : Capacity 322 123 62 :=
  ⟨(base123_62, tail123_62),(1021419, 194585853, 81043641, 43220998653),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c323_123_62 : Capacity 323 123 62 :=
  ⟨(base123_62, tail123_62),(1025325, 195847491, 81363282, 43628507727),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c324_123_62 : Capacity 324 123 62 :=
  ⟨(base123_62, tail123_62),(1029231, 197113035, 81682923, 44038543983),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c327_123_62 : Capacity 327 123 62 :=
  ⟨(base123_62, tail123_62),(1040949, 200933103, 82641846, 45283893963),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c329_123_62 : Capacity 329 123 62 :=
  ⟨(base123_62, tail123_62),(1048761, 203499345, 83281128, 46126906413),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c336_123_62 : Capacity 336 123 62 :=
  ⟨(base123_62, tail123_62),(1076103, 212604231, 85518615, 49158942819),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c338_123_62 : Capacity 338 123 62 :=
  ⟨(base123_62, tail123_62),(1083915, 215240781, 86157897, 50048780397),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c339_123_62 : Capacity 339 123 62 :=
  ⟨(base123_62, tail123_62),(1087821, 216564915, 86477538, 50497661823),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c340_123_62 : Capacity 340 123 62 :=
  ⟨(base123_62, tail123_62),(1091727, 217892955, 86797179, 50949195423),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c345_123_62 : Capacity 345 123 62 :=
  ⟨(base123_62, tail123_62),(1111257, 224591745, 88395384, 53246919453),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c346_123_62 : Capacity 346 123 62 :=
  ⟨(base123_62, tail123_62),(1115163, 225943221, 88715025, 53714530149),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c347_123_62 : Capacity 347 123 62 :=
  ⟨(base123_62, tail123_62),(1119069, 227298603, 89034666, 54184847703),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c350_123_62 : Capacity 350 123 62 :=
  ⟨(base123_62, tail123_62),(1130787, 231388185, 89993589, 55612119633),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c352_123_62 : Capacity 352 123 62 :=
  ⟨(base123_62, tail123_62),(1138599, 234134103, 90632871, 56577311763),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c359_123_62 : Capacity 359 123 62 :=
  ⟨(base123_62, tail123_62),(1165941, 243867855, 92870358, 60042636843),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c360_123_62 : Capacity 360 123 62 :=
  ⟨(base123_62, tail123_62),(1169847, 245274015, 93189999, 60548854443),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c362_123_62 : Capacity 362 123 62 :=
  ⟨(base123_62, tail123_62),(1177659, 248098053, 93829281, 61569746133),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c370_123_62 : Capacity 370 123 62 :=
  ⟨(base123_62, tail123_62),(1208907, 259550445, 96386409, 65767211853),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c371_123_62 : Capacity 371 123 62 :=
  ⟨(base123_62, tail123_62),(1212813, 260999571, 96706050, 66304837599),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c377_123_62 : Capacity 377 123 62 :=
  ⟨(base123_62, tail123_62),(1236249, 269776353, 98623896, 69591810813),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c379_123_62 : Capacity 379 123 62 :=
  ⟨(base123_62, tail123_62),(1244061, 272733195, 99263178, 70710977463),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c388_123_62 : Capacity 388 123 62 :=
  ⟨(base123_62, tail123_62),(1279215, 286232331, 102139947, 75894880047),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c390_123_62 : Capacity 390 123 62 :=
  ⟨(base123_62, tail123_62),(1287027, 289275105, 102779229, 77080042473),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c391_123_62 : Capacity 391 123 62 :=
  ⟨(base123_62, tail123_62),(1290933, 290802351, 103098870, 77677195659),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c400_123_62 : Capacity 400 123 62 :=
  ⟨(base123_62, tail123_62),(1326087, 304723335, 105975639, 83190139683),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c401_123_62 : Capacity 401 123 62 :=
  ⟨(base123_62, tail123_62),(1329993, 306289641, 106295280, 83818228389),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c404_123_62 : Capacity 404 123 62 :=
  ⟨(base123_62, tail123_62),(1341711, 311011995, 107254203, 85721344863),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c405_123_62 : Capacity 405 123 62 :=
  ⟨(base123_62, tail123_62),(1345617, 312593925, 107573844, 86362026513),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c409_123_62 : Capacity 409 123 62 :=
  ⟨(base123_62, tail123_62),(1361241, 318960705, 108852408, 88956508893),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c410_123_62 : Capacity 410 123 62 :=
  ⟨(base123_62, tail123_62),(1365147, 320562165, 109172049, 89613107493),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c411_123_62 : Capacity 411 123 62 :=
  ⟨(base123_62, tail123_62),(1369053, 322167531, 109491690, 90272912919),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c412_123_62 : Capacity 412 123 62 :=
  ⟨(base123_62, tail123_62),(1372959, 323776803, 109811331, 90935932983),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c413_123_62 : Capacity 413 123 62 :=
  ⟨(base123_62, tail123_62),(1376865, 325389981, 110130972, 91602175497),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c414_123_62 : Capacity 414 123 62 :=
  ⟨(base123_62, tail123_62),(1380771, 327007065, 110450613, 92271648273),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c415_123_62 : Capacity 415 123 62 :=
  ⟨(base123_62, tail123_62),(1384677, 328628055, 110770254, 92944359123),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c416_123_62 : Capacity 416 123 62 :=
  ⟨(base123_62, tail123_62),(1388583, 330252951, 111089895, 93620315859),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c417_123_62 : Capacity 417 123 62 :=
  ⟨(base123_62, tail123_62),(1392489, 331881753, 111409536, 94299526293),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c418_123_62 : Capacity 418 123 62 :=
  ⟨(base123_62, tail123_62),(1396395, 333514461, 111729177, 94981998237),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c419_123_62 : Capacity 419 123 62 :=
  ⟨(base123_62, tail123_62),(1400301, 335151075, 112048818, 95667739503),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c421_123_62 : Capacity 421 123 62 :=
  ⟨(base123_62, tail123_62),(1408113, 338436021, 112688100, 97049061249),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c423_123_62 : Capacity 423 123 62 :=
  ⟨(base123_62, tail123_62),(1415925, 341736591, 113327382, 98443554027),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c424_123_62 : Capacity 424 123 62 :=
  ⟨(base123_62, tail123_62),(1419831, 343392735, 113647023, 99145759083),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c430_123_62 : Capacity 430 123 62 :=
  ⟨(base123_62, tail123_62),(1443267, 353411625, 115564869, 103428902913),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c431_123_62 : Capacity 431 123 62 :=
  ⟨(base123_62, tail123_62),(1447173, 355095111, 115884510, 104154485379),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c432_123_62 : Capacity 432 123 62 :=
  ⟨(base123_62, tail123_62),(1451079, 356782503, 116204151, 104883438723),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c433_123_62 : Capacity 433 123 62 :=
  ⟨(base123_62, tail123_62),(1454985, 358473801, 116523792, 105615770757),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c434_123_62 : Capacity 434 123 62 :=
  ⟨(base123_62, tail123_62),(1458891, 360169005, 116843433, 106351489293),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c435_123_62 : Capacity 435 123 62 :=
  ⟨(base123_62, tail123_62),(1462797, 361868115, 117163074, 107090602143),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c436_123_62 : Capacity 436 123 62 :=
  ⟨(base123_62, tail123_62),(1466703, 363571131, 117482715, 107833117119),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c437_123_62 : Capacity 437 123 62 :=
  ⟨(base123_62, tail123_62),(1470609, 365278053, 117802356, 108579042033),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c438_123_62 : Capacity 438 123 62 :=
  ⟨(base123_62, tail123_62),(1474515, 366988881, 118121997, 109328384697),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c439_123_62 : Capacity 439 123 62 :=
  ⟨(base123_62, tail123_62),(1478421, 368703615, 118441638, 110081152923),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c442_123_62 : Capacity 442 123 62 :=
  ⟨(base123_62, tail123_62),(1490139, 373871253, 119400561, 112360089093),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c443_123_62 : Capacity 443 123 62 :=
  ⟨(base123_62, tail123_62),(1494045, 375601611, 119720202, 113126637687),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩
def c445_123_62 : Capacity 445 123 62 :=
  ⟨(base123_62, tail123_62),(1501857, 379074045, 120359484, 114670136553),ranks123_62,
    statsWU_of_cached (by decide) start123_62 plate123_62 (by decide +kernel),by decide⟩

private def base130_64 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4354 8771 13252) (quad 22082 31036 40115 53535)) (n (quad 67137 80922 99037 117389) (quad 135979 158885 182080 205565))) (n (n (quad 233349 261471 289932 322672) (quad 355796 389305 427070 465262)) (n (quad 503882 546732 590049 633834) (quad 681820 730310 779305 832469)))) (n (n (n (quad 886171 940412 998787 1057731) (quad 1117245 1180855 1245062 1309867)) (n (quad 1378727 1448209 1518314 1592430) (quad 1667190 1742595 1821964 1901996))) (n (n (quad 1982692 2067302 2152591 2238560) (quad 2328390 2418912 2510127 2605147)) (n (quad 2700869 2797294 2897465 2998345) (quad 3099935 3205209 3311196 3417897))))) (n (n (n (n (quad 3528217 3639251 3751001 3866303) (quad 3982320 4099053 4219272 4340205)) (n (quad 4461856 4586925 4712709 4839211) (quad 4969065 5099633 5230921 5365493))) (n (n (quad 5500780 5636787 5776012 5915951) (quad 6056612 6200423 6344949 6490197)) (n (quad 6638529 6787575 6937345 7090131) (quad 7243632 7397857 7555032 7712921)))) (n (n (n (quad 7871536 8033033 8195245 8358183) (quad 8523937 8690405 8857601 9027545)) (n (quad 9198204 9369591 9543660 9718443) (quad 9893956 10072083 10250925 10430497))) (n (n (quad 10612617 10795451 10979017 11165063) (quad 11351824 11539317 11729224 11919845)) (n (quad 12111200 12304901 12499317 12694467) (quad 12891897 13090041 13288921 13490013)))))) (n (n (n (n (n (quad 13691820 13894363 14099052 14304455) (quad 14510596 14718815 14927749 15137421)) (n (quad 15349105 15561503 15774641 15989723) (quad 16205520 16422057 16640472 16859601))) (n (n (quad 17079472 17301153 17523549 17746687) (quad 17971569 18197165 18423505 18651521)) (n (quad 18880252 19109727 19340812 19572611) (quad 19805156 20039243 20274045 20509593)))) (n (n (n (quad 20746617 20984355 21222841 21462735) (quad 21703344 21944701 22187400 22430813)) (n (quad 22674976 22920413 23166565 23413467) (quad 23661577 23910401 24159977 24410693))) (n (n (quad 24662124 24914307 25167564 25421535) (quad 25676260 25931991 26188437 26445637)) (n (quad 26703777 26962631 27222241 27482723) (quad 27743920 28005873 28268632 28532105))))) (n (n (n (n (quad 28796336 29061305 29326989 29593431) (quad 29860545 30128374 30396896 30666090)) (n (quad 30935935 31206410 31477495 31749170) (quad 32021415 32294211 32567539 32841380))) (n (n (quad 33115716 33390529 33665801 33941515) (quad 34217654 34494201 34771140 35048455)) (n (quad 35326130 35604150 35882500 36161165) (quad 36440131 36719384 36998910 37278696)))) (n (n (n (quad 37558729 37838996 38119485 38400184) (quad 38681081 38962165 39243425 39524850)) (n (quad 39806430 40088155 40370015 40652001) (quad 40934104 41216315 41498626 41781029))) (n (n (quad 42063516 42346080 42628714 42911411) (quad 43194165 43476970 43759820 44042710)) (n (quad 44325635 44608590 44891571 45174574) (quad 45457595 45740631 46023679 46306736))))))) (n (n (n (n (n (n (quad 46589800 46872869 47155941 47439015) (quad 47722090 48005165 48288240 48571315)) (n (quad 48854390 49137465 49420540 49703615) (quad 49986690 50269765 50552840 50835915))) (quadraticTree 4 51118990 283075 0)) (quadraticTree 5 55648190 283075 0)) (quadraticTree 6 64706590 283075 0)) (quadraticTree 7 82823390 283075 0))) (quadraticTree 9 119056990 283075 0))
private def tail130_64 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305370 323607) (quad 342646 362510 383220 404799)) (n (quad 427268 450650 474966 500239) (quad 526490 553742 582016 611335))) (n (n (quad 641720 673194 705778 739495) (quad 774366 810414 847660 886127)) (n (quad 925836 966810 1009070 1052639) (quad 1097538 1143790 1191416 1240439)))) (n (n (n (quad 1290880 1342762 1396106 1450935) (quad 1507270 1565134 1624548 1685535)) (n (quad 1748116 1812314 1878150 1945647) (quad 2014826 2085710 2158320 2232679))) (n (n (quad 2308808 2386730 2466466 2548039) (quad 2631470 2716782 2803996 2893135)) (n (quad 2984220 3077274 3172318 3269375) (quad 3368466 3469614 3572840 3678167)))))) (n (n (n (n (n (quad 3785616 3895210 4006970 4120919) (quad 4237078 4355470 4476116 4599039)) (n (quad 4724260 4851802 4981686 5113935) (quad 5248570 5385614 5525088 5667015))) (n (n (quad 5811416 5958314 6107730 6259687) (quad 6414206 6571310 6731020 6893359)) (n (quad 7058348 7226010 7396366 7569439) (quad 7745250 7923822 8105176 8289335)))) (n (n (n (quad 8476320 8666154 8858858 9054455) (quad 9252966 9454414 9658820 9866207)) (n (quad 10076596 10290010 10506470 10725999) (quad 10948618 11174350 11403216 11635239))) (n (n (quad 11870440 12108842 12350466 12595335) (quad 12843470 13094894 13349628 13607695)) (n (quad 13869116 14133914 14402110 14673727) (quad 14948786 15227310 15509320 15794839))))) (n (n (n (n (quad 16083888 16376490 16672666 16972439) (quad 17275830 17582861 17893554 18207930)) (n (quad 18526010 18847815 19173365 19502680) (quad 19835780 20172684 20513411 20857980))) (n (n (quad 21206409 21558716 21914919 22275035) (quad 22639081 23007074 23379030 23754965)) (n (quad 24134895 24518835 24906800 25298805) (quad 25694864 26094991 26499200 26907504)))) (n (n (n (quad 27319916 27736449 28157115 28581926) (quad 29010894 29444030 29881345 30322850)) (n (quad 30768555 31218470 31672605 32130969) (quad 32593571 33060420 33531524 34006891))) (n (n (quad 34486529 34970445 35458646 35951139) (quad 36447930 36949025 37454430 37964150)) (n (quad 38478190 38996555 39519249 40046276) (quad 40577640 41113344 41653391 42197784))))))) (n (n (n (n (n (n (quad 42746525 43299616 43857059 44418855) (quad 44985005 45555510 46130370 46709585)) (n (quad 47293155 47881080 48473360 49069995) (quad 49670985 50276330 50886030 51500085))) (quadraticTree 4 52118495 622765 4355)) (quadraticTree 5 62605335 692445 4355)) (quadraticTree 6 86923655 831805 4355)) (quadraticTree 7 148938855 1110525 4355))) (quadraticTree 9 326483495 1667965 4355))
private theorem ranks130_64 : buildWUTables 130 64 = (base130_64, tail130_64) := by decide +kernel
private theorem start130_64 : tailBase 130 64 = (283075, 25877410, 21322145, 2559163490) := by decide +kernel
private theorem plate130_64 : tailPlate 130 64 = (4355, 376675) := by decide +kernel
def c355_130_64 : Capacity 355 130 64 :=
  ⟨(base130_64, tail130_64),(1267305, 264553185, 106450695, 64627167865),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c356_130_64 : Capacity 356 130 64 :=
  ⟨(base130_64, tail130_64),(1271660, 266103565, 106827370, 65179103145),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c358_130_64 : Capacity 358 130 64 :=
  ⟨(base130_64, tail130_64),(1280370, 269217390, 107580720, 66292297760),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c369_130_64 : Capacity 369 130 64 :=
  ⟨(base130_64, tail130_64),(1328275, 286654810, 111724145, 72639997690),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c370_130_64 : Capacity 370 130 64 :=
  ⟨(base130_64, tail130_64),(1332630, 288266160, 112100820, 73236197190),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c387_130_64 : Capacity 387 130 64 :=
  ⟨(base130_64, tail130_64),(1406665, 316325425, 118504295, 83872435465),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c389_130_64 : Capacity 389 130 64 :=
  ⟨(base130_64, tail130_64),(1415375, 319709260, 119257645, 85187057540),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c400_130_64 : Capacity 400 130 64 :=
  ⟨(base130_64, tail130_64),(1463280, 338631735, 123401070, 92661914215),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c407_130_64 : Capacity 407 130 64 :=
  ⟨(base130_64, tail130_64),(1493765, 350947675, 126037795, 97637675915),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c411_130_64 : Capacity 411 130 64 :=
  ⟨(base130_64, tail130_64),(1511185, 358081165, 127544495, 100558861845),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c412_130_64 : Capacity 412 130 64 :=
  ⟨(base130_64, tail130_64),(1515540, 359875425, 127921170, 101298096965),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c413_130_64 : Capacity 413 130 64 :=
  ⟨(base130_64, tail130_64),(1519895, 361674040, 128297845, 102040924960),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c414_130_64 : Capacity 414 130 64 :=
  ⟨(base130_64, tail130_64),(1524250, 363477010, 128674520, 102787354540),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c415_130_64 : Capacity 415 130 64 :=
  ⟨(base130_64, tail130_64),(1528605, 365284335, 129051195, 103537394415),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c416_130_64 : Capacity 416 130 64 :=
  ⟨(base130_64, tail130_64),(1532960, 367096015, 129427870, 104291053295),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c417_130_64 : Capacity 417 130 64 :=
  ⟨(base130_64, tail130_64),(1537315, 368912050, 129804545, 105048339890),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c431_130_64 : Capacity 431 130 64 :=
  ⟨(base130_64, tail130_64),(1598285, 394793815, 135077995, 116036139895),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c432_130_64 : Capacity 432 130 64 :=
  ⟨(base130_64, tail130_64),(1602640, 396675175, 135454670, 116848887415),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c434_130_64 : Capacity 434 130 64 :=
  ⟨(base130_64, tail130_64),(1611350, 400450960, 136208020, 118485692390),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c436_130_64 : Capacity 436 130 64 :=
  ⟨(base130_64, tail130_64),(1620060, 404244165, 136961370, 120137635345),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
def c438_130_64 : Capacity 438 130 64 :=
  ⟨(base130_64, tail130_64),(1628770, 408054790, 137714720, 121804785960),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩

def c406_130_64 : Capacity 406 130 64 :=
  ⟨(base130_64, tail130_64),(1489410, 349175190, 125661120, 96916274520),ranks130_64,
    statsWU_of_cached (by decide) start130_64 plate130_64 (by decide +kernel),by decide⟩
private def base129_68 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4289 8641 13056) (quad 21756 30579 39525 52749)) (n (quad 66153 79737 97589 115675) (quad 133995 156570 179430 202575))) (n (n (quad 229959 257676 285726 317996) (quad 350644 383670 420894 458538)) (n (quad 496602 538839 581535 624690) (quad 671990 719785 768075 820479)))) (n (n (n (quad 873411 926871 984411 1042509) (quad 1101165 1163864 1227148 1291017)) (n (quad 1358889 1427370 1496460 1569510) (quad 1643190 1717500 1795724 1874596))) (n (n (quad 1954116 2037501 2121549 2206260) (quad 2294784 2383983 2473857 2567489)) (n (quad 2661805 2756805 2855505 2954895) (quad 3054975 3158694 3263106 3368211))))) (n (n (n (n (quad 3476891 3586264 3696331 3809907) (quad 3924176 4039139 4157546 4276645)) (n (quad 4396439 4519611 4643475 4768034) (quad 4895906 5024469 5153728 5286234))) (n (n (quad 5419431 5553324 5690399 5828164) (quad 5966626 6108204 6250472 6393437)) (n (quad 6539453 6686158 6833561 6983949) (quad 7135026 7286801 7441496 7596879)))) (n (n (n (quad 7752961 7911897 8071521 8231844) (quad 8394956 8558755 8723254 8890476)) (n (quad 9058385 9226994 9398261 9570214) (quad 9742868 9918114 10094046 10270679))) (n (n (quad 10449839 10629684 10810231 10993239) (quad 11176932 11361327 11548118 11735593)) (n (quad 11923771 12114279 12305471 12497366) (quad 12691526 12886369 13081916 13279662)))))) (n (n (n (n (n (quad 13478091 13677224 13878491 14080440) (quad 14283094 14487816 14693220 14899329)) (n (quad 15107441 15316234 15525733 15737169) (quad 15949286 16162109 16376804 16592179))) (n (n (quad 16808261 17026149 17244717 17463992) (quad 17685008 17906703 18129106 18353184)) (n (quad 18577941 18803406 19030481 19258234) (quad 19486696 19716702 19947386 20178779)))) (n (n (n (quad 20411651 20645200 20879459 21115131) (quad 21351480 21588539 21826946 22066029)) (n (quad 22305823 22546899 22788651 23031114) (quad 23274794 23519149 23764216 24010434))) (n (n (quad 24257327 24504932 24753623 25002988) (quad 25253066 25504164 25755936 26008421)) (n (quad 26261861 26515974 26770801 27026517) (quad 27282906 27540009 27797936 28056535))))) (n (n (n (n (quad 28315849 28575921 28836665 29098124) (quad 29360276 29623100 29886575 30150680)) (n (quad 30415395 30680700 30946575 31213001) (quad 31479959 31747430 32015396 32283839))) (n (n (quad 32552741 32822085 33091854 33362031) (quad 33632600 33903545 34174850 34446500)) (n (quad 34718480 34990775 35263371 35536254) (quad 35809410 36082826 36356489 36630386)))) (n (n (n (quad 36904505 37178834 37453361 37728075) (quad 38002965 38278020 38553230 38828585)) (n (quad 39104075 39379691 39655424 39931265) (quad 40207206 40483239 40759356 41035550))) (n (n (quad 41311814 41588141 41864525 42140960) (quad 42417440 42693960 42970515 43247100)) (n (quad 43523711 43800344 44076995 44353661) (quad 44630339 44907026 45183720 45460419))))))) (n (n (n (n (n (n (quad 45737121 46013825 46290530 46567235) (quad 46843940 47120645 47397350 47674055)) (n (quad 47950760 48227465 48504170 48780875) (quad 49057580 49334285 49610990 49887695))) (quadraticTree 4 50164400 276705 0)) (quadraticTree 5 54591680 276705 0)) (quadraticTree 6 63446240 276705 0)) (quadraticTree 7 81155360 276705 0))) (quadraticTree 9 116573600 276705 0))
private def tail129_68 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305370 323607) (quad 342646 362509 383218 404795)) (n (quad 427261 450639 474950 500216) (quad 526459 553701 581963 611268))) (n (n (quad 641637 673092 705655 739348) (quad 774192 810210 847423 885853)) (n (quad 925522 966452 1008664 1052181) (quad 1097024 1143215 1190776 1239729)))) (n (n (n (quad 1290095 1341897 1395156 1449894) (quad 1506133 1563895 1623201 1684074)) (n (quad 1746535 1810606 1876309 1943666) (quad 2012698 2083428 2155877 2230067))) (n (n (quad 2306020 2383758 2463302 2544675) (quad 2627898 2712993 2799982 2888887)) (n (quad 2979729 3072531 3167314 3264100) (quad 3362911 3463769 3566695 3671712)))))) (n (n (n (n (n (quad 3778841 3888104 3999523 4113120) (quad 4228916 4346934 4467195 4589721)) (n (quad 4714534 4841656 4971108 5102913) (quad 5237092 5373667 5512660 5654093))) (n (n (quad 5797987 5944365 6093248 6244658) (quad 6398617 6555147 6714269 6876006)) (n (quad 7040379 7207410 7377121 7549534) (quad 7724670 7902552 8083201 8266639)))) (n (n (n (quad 8452888 8641970 8833906 9028719) (quad 9226430 9427061 9630634 9837171)) (n (quad 10046693 10259223 10474782 10693392) (quad 10915075 11139853 11367747 11598780))) (n (n (quad 11832973 12070348 12310927 12554732) (quad 12801784 13052106 13305719 13562645)) (n (quad 13822906 14086524 14353520 14623917) (quad 14897736 15174999 15455728 15739945))))) (n (n (n (n (quad 16027671 16318929 16613740 16912126) (quad 17214109 17519710 17828950 18141850)) (n (quad 18458430 18778710 19102710 19430449) (quad 19761946 20097220 20436289 20779171))) (n (n (quad 21125884 21476445 21830871 22189179) (quad 22551385 22917505 23287555 23661550)) (n (quad 24039505 24421435 24807354 25197276) (quad 25591215 25989184 26391196 26797264)))) (n (n (n (quad 27207400 27621616 28039924 28462335) (quad 28888860 29319510 29754295 30193225)) (n (quad 30636310 31083559 31534981 31990585) (quad 32450379 32914371 33382569 33854980))) (n (n (quad 34331611 34812469 35297560 35786890) (quad 36280465 36778290 37280370 37786710)) (n (quad 38297314 38812186 39331330 39854749) (quad 40382446 40914424 41450685 41991231))))))) (n (n (n (n (n (n (quad 42536064 43085185 43638595 44196295) (quad 44758285 45324565 45895135 46469995)) (n (quad 47049145 47632585 48220315 48812335) (quad 49408645 50009245 50614135 51223315))) (quadraticTree 4 51836785 617760 4290)) (quadraticTree 5 62235745 686400 4290)) (quadraticTree 6 86328385 823680 4290)) (quadraticTree 7 147692545 1098240 4290))) (quadraticTree 9 323136385 1647360 4290))
private theorem ranks129_68 : buildWUTables 129 68 = (base129_68, tail129_68) := by decide +kernel
private theorem start129_68 : tailBase 129 68 = (276705, 25099360, 20683520, 2463032000) := by decide +kernel
private theorem plate129_68 : tailPlate 129 68 = (4290, 368225) := by decide +kernel
def c345_129_68 : Capacity 345 129 68 :=
  ⟨(base129_68, tail129_68),(1207635, 245729770, 100588345, 58405408490),ranks129_68,
    statsWU_of_cached (by decide) start129_68 plate129_68 (by decide +kernel),by decide⟩
def c346_129_68 : Capacity 346 129 68 :=
  ⟨(base129_68, tail129_68),(1211925, 247214110, 100956570, 58918990130),ranks129_68,
    statsWU_of_cached (by decide) start129_68 plate129_68 (by decide +kernel),by decide⟩
def c348_129_68 : Capacity 348 129 68 :=
  ⟨(base129_68, tail129_68),(1220505, 250195660, 101693020, 59955080900),ranks129_68,
    statsWU_of_cached (by decide) start129_68 plate129_68 (by decide +kernel),by decide⟩
def c368_129_68 : Capacity 368 129 68 :=
  ⟨(base129_68, tail129_68),(1306305, 280954960, 109057520, 70985142800),ranks129_68,
    statsWU_of_cached (by decide) start129_68 plate129_68 (by decide +kernel),by decide⟩
def c369_129_68 : Capacity 369 129 68 :=
  ⟨(base129_68, tail129_68),(1310595, 282537970, 109425745, 71569273490),ranks129_68,
    statsWU_of_cached (by decide) start129_68 plate129_68 (by decide +kernel),by decide⟩
def c379_129_68 : Capacity 379 129 68 :=
  ⟨(base129_68, tail129_68),(1353495, 298604020, 113107995, 77586363140),ranks129_68,
    statsWU_of_cached (by decide) start129_68 plate129_68 (by decide +kernel),by decide⟩
def c390_129_68 : Capacity 390 129 68 :=
  ⟨(base129_68, tail129_68),(1400685, 316772170, 117158470, 84581572790),ranks129_68,
    statsWU_of_cached (by decide) start129_68 plate129_68 (by decide +kernel),by decide⟩
def c416_129_68 : Capacity 416 129 68 :=
  ⟨(base129_68, tail129_68),(1512225, 361778560, 126732320, 102747925280),ranks129_68,
    statsWU_of_cached (by decide) start129_68 plate129_68 (by decide +kernel),by decide⟩
def c417_129_68 : Capacity 417 129 68 :=
  ⟨(base129_68, tail129_68),(1516515, 363567490, 127100545, 103493909090),ranks129_68,
    statsWU_of_cached (by decide) start129_68 plate129_68 (by decide +kernel),by decide⟩
def c418_129_68 : Capacity 418 129 68 :=
  ⟨(base129_68, tail129_68),(1520805, 365360710, 127468770, 104243475050),ranks129_68,
    statsWU_of_cached (by decide) start129_68 plate129_68 (by decide +kernel),by decide⟩
def c419_129_68 : Capacity 419 129 68 :=
  ⟨(base129_68, tail129_68),(1525095, 367158220, 127836995, 104996631740),ranks129_68,
    statsWU_of_cached (by decide) start129_68 plate129_68 (by decide +kernel),by decide⟩
def c420_129_68 : Capacity 420 129 68 :=
  ⟨(base129_68, tail129_68),(1529385, 368960020, 128205220, 105753387740),ranks129_68,
    statsWU_of_cached (by decide) start129_68 plate129_68 (by decide +kernel),by decide⟩
def c421_129_68 : Capacity 421 129 68 :=
  ⟨(base129_68, tail129_68),(1533675, 370766110, 128573445, 106513751630),ranks129_68,
    statsWU_of_cached (by decide) start129_68 plate129_68 (by decide +kernel),by decide⟩
def c435_129_68 : Capacity 435 129 68 :=
  ⟨(base129_68, tail129_68),(1593735, 396501820, 133728595, 117542479340),ranks129_68,
    statsWU_of_cached (by decide) start129_68 plate129_68 (by decide +kernel),by decide⟩

private def base113_58 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3305 6665 10080) (quad 16796 23619 30549 40773)) (n (quad 51153 61689 75509 89531) (quad 103755 121250 138990 156975))) (n (n (quad 178215 199740 221550 246596) (quad 271964 297654 326558 355818)) (n (quad 385434 418239 451431 485010) (quad 521750 558905 596475 637175)))) (n (n (n (quad 678315 719895 764571 809709) (quad 855309 903968 953108 1002729)) (n (quad 1055369 1108506 1162140 1218750) (quad 1275870 1333500 1394060 1455140))) (n (n (quad 1516740 1581221 1646229 1711764) (quad 1780128 1849023 1918449 1990649)) (n (quad 2063381 2136645 2212626 2289138) (quad 2366183 2445887 2526122 2606890))))) (n (n (n (n (quad 2690260 2774160 2858594 2945572) (quad 3033080 3121122 3211651 3302709)) (n (quad 3394302 3488324 3582875 3677961) (quad 3775419 3873405 3971927 4072763))) (n (n (quad 4174127 4276027 4380184 4484868) (quad 4590089 4697509 4805456 4913940)) (n (quad 5024566 5135718 5247408 5361182) (quad 5475482 5590320 5707185 5824575)))) (n (n (n (quad 5942504 6062402 6182825 6303787) (quad 6426661 6550059 6673997 6799789)) (n (quad 6926105 7052961 7181614 7310790) (quad 7440507 7571963 7703942 7836462))) (n (n (quad 7970664 8105388 8240654 8377544) (quad 8514956 8652910 8792431 8932473)) (n (quad 9073058 9215152 9357767 9500925) (quad 9645535 9790665 9936339 10083407)))))) (n (n (n (n (n (quad 10230995 10379127 10528596 10678584) (quad 10829117 10980929 11133260 11286136)) (n (quad 11440234 11594850 11750012 11906338) (quad 12063182 12220572 12379069 12538083))) (n (n (quad 12697644 12858254 13019381 13181055) (quad 13343721 13506903 13670633 13835297)) (n (quad 14000477 14166205 14332810 14499930) (quad 14667599 14836087 15005090 15174642)))) (n (n (n (quad 15344956 15515784 15687162 15859244) (quad 16031840 16204986 16378779 16553085)) (n (quad 16727942 16903388 17079347 17255857) (quad 17432899 17610454 17788504 17967031))) (n (n (quad 18146017 18325445 18505298 18685559) (quad 18866212 19047241 19228630 19410364)) (n (quad 19592428 19774807 19957487 20140454) (quad 20323694 20507194 20690941 20874922))))) (n (n (n (n (quad 21059125 21243538 21428149 21612947) (quad 21797921 21983060 22168354 22353793)) (n (quad 22539367 22725067 22910884 23096809) (quad 23282834 23468951 23655152 23841430))) (n (n (quad 24027778 24214189 24400657 24587176) (quad 24773740 24960344 25146983 25333652)) (n (quad 25520347 25707064 25893799 26080549) (quad 26267311 26454082 26640860 26827643)))) (n (n (n (quad 27014429 27201217 27388006 27574795) (quad 27761584 27948373 28135162 28321951)) (n (quad 28508740 28695529 28882318 29069107) (quad 29255896 29442685 29629474 29816263))) (quadraticTree 4 30003052 186789 0))))) (quadraticTree 8 32991676 186789 0)) (quadraticTree 9 80809660 186789 0))
private def tail113_58 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185744 198342) (quad 211567 225439 239977 255200))))) (n (n (n (n (quad 271127 287778 305171 323326) (quad 342262 361998 382553 403947)) (n (quad 426198 449326 473350 498289) (quad 524162 550989 578788 607579))) (n (n (quad 637381 668213 700094 733044) (quad 767081 802225 838495 875910)) (n (quad 914489 954252 995217 1037404) (quad 1080832 1125520 1171487 1218753)))) (n (n (n (quad 1267336 1317256 1368532 1421183) (quad 1475228 1530687 1587578 1645921)) (n (quad 1705735 1767039 1829852 1894194) (quad 1960083 2027539 2096581 2167228))) (n (n (quad 2239499 2313414 2388991 2466250) (quad 2545210 2625890 2708309 2792487)) (n (quad 2878442 2966194 3055762 3147165) (quad 3240422 3335553 3432576 3531511)))))) (n (n (n (n (n (quad 3632377 3735193 3839978 3946752) (quad 4055533 4166341 4279195 4394114)) (n (quad 4511117 4630224 4751453 4874824) (quad 5000356 5128068 5257979 5390109))) (n (n (quad 5524476 5661100 5800000 5941195) (quad 6084704 6230547 6378742 6529309)) (n (quad 6682267 6837635 6995432 7155678) (quad 7318391 7483591 7651297 7821528)))) (n (n (n (quad 7994303 8169642 8347563 8528086) (quad 8711230 8897014 9085457 9276579)) (n (quad 9470398 9666934 9866206 10068233) (quad 10273034 10480628 10691033 10904267))) (n (n (quad 11120348 11339293 11561119 11785843) (quad 12013481 12244049 12477563 12714038)) (n (quad 12953489 13195931 13441378 13689844) (quad 13941343 14195888 14453492 14714168))))) (n (n (n (n (quad 14977928 15244784 15514748 15787831) (quad 16064044 16343398 16625903 16911569)) (n (quad 17200406 17492423 17787629 18086033) (quad 18387643 18692467 19000513 19311788))) (n (n (quad 19626299 19944053 20265056 20589314) (quad 20916833 21247618 21581674 21919006)) (n (quad 22259618 22603514 22950698 23301173) (quad 23654942 24012008 24372373 24736039)))) (n (n (n (quad 25103008 25473281 25846859 26223743) (quad 26603933 26987429 27374231 27764339)) (n (quad 28157753 28554473 28954499 29357831) (quad 29764469 30174413 30587663 31004219))) (quadraticTree 4 31424081 423168 3306))))) (quadraticTree 8 38591489 476064 3306)) (quadraticTree 9 268371713 1322400 3306))
private theorem ranks113_58 : buildWUTables 113 58 = (base113_58, tail113_58) := by decide +kernel
private theorem start113_58 : tailBase 113 58 = (186789, 14826308, 12218976, 1273519688) := by decide +kernel
private theorem plate113_58 : tailPlate 113 58 = (3306, 248501) := by decide +kernel
def c288_113_58 : Capacity 288 113 58 :=
  ⟨(base113_58, tail113_58),(768645, 131488436, 55955152, 26166192152),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c293_113_58 : Capacity 293 113 58 :=
  ⟨(base113_58, tail113_58),(785175, 136298666, 57197657, 27566002142),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c294_113_58 : Capacity 294 113 58 :=
  ⟨(base113_58, tail113_58),(788481, 137270630, 57446158, 27851759558),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c305_113_58 : Capacity 305 113 58 :=
  ⟨(base113_58, tail113_58),(824847, 148180430, 60179669, 31125063218),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c307_113_58 : Capacity 307 113 58 :=
  ⟨(base113_58, tail113_58),(831459, 150207008, 60676671, 31746211028),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c308_113_58 : Capacity 308 113 58 :=
  ⟨(base113_58, tail113_58),(834765, 151225256, 60925172, 32059831412),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c316_113_58 : Capacity 316 113 58 :=
  ⟨(base113_58, tail113_58),(861213, 159490256, 62913180, 34642782764),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c317_113_58 : Capacity 317 113 58 :=
  ⟨(base113_58, tail113_58),(864519, 160538258, 63161681, 34974999398),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c318_113_58 : Capacity 318 113 58 :=
  ⟨(base113_58, tail113_58),(867825, 161589566, 63410182, 35309315342),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c322_113_58 : Capacity 322 113 58 :=
  ⟨(base113_58, tail113_58),(881049, 165827858, 64404186, 36667704458),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c329_113_58 : Capacity 329 113 58 :=
  ⟨(base113_58, tail113_58),(904191, 173372150, 66143693, 39127236218),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c331_113_58 : Capacity 331 113 58 :=
  ⟨(base113_58, tail113_58),(910803, 175557416, 66640695, 39849468284),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c333_113_58 : Capacity 333 113 58 :=
  ⟨(base113_58, tail113_58),(917415, 177755906, 67137697, 40580467862),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c337_113_58 : Capacity 337 113 58 :=
  ⟨(base113_58, tail113_58),(930639, 182192558, 68131701, 42068981138),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c339_113_58 : Capacity 339 113 58 :=
  ⟨(base113_58, tail113_58),(937251, 184430720, 68628703, 42826600628),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c346_113_58 : Capacity 346 113 58 :=
  ⟨(base113_58, tail113_58),(960393, 192368426, 70368210, 45549326354),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c351_113_58 : Capacity 351 113 58 :=
  ⟨(base113_58, tail113_58),(976923, 198137396, 71610715, 47562729944),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c352_113_58 : Capacity 352 113 58 :=
  ⟨(base113_58, tail113_58),(980229, 199301108, 71859216, 47972356568),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c353_113_58 : Capacity 353 113 58 :=
  ⟨(base113_58, tail113_58),(983535, 200468126, 72107717, 48384313922),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c355_113_58 : Capacity 355 113 58 :=
  ⟨(base113_58, tail113_58),(990147, 202812080, 72604719, 49215247268),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c366_113_58 : Capacity 366 113 58 :=
  ⟨(base113_58, tail113_58),(1026513, 215940206, 75338230, 53954864414),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c374_113_58 : Capacity 374 113 58 :=
  ⟨(base113_58, tail113_58),(1052961, 225739190, 77326238, 57585526838),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c376_113_58 : Capacity 376 113 58 :=
  ⟨(base113_58, tail113_58),(1059573, 228221996, 77823240, 58517822144),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c380_113_58 : Capacity 380 113 58 :=
  ⟨(base113_58, tail113_58),(1072797, 233227280, 78817244, 60412338668),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c382_113_58 : Capacity 382 113 58 :=
  ⟨(base113_58, tail113_58),(1079409, 235749758, 79314246, 61374665678),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c385_113_58 : Capacity 385 113 58 :=
  ⟨(base113_58, tail113_58),(1089327, 239558270, 80059749, 62837140898),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c387_113_58 : Capacity 387 113 58 :=
  ⟨(base113_58, tail113_58),(1095939, 242113808, 80556751, 63824857988),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c411_113_58 : Capacity 411 113 58 :=
  ⟨(base113_58, tail113_58),(1175283, 273811736, 86520775, 76491982124),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c412_113_58 : Capacity 412 113 58 :=
  ⟨(base113_58, tail113_58),(1178589, 275173808, 86769276, 77053155788),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c413_113_58 : Capacity 413 113 58 :=
  ⟨(base113_58, tail113_58),(1181895, 276539186, 87017777, 77617056902),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c417_113_58 : Capacity 417 113 58 :=
  ⟨(base113_58, tail113_58),(1195119, 282033758, 88011781, 79900068098),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c426_113_58 : Capacity 426 113 58 :=
  ⟨(base113_58, tail113_58),(1224873, 294589946, 90248290, 85198977794),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c427_113_58 : Capacity 427 113 58 :=
  ⟨(base113_58, tail113_58),(1228179, 296001608, 90496791, 85801757468),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩
def c440_113_58 : Capacity 440 113 58 :=
  ⟨(base113_58, tail113_58),(1271157, 314654060, 93727304, 93897523328),ranks113_58,
    statsWU_of_cached (by decide) start113_58 plate113_58 (by decide +kernel),by decide⟩

private def base105_59 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2861 5773 8736) (quad 14556 20475 26493 35361)) (n (quad 44373 53529 65525 77707) (quad 90075 105270 120690 136335))) (n (n (quad 154791 173508 192486 214256) (quad 236320 258678 283806 309258)) (n (quad 335034 363555 392427 421650) (quad 453590 485905 518595 553971)))) (n (n (n (quad 589743 625911 664731 703965) (quad 743613 785876 828568 871689)) (n (quad 917385 963522 1010100 1059210) (quad 1108770 1158780 1211276 1264228))) (n (n (quad 1317636 1373481 1429785 1486548) (quad 1545696 1605303 1665370 1727768)) (n (quad 1790625 1853942 1919537 1985590) (quad 2052104 2120842 2190038 2259695))))) (n (n (n (n (quad 2331523 2403808 2476555 2551419) (quad 2626740 2702523 2780370 2858673)) (n (quad 2937439 3018215 3099447 3181142) (quad 3264794 3348901 3433472 3519946))) (n (n (quad 3606875 3694268 3783511 3873208) (quad 3963370 4055328 4147740 4240617)) (n (quad 4335237 4430310 4525849 4623077) (quad 4720758 4818905 4918688 5018923)))) (n (n (n (quad 5119625 5221909 5324645 5427848) (quad 5532580 5637763 5743414 5850540)) (n (quad 5958117 6066162 6175629 6285546) (quad 6395932 6507686 6619890 6732563))) (n (n (quad 6846551 6960988 7075895 7192063) (quad 7308680 7425767 7544062 7662805)) (n (quad 7782019 7902387 8023203 8144490) (quad 8266878 8389713 8513020 8637374)))))) (n (n (n (n (n (quad 8762175 8887448 9013715 9140428) (quad 9267614 9395740 9524312 9653357)) (n (quad 9783289 9913666 10044517 10176201) (quad 10308330 10440933 10574316 10708143))) (n (n (quad 10842445 10977473 11112945 11248892) (quad 11385512 11522575 11660114 11798272)) (n (quad 11936873 12075950 12215593 12355678) (quad 12496240 12637314 12778830 12920823)))) (n (n (n (quad 13063275 13206169 13349488 13493215) (quad 13637334 13781829 13926684 14071884)) (n (quad 14217414 14363259 14509405 14655838) (quad 14802544 14949510 15096723 15244170))) (n (n (quad 15391839 15539718 15687795 15836059) (quad 15984499 16133104 16281864 16430769)) (n (quad 16579809 16728975 16878258 17027649) (quad 17177140 17326723 17476390 17626134))))) (n (n (n (n (quad 17775948 17925825 18075759 18225744) (quad 18375774 18525844 18675949 18826084)) (n (quad 18976245 19126428 19276629 19426845) (quad 19577073 19727310 19877554 20027803))) (n (n (quad 20178055 20328309 20478564 20628819) (quad 20779074 20929329 21079584 21229839)) (n (quad 21380094 21530349 21680604 21830859) (quad 21981114 22131369 22281624 22431879)))) (quadraticTree 5 22582134 150255 0)))) (quadraticTree 8 27390294 150255 0)) (quadraticTree 9 65855574 150255 0))
private def tail105_59 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141245 151522)) (n (quad 162347 173738 185713 198290) (quad 211486 225320 239809 254971))))) (n (n (n (n (quad 270824 287386 304674 322707) (quad 341502 361077 381450 402639)) (n (quad 424661 447535 471278 495908) (quad 521443 547901 575299 603656))) (n (n (quad 632989 663316 694655 727024) (quad 760440 794922 830487 867153)) (n (quad 904938 943860 983936 1025185) (quad 1067624 1111271 1156144 1202261)))) (n (n (n (quad 1249639 1298297 1348252 1399522) (quad 1452125 1506079 1561401 1618110)) (n (quad 1676223 1735758 1796733 1859166) (quad 1923074 1988476 2055389 2123831))) (n (n (quad 2193820 2265374 2338510 2413247) (quad 2489602 2567593 2647238 2728555)) (n (quad 2811561 2896275 2982714 3070896) (quad 3160839 3252561 3346079 3441412)))))) (n (n (n (n (n (quad 3538577 3637592 3738475 3841244) (quad 3945916 4052510 4161043 4271533)) (n (quad 4383998 4498456 4614924 4733421) (quad 4853964 4976571 5101260 5228049))) (n (n (quad 5356955 5487997 5621192 5756558) (quad 5894113 6033875 6175861 6320090)) (n (quad 6466579 6615346 6766409 6919786) (quad 7075494 7233552 7393977 7556787)))) (n (n (n (quad 7722000 7889633 8059703 8232227) (quad 8407221 8584701 8764683 8947182)) (n (quad 9132213 9319791 9509930 9702644) (quad 9897947 10095852 10296372 10499520))) (n (n (quad 10705308 10913748 11124852 11338631) (quad 11555096 11774258 11996127 12220713)) (n (quad 12448026 12678075 12910869 13146417) (quad 13384727 13625807 13869665 14116308))))) (n (n (n (n (quad 14365743 14617977 14873016 15130866) (quad 15391533 15655022 15921338 16190486)) (n (quad 16462470 16737294 17014962 17295477) (quad 17578842 17865060 18154133 18446063))) (n (n (quad 18740852 19038501 19339011 19642383) (quad 19948617 20257713 20569671 20884491)) (n (quad 21202173 21522717 21846123 22172391) (quad 22501521 22833513 23168367 23506083)))) (quadraticTree 5 23846661 343440 2862)))) (quadraticTree 8 36256293 435024 2862)) (quadraticTree 9 241038117 1167696 2862))
private theorem ranks105_59 : buildWUTables 105 59 = (base105_59, tail105_59) := by decide +kernel
private theorem start105_59 : tailBase 105 59 = (150255, 11074986, 9127872, 883543284) := by decide +kernel
private theorem plate105_59 : tailPlate 105 59 = (2862, 199863) := by decide +kernel
def c297_105_59 : Capacity 297 105 59 :=
  ⟨(base105_59, tail105_59),(702621, 122100552, 47701431, 24914226114),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c298_105_59 : Capacity 298 105 59 :=
  ⟨(base105_59, tail105_59),(705483, 122953428, 47901294, 25168383162),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c299_105_59 : Capacity 299 105 59 :=
  ⟨(base105_59, tail105_59),(708345, 123809166, 48101157, 25424248824),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c300_105_59 : Capacity 300 105 59 :=
  ⟨(base105_59, tail105_59),(711207, 124667766, 48301020, 25681828824),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c301_105_59 : Capacity 301 105 59 :=
  ⟨(base105_59, tail105_59),(714069, 125529228, 48500883, 25941128886),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c308_105_59 : Capacity 308 105 59 :=
  ⟨(base105_59, tail105_59),(734103, 131639598, 49899924, 27804871872),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c309_105_59 : Capacity 309 105 59 :=
  ⟨(base105_59, tail105_59),(736965, 132523956, 50099787, 28078138494),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c310_105_59 : Capacity 310 105 59 :=
  ⟨(base105_59, tail105_59),(739827, 133411176, 50299650, 28353176694),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c311_105_59 : Capacity 311 105 59 :=
  ⟨(base105_59, tail105_59),(742689, 134301258, 50499513, 28629992196),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c312_105_59 : Capacity 312 105 59 :=
  ⟨(base105_59, tail105_59),(745551, 135194202, 50699376, 28908590724),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c313_105_59 : Capacity 313 105 59 :=
  ⟨(base105_59, tail105_59),(748413, 136090008, 50899239, 29188978002),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c314_105_59 : Capacity 314 105 59 :=
  ⟨(base105_59, tail105_59),(751275, 136988676, 51099102, 29471159754),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c372_105_59 : Capacity 372 105 59 :=
  ⟨(base105_59, tail105_59),(917271, 194008302, 62691156, 49103921664),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c373_105_59 : Capacity 373 105 59 :=
  ⟨(base105_59, tail105_59),(920133, 195075828, 62891019, 49502108862),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c381_105_59 : Capacity 381 105 59 :=
  ⟨(base105_59, tail105_59),(943029, 203719068, 64489923, 52765052166),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c382_105_59 : Capacity 382 105 59 :=
  ⟨(base105_59, tail105_59),(945891, 204812352, 64689786, 53182686654),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c385_105_59 : Capacity 385 105 59 :=
  ⟨(base105_59, tail105_59),(954477, 208109376, 65289375, 54448749594),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c387_105_59 : Capacity 387 105 59 :=
  ⟨(base105_59, tail105_59),(960201, 210321702, 65689101, 55303815024),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c391_105_59 : Capacity 391 105 59 :=
  ⟨(base105_59, tail105_59),(971649, 214780698, 66488553, 57040608276),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c399_105_59 : Capacity 399 105 59 :=
  ⟨(base105_59, tail105_59),(994545, 223836066, 68087457, 60622126524),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c402_105_59 : Capacity 402 105 59 :=
  ⟨(base105_59, tail105_59),(1003131, 227279052, 68687046, 62002769634),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c403_105_59 : Capacity 403 105 59 :=
  ⟨(base105_59, tail105_59),(1005993, 228432438, 68886909, 62467584192),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c404_105_59 : Capacity 404 105 59 :=
  ⟨(base105_59, tail105_59),(1008855, 229588686, 69086772, 62934708384),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c405_105_59 : Capacity 405 105 59 :=
  ⟨(base105_59, tail105_59),(1011717, 230747796, 69286635, 63404147934),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c406_105_59 : Capacity 406 105 59 :=
  ⟨(base105_59, tail105_59),(1014579, 231909768, 69486498, 63875908566),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c407_105_59 : Capacity 407 105 59 :=
  ⟨(base105_59, tail105_59),(1017441, 233074602, 69686361, 64349996004),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c408_105_59 : Capacity 408 105 59 :=
  ⟨(base105_59, tail105_59),(1020303, 234242298, 69886224, 64826415972),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c409_105_59 : Capacity 409 105 59 :=
  ⟨(base105_59, tail105_59),(1023165, 235412856, 70086087, 65305174194),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c412_105_59 : Capacity 412 105 59 :=
  ⟨(base105_59, tail105_59),(1031751, 238941702, 70685676, 66755535624),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c413_105_59 : Capacity 413 105 59 :=
  ⟨(base105_59, tail105_59),(1034613, 240123708, 70885539, 67243704102),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c414_105_59 : Capacity 414 105 59 :=
  ⟨(base105_59, tail105_59),(1037475, 241308576, 71085402, 67734239454),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c415_105_59 : Capacity 415 105 59 :=
  ⟨(base105_59, tail105_59),(1040337, 242496306, 71285265, 68227147404),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c420_105_59 : Capacity 420 105 59 :=
  ⟨(base105_59, tail105_59),(1054647, 248477886, 72284580, 70727476464),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩
def c422_105_59 : Capacity 422 105 59 :=
  ⟨(base105_59, tail105_59),(1060371, 250890552, 72684306, 71744416614),ranks105_59,
    statsWU_of_cached (by decide) start105_59 plate105_59 (by decide +kernel),by decide⟩

private def base104_54 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2808 5667 8576) (quad 14289 20101 26010 34716)) (n (quad 43566 52557 64335 76299) (quad 88445 103365 118510 133875))) (n (n (quad 151998 170382 189021 210399) (quad 232071 254030 278706 303706)) (n (quad 329022 357030 385389 414090) (quad 445455 477195 509300 544038)))) (n (n (n (quad 579172 614691 652809 691341) (quad 730275 771771 813696 856037)) (n (quad 900900 946204 991935 1040145) (quad 1088805 1137900 1189428 1241412))) (n (n (quad 1293836 1348644 1403911 1459620) (quad 1517661 1576161 1635103 1696324)) (n (quad 1758004 1820126 1884474 1949281) (quad 2014530 2081952 2149833 2218156))))) (n (n (n (n (quad 2288599 2359501 2430845 2504256) (quad 2578126 2652438 2728764 2805549)) (n (quad 2882776 2961964 3041611 3121700) (quad 3203697 3286153 3369051 3453804))) (n (n (quad 3539016 3624670 3712126 3800041) (quad 3888398 3978504 4069069 4160076)) (n (quad 4252779 4345941 4439545 4534792) (quad 4630498 4726646 4824384 4922581)))) (n (n (n (quad 5021220 5121396 5222031 5323108) (quad 5425669 5528689 5632151 5737044)) (n (quad 5842396 5948190 6055362 6162993) (quad 6271066 6380464 6490321 6600620))) (n (n (quad 6712191 6824221 6936693 7050384) (quad 7164534 7279126 7394884 7511101)) (n (quad 7627760 7745532 7863763 7982436) (quad 8102169 8222361 8342995 8464636)))))) (n (n (n (n (n (quad 8586736 8709278 8832774 8956729) (quad 9081126 9206424 9332181 9458380)) (n (quad 9585427 9712933 9840881 9969624) (quad 10098826 10228470 10358856 10489701))) (n (n (quad 10620988 10752964 10885399 11018276) (quad 11151789 11285761 11420175 11555172)) (n (quad 11690628 11826526 11962954 12099841) (quad 12237170 12374976 12513241 12651948)))) (n (n (n (quad 12791080 12930620 13070552 13210860) (quad 13351528 13492541 13633884 13775542)) (n (quad 13917501 14059747 14202266 14345045) (quad 14488071 14631331 14774813 14918505))) (n (n (quad 15062395 15206472 15350725 15495143) (quad 15639716 15784434 15929287 16074266)) (n (quad 16219362 16364566 16509870 16655266) (quad 16800746 16946303 17091930 17237620))))) (n (n (n (n (quad 17383367 17529165 17675008 17820891) (quad 17966809 18112757 18258731 18404727)) (n (quad 18550741 18696770 18842811 18988861) (quad 19134918 19280980 19427045 19573112))) (quadraticTree 4 19719180 146068 0)) (quadraticTree 5 22056268 146068 0)))) (quadraticTree 8 26730444 146068 0)) (quadraticTree 9 64123852 146068 0))
private def tail104_54 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141245 151521)) (n (quad 162345 173734 185706 198279) (quad 211470 225297 239778 254930))))) (n (n (n (n (quad 270771 287319 304591 322605) (quad 341379 360930 381276 402435)) (n (quad 424424 447261 470964 495550) (quad 521037 547443 574785 603081))) (n (n (quad 632349 662606 693870 726159) (quad 759490 793881 829350 865914)) (n (quad 903591 942399 982355 1023477) (quad 1065783 1109290 1154016 1199979)))) (n (n (n (quad 1247196 1295685 1345464 1396550) (quad 1448961 1502715 1557829 1614321)) (n (quad 1672209 1731510 1792242 1854423) (quad 1918070 1983201 2049834 2117986))) (n (n (quad 2187675 2258919 2331735 2406141) (quad 2482155 2559794 2639076 2720019)) (n (quad 2802640 2886957 2972988 3060750) (quad 3150261 3241539 3334601 3429465)))))) (n (n (n (n (n (quad 3526149 3624670 3725046 3827295) (quad 3931434 4037481 4145454 4255370)) (n (quad 4367247 4481103 4596955 4714821) (quad 4834719 4956666 5080680 5206779))) (n (n (quad 5334980 5465301 5597760 5732374) (quad 5869161 6008139 6149325 6292737)) (n (quad 6438393 6586310 6736506 6888999) (quad 7043806 7200945 7360434 7522290)))) (n (n (n (quad 7686530 7853171 8022229 8193720) (quad 8367660 8544064 8722947 8904324)) (n (quad 9088209 9274616 9463559 9655051) (quad 9849105 10045734 10244950 10446765))) (n (n (quad 10651191 10858239 11067920 11280245) (quad 11495224 11712867 11933184 12156184)) (n (quad 12381876 12610269 12841371 13075190) (quad 13311734 13551010 13793025 14037786))))) (n (n (n (n (quad 14285299 14535570 14788605 15044409) (quad 15302987 15564344 15828484 16095411)) (n (quad 16365129 16637641 16912950 17191059) (quad 17471970 17755685 18042206 18331534))) (quadraticTree 4 18623670 294945 2809)) (quadraticTree 5 23679870 339889 2809)))) (quadraticTree 8 35949582 429777 2809)) (quadraticTree 9 237658254 1148881 2809))
private theorem ranks104_54 : buildWUTables 104 54 = (base104_54, tail104_54) := by decide +kernel
private theorem start104_54 : tailBase 104 54 = (146068, 10662964, 8788884, 842520224) := by decide +kernel
private theorem plate104_54 : tailPlate 104 54 = (2809, 194298) := by decide +kernel
def c311_104_54 : Capacity 311 104 54 :=
  ⟨(base104_54, tail104_54),(730340, 131899404, 49202868, 28105528152),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩
def c362_104_54 : Capacity 362 104 54 :=
  ⟨(base104_54, tail104_54),(873599, 180177687, 59112066, 44406348973),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩
def c367_104_54 : Capacity 367 104 54 :=
  ⟨(base104_54, tail104_54),(887644, 185304112, 60083556, 46277522188),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩
def c368_104_54 : Capacity 368 104 54 :=
  ⟨(base104_54, tail104_54),(890453, 186337824, 60277854, 46657928204),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩
def c369_104_54 : Capacity 369 104 54 :=
  ⟨(base104_54, tail104_54),(893262, 187374345, 60472152, 47040404453),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩
def c370_104_54 : Capacity 370 104 54 :=
  ⟨(base104_54, tail104_54),(896071, 188413675, 60666450, 47424956553),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩
def c372_104_54 : Capacity 372 104 54 :=
  ⟨(base104_54, tail104_54),(901689, 190500762, 61055046, 48200310778),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩
def c373_104_54 : Capacity 373 104 54 :=
  ⟨(base104_54, tail104_54),(904498, 191548519, 61249344, 48591124139),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩
def c374_104_54 : Capacity 374 104 54 :=
  ⟨(base104_54, tail104_54),(907307, 192599085, 61443642, 48984035823),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩
def c380_104_54 : Capacity 380 104 54 :=
  ⟨(base104_54, tail104_54),(924161, 198961470, 62609430, 51385885318),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩
def c381_104_54 : Capacity 381 104 54 :=
  ⟨(base104_54, tail104_54),(926970, 200031699, 62803728, 51793642567),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩
def c382_104_54 : Capacity 382 104 54 :=
  ⟨(base104_54, tail104_54),(929779, 201104737, 62998026, 52203543083),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩
def c415_104_54 : Capacity 415 104 54 :=
  ⟨(base104_54, tail104_54),(1022476, 238090840, 69409860, 66969402708),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩
def c416_104_54 : Capacity 416 104 54 :=
  ⟨(base104_54, tail104_54),(1025285, 239259384, 69604158, 67455517012),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩
def c417_104_54 : Capacity 417 104 54 :=
  ⟨(base104_54, tail104_54),(1028094, 240430737, 69798456, 67943971213),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩
def c418_104_54 : Capacity 418 104 54 :=
  ⟨(base104_54, tail104_54),(1030903, 241604899, 69992754, 68434770929),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩
def c419_104_54 : Capacity 419 104 54 :=
  ⟨(base104_54, tail104_54),(1033712, 242781870, 70187052, 68927921778),ranks104_54,
    statsWU_of_cached (by decide) start104_54 plate104_54 (by decide +kernel),by decide⟩

private def base91_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2161 4366 6615) (quad 11021 15512 20088 26814)) (n (quad 33663 40635 49747 59017) (quad 68445 80000 91745 103680))) (n (n (quad 117726 131991 146475 163051) (quad 179872 196938 216074 235478)) (n (quad 255150 276867 298872 321165) (quad 345475 370090 395010 421916)))) (n (n (n (quad 449141 476685 506181 536007) (quad 566163 598234 630643 663390)) (n (quad 698012 732977 768285 805425) (quad 842910 880740 920356 960317))) (n (n (quad 1000623 1042669 1085059 1127795) (quad 1172224 1216997 1262116 1308882)) (n (quad 1355991 1403447 1452503 1501902) (quad 1551648 1602948 1654590 1706580))))) (n (n (n (n (quad 1760077 1813916 1868103 1923751) (quad 1979740 2036078 2093830 2151923)) (n (quad 2210365 2270175 2330325 2390825) (quad 2452646 2514807 2577318 2641104))) (n (n (quad 2705229 2769705 2835409 2901452) (quad 2967846 3035422 3103336 3171602)) (n (quad 3241003 3310742 3380833 3452013) (quad 3523530 3595400 3668312 3741561)))) (n (n (n (quad 3815163 3889761 3964695 4039983) (quad 4116220 4192793 4269720 4347550)) (n (quad 4425715 4504235 4583611 4663322) (quad 4743388 4824264 4905474 4987040))) (n (n (quad 5069369 5152032 5235051 5318787) (quad 5402856 5487282 5572378 5657807)) (n (quad 5743593 5830003 5916745 6003845) (quad 6091522 6179531 6267898 6356796)))))) (n (n (n (n (n (quad 6446025 6535613 6625685 6716088) (quad 6806850 6898050 6989580 7081470)) (n (quad 7173751 7266362 7359333 7452649) (quad 7546295 7640256 7734518 7829067))) (n (n (quad 7923889 8018971 8114300 8209863) (quad 8305648 8401643 8497836 8594216)) (n (quad 8690772 8787493 8884369 8981390) (quad 9078546 9175828 9273227 9370734)))) (n (n (n (quad 9468341 9566040 9663823 9761683) (quad 9859613 9957606 10055656 10153757)) (n (quad 10251903 10350089 10448310 10546561) (quad 10644838 10743137 10841454 10939786))) (n (n (quad 11038130 11136483 11234843 11333208) (quad 11431576 11529946 11628317 11726688)) (n (quad 11825059 11923430 12021801 12120172) (quad 12218543 12316914 12415285 12513656))))) (quadraticTree 6 12612027 98371 0))) (quadraticTree 8 18907771 98371 0)) (quadraticTree 9 44090747 98371 0))
private def tail91_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83163))) (n (n (quad 90097 97453 105247 113494) (quad 122210 131410 141110 151325)) (n (quad 162071 173363 185217 197648) (quad 210672 224304 238560 253455))))) (n (n (n (n (quad 269005 285225 302131 319738) (quad 338062 357118 376922 397489)) (n (quad 418835 440975 463925 487700) (quad 512316 537788 564132 591363))) (n (n (quad 619497 648549 678535 709470) (quad 741370 774250 808126 843013)) (n (quad 878927 915883 953897 992984) (quad 1033160 1074440 1116840 1160375)))) (n (n (n (quad 1205061 1250913 1297947 1346178) (quad 1395622 1446294 1498210 1551385)) (n (quad 1605835 1661575 1718621 1776988) (quad 1836692 1897748 1960172 2023979))) (n (n (quad 2089185 2155805 2223855 2293350) (quad 2364306 2436738 2510662 2586093)) (n (quad 2663047 2741539 2821585 2903200) (quad 2986400 3071200 3157616 3245663)))))) (n (n (n (n (n (quad 3335357 3426713 3519747 3614474) (quad 3710910 3809070 3908970 4010625)) (n (quad 4114051 4219263 4326277 4435108) (quad 4545771 4658281 4772652 4888898))) (n (n (quad 5007033 5127070 5249022 5372902) (quad 5498722 5626494 5756230 5887941)) (n (quad 6021638 6157332 6295033 6434751) (quad 6576496 6720277 6866103 7013983)))) (n (n (n (quad 7163925 7315937 7470027 7626202) (quad 7784469 7944835 8107306 8271888)) (n (quad 8438587 8607408 8778356 8951436) (quad 9126652 9304008 9483508 9665155))) (n (n (quad 9848952 10034902 10223007 10413269) (quad 10605690 10800271 10997013 11195917)) (n (quad 11396983 11600211 11805601 12013153) (quad 12222867 12434743 12648781 12864981))))) (quadraticTree 6 13083343 220524 2162))) (quadraticTree 8 31555471 358892 2162)) (quadraticTree 9 193999503 912364 2162))
private theorem ranks91_45 : buildWUTables 91 45 = (base91_45, tail91_45) := by decide +kernel
private theorem start91_45 : tailBase 91 45 = (98371, 6275205, 5172585, 433443165) := by decide +kernel
private theorem plate91_45 : tailPlate 91 45 = (2162, 130801) := by decide +kernel
def c241_91_45 : Capacity 241 91 45 :=
  ⟨(base91_45, tail91_45),(424833, 60467897, 24923536, 10049707837),ranks91_45,
    statsWU_of_cached (by decide) start91_45 plate91_45 (by decide +kernel),by decide⟩
def c242_91_45 : Capacity 242 91 45 :=
  ⟨(base91_45, tail91_45),(426995, 60991101, 25054337, 10176323205),ranks91_45,
    statsWU_of_cached (by decide) start91_45 plate91_45 (by decide +kernel),by decide⟩
def c243_91_45 : Capacity 243 91 45 :=
  ⟨(base91_45, tail91_45),(429157, 61516467, 25185138, 10303987143),ranks91_45,
    statsWU_of_cached (by decide) start91_45 plate91_45 (by decide +kernel),by decide⟩
def c250_91_45 : Capacity 250 91 45 :=
  ⟨(base91_45, tail91_45),(444291, 65254565, 26100745, 11227357885),ranks91_45,
    statsWU_of_cached (by decide) start91_45 plate91_45 (by decide +kernel),by decide⟩
def c254_91_45 : Capacity 254 91 45 :=
  ⟨(base91_45, tail91_45),(452939, 67438185, 26623949, 11778732745),ranks91_45,
    statsWU_of_cached (by decide) start91_45 plate91_45 (by decide +kernel),by decide⟩
def c263_91_45 : Capacity 263 91 45 :=
  ⟨(base91_45, tail91_45),(472397, 72477807, 27801158, 13084124563),ranks91_45,
    statsWU_of_cached (by decide) start91_45 plate91_45 (by decide +kernel),by decide⟩
def c283_91_45 : Capacity 283 91 45 :=
  ⟨(base91_45, tail91_45),(515637, 84303947, 30417178, 16320011583),ranks91_45,
    statsWU_of_cached (by decide) start91_45 plate91_45 (by decide +kernel),by decide⟩
def c284_91_45 : Capacity 284 91 45 :=
  ⟨(base91_45, tail91_45),(517799, 84917955, 30547979, 16494389855),ranks91_45,
    statsWU_of_cached (by decide) start91_45 plate91_45 (by decide +kernel),by decide⟩
def c285_91_45 : Capacity 285 91 45 :=
  ⟨(base91_45, tail91_45),(519961, 85534125, 30678780, 16669998305),ranks91_45,
    statsWU_of_cached (by decide) start91_45 plate91_45 (by decide +kernel),by decide⟩
def c286_91_45 : Capacity 286 91 45 :=
  ⟨(base91_45, tail91_45),(522123, 86152457, 30809581, 16846841257),ranks91_45,
    statsWU_of_cached (by decide) start91_45 plate91_45 (by decide +kernel),by decide⟩
def c287_91_45 : Capacity 287 91 45 :=
  ⟨(base91_45, tail91_45),(524285, 86772951, 30940382, 17024923035),ranks91_45,
    statsWU_of_cached (by decide) start91_45 plate91_45 (by decide +kernel),by decide⟩
def c288_91_45 : Capacity 288 91 45 :=
  ⟨(base91_45, tail91_45),(526447, 87395607, 31071183, 17204247963),ranks91_45,
    statsWU_of_cached (by decide) start91_45 plate91_45 (by decide +kernel),by decide⟩
def c294_91_45 : Capacity 294 91 45 :=
  ⟨(base91_45, tail91_45),(539419, 91176945, 31855989, 18306545825),ranks91_45,
    statsWU_of_cached (by decide) start91_45 plate91_45 (by decide +kernel),by decide⟩
def c337_91_45 : Capacity 337 91 45 :=
  ⟨(base91_45, tail91_45),(632385, 120554201, 37480432, 27604075485),ranks91_45,
    statsWU_of_cached (by decide) start91_45 plate91_45 (by decide +kernel),by decide⟩
def c366_91_45 : Capacity 366 91 45 :=
  ⟨(base91_45, tail91_45),(695083, 142623897, 41273661, 35376997337),ranks91_45,
    statsWU_of_cached (by decide) start91_45 plate91_45 (by decide +kernel),by decide⟩
private def base162_75 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 6687 13448 20294) (quad 33812 47486 61317 81812)) (n (quad 102533 123489 151090 178992) (quad 207197 242032 277234 312810))) (n (n (quad 354993 397611 440667 490308) (quad 540446 591086 648284 706040)) (n (quad 764358 829205 894668 960750) (quad 1033329 1106579 1180502 1260887)))) (n (n (n (quad 1341995 1423827 1512083 1601111) (quad 1690911 1787094 1884095 1981913)) (n (quad 2086070 2191088 2296965 2409134) (quad 2522204 2636172 2756382 2877530))) (n (n (quad 2999612 3127883 3257126 3387336) (quad 3523679 3661025 3799368 3943785)) (n (quad 4089233 4235705 4388189 4541729) (quad 4696317 4856852 5018465 5181147))))) (n (n (n (n (quad 5349708 5519366 5690111 5866664) (quad 6044330 6223098 6407600 6593228)) (n (quad 6779970 6972369 7165904 7360562) (quad 7560797 7762176 7964685 8172691))) (n (n (quad 8381847 8592141 8807849 9024715) (quad 9242723 9466065 9690568 9916221)) (n (quad 10147122 10379192 10612413 10850802) (quad 11090360 11331077 11576873 11823846)))) (n (n (n (quad 12071976 12325105 12579408 12834876) (quad 13095251 13356808 13619526 13887071)) (n (quad 14155794 14425686 14700313 14976126) (quad 15253104 15534737 15817552 16101540))) (n (n (quad 16390091 16679832 16970742 17266135) (quad 17562714 17860470 18162617 18465958)) (n (quad 18770472 19079297 19389312 19700508) (quad 20015923 20332536 20650326 20972255)))))) (n (n (n (n (n (quad 21295378 21619686 21948041 22277598) (quad 22608336 22943041 23278944 23616036)) (n (quad 23957003 24299176 24642534 24989687) (quad 25338042 25687590 26040841 26395302))) (n (n (quad 26750952 27110225 27470704 27832380) (quad 28197587 28564008 28931622 29302687)) (n (quad 29674962 30048438 30425273 30803326) (quad 31182576 31565105 31948848 32333796)))) (n (n (n (quad 32721931 33111288 33501846 33895511) (quad 34290394 34686486 35085593 35485926)) (n (quad 35887464 36291937 36697632 37104540) (quad 37514291 37925272 38337462 38752415))) (n (n (quad 39168594 39585990 40006057 40427358) (quad 40849872 41274977 41701312 42128868)) (n (quad 42558923 42990216 43422726 43857655) (quad 44293818 44731206 45170921 45611878))))) (n (n (n (n (quad 46054056 46498481 46944144 47391036) (quad 47840083 48290376 48741894 49195487)) (n (quad 49650322 50106390 50564441 51023742) (quad 51484272 51946705 52410384 52875300))) (n (n (quad 53342027 53810008 54279222 54750167) (quad 55222362 55695798 56170873 56647206)) (n (quad 57124776 57603905 58084288 58565916) (quad 59049011 59533368 60018966 60505951)))) (n (n (n (quad 60994194 61483686 61974473 62466526) (quad 62959824 63454337 63950113 64447054)) (n (quad 64945207 65444544 65945043 66446675) (quad 66949489 67453386 67958414 68464546))) (n (n (quad 68971759 69480025 69989394 70499766) (quad 71011190 71523640 72037092 72551519)) (n (quad 73066972 73583350 74100703 74619006) (quad 75138234 75658362 76179366 76701222))))))) (n (n (n (n (n (n (quad 77223906 77747395 78271666 78796696) (quad 79322463 79848945 80376120 80903967)) (n (quad 81432465 81961593 82491331 83021659) (quad 83552557 84084006 84615987 85148481))) (n (n (quad 85681470 86214936 86748861 87283228) (quad 87818020 88353220 88888812 89424780)) (n (quad 89961108 90497781 91034784 91572102) (quad 92109721 92647627 93185806 93724245)))) (n (n (n (quad 94262931 94801851 95340993 95880345) (quad 96419895 96959632 97499545 98039623)) (n (quad 98579856 99120234 99660747 100201386) (quad 100742142 101283006 101823970 102365026))) (n (n (quad 102906166 103447383 103988670 104530020) (quad 105071427 105612885 106154388 106695931)) (n (quad 107237509 107779117 108320751 108862407) (quad 109404081 109945770 110487471 111029181))))) (n (n (n (n (quad 111570898 112112620 112654345 113196072) (quad 113737800 114279528 114821256 115362984)) (quadraticTree 3 115904712 541728 0)) (quadraticTree 4 120238536 541728 0)) (quadraticTree 5 128906184 541728 0))) (quadraticTree 7 146241480 541728 0))) (quadraticTree 9 215582664 541728 0))
private def tail162_75 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305371 323610) (quad 342654 362526 383250 404850)) (n (quad 427350 450775 475150 500500) (quad 526851 554228 582657 612163))) (n (n (quad 642773 674511 707405 741479) (quad 776761 813275 851050 890109)) (n (quad 930482 972192 1015269 1059736) (quad 1105624 1152955 1201761 1252064)))) (n (n (n (quad 1303896 1357279 1412246 1468818) (quad 1527029 1586900 1648464 1711743)) (n (quad 1776770 1843566 1912165 1982588) (quad 2054868 2129027 2205098 2283102))) (n (n (quad 2363073 2445032 2529012 2615035) (quad 2703134 2793330 2885657 2980136)) (n (quad 3076800 3175671 3276782 3380154) (quad 3485821 3593804 3704136 3816839)))))) (n (n (n (n (n (quad 3931946 4049478 4169469 4291940) (quad 4416924 4544443 4674530 4807206)) (n (quad 4942505 5080448 5221068 5364387) (quad 5510438 5659242 5810833 5965232))) (n (n (quad 6122472 6282575 6445574 6611490) (quad 6780357 6952196 7127040 7304911)) (n (quad 7485842 7669854 7856981 8047244) (quad 8240676 8437299 8637146 8840238)))) (n (n (n (quad 9046609 9256280 9469284 9685643) (quad 9905390 10128546 10355145 10585208)) (n (quad 10818768 11055847 11296478 11540682) (quad 11788493 12039932 12295032 12553815))) (n (n (quad 12816314 13082550 13352557 13626356) (quad 13903980 14185451 14470802 14760054)) (n (quad 15053241 15350384 15651516 15956659) (quad 16265846 16579098 16896449 17217920))))) (n (n (n (n (quad 17543544 17873343 18207350 18545586) (quad 18888085 19234868 19585968 19941407)) (n (quad 20301218 20665422 21034053 21407132) (quad 21784692 22166755 22553354 22944510))) (n (n (quad 23340257 23740616 24145620 24555291) (quad 24969662 25388754 25812601 26241224)) (n (quad 26674656 27112919 27556046 28004058) (quad 28456989 28914860 29377704 29845543)))) (n (n (n (quad 30318410 30796326 31279325 31767428) (quad 32260668 32759067 33262657 33771460)) (n (quad 34285508 34804823 35329436 35859370) (quad 36394655 36935314 37481377 38032867))) (n (n (quad 38589813 39152239 39720173 40293639) (quad 40872665 41457275 42047496 42643353)) (n (quad 43244872 43852078 44464997 45083654) (quad 45708074 46338282 46974302 47616158))))))) (n (n (n (n (n (n (quad 48263874 48917473 49576978 50242412) (quad 50913797 51591155 52274508 52963877)) (n (quad 53659283 54360747 55068289 55781929) (quad 56501687 57227582 57959633 58697859))) (n (n (quad 59442278 60192908 60949767 61712872) (quad 62482240 63257888 64039832 64828088)) (n (quad 65622672 66423599 67230884 68044542) (quad 68864587 69691033 70523894 71363183)))) (n (n (n (quad 72208913 73061097 73919747 74784875) (quad 75656493 76534612 77419243 78310397)) (n (quad 79208084 80112314 81023097 81940442) (quad 82864358 83794854 84731938 85675618))) (n (n (quad 86625902 87582797 88546310 89516448) (quad 90493217 91476623 92466672 93463369)) (n (quad 94466719 95476727 96493397 97516733) (quad 98546739 99583418 100626773 101676807))))) (n (n (n (n (quad 102733522 103796920 104867003 105943772) (quad 107027228 108117372 109214204 110317724)) (quadraticTree 3 111427932 1116896 6688)) (quadraticTree 4 120550364 1170400 6688)) (quadraticTree 5 140079324 1277408 6688))) (quadraticTree 7 184273628 1491424 6688))) (quadraticTree 9 429535964 2347488 6688))
private theorem ranks162_75 : buildWUTables 162 75 = (base162_75, tail162_75) := by decide +kernel
private theorem start162_75 : tailBase 162 75 = (541728, 61782072, 50735586, 7621094712) := by decide +kernel
private theorem plate162_75 : tailPlate 162 75 = (6688, 719378) := by decide +kernel
def c570_162_75 : Capacity 570 162 75 :=
  ⟨(base162_75, tail162_75),(3277120, 1062935544, 344961188, 412174629944),ranks162_75,
    statsWU_of_cached (by decide) start162_75 plate162_75 (by decide +kernel),by decide⟩

end
end Koala7049
