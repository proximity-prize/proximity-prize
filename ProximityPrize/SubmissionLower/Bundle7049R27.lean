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

private def base128_62 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4220 8501 12846) (quad 21404 30084 38887 51895)) (n (quad 65082 78449 96010 113804) (quad 131832 154040 176532 199309))) (n (n (quad 226249 253521 281126 312874) (quad 344999 377502 414125 451167)) (n (quad 488629 530185 572199 614672) (quad 661210 708242 755769 807329)))) (n (n (n (quad 859416 912031 968644 1025814) (quad 1083542 1145230 1207502 1270359)) (n (quad 1337135 1404519 1472512 1544380) (quad 1616877 1690004 1766959 1844561))) (n (n (quad 1922811 2004839 2087529 2170882) (quad 2257960 2345712 2434139 2526235)) (n (quad 2619014 2712477 2809550 2907312) (quad 3005764 3107764 3210456 3313841))))) (n (n (n (n (quad 3420710 3528272 3636530 3748206) (quad 3860577 3973644 4090065 4207179)) (n (quad 4324992 4446091 4567885 4690377) (quad 4816091 4942498 5069606 5199868))) (n (n (quad 5330825 5462482 5597229 5732669) (quad 5868812 6007977 6147837 6288399)) (n (quad 6431919 6576132 6721050 6868858) (quad 7017361 7166568 7318601 7471327)))) (n (n (n (quad 7624760 7780951 7937837 8095429) (quad 8255715 8416694 8578382 8742696)) (n (quad 8907705 9073422 9241701 9410673) (quad 9580356 9752533 9925405 10098987))) (n (n (quad 10274999 10451704 10629122 10808902) (quad 10989377 11170564 11354049 11538227)) (n (quad 11723120 11910243 12098061 12286593) (quad 12477291 12668682 12860790 13054996)))))) (n (n (n (n (n (quad 13249897 13445514 13643165 13841509) (quad 14040572 14241601 14443325 14645767)) (n (quad 14850111 15055148 15260906 15468498) (quad 15676785 15885792 16096569 16308039))) (n (n (quad 16520232 16734127 16948717 17164029) (quad 17380979 17598622 17816990 18036928)) (n (quad 18257561 18478918 18701781 18925337) (quad 19149620 19375341 19601757 19828899)))) (n (n (n (quad 20057415 20286624 20516562 20747806) (quad 20979745 21212412 21446321 21680923)) (n (quad 21916256 22152763 22389965 22627897) (quad 22866939 23106674 23347142 23588652))) (n (n (quad 23830857 24073794 24317709 24562317) (quad 24807660 25053913 25300861 25548543)) (n (quad 25797071 26046292 26296250 26546986) (quad 26798417 27050584 27303465 27557040))))) (n (n (n (n (quad 27811287 28066248 28321839 28578102) (quad 28835016 29092560 29350714 29609458)) (n (quad 29868772 30128637 30389034 30649944) (quad 30911349 31173231 31435572 31698355))) (n (n (quad 31961563 32225179 32489187 32753571) (quad 33018315 33283404 33548823 33814557)) (n (quad 34080592 34346914 34613509 34880364) (quad 35147466 35414802 35682360 35950128)))) (n (n (n (quad 36218094 36486247 36754576 37023070) (quad 37291719 37560513 37829442 38098497)) (n (quad 38367669 38636949 38906329 39175801) (quad 39445357 39714990 39984693 40254459))) (n (n (quad 40524282 40794156 41064075 41334034) (quad 41604028 41874052 42144102 42414174)) (n (quad 42684264 42954369 43224486 43494612) (quad 43764745 44034883 44305024 44575167))))))) (quadraticTree 8 44845311 270144 0)) (quadraticTree 9 114002175 270144 0))
private def tail128_62 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271215 287911 305363 323594) (quad 342624 362476 383170 404730)) (n (quad 427175 450529 474812 500047) (quad 526254 553457 581675 610932))) (n (n (quad 641248 672646 705146 738772) (quad 773543 809483 846612 884953)) (n (quad 924526 965355 1007459 1050862) (quad 1095584 1141648 1189074 1237886)))) (n (n (n (quad 1288103 1339749 1392844 1447411) (quad 1503470 1561045 1620155 1680824)) (n (quad 1743072 1806922 1872394 1939512) (quad 2008295 2078767 2150948 2224861))) (n (n (quad 2300526 2377967 2457203 2538258) (quad 2621152 2705908 2792546 2881090)) (n (quad 2971559 3063977 3158364 3254743) (quad 3353134 3453561 3556043 3660604)))))) (n (n (n (n (n (quad 3767264 3876046 3986970 4100060) (quad 4215335 4332819 4452532 4574497)) (n (quad 4698734 4825267 4954115 5085302) (quad 5218848 5354776 5493106 5633862))) (n (n (quad 5777063 5922733 6070892 6221563) (quad 6374766 6530525 6688859 6849792)) (n (quad 7013344 7179538 7348394 7519936) (quad 7694183 7871159 8050884 8233381)))) (n (n (n (quad 8418670 8606775 8797715 8991514) (quad 9188192 9387772 9590274 9795722)) (n (quad 10004135 10215537 10429948 10647391) (quad 10867886 11091457 11318123 11547908))) (n (n (quad 11780832 12016918 12256186 12498660) (quad 12744359 12993307 13245524 13501033)) (n (quad 13759854 14022011 14287523 14556414) (quad 14828704 15104416 15383570 15666189))))) (n (n (n (n (quad 15952293 16241904 16535043 16831731) (quad 17131989 17435838 17743298 18054389)) (n (quad 18369131 18687543 19009644 19335453) (quad 19664988 19998267 20335308 20676128))) (n (n (quad 21020744 21369173 21721431 22077534) (quad 22437498 22801338 23169069 23540706)) (n (quad 23916263 24295754 24679193 25066593) (quad 25457967 25853328 26252688 26656059)))) (n (n (n (quad 27063453 27474881 27890354 28309883) (quad 28733478 29161149 29592906 30028758)) (n (quad 30468714 30912783 31360973 31813292) (quad 32269748 32730348 33195099 33664008))) (n (n (quad 34137081 34614324 35095743 35581343) (quad 36071129 36565106 37063278 37565649)) (n (quad 38072223 38583003 39097992 39617193) (quad 40140608 40668239 41200088 41736156))))))) (quadraticTree 8 42276444 544509 4221)) (quadraticTree 9 319444188 1625085 4221))
private theorem ranks128_62 : buildWUTables 128 62 = (base128_62, tail128_62) := by decide +kernel
private theorem start128_62 : tailBase 128 62 = (270144, 24311553, 20022786, 2367093183) := by decide +kernel
private theorem plate128_62 : tailPlate 128 62 = (4221, 359331) := by decide +kernel
def c323_128_62 : Capacity 323 128 62 :=
  ⟨(base128_62, tail128_62),(1097460, 210871311, 90451662, 47084763957),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c332_128_62 : Capacity 332 128 62 :=
  ⟨(base128_62, tail128_62),(1135449, 223331703, 93685641, 51172025793),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c333_128_62 : Capacity 333 128 62 :=
  ⟨(base128_62, tail128_62),(1139670, 224737296, 94044972, 51640088262),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c334_128_62 : Capacity 334 128 62 :=
  ⟨(base128_62, tail128_62),(1143891, 226147110, 94404303, 52110966138),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c336_128_62 : Capacity 336 128 62 :=
  ⟨(base128_62, tail128_62),(1152333, 228979401, 95122965, 53061201879),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c338_128_62 : Capacity 338 128 62 :=
  ⟨(base128_62, tail128_62),(1160775, 231828576, 95841627, 54022800552),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c339_128_62 : Capacity 339 128 62 :=
  ⟨(base128_62, tail128_62),(1164996, 233259495, 96200958, 54507882093),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c343_128_62 : Capacity 343 128 62 :=
  ⟨(base128_62, tail128_62),(1181880, 239025381, 97638282, 56476953267),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c344_128_62 : Capacity 344 128 62 :=
  ⟨(base128_62, tail128_62),(1186101, 240477405, 97997613, 56976449523),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c345_128_62 : Capacity 345 128 62 :=
  ⟨(base128_62, tail128_62),(1190322, 241933650, 98356944, 57478854048),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c346_128_62 : Capacity 346 128 62 :=
  ⟨(base128_62, tail128_62),(1194543, 243394116, 98716275, 57984175284),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c347_128_62 : Capacity 347 128 62 :=
  ⟨(base128_62, tail128_62),(1198764, 244858803, 99075606, 58492421673),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c350_128_62 : Capacity 350 128 62 :=
  ⟨(base128_62, tail128_62),(1211427, 249278190, 100153599, 60034796178),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c351_128_62 : Capacity 351 128 62 :=
  ⟨(base128_62, tail128_62),(1215648, 250759761, 100512930, 60554827599),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c353_128_62 : Capacity 353 128 62 :=
  ⟨(base128_62, tail128_62),(1224090, 253735566, 101231592, 61603800972),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c354_128_62 : Capacity 354 128 62 :=
  ⟨(base128_62, tail128_62),(1228311, 255229800, 101590923, 62132759808),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c358_128_62 : Capacity 358 128 62 :=
  ⟨(base128_62, tail128_62),(1245195, 261248946, 103028247, 64278606462),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c359_128_62 : Capacity 359 128 62 :=
  ⟨(base128_62, tail128_62),(1249416, 262764285, 103387578, 64822613163),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c364_128_62 : Capacity 364 128 62 :=
  ⟨(base128_62, tail128_62),(1270521, 270404295, 105184233, 67588338993),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c367_128_62 : Capacity 367 128 62 :=
  ⟨(base128_62, tail128_62),(1283184, 275038953, 106262226, 69284632263),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c371_128_62 : Capacity 371 128 62 :=
  ⟨(base128_62, tail128_62),(1300068, 281277591, 107699550, 71589830109),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c374_128_62 : Capacity 374 128 62 :=
  ⟨(base128_62, tail128_62),(1312731, 286000890, 108777543, 73351629078),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c376_128_62 : Capacity 376 128 62 :=
  ⟨(base128_62, tail128_62),(1321173, 289170861, 109496205, 74541955299),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c377_128_62 : Capacity 377 128 62 :=
  ⟨(base128_62, tail128_62),(1325394, 290762178, 109855536, 75141881808),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c378_128_62 : Capacity 378 128 62 :=
  ⟨(base128_62, tail128_62),(1329615, 292357716, 110214867, 75744995172),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c379_128_62 : Capacity 379 128 62 :=
  ⟨(base128_62, tail128_62),(1333836, 293957475, 110574198, 76351303833),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c380_128_62 : Capacity 380 128 62 :=
  ⟨(base128_62, tail128_62),(1338057, 295561455, 110933529, 76960816233),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c381_128_62 : Capacity 381 128 62 :=
  ⟨(base128_62, tail128_62),(1342278, 297169656, 111292860, 77573540814),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c382_128_62 : Capacity 382 128 62 :=
  ⟨(base128_62, tail128_62),(1346499, 298782078, 111652191, 78189486018),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c384_128_62 : Capacity 384 128 62 :=
  ⟨(base128_62, tail128_62),(1354941, 302019585, 112370853, 79431072063),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c385_128_62 : Capacity 385 128 62 :=
  ⟨(base128_62, tail128_62),(1359162, 303644670, 112730184, 80056729788),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c386_128_62 : Capacity 386 128 62 :=
  ⟨(base128_62, tail128_62),(1363383, 305273976, 113089515, 80685641904),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c391_128_62 : Capacity 391 128 62 :=
  ⟨(base128_62, tail128_62),(1384488, 313483821, 114886170, 83879313819),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c392_128_62 : Capacity 392 128 62 :=
  ⟨(base128_62, tail128_62),(1388709, 315138453, 115245501, 84527929563),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c393_128_62 : Capacity 393 128 62 :=
  ⟨(base128_62, tail128_62),(1392930, 316797306, 115604832, 85179858792),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c395_128_62 : Capacity 395 128 62 :=
  ⟨(base128_62, tail128_62),(1401372, 320127675, 116323494, 86493691473),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c398_128_62 : Capacity 398 128 62 :=
  ⟨(base128_62, tail128_62),(1414035, 325154886, 117401487, 88489502682),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c399_128_62 : Capacity 399 128 62 :=
  ⟨(base128_62, tail128_62),(1418256, 326839065, 117760818, 89161490103),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c401_128_62 : Capacity 401 128 62 :=
  ⟨(base128_62, tail128_62),(1426698, 330220086, 118479480, 90515591124),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c402_128_62 : Capacity 402 128 62 :=
  ⟨(base128_62, tail128_62),(1430919, 331916928, 118838811, 91197721608),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c403_128_62 : Capacity 403 128 62 :=
  ⟨(base128_62, tail128_62),(1435140, 333617991, 119198142, 91883249997),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c406_128_62 : Capacity 406 128 62 :=
  ⟨(base128_62, tail128_62),(1447803, 338746506, 120276135, 93960307014),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c409_128_62 : Capacity 409 128 62 :=
  ⟨(base128_62, tail128_62),(1460466, 343913010, 121354128, 96068249088),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c410_128_62 : Capacity 410 128 62 :=
  ⟨(base128_62, tail128_62),(1464687, 345643620, 121713459, 96777799188),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c411_128_62 : Capacity 411 128 62 :=
  ⟨(base128_62, tail128_62),(1468908, 347378451, 122072790, 97490814729),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c412_128_62 : Capacity 412 128 62 :=
  ⟨(base128_62, tail128_62),(1473129, 349117503, 122432121, 98207304153),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c414_128_62 : Capacity 414 128 62 :=
  ⟨(base128_62, tail128_62),(1481571, 352608270, 123150783, 99650738418),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c419_128_62 : Capacity 419 128 62 :=
  ⟨(base128_62, tail128_62),(1502676, 361409055, 124947438, 103320707973),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c420_128_62 : Capacity 420 128 62 :=
  ⟨(base128_62, tail128_62),(1506897, 363181875, 125306769, 104065292373),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c421_128_62 : Capacity 421 128 62 :=
  ⟨(base128_62, tail128_62),(1511118, 364958916, 125666100, 104813426634),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c422_128_62 : Capacity 422 128 62 :=
  ⟨(base128_62, tail128_62),(1515339, 366740178, 126025431, 105565119198),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c423_128_62 : Capacity 423 128 62 :=
  ⟨(base128_62, tail128_62),(1519560, 368525661, 126384762, 106320378507),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c424_128_62 : Capacity 424 128 62 :=
  ⟨(base128_62, tail128_62),(1523781, 370315365, 126744093, 107079213003),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c425_128_62 : Capacity 425 128 62 :=
  ⟨(base128_62, tail128_62),(1528002, 372109290, 127103424, 107841631128),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c426_128_62 : Capacity 426 128 62 :=
  ⟨(base128_62, tail128_62),(1532223, 373907436, 127462755, 108607641324),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c427_128_62 : Capacity 427 128 62 :=
  ⟨(base128_62, tail128_62),(1536444, 375709803, 127822086, 109377252033),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c428_128_62 : Capacity 428 128 62 :=
  ⟨(base128_62, tail128_62),(1540665, 377516391, 128181417, 110150471697),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c429_128_62 : Capacity 429 128 62 :=
  ⟨(base128_62, tail128_62),(1544886, 379327200, 128540748, 110927308758),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c430_128_62 : Capacity 430 128 62 :=
  ⟨(base128_62, tail128_62),(1549107, 381142230, 128900079, 111707771658),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c434_128_62 : Capacity 434 128 62 :=
  ⟨(base128_62, tail128_62),(1565991, 388444560, 130337403, 114866050488),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c435_128_62 : Capacity 435 128 62 :=
  ⟨(base128_62, tail128_62),(1570212, 390280695, 130696734, 115664769213),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c436_128_62 : Capacity 436 128 62 :=
  ⟨(base128_62, tail128_62),(1574433, 392121051, 131056065, 116467164429),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c438_128_62 : Capacity 438 128 62 :=
  ⟨(base128_62, tail128_62),(1582875, 395814426, 131774727, 118083018102),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩
def c443_128_62 : Capacity 443 128 62 :=
  ⟨(base128_62, tail128_62),(1603980, 405121731, 133571382, 122187581817),ranks128_62,
    statsWU_of_cached (by decide) start128_62 plate128_62 (by decide +kernel),by decide⟩

private def base119_59 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3659 7376 11151) (quad 18581 26124 33780 45084)) (n (quad 56553 68187 83459 98945) (quad 114645 133970 153555 173400))) (n (n (quad 196854 220611 244671 272321) (quad 300314 328650 360554 392838)) (n (quad 425502 461709 498330 535365) (quad 575915 616910 658350 703274)))) (n (n (n (quad 748671 794541 843861 893679) (quad 943995 997724 1051973 1106742)) (n (quad 1164884 1223565 1282785 1345335) (quad 1408440 1472100 1539044 1606556))) (n (n (quad 1674636 1745951 1817844 1890315) (quad 1965969 2042208 2119032 2198984)) (n (quad 2279525 2360655 2444855 2529645) (quad 2615025 2703415 2792394 2881964))))) (n (n (n (n (quad 2974483 3067591 3161290 3257878) (quad 3355054 3452822 3553418 3654602)) (n (quad 3756378 3860922 3966053 4071777) (quad 4180208 4289226 4398837 4511095))) (n (n (quad 4623939 4737377 4853401 4970011) (quad 5087215 5206945 5327260 5448170)) (n (quad 5571545 5695505 5820060 5947020) (quad 6074564 6202704 6333188 6464256)))) (n (n (n (quad 6595920 6729868 6864399 6999527) (quad 7136878 7274812 7413343 7554037)) (n (quad 7695313 7837187 7981163 8125721) (quad 8270877 8418075 8565854 8714232))) (n (n (quad 8864591 9015531 9167070 9320530) (quad 9474570 9629210 9785710 9942790)) (n (quad 10100470 10259950 10420009 10580669) (quad 10743068 10906046 11069625 11234883)))))) (n (n (n (n (n (quad 11400719 11567157 11735213 11903847) (quad 12073083 12243877 12415248 12587222)) (n (quad 12760693 12934741 13109392 13285480) (quad 13462144 13639412 13818056 13997276))) (n (n (quad 14177100 14358240 14539955 14722275) (quad 14905850 15090000 15274755 15460705)) (n (quad 15647229 15834359 16022623 16211461) (quad 16400905 16591423 16782514 16974212)))) (n (n (n (quad 17166923 17360207 17554098 17748942) (quad 17944358 18140382 18337298 18534786)) (n (quad 18732882 18931810 19131309 19331417) (quad 19532296 19733746 19935805 20138575))) (n (n (quad 20341915 20545865 20750465 20955635) (quad 21161415 21367785 21574725 21782216)) (n (quad 21990239 22198775 22407806 22617314) (quad 22827281 23037690 23248524 23459766))))) (n (n (n (n (quad 23671400 23883410 24095780 24308495) (quad 24521540 24734900 24948561 25162509)) (n (quad 25376730 25591211 25805939 26020901) (quad 26236085 26451479 26667071 26882850))) (n (n (quad 27098805 27314925 27531200 27747620) (quad 27964175 28180856 28397654 28614560)) (n (quad 28831566 29048664 29265846 29483105) (quad 29700434 29917826 30135275 30352775)))) (n (n (n (quad 30570320 30787905 31005525 31223175) (quad 31440851 31658549 31876265 32093996)) (n (quad 32311739 32529491 32747250 32965014) (quad 33182781 33400550 33618320 33836090))) (quadraticTree 4 34053860 217770 0))))) (quadraticTree 8 37538180 217770 0)) (quadraticTree 9 93287300 217770 0))
private def tail119_59 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225455 240006 255247))))) (n (n (n (n (quad 271199 287882 305316 323521) (quad 342518 362326 382966 404458)) (n (quad 426822 450078 474247 499348) (quad 525402 552429 580449 609482))) (n (n (quad 639549 670669 702863 736151) (quad 770553 806089 842780 880645)) (n (quad 919705 959980 1001490 1044255) (quad 1088296 1133632 1180284 1228272)))) (n (n (n (quad 1277616 1328336 1380453 1433986) (quad 1488956 1545383 1603287 1662688)) (n (quad 1723607 1786063 1850077 1915669) (quad 1982859 2051667 2122114 2194219))) (n (n (quad 2268003 2343486 2420688 2499629) (quad 2580330 2662810 2747090 2833190)) (n (quad 2921130 3010930 3102611 3196192) (quad 3291694 3389137 3488541 3589926)))))) (n (n (n (n (n (quad 3693313 3798721 3906171 4015683) (quad 4127277 4240973 4356792 4474753)) (n (quad 4594877 4717184 4841694 4968427) (quad 5097404 5228644 5362168 5497996))) (n (n (quad 5636148 5776644 5919505 6064750) (quad 6212400 6362475 6514995 6669980)) (n (quad 6827451 6987427 7149929 7314977) (quad 7482591 7652791 7825598 8001031)))) (n (n (n (quad 8179111 8359858 8543292 8729433) (quad 8918302 9109918 9304302 9501474)) (n (quad 9701454 9904262 10109919 10318444) (quad 10529858 10744181 10961433 11181634))) (n (n (quad 11404805 11630965 11860135 12092335) (quad 12327585 12565905 12807315 13051834)) (n (quad 13299481 13550275 13804234 14061376) (quad 14321719 14585280 14852076 15122124))))) (n (n (n (n (quad 15395440 15672040 15951940 16235155) (quad 16521700 16811590 17104839 17401461)) (n (quad 17701470 18004879 18311701 18621949) (quad 18935635 19252771 19573369 19897440))) (n (n (quad 20224995 20556045 20890600 21228670) (quad 21570265 21915394 22264066 22616290)) (n (quad 22972074 23331426 23694354 24060865) (quad 24430966 24804664 25181965 25562875)))) (n (n (n (quad 25947400 26335545 26727315 27122715) (quad 27521749 27924421 28330735 28740694)) (n (quad 29154301 29571559 29992470 30417036) (quad 30845259 31277140 31712680 32151880))) (quadraticTree 4 32594740 446520 3660))))) (quadraticTree 8 40178260 505080 3660)) (quadraticTree 9 288941140 1442040 3660))
private theorem ranks119_59 : buildWUTables 119 59 = (base119_59, tail119_59) := by decide +kernel
private theorem start119_59 : tailBase 119 59 = (217770, 18210940, 15007830, 1647802150) := by decide +kernel
private theorem plate119_59 : tailPlate 119 59 = (3660, 289750) := by decide +kernel
def c289_119_59 : Capacity 289 119 59 :=
  ⟨(base119_59, tail119_59),(843630, 145886380, 64555080, 29218604110),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c295_119_59 : Capacity 295 119 59 :=
  ⟨(base119_59, tail119_59),(865590, 152309680, 66293580, 31097483410),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c296_119_59 : Capacity 296 119 59 :=
  ⟨(base119_59, tail119_59),(869250, 153393040, 66583330, 31418157970),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c297_119_59 : Capacity 297 119 59 :=
  ⟨(base119_59, tail119_59),(872910, 154480060, 66873080, 31741002910),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c298_119_59 : Capacity 298 119 59 :=
  ⟨(base119_59, tail119_59),(876570, 155570740, 67162830, 32066025550),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c299_119_59 : Capacity 299 119 59 :=
  ⟨(base119_59, tail119_59),(880230, 156665080, 67452580, 32393233210),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c300_119_59 : Capacity 300 119 59 :=
  ⟨(base119_59, tail119_59),(883890, 157763080, 67742330, 32722633210),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c301_119_59 : Capacity 301 119 59 :=
  ⟨(base119_59, tail119_59),(887550, 158864740, 68032080, 33054232870),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c305_119_59 : Capacity 305 119 59 :=
  ⟨(base119_59, tail119_59),(902190, 163307980, 69191080, 34402774510),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c307_119_59 : Capacity 307 119 59 :=
  ⟨(base119_59, tail119_59),(909510, 165551560, 69770580, 35090433610),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c308_119_59 : Capacity 308 119 59 :=
  ⟨(base119_59, tail119_59),(913170, 166678840, 70060330, 35437635850),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c310_119_59 : Capacity 310 119 59 :=
  ⟨(base119_59, tail119_59),(920490, 168944380, 70639830, 36138822310),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c319_119_59 : Capacity 319 119 59 :=
  ⟨(base119_59, tail119_59),(953430, 179320480, 73247580, 39407513410),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c321_119_59 : Capacity 321 119 59 :=
  ⟨(base119_59, tail119_59),(960750, 181666540, 73827080, 40159427470),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c323_119_59 : Capacity 323 119 59 :=
  ⟨(base119_59, tail119_59),(968070, 184027240, 74406580, 40920755050),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c337_119_59 : Capacity 337 119 59 :=
  ⟨(base119_59, tail119_59),(1019310, 200962060, 78463080, 46518545710),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c338_119_59 : Capacity 338 119 59 :=
  ⟨(base119_59, tail119_59),(1022970, 202199140, 78752830, 46936678750),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c342_119_59 : Capacity 342 119 59 :=
  ⟨(base119_59, tail119_59),(1037610, 207184060, 79911830, 48634062310),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c343_119_59 : Capacity 343 119 59 :=
  ⟨(base119_59, tail119_59),(1041270, 208439440, 80201580, 49064657650),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c344_119_59 : Capacity 344 119 59 :=
  ⟨(base119_59, tail119_59),(1044930, 209698480, 80491330, 49497767410),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c346_119_59 : Capacity 346 119 59 :=
  ⟨(base119_59, tail119_59),(1052250, 212227540, 81070830, 50371559470),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c347_119_59 : Capacity 347 119 59 :=
  ⟨(base119_59, tail119_59),(1055910, 213497560, 81360580, 50812256410),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c349_119_59 : Capacity 349 119 59 :=
  ⟨(base119_59, tail119_59),(1063230, 216048580, 81940080, 51701288710),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c350_119_59 : Capacity 350 119 59 :=
  ⟨(base119_59, tail119_59),(1066890, 217329580, 82229830, 52149638710),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c357_119_59 : Capacity 357 119 59 :=
  ⟨(base119_59, tail119_59),(1092510, 226399060, 84258080, 55360337110),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c358_119_59 : Capacity 358 119 59 :=
  ⟨(base119_59, tail119_59),(1096170, 227709340, 84547830, 55829417350),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c359_119_59 : Capacity 359 119 59 :=
  ⟨(base119_59, tail119_59),(1099830, 229023280, 84837580, 56301121810),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c360_119_59 : Capacity 360 119 59 :=
  ⟨(base119_59, tail119_59),(1103490, 230340880, 85127330, 56775457810),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c361_119_59 : Capacity 361 119 59 :=
  ⟨(base119_59, tail119_59),(1107150, 231662140, 85417080, 57252432670),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c362_119_59 : Capacity 362 119 59 :=
  ⟨(base119_59, tail119_59),(1110810, 232987060, 85706830, 57732053710),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c363_119_59 : Capacity 363 119 59 :=
  ⟨(base119_59, tail119_59),(1114470, 234315640, 85996580, 58214328250),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c367_119_59 : Capacity 367 119 59 :=
  ⟨(base119_59, tail119_59),(1129110, 239666560, 87155580, 60170107810),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c368_119_59 : Capacity 368 119 59 :=
  ⟨(base119_59, tail119_59),(1132770, 241013440, 87445330, 60665759650),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c375_119_59 : Capacity 375 119 59 :=
  ⟨(base119_59, tail119_59),(1158390, 250544080, 89473580, 64211260210),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c384_119_59 : Capacity 384 119 59 :=
  ⟨(base119_59, tail119_59),(1191330, 263061280, 92081330, 68968015810),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c385_119_59 : Capacity 385 119 59 :=
  ⟨(base119_59, tail119_59),(1194990, 264470380, 92371080, 69510519310),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c387_119_59 : Capacity 387 119 59 :=
  ⟨(base119_59, tail119_59),(1202310, 267299560, 92950580, 70603999210),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c396_119_59 : Capacity 396 119 59 :=
  ⟨(base119_59, tail119_59),(1235250, 280212040, 95558330, 75665910970),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c397_119_59 : Capacity 397 119 59 :=
  ⟨(base119_59, tail119_59),(1238910, 281665060, 95848080, 76242759910),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c398_119_59 : Capacity 398 119 59 :=
  ⟨(base119_59, tail119_59),(1242570, 283121740, 96137830, 76822518550),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c399_119_59 : Capacity 399 119 59 :=
  ⟨(base119_59, tail119_59),(1246230, 284582080, 96427580, 77405194210),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c400_119_59 : Capacity 400 119 59 :=
  ⟨(base119_59, tail119_59),(1249890, 286046080, 96717330, 77990794210),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c405_119_59 : Capacity 405 119 59 :=
  ⟨(base119_59, tail119_59),(1268190, 293420980, 98166080, 80962915510),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c408_119_59 : Capacity 408 119 59 :=
  ⟨(base119_59, tail119_59),(1279170, 297889840, 99035330, 82781748850),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c409_119_59 : Capacity 409 119 59 :=
  ⟨(base119_59, tail119_59),(1282830, 299386780, 99325080, 83393997310),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c410_119_59 : Capacity 410 119 59 :=
  ⟨(base119_59, tail119_59),(1286490, 300887380, 99614830, 84009243310),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c411_119_59 : Capacity 411 119 59 :=
  ⟨(base119_59, tail119_59),(1290150, 302391640, 99904580, 84627494170),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c412_119_59 : Capacity 412 119 59 :=
  ⟨(base119_59, tail119_59),(1293810, 303899560, 100194330, 85248757210),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c413_119_59 : Capacity 413 119 59 :=
  ⟨(base119_59, tail119_59),(1297470, 305411140, 100484080, 85873039750),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c418_119_59 : Capacity 418 119 59 :=
  ⟨(base119_59, tail119_59),(1315770, 313023940, 101932830, 89040001150),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c419_119_59 : Capacity 419 119 59 :=
  ⟨(base119_59, tail119_59),(1319430, 314557480, 102222580, 89682554410),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c420_119_59 : Capacity 420 119 59 :=
  ⟨(base119_59, tail119_59),(1323090, 316094680, 102512330, 90328178410),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c421_119_59 : Capacity 421 119 59 :=
  ⟨(base119_59, tail119_59),(1326750, 317635540, 102802080, 90976880470),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c422_119_59 : Capacity 422 119 59 :=
  ⟨(base119_59, tail119_59),(1330410, 319180060, 103091830, 91628667910),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c424_119_59 : Capacity 424 119 59 :=
  ⟨(base119_59, tail119_59),(1337730, 322280080, 103671330, 92941528210),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c425_119_59 : Capacity 425 119 59 :=
  ⟨(base119_59, tail119_59),(1341390, 323835580, 103961080, 93602615710),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c427_119_59 : Capacity 427 119 59 :=
  ⟨(base119_59, tail119_59),(1348710, 326957560, 104540580, 94934142010),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c431_119_59 : Capacity 431 119 59 :=
  ⟨(base119_59, tail119_59),(1363350, 333245440, 105699580, 97634804770),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c432_119_59 : Capacity 432 119 59 :=
  ⟨(base119_59, tail119_59),(1367010, 334826560, 105989330, 98317848610),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c433_119_59 : Capacity 433 119 59 :=
  ⟨(base119_59, tail119_59),(1370670, 336411340, 106279080, 99004058350),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c434_119_59 : Capacity 434 119 59 :=
  ⟨(base119_59, tail119_59),(1374330, 337999780, 106568830, 99693441310),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c435_119_59 : Capacity 435 119 59 :=
  ⟨(base119_59, tail119_59),(1377990, 339591880, 106858580, 100386004810),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c436_119_59 : Capacity 436 119 59 :=
  ⟨(base119_59, tail119_59),(1381650, 341187640, 107148330, 101081756170),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c437_119_59 : Capacity 437 119 59 :=
  ⟨(base119_59, tail119_59),(1385310, 342787060, 107438080, 101780702710),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c438_119_59 : Capacity 438 119 59 :=
  ⟨(base119_59, tail119_59),(1388970, 344390140, 107727830, 102482851750),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c444_119_59 : Capacity 444 119 59 :=
  ⟨(base119_59, tail119_59),(1410930, 354085480, 109466330, 106763408410),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c445_119_59 : Capacity 445 119 59 :=
  ⟨(base119_59, tail119_59),(1414590, 355714180, 109756080, 107488179910),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩
def c450_119_59 : Capacity 450 119 59 :=
  ⟨(base119_59, tail119_59),(1432890, 363912580, 111204830, 111161099710),ranks119_59,
    statsWU_of_cached (by decide) start119_59 plate119_59 (by decide +kernel),by decide⟩

private def base121_60 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3781 7621 11520) (quad 19196 26987 34893 46569)) (n (quad 58413 70425 86197 102187) (quad 118395 138350 158570 179055))) (n (n (quad 203271 227796 252630 281176) (quad 310072 339318 372254 405578)) (n (quad 439290 476667 514467 552690) (quad 594550 636865 679635 726011)))) (n (n (n (quad 772871 820215 871131 922557) (quad 974493 1029964 1085968 1142505)) (n (quad 1202537 1263122 1324260 1388850) (quad 1454010 1519740 1588876 1658596))) (n (n (quad 1728900 1802561 1876817 1951668) (quad 2029824 2108583 2187945 2270557)) (n (quad 2353777 2437605 2524625 2612255) (quad 2700495 2791866 2883847 2976438))))) (n (n (n (n (quad 3072099 3168369 3265250 3365139) (quad 3465637 3566746 3670802 3775466)) (n (quad 3880742 3988903 4097672 4207053) (quad 4319258 4432070 4545495 4661682))) (n (n (quad 4778476 4895883 5015991 5136705) (quad 5258033 5382000 5506573 5631760)) (n (quad 5759525 5887895 6016880 6148381) (quad 6280487 6413208 6548384 6684164)))) (n (n (n (quad 6820560 6959349 7098742 7238751) (quad 7381092 7524036 7667597 7813428)) (n (quad 7959862 8106913 8256173 8406035) (quad 8556515 8709142 8862371 9016218))) (n (n (quad 9172151 9328685 9485838 9645015) (quad 9804793 9965190 10127550 10290510)) (n (quad 10454090 10619571 10785652 10952353) (quad 11120894 11290034 11459795 11631334)))))) (n (n (n (n (n (quad 11803472 11976231 12150707 12325781) (quad 12501477 12678828 12856777 13035348)) (n (quad 13215513 13396275 13577660 13760577) (quad 13944091 14128228 14313836 14500040))) (n (n (quad 14686868 14875105 15063938 15253395) (quad 15444200 15635600 15827625 16020936)) (n (quad 16214842 16409373 16605129 16801479) (quad 16998455 17196594 17395327 17594686)))) (n (n (n (quad 17795147 17996201 18197882 18400603) (quad 18603917 18807858 19012778 19218290)) (n (quad 19424430 19631487 19839136 20047413) (quad 20256546 20466270 20676623 20887770))) (n (n (quad 21099508 21311875 21524975 21738665) (quad 21952985 22167976 22383557 22599768)) (n (quad 22816589 23034000 23251981 23470513) (quad 23689577 23909154 24129226 24349775))))) (n (n (n (n (quad 24570783 24792233 25014108 25236391) (quad 25459066 25682117 25905528 26129284)) (n (quad 26353370 26577771 26802473 27027462) (quad 27252724 27478246 27704015 27930018))) (n (n (quad 28156243 28382678 28609311 28836131) (quad 29063127 29290288 29517604 29745065)) (n (quad 29972661 30200383 30428222 30656169) (quad 30884216 31112355 31340578 31568878)))) (n (n (n (quad 31797248 32025681 32254171 32482712) (quad 32711298 32939924 33168585 33397276)) (n (quad 33625993 33854732 34083489 34312261) (quad 34541045 34769838 34998638 35227443))) (n (n (quad 35456251 35685061 35913872 36142683) (quad 36371494 36600305 36829116 37057927)) (n (quad 37286738 37515549 37744360 37973171) (quad 38201982 38430793 38659604 38888415))))))) (quadraticTree 8 39117226 228811 0)) (quadraticTree 9 97692842 228811 0))
private def tail121_60 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240008 255252))))) (n (n (n (n (quad 271208 287897 305339 323555) (quad 342565 362390 383050 404566)) (n (quad 426958 450247 474453 499597) (quad 525699 552780 580860 609960))) (n (n (quad 640100 671301 703583 736967) (quad 771473 807122 843934 881930)) (n (quad 921130 961555 1003225 1046161) (quad 1090383 1135912 1182768 1230972)))) (n (n (n (quad 1280544 1331505 1383875 1437675) (quad 1492925 1549646 1607858 1667582)) (n (quad 1728838 1791647 1856029 1922005) (quad 1989595 2058820 2129700 2202256))) (n (n (quad 2276508 2352477 2430183 2509647) (quad 2590889 2673930 2758790 2845490)) (n (quad 2934050 3024491 3116833 3211097) (quad 3307303 3405472 3505624 3607780)))))) (n (n (n (n (n (quad 3711960 3818185 3926475 4036851) (quad 4149333 4263942 4380698 4499622)) (n (quad 4620734 4744055 4869605 4997405) (quad 5127475 5259836 5394508 5531512))) (n (n (quad 5670868 5812597 5956719 6103255) (quad 6252225 6403650 6557550 6713946)) (n (quad 6872858 7034307 7198313 7364897) (quad 7534079 7705880 7880320 8057420)))) (n (n (n (quad 8237200 8419681 8604883 8792827) (quad 8983533 9177022 9373314 9572430)) (n (quad 9774390 9979215 10186925 10397541) (quad 10611083 10827572 11047028 11269472))) (n (n (quad 11494924 11723405 11954935 12189535) (quad 12427225 12668026 12911958 13159042)) (n (quad 13409298 13662746 13919406 14179297) (quad 14442438 14708848 14978545 15251547))))) (n (n (n (n (quad 15527872 15807537 16090559 16376955) (quad 16666741 16959933 17256547 17556598)) (n (quad 17860101 18167071 18477522 18791468) (quad 19108923 19429900 19754412 20082472))) (n (n (quad 20414092 20749284 21088060 21430431) (quad 21776408 22126002 22479223 22836081)) (n (quad 23196586 23560747 23928573 24300073) (quad 24675255 25054127 25436697 25822972)))) (n (n (n (quad 26212959 26606665 27004096 27405258) (quad 27810157 28218798 28631186 29047326)) (n (quad 29467222 29890878 30318298 30749485) (quad 31184442 31623172 32065677 32511959))) (n (n (quad 32962020 33415861 33873483 34334887) (quad 34800073 35269041 35741791 36218323)) (n (quad 36698637 37182733 37670611 38162271) (quad 38657713 39156937 39659943 40166731))))))) (quadraticTree 8 40677301 514352 3782)) (quadraticTree 9 295795893 1482544 3782))
private theorem ranks121_60 : buildWUTables 121 60 = (base121_60, tail121_60) := by decide +kernel
private theorem start121_60 : tailBase 121 60 = (228811, 19458390, 16035680, 1790436620) := by decide +kernel
private theorem plate121_60 : tailPlate 121 60 = (3782, 304451) := by decide +kernel
def c314_121_60 : Capacity 314 121 60 :=
  ⟨(base121_60, tail121_60),(962519, 179039880, 75099174, 38800502410),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c325_121_60 : Capacity 325 121 60 :=
  ⟨(base121_60, tail121_60),(1004121, 192352520, 78448135, 43060963230),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c329_121_60 : Capacity 329 121 60 :=
  ⟨(base121_60, tail121_60),(1019249, 197306940, 79665939, 44683554690),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c340_121_60 : Capacity 340 121 60 :=
  ⟨(base121_60, tail121_60),(1060851, 211243610, 83014900, 49352755160),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c348_121_60 : Capacity 348 121 60 :=
  ⟨(base121_60, tail121_60),(1091107, 221666802, 85450508, 52943703648),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c350_121_60 : Capacity 350 121 60 :=
  ⟨(base121_60, tail121_60),(1098671, 224310420, 86059410, 53867650030),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c351_121_60 : Capacity 351 121 60 :=
  ⟨(base121_60, tail121_60),(1102453, 225637902, 86363861, 54333596212),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c359_121_60 : Capacity 359 121 60 :=
  ⟨(base121_60, tail121_60),(1132709, 236393910, 88799469, 58157515900),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c363_121_60 : Capacity 363 121 60 :=
  ⟨(base121_60, tail121_60),(1147837, 241862682, 90017273, 60134495888),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c371_121_60 : Capacity 371 121 60 :=
  ⟨(base121_60, tail121_60),(1178093, 252981762, 92452881, 64220916632),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c385_121_60 : Capacity 385 121 60 :=
  ⟨(base121_60, tail121_60),(1231041, 273022580, 96715195, 71807226650),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c386_121_60 : Capacity 386 121 60 :=
  ⟨(base121_60, tail121_60),(1234823, 274482432, 97019646, 72370729522),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c387_121_60 : Capacity 387 121 60 :=
  ⟨(base121_60, tail121_60),(1238605, 275946066, 97324097, 72937155880),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c388_121_60 : Capacity 388 121 60 :=
  ⟨(base121_60, tail121_60),(1242387, 277413482, 97628548, 73506513288),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c390_121_60 : Capacity 390 121 60 :=
  ⟨(base121_60, tail121_60),(1249951, 280359660, 98237450, 74654051510),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c393_121_60 : Capacity 393 121 60 :=
  ⟨(base121_60, tail121_60),(1261297, 284807292, 99150803, 76397530818),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c396_121_60 : Capacity 396 121 60 :=
  ⟨(base121_60, tail121_60),(1272643, 289288962, 100064156, 78167798032),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c400_121_60 : Capacity 400 121 60 :=
  ⟨(base121_60, tail121_60),(1287771, 295317470, 101281960, 80570177380),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c405_121_60 : Capacity 405 121 60 :=
  ⟨(base121_60, tail121_60),(1306681, 302938200, 102804215, 83641369390),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c406_121_60 : Capacity 406 121 60 :=
  ⟨(base121_60, tail121_60),(1310463, 304473692, 103108666, 84264779142),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c407_121_60 : Capacity 407 121 60 :=
  ⟨(base121_60, tail121_60),(1314245, 306012966, 103413117, 84891263660),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c408_121_60 : Capacity 408 121 60 :=
  ⟨(base121_60, tail121_60),(1318027, 307556022, 103717568, 85520830508),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c409_121_60 : Capacity 409 121 60 :=
  ⟨(base121_60, tail121_60),(1321809, 309102860, 104022019, 86153487250),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c410_121_60 : Capacity 410 121 60 :=
  ⟨(base121_60, tail121_60),(1325591, 310653480, 104326470, 86789241450),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c413_121_60 : Capacity 413 121 60 :=
  ⟨(base121_60, tail121_60),(1336937, 315328032, 105239823, 88715164438),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c416_121_60 : Capacity 416 121 60 :=
  ⟨(base121_60, tail121_60),(1348283, 320036622, 106153176, 90669236852),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c418_121_60 : Capacity 418 121 60 :=
  ⟨(base121_60, tail121_60),(1355847, 323194592, 106762078, 91987691218),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c419_121_60 : Capacity 419 121 60 :=
  ⟨(base121_60, tail121_60),(1359629, 324779250, 107066529, 92651662920),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c420_121_60 : Capacity 420 121 60 :=
  ⟨(base121_60, tail121_60),(1363411, 326367690, 107370980, 93318807720),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c421_121_60 : Capacity 421 121 60 :=
  ⟨(base121_60, tail121_60),(1367193, 327959912, 107675431, 93989133182),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c422_121_60 : Capacity 422 121 60 :=
  ⟨(base121_60, tail121_60),(1370975, 329555916, 107979882, 94662646870),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c423_121_60 : Capacity 423 121 60 :=
  ⟨(base121_60, tail121_60),(1374757, 331155702, 108284333, 95339356348),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c424_121_60 : Capacity 424 121 60 :=
  ⟨(base121_60, tail121_60),(1378539, 332759270, 108588784, 96019269180),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c425_121_60 : Capacity 425 121 60 :=
  ⟨(base121_60, tail121_60),(1382321, 334366620, 108893235, 96702392930),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c426_121_60 : Capacity 426 121 60 :=
  ⟨(base121_60, tail121_60),(1386103, 335977752, 109197686, 97388735162),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c427_121_60 : Capacity 427 121 60 :=
  ⟨(base121_60, tail121_60),(1389885, 337592666, 109502137, 98078303440),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c428_121_60 : Capacity 428 121 60 :=
  ⟨(base121_60, tail121_60),(1393667, 339211362, 109806588, 98771105328),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c429_121_60 : Capacity 429 121 60 :=
  ⟨(base121_60, tail121_60),(1397449, 340833840, 110111039, 99467148390),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c430_121_60 : Capacity 430 121 60 :=
  ⟨(base121_60, tail121_60),(1401231, 342460100, 110415490, 100166440190),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c431_121_60 : Capacity 431 121 60 :=
  ⟨(base121_60, tail121_60),(1405013, 344090142, 110719941, 100868988292),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c432_121_60 : Capacity 432 121 60 :=
  ⟨(base121_60, tail121_60),(1408795, 345723966, 111024392, 101574800260),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c434_121_60 : Capacity 434 121 60 :=
  ⟨(base121_60, tail121_60),(1416359, 349002960, 111633294, 102996246050),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c442_121_60 : Capacity 442 121 60 :=
  ⟨(base121_60, tail121_60),(1446615, 362270216, 114068902, 108814096650),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c444_121_60 : Capacity 444 121 60 :=
  ⟨(base121_60, tail121_60),(1454179, 365624850, 114677804, 110301878720),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩
def c446_121_60 : Capacity 446 121 60 :=
  ⟨(base121_60, tail121_60),(1461743, 368994612, 115286706, 111803109582),ranks121_60,
    statsWU_of_cached (by decide) start121_60 plate121_60 (by decide +kernel),by decide⟩

private def base129_66 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4289 8641 13056) (quad 21756 30579 39525 52749)) (n (quad 66153 79737 97589 115675) (quad 133995 156570 179430 202575))) (n (n (quad 229959 257676 285726 317996) (quad 350644 383670 420894 458538)) (n (quad 496602 538839 581535 624690) (quad 671990 719785 768075 820479)))) (n (n (n (quad 873411 926871 984411 1042509) (quad 1101165 1163864 1227148 1291017)) (n (quad 1358889 1427370 1496460 1569510) (quad 1643190 1717500 1795724 1874596))) (n (n (quad 1954116 2037501 2121549 2206260) (quad 2294784 2383983 2473857 2567489)) (n (quad 2661805 2756805 2855505 2954895) (quad 3054975 3158694 3263106 3368211))))) (n (n (n (n (quad 3476891 3586264 3696331 3809907) (quad 3924176 4039139 4157546 4276645)) (n (quad 4396439 4519611 4643475 4768034) (quad 4895906 5024469 5153728 5286234))) (n (n (quad 5419431 5553324 5690399 5828164) (quad 5966626 6108204 6250472 6393437)) (n (quad 6539453 6686158 6833561 6983949) (quad 7135026 7286801 7441496 7596879)))) (n (n (n (quad 7752961 7911897 8071521 8231844) (quad 8394956 8558755 8723254 8890476)) (n (quad 9058385 9226994 9398261 9570214) (quad 9742868 9918114 10094046 10270679))) (n (n (quad 10449839 10629684 10810231 10993239) (quad 11176932 11361327 11548118 11735593)) (n (quad 11923771 12114279 12305471 12497366) (quad 12691526 12886369 13081916 13279662)))))) (n (n (n (n (n (quad 13478091 13677224 13878491 14080440) (quad 14283094 14487816 14693220 14899329)) (n (quad 15107441 15316234 15525733 15737169) (quad 15949286 16162109 16376804 16592179))) (n (n (quad 16808261 17026149 17244717 17463992) (quad 17685008 17906703 18129106 18353184)) (n (quad 18577941 18803406 19030481 19258234) (quad 19486696 19716702 19947386 20178779)))) (n (n (n (quad 20411651 20645200 20879459 21115131) (quad 21351480 21588539 21826946 22066029)) (n (quad 22305823 22546899 22788651 23031114) (quad 23274794 23519149 23764216 24010434))) (n (n (quad 24257327 24504932 24753623 25002988) (quad 25253066 25504164 25755936 26008421)) (n (quad 26261861 26515974 26770801 27026517) (quad 27282906 27540009 27797936 28056535))))) (n (n (n (n (quad 28315849 28575921 28836665 29098124) (quad 29360276 29623100 29886575 30150680)) (n (quad 30415395 30680700 30946575 31213001) (quad 31479959 31747430 32015396 32283839))) (n (n (quad 32552741 32822085 33091854 33362031) (quad 33632600 33903545 34174850 34446500)) (n (quad 34718480 34990775 35263371 35536254) (quad 35809410 36082826 36356489 36630386)))) (n (n (n (quad 36904505 37178834 37453361 37728075) (quad 38002965 38278020 38553230 38828585)) (n (quad 39104075 39379691 39655424 39931265) (quad 40207206 40483239 40759356 41035550))) (n (n (quad 41311814 41588141 41864525 42140960) (quad 42417440 42693960 42970515 43247100)) (n (quad 43523711 43800344 44076995 44353661) (quad 44630339 44907026 45183720 45460419))))))) (n (n (n (n (n (n (quad 45737121 46013825 46290530 46567235) (quad 46843940 47120645 47397350 47674055)) (n (quad 47950760 48227465 48504170 48780875) (quad 49057580 49334285 49610990 49887695))) (quadraticTree 4 50164400 276705 0)) (quadraticTree 5 54591680 276705 0)) (quadraticTree 6 63446240 276705 0)) (quadraticTree 7 81155360 276705 0))) (quadraticTree 9 116573600 276705 0))
private def tail129_66 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305370 323607) (quad 342646 362509 383218 404795)) (n (quad 427261 450639 474950 500216) (quad 526459 553701 581963 611268))) (n (n (quad 641637 673092 705655 739348) (quad 774192 810210 847423 885853)) (n (quad 925522 966452 1008664 1052181) (quad 1097024 1143215 1190776 1239729)))) (n (n (n (quad 1290095 1341897 1395156 1449894) (quad 1506133 1563895 1623201 1684074)) (n (quad 1746535 1810606 1876309 1943666) (quad 2012698 2083428 2155877 2230067))) (n (n (quad 2306020 2383758 2463302 2544675) (quad 2627898 2712993 2799982 2888887)) (n (quad 2979729 3072531 3167314 3264100) (quad 3362911 3463769 3566695 3671712)))))) (n (n (n (n (n (quad 3778841 3888104 3999523 4113120) (quad 4228916 4346934 4467195 4589721)) (n (quad 4714534 4841656 4971108 5102913) (quad 5237092 5373667 5512660 5654093))) (n (n (quad 5797987 5944365 6093248 6244658) (quad 6398617 6555147 6714269 6876006)) (n (quad 7040379 7207410 7377121 7549534) (quad 7724670 7902552 8083201 8266639)))) (n (n (n (quad 8452888 8641970 8833906 9028719) (quad 9226430 9427061 9630634 9837171)) (n (quad 10046693 10259223 10474782 10693392) (quad 10915075 11139853 11367747 11598780))) (n (n (quad 11832973 12070348 12310927 12554732) (quad 12801784 13052106 13305719 13562645)) (n (quad 13822906 14086524 14353520 14623917) (quad 14897736 15174999 15455728 15739945))))) (n (n (n (n (quad 16027671 16318929 16613740 16912126) (quad 17214109 17519710 17828950 18141850)) (n (quad 18458430 18778710 19102710 19430449) (quad 19761946 20097220 20436289 20779171))) (n (n (quad 21125884 21476445 21830871 22189179) (quad 22551385 22917505 23287555 23661550)) (n (quad 24039505 24421435 24807354 25197276) (quad 25591215 25989184 26391196 26797264)))) (n (n (n (quad 27207400 27621616 28039924 28462335) (quad 28888860 29319510 29754295 30193225)) (n (quad 30636310 31083559 31534981 31990585) (quad 32450379 32914371 33382569 33854980))) (n (n (quad 34331611 34812469 35297560 35786890) (quad 36280465 36778290 37280370 37786710)) (n (quad 38297314 38812186 39331330 39854749) (quad 40382446 40914424 41450685 41991231))))))) (n (n (n (n (n (n (quad 42536064 43085185 43638595 44196295) (quad 44758285 45324565 45895135 46469995)) (n (quad 47049145 47632585 48220315 48812335) (quad 49408645 50009245 50614135 51223315))) (quadraticTree 4 51836785 617760 4290)) (quadraticTree 5 62235745 686400 4290)) (quadraticTree 6 86328385 823680 4290)) (quadraticTree 7 147692545 1098240 4290))) (quadraticTree 9 323136385 1647360 4290))
private theorem ranks129_66 : buildWUTables 129 66 = (base129_66, tail129_66) := by decide +kernel
private theorem start129_66 : tailBase 129 66 = (276705, 25099360, 20683520, 2463032000) := by decide +kernel
private theorem plate129_66 : tailPlate 129 66 = (4290, 368225) := by decide +kernel
def c345_129_66 : Capacity 345 129 66 :=
  ⟨(base129_66, tail129_66),(1207635, 245729770, 100588345, 58405408490),ranks129_66,
    statsWU_of_cached (by decide) start129_66 plate129_66 (by decide +kernel),by decide⟩
def c368_129_66 : Capacity 368 129 66 :=
  ⟨(base129_66, tail129_66),(1306305, 280954960, 109057520, 70985142800),ranks129_66,
    statsWU_of_cached (by decide) start129_66 plate129_66 (by decide +kernel),by decide⟩
def c369_129_66 : Capacity 369 129 66 :=
  ⟨(base129_66, tail129_66),(1310595, 282537970, 109425745, 71569273490),ranks129_66,
    statsWU_of_cached (by decide) start129_66 plate129_66 (by decide +kernel),by decide⟩
def c379_129_66 : Capacity 379 129 66 :=
  ⟨(base129_66, tail129_66),(1353495, 298604020, 113107995, 77586363140),ranks129_66,
    statsWU_of_cached (by decide) start129_66 plate129_66 (by decide +kernel),by decide⟩
def c390_129_66 : Capacity 390 129 66 :=
  ⟨(base129_66, tail129_66),(1400685, 316772170, 117158470, 84581572790),ranks129_66,
    statsWU_of_cached (by decide) start129_66 plate129_66 (by decide +kernel),by decide⟩
def c415_129_66 : Capacity 415 129 66 :=
  ⟨(base129_66, tail129_66),(1507935, 359993920, 126364095, 102005515040),ranks129_66,
    statsWU_of_cached (by decide) start129_66 plate129_66 (by decide +kernel),by decide⟩
def c416_129_66 : Capacity 416 129 66 :=
  ⟨(base129_66, tail129_66),(1512225, 361778560, 126732320, 102747925280),ranks129_66,
    statsWU_of_cached (by decide) start129_66 plate129_66 (by decide +kernel),by decide⟩
def c417_129_66 : Capacity 417 129 66 :=
  ⟨(base129_66, tail129_66),(1516515, 363567490, 127100545, 103493909090),ranks129_66,
    statsWU_of_cached (by decide) start129_66 plate129_66 (by decide +kernel),by decide⟩
def c418_129_66 : Capacity 418 129 66 :=
  ⟨(base129_66, tail129_66),(1520805, 365360710, 127468770, 104243475050),ranks129_66,
    statsWU_of_cached (by decide) start129_66 plate129_66 (by decide +kernel),by decide⟩
def c419_129_66 : Capacity 419 129 66 :=
  ⟨(base129_66, tail129_66),(1525095, 367158220, 127836995, 104996631740),ranks129_66,
    statsWU_of_cached (by decide) start129_66 plate129_66 (by decide +kernel),by decide⟩
def c420_129_66 : Capacity 420 129 66 :=
  ⟨(base129_66, tail129_66),(1529385, 368960020, 128205220, 105753387740),ranks129_66,
    statsWU_of_cached (by decide) start129_66 plate129_66 (by decide +kernel),by decide⟩
def c421_129_66 : Capacity 421 129 66 :=
  ⟨(base129_66, tail129_66),(1533675, 370766110, 128573445, 106513751630),ranks129_66,
    statsWU_of_cached (by decide) start129_66 plate129_66 (by decide +kernel),by decide⟩

private def base111_55 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3191 6436 9735) (quad 16221 22812 29508 39384)) (n (quad 49413 59595 72947 86497) (quad 100245 117150 134295 151680))) (n (n (quad 172206 193011 214095 238301) (quad 262822 287658 315594 343878)) (n (quad 372510 404217 436302 468765) (quad 504275 540190 576510 615846)))) (n (n (n (quad 655611 695805 738981 782607) (quad 826683 873704 921193 969150)) (n (quad 1020012 1071357 1123185 1177875) (quad 1233060 1288740 1347236 1406236))) (n (n (quad 1465740 1528011 1590792 1654083) (quad 1720089 1786608 1853640 1923332)) (n (quad 1993537 2064256 2137578 2211413) (quad 2285762 2362658 2440066 2517989))))) (n (n (n (n (quad 2598402 2679327 2760767 2844641) (quad 2929026 3013927 3101205 3188994)) (n (quad 3277299 3367925 3459061 3550714) (quad 3644631 3739058 3834002 3931154))) (n (n (quad 4028815 4126994 4227324 4328163) (quad 4429520 4532972 4636932 4741411)) (n (quad 4847928 4954953 5062497 5172023) (quad 5282056 5392609 5505087 5618072)))) (n (n (n (quad 5731577 5846951 5962831 6079232) (quad 6197445 6316164 6435404 6556400)) (n (quad 6677901 6799924 6923646 7047873) (quad 7172622 7299014 7425910 7553329))) (n (n (quad 7682334 7811843 7941875 8073437) (quad 8205502 8338091 8472153 8606718)) (n (quad 8741807 8878313 9015321 9152854) (quad 9291747 9431142 9571062 9712286)))))) (n (n (n (n (n (quad 9854011 9996262 10139760 10283759) (quad 10428284 10574000 10720216 10866959)) (n (quad 11014836 11163213 11312117 11462099) (quad 11612580 11763589 11915619 12068148))) (n (n (quad 12221205 12375227 12529747 12684796) (quad 12840753 12997208 13154192 13312028)) (n (quad 13470361 13629224 13788882 13949037) (quad 14109722 14271146 14433066 14595517)))) (n (n (n (quad 14758650 14922279 15086439 15251225) (quad 15416506 15582319 15748701 15915578)) (n (quad 16082987 16250909 16419326 16588220) (quad 16757573 16927368 17097588 17268216))) (n (n (quad 17439236 17610632 17782388 17954489) (quad 18126920 18299666 18472713 18646047)) (n (quad 18819654 18993521 19167635 19341983) (quad 19516553 19691333 19866311 20041476))))) (n (n (n (n (quad 20216817 20392323 20567984 20743790) (quad 20919731 21095798 21271982 21448274)) (n (quad 21624666 21801150 21977718 22154363) (quad 22331078 22507856 22684691 22861577))) (n (n (quad 23038508 23215479 23392485 23569521) (quad 23746583 23923667 24100769 24277886)) (n (quad 24455015 24632153 24809298 24986448) (quad 25163601 25340756 25517912 25695068)))) (quadraticTree 5 25872224 177156 0)))) (quadraticTree 8 31541216 177156 0)) (quadraticTree 9 76893152 177156 0))
private def tail111_55 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173754 185742 198337) (quad 211558 225424 239954 255166))))) (n (n (n (n (quad 271080 287714 305087 323218) (quad 342126 361829 382347 403698)) (n (quad 425901 448975 472939 497811) (quad 523611 550357 578068 606763))) (n (n (quad 636461 667180 698940 731759) (quad 765656 800650 836760 874004)) (n (quad 912402 951972 992733 1034704) (quad 1077904 1122351 1168065 1215064)))) (n (n (n (quad 1263367 1312993 1363961 1416289) (quad 1469997 1525103 1581626 1639585)) (n (quad 1698999 1759886 1822266 1886157) (quad 1951578 2018548 2087086 2157210))) (n (n (quad 2228940 2302294 2377291 2453950) (quad 2532290 2612329 2694087 2777582)) (n (quad 2862833 2949859 3038679 3129311) (quad 3221775 3316089 3412272 3510343)))))) (n (n (n (n (n (quad 3610321 3712224 3816072 3921883) (quad 4029676 4139470 4251284 4365136)) (n (quad 4481046 4599032 4719113 4841308) (quad 4965636 5092115 5220765 5351604))) (n (n (quad 5484651 5619925 5757445 5897229) (quad 6039297 6183667 6330358 6479389)) (n (quad 6630779 6784546 6940710 7099289) (quad 7260302 7423768 7589706 7758134)))) (n (n (n (quad 7929072 8102538 8278551 8457130) (quad 8638294 8822061 9008451 9197482)) (n (quad 9389173 9583543 9780610 9980392) (quad 10182907 10388172 10596204 10807020))) (n (n (quad 11020636 11237068 11456332 11678443) (quad 11903416 12131266 12362007 12595653)) (n (quad 12832218 13071715 13314157 13559557) (quad 13807927 14059279 14313625 14570976))))) (n (n (n (n (quad 14831343 15094737 15361168 15630646) (quad 15903181 16178782 16457458 16739218)) (n (quad 17024070 17312022 17603082 17897257) (quad 18194554 18494980 18798541 19105243))) (n (n (quad 19415092 19728093 20044251 20363571) (quad 20686057 21011713 21340543 21672550)) (n (quad 22007737 22346107 22687662 23032404) (quad 23380335 23731456 24085768 24443272)))) (quadraticTree 5 24803968 363888 3192)))) (quadraticTree 8 38031616 466032 3192)) (quadraticTree 9 261522688 1283184 3192))
private theorem ranks111_55 : buildWUTables 111 55 = (base111_55, tail111_55) := by decide +kernel
private theorem start111_55 : tailBase 111 55 = (177156, 13810720, 11382140, 1165162460) := by decide +kernel
private theorem plate111_55 : tailPlate 111 55 = (3192, 235676) := by decide +kernel
def c295_111_55 : Capacity 295 111 55 :=
  ⟨(base111_55, tail111_55),(767676, 133686280, 54982200, 27184064180),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c307_111_55 : Capacity 307 111 55 :=
  ⟨(base111_55, tail111_55),(805980, 145234936, 57810312, 30666440420),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c308_111_55 : Capacity 308 111 55 :=
  ⟨(base111_55, tail111_55),(809172, 146218072, 58045988, 30969246308),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c312_111_55 : Capacity 312 111 55 :=
  ⟨(base111_55, tail111_55),(821940, 150182536, 58988692, 32200228340),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c313_111_55 : Capacity 313 111 55 :=
  ⟨(base111_55, tail111_55),(825132, 151181632, 59224368, 32512945388),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c318_111_55 : Capacity 318 111 55 :=
  ⟨(base111_55, tail111_55),(841092, 156224992, 60402748, 34106679068),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c325_111_55 : Capacity 325 111 55 :=
  ⟨(base111_55, tail111_55),(863436, 163419760, 62052480, 36423483740),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c329_111_55 : Capacity 329 111 55 :=
  ⟨(base111_55, tail111_55),(876204, 167601280, 62995184, 37792947500),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c331_111_55 : Capacity 331 111 55 :=
  ⟨(base111_55, tail111_55),(882588, 169711192, 63466536, 38490275012),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c332_111_55 : Capacity 332 111 55 :=
  ⟨(base111_55, tail111_55),(885780, 170770936, 63702212, 38842110020),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c333_111_55 : Capacity 333 111 55 :=
  ⟨(base111_55, tail111_55),(888972, 171833872, 63937888, 39196067708),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c341_111_55 : Capacity 341 111 55 :=
  ⟨(base111_55, tail111_55),(914508, 180452272, 65823296, 42104911772),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c347_111_55 : Capacity 347 111 55 :=
  ⟨(base111_55, tail111_55),(933660, 187050136, 67237352, 44377931780),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c350_111_55 : Capacity 350 111 55 :=
  ⟨(base111_55, tail111_55),(943236, 190392160, 67944380, 45544304540),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c351_111_55 : Capacity 351 111 55 :=
  ⟨(base111_55, tail111_55),(946428, 191512552, 68180056, 45937562132),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c352_111_55 : Capacity 352 111 55 :=
  ⟨(base111_55, tail111_55),(949620, 192636136, 68415732, 46333063700),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c353_111_55 : Capacity 353 111 55 :=
  ⟨(base111_55, tail111_55),(952812, 193762912, 68651408, 46730815628),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c354_111_55 : Capacity 354 111 55 :=
  ⟨(base111_55, tail111_55),(956004, 194892880, 68887084, 47130824300),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c355_111_55 : Capacity 355 111 55 :=
  ⟨(base111_55, tail111_55),(959196, 196026040, 69122760, 47533096100),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c363_111_55 : Capacity 363 111 55 :=
  ⟨(base111_55, tail111_55),(984732, 205206232, 71008168, 50833509188),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c364_111_55 : Capacity 364 111 55 :=
  ⟨(base111_55, tail111_55),(987924, 206368120, 71243844, 51256436420),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c366_111_55 : Capacity 366 111 55 :=
  ⟨(base111_55, tail111_55),(994308, 208701472, 71715196, 52109278172),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c370_111_55 : Capacity 370 111 55 :=
  ⟨(base111_55, tail111_55),(1007076, 213406480, 72657900, 53843089580),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c371_111_55 : Capacity 371 111 55 :=
  ⟨(base111_55, tail111_55),(1010268, 214590712, 72893576, 54282439652),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c379_111_55 : Capacity 379 111 55 :=
  ⟨(base111_55, tail111_55),(1035804, 224179480, 74778984, 57883156100),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c382_111_55 : Capacity 382 111 55 :=
  ⟨(base111_55, tail111_55),(1045380, 227827936, 75486012, 59273224220),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c383_111_55 : Capacity 383 111 55 :=
  ⟨(base111_55, tail111_55),(1048572, 229050472, 75721688, 59741455508),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c384_111_55 : Capacity 384 111 55 :=
  ⟨(base111_55, tail111_55),(1051764, 230276200, 75957364, 60212135060),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c385_111_55 : Capacity 385 111 55 :=
  ⟨(base111_55, tail111_55),(1054956, 231505120, 76193040, 60685269260),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c388_111_55 : Capacity 388 111 55 :=
  ⟨(base111_55, tail111_55),(1064532, 235211032, 76900068, 62119463588),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c404_111_55 : Capacity 404 111 55 :=
  ⟨(base111_55, tail111_55),(1115604, 255461080, 80670884, 70149692900),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c406_111_55 : Capacity 406 111 55 :=
  ⟨(base111_55, tail111_55),(1121988, 258049792, 81142236, 71199417212),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c415_111_55 : Capacity 415 111 55 :=
  ⟨(base111_55, tail111_55),(1150716, 269857000, 83263320, 76052371220),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c416_111_55 : Capacity 416 111 55 :=
  ⟨(base111_55, tail111_55),(1153908, 271184872, 83498996, 76604765972),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c420_111_55 : Capacity 420 111 55 :=
  ⟨(base111_55, tail111_55),(1166676, 276528280, 84441700, 78840998180),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c433_111_55 : Capacity 433 111 55 :=
  ⟨(base111_55, tail111_55),(1208172, 294247072, 87505488, 86407503308),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c437_111_55 : Capacity 437 111 55 :=
  ⟨(base111_55, tail111_55),(1220940, 299807536, 88448192, 88829101340),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c439_111_55 : Capacity 439 111 55 :=
  ⟨(base111_55, tail111_55),(1227324, 302606920, 88919544, 90056632820),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c440_111_55 : Capacity 440 111 55 :=
  ⟨(base111_55, tail111_55),(1230516, 304011400, 89155220, 90674604020),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩
def c441_111_55 : Capacity 441 111 55 :=
  ⟨(base111_55, tail111_55),(1233708, 305419072, 89390896, 91295387372),ranks111_55,
    statsWU_of_cached (by decide) start111_55 plate111_55 (by decide +kernel),by decide⟩

private def base101_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2651 5351 8100) (quad 13496 18987 24573 32799)) (n (quad 41163 49665 60797 72107) (quad 83595 97700 112020 126555))) (n (n (quad 143691 161076 178710 198926) (quad 219422 240198 263534 287178)) (n (quad 311130 337617 364437 391590) (quad 421250 451265 481635 514481)))) (n (n (n (quad 547701 581295 617331 653757) (quad 690573 729794 769418 809445)) (n (quad 851837 894642 937860 983400) (quad 1029360 1075740 1124396 1173476))) (n (n (quad 1222980 1274711 1326867 1379448) (quad 1434205 1489386 1544993 1602724)) (n (quad 1660879 1719460 1780114 1841191) (quad 1902695 1966220 2030168 2094543))))) (n (n (n (n (quad 2160888 2227655 2294850 2363963) (quad 2433498 2503461 2575291 2647542)) (n (quad 2720222 2794717 2869633 2944978) (quad 3022087 3099616 3177575 3257246))) (n (n (quad 3337337 3417858 3500040 3582641) (quad 3665673 3750314 3835374 3920865)) (n (quad 4007914 4095381 4183280 4272685) (quad 4362508 4452763 4544473 4636600)))) (n (n (n (quad 4729160 4823123 4917503 5012316) (quad 5108481 5205062 5302077 5400392)) (n (quad 5499123 5598288 5698702 5799531) (quad 5900795 6003256 6106132 6209443))) (n (n (quad 6313900 6418771 6524078 6630479) (quad 6737294 6844545 6952839 7061546)) (n (quad 7170690 7280825 7391373 7502358) (quad 7614283 7726620 7839395 7953058)))))) (n (n (n (n (n (quad 8067133 8181646 8296996 8412757) (quad 8528957 8645942 8763338 8881173)) (n (quad 8999742 9118721 9238140 9358241) (quad 9478752 9599703 9721285 9843276))) (n (n (quad 9965708 10088719 10212139 10336000) (quad 10460389 10585186 10710425 10836140)) (n (quad 10962263 11088828 11215818 11343216) (quad 11471006 11599172 11727698 11856569)))) (n (n (n (quad 11985770 12115286 12245103 12375207) (quad 12505584 12636221 12767105 12898223)) (n (quad 13029563 13161113 13292861 13424796) (quad 13556907 13689183 13821614 13954190))) (n (n (quad 14086901 14219738 14352692 14485754) (quad 14618916 14752170 14885508 15018923)) (n (quad 15152408 15285956 15419561 15553217) (quad 15686918 15820659 15954435 16088241))))) (n (n (n (n (quad 16222073 16355927 16489799 16623686) (quad 16757585 16891493 17025408 17159328)) (n (quad 17293251 17427176 17561102 17695028) (quad 17828954 17962880 18096806 18230732))) (quadraticTree 4 18364658 133926 0)) (quadraticTree 5 20507474 133926 0)))) (quadraticTree 8 24793106 133926 0)) (quadraticTree 9 59078162 133926 0))
private def tail101_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122264 131496 141238 151508)) (n (quad 162323 173700 185656 198209) (quad 211375 225172 239617 254727))))) (n (n (n (n (quad 270519 287011 304219 322161) (quad 340854 360315 380561 401610)) (n (quad 423478 446183 469742 494172) (quad 519490 545714 572860 600946))) (n (n (quad 629989 660006 691014 723031) (quad 756073 790158 825303 861525)) (n (quad 898841 937269 976825 1017527) (quad 1059392 1102437 1146679 1192136)))) (n (n (n (quad 1238824 1286761 1335964 1386450) (quad 1438236 1491340 1545778 1601568)) (n (quad 1658727 1717272 1777220 1838589) (quad 1901395 1965656 2031389 2098611))) (n (n (quad 2167339 2237591 2309383 2382733) (quad 2457658 2534175 2612301 2692054)) (n (quad 2773450 2856507 2941242 3027672) (quad 3115814 3205686 3297304 3390686)))))) (n (n (n (n (n (quad 3485849 3582810 3681586 3782195) (quad 3884653 3988978 4095187 4203297)) (n (quad 4313325 4425289 4539205 4655091) (quad 4772964 4892841 5014739 5138676))) (n (n (quad 5264668 5392733 5522888 5655150) (quad 5789536 5926064 6064750 6205612)) (n (quad 6348667 6493932 6641424 6791160) (quad 6943156 7097428 7253992 7412863)))) (n (n (n (quad 7574056 7737586 7903467 8071713) (quad 8242338 8415355 8590777 8768617)) (n (quad 8948887 9131599 9316765 9504396) (quad 9694503 9887097 10082188 10279786))) (n (n (quad 10479901 10682542 10887718 11095438) (quad 11305710 11518542 11733942 11951917)) (n (quad 12172474 12395620 12621361 12849703) (quad 13080652 13314213 13550391 13789191))))) (n (n (n (n (quad 14030617 14274673 14521363 14770690) (quad 15022657 15277267 15534522 15794424)) (n (quad 16056975 16322176 16590028 16860532) (quad 17133688 17409496 17687956 17969068))) (quadraticTree 4 18252832 286416 2652)) (quadraticTree 5 23153728 328848 2652)))) (quadraticTree 8 34992256 413712 2652)) (quadraticTree 9 227463808 1092624 2652))
private theorem ranks101_53 : buildWUTables 101 53 = (base101_53, tail101_53) := by decide +kernel
private theorem start101_53 : tailBase 101 53 = (133926, 9491950, 7823400, 728217100) := by decide +kernel
private theorem plate101_53 : tailPlate 101 53 = (2652, 178126) := by decide +kernel
def c263_101_53 : Capacity 263 101 53 :=
  ⟨(base101_53, tail101_53),(566202, 88166182, 36857938, 16003986388),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c265_101_53 : Capacity 265 101 53 :=
  ⟨(base101_53, tail101_53),(571506, 89569090, 37214190, 16375056880),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c266_101_53 : Capacity 266 101 53 :=
  ⟨(base101_53, tail101_53),(574158, 90274522, 37392316, 16562701792),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c267_101_53 : Capacity 267 101 53 :=
  ⟨(base101_53, tail101_53),(576810, 90982606, 37570442, 16751760220),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c273_101_53 : Capacity 273 101 53 :=
  ⟨(base101_53, tail101_53),(592722, 95286802, 38639198, 17916091648),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c274_101_53 : Capacity 274 101 53 :=
  ⟨(base101_53, tail101_53),(595374, 96013450, 38817324, 18115193200),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c279_101_53 : Capacity 279 101 53 :=
  ⟨(base101_53, tail101_53),(608634, 99686470, 39707954, 19132646260),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c280_101_53 : Capacity 280 101 53 :=
  ⟨(base101_53, tail101_53),(611286, 100429030, 39886080, 19340563060),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c281_101_53 : Capacity 281 101 53 :=
  ⟨(base101_53, tail101_53),(613938, 101174242, 40064206, 19549967632),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c282_101_53 : Capacity 282 101 53 :=
  ⟨(base101_53, tail101_53),(616590, 101922106, 40242332, 19760865280),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c283_101_53 : Capacity 283 101 53 :=
  ⟨(base101_53, tail101_53),(619242, 102672622, 40420458, 19973261308),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c284_101_53 : Capacity 284 101 53 :=
  ⟨(base101_53, tail101_53),(621894, 103425790, 40598584, 20187161020),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c285_101_53 : Capacity 285 101 53 :=
  ⟨(base101_53, tail101_53),(624546, 104181610, 40776710, 20402569720),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c292_101_53 : Capacity 292 101 53 :=
  ⟨(base101_53, tail101_53),(643110, 109546606, 42023592, 21953127820),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c293_101_53 : Capacity 293 101 53 :=
  ⟨(base101_53, tail101_53),(645762, 110323642, 42201718, 22180799368),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c294_101_53 : Capacity 294 101 53 :=
  ⟨(base101_53, tail101_53),(648414, 111103330, 42379844, 22410027640),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c298_101_53 : Capacity 298 101 53 :=
  ⟨(base101_53, tail101_53),(659022, 114248602, 43092348, 23342614048),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c299_101_53 : Capacity 299 101 53 :=
  ⟨(base101_53, tail101_53),(661674, 115041550, 43270474, 23579705500),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c300_101_53 : Capacity 300 101 53 :=
  ⟨(base101_53, tail101_53),(664326, 115837150, 43448600, 23818385500),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c301_101_53 : Capacity 301 101 53 :=
  ⟨(base101_53, tail101_53),(666978, 116635402, 43626726, 24058659352),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c313_101_53 : Capacity 313 101 53 :=
  ⟨(base101_53, tail101_53),(698802, 126421282, 45764238, 27068196688),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c319_101_53 : Capacity 319 101 53 :=
  ⟨(base101_53, tail101_53),(714714, 131457430, 46832994, 28662183940),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c320_101_53 : Capacity 320 101 53 :=
  ⟨(base101_53, tail101_53),(717366, 132306070, 47011120, 28933748740),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c326_101_53 : Capacity 326 101 53 :=
  ⟨(base101_53, tail101_53),(733278, 137453602, 48079876, 30599021752),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c327_101_53 : Capacity 327 101 53 :=
  ⟨(base101_53, tail101_53),(735930, 138320806, 48258002, 30882597460),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c328_101_53 : Capacity 328 101 53 :=
  ⟨(base101_53, tail101_53),(738582, 139190662, 48436128, 31167910228),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c335_101_53 : Capacity 335 101 53 :=
  ⟨(base101_53, tail101_53),(757146, 145353910, 49683010, 33214182820),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c348_101_53 : Capacity 348 101 53 :=
  ⟨(base101_53, tail101_53),(791622, 157144702, 51998648, 37247116348),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c349_101_53 : Capacity 349 101 53 :=
  ⟨(base101_53, tail101_53),(794274, 158070250, 52176774, 37570132600),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c350_101_53 : Capacity 350 101 53 :=
  ⟨(base101_53, tail101_53),(796926, 158998450, 52354900, 37895002600),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c354_101_53 : Capacity 354 101 53 :=
  ⟨(base101_53, tail101_53),(807534, 162737770, 53067404, 39213126160),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c366_101_53 : Capacity 366 101 53 :=
  ⟨(base101_53, tail101_53),(839358, 174210322, 55204916, 43349360392),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c367_101_53 : Capacity 367 101 53 :=
  ⟨(base101_53, tail101_53),(842010, 175183606, 55383042, 43706555620),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c368_101_53 : Capacity 368 101 53 :=
  ⟨(base101_53, tail101_53),(844662, 176159542, 55561168, 44065700068),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c369_101_53 : Capacity 369 101 53 :=
  ⟨(base101_53, tail101_53),(847314, 177138130, 55739294, 44426799040),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c370_101_53 : Capacity 370 101 53 :=
  ⟨(base101_53, tail101_53),(849966, 178119370, 55917420, 44789857840),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c371_101_53 : Capacity 371 101 53 :=
  ⟨(base101_53, tail101_53),(852618, 179103262, 56095546, 45154881772),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c372_101_53 : Capacity 372 101 53 :=
  ⟨(base101_53, tail101_53),(855270, 180089806, 56273672, 45521876140),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c385_101_53 : Capacity 385 101 53 :=
  ⟨(base101_53, tail101_53),(889746, 193156210, 58589310, 50474525920),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c418_101_53 : Capacity 418 101 53 :=
  ⟨(base101_53, tail101_53),(977262, 228337642, 64467468, 64625396368),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c419_101_53 : Capacity 419 101 53 :=
  ⟨(base101_53, tail101_53),(979914, 229448830, 64645594, 65090984140),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c420_101_53 : Capacity 420 101 53 :=
  ⟨(base101_53, tail101_53),(982566, 230562670, 64823720, 65558796940),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩
def c421_101_53 : Capacity 421 101 53 :=
  ⟨(base101_53, tail101_53),(985218, 231679162, 65001846, 66028840072),ranks101_53,
    statsWU_of_cached (by decide) start101_53 plate101_53 (by decide +kernel),by decide⟩

private def base100_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2600 5249 7946) (quad 13239 18627 24108 32178)) (n (quad 40386 48729 59651 70751) (quad 82025 95865 109920 124185))) (n (n (quad 141000 158064 175371 195209) (quad 215327 235718 258618 281826)) (n (quad 305334 331326 357651 384300) (quad 413405 442865 472670 504900)))) (n (n (n (quad 537504 570471 605829 641577) (quad 677703 716183 755066 794339)) (n (quad 835926 877926 920325 964995) (quad 1010085 1055580 1103300 1151444))) (n (n (quad 1199996 1250724 1301877 1353438) (quad 1407124 1461235 1515754 1572347)) (n (quad 1629365 1686791 1746240 1806114) (quad 1866396 1928650 1991329 2054416))))) (n (n (n (n (quad 2119424 2184857 2250698 2318409) (quad 2386545 2455089 2525452 2596240)) (n (quad 2667436 2740400 2813789 2887586) (quad 2963100 3039039 3115386 3193399))) (n (n (quad 3271837 3350683 3431144 3512030) (quad 3593324 3676182 3759465 3843156)) (n (quad 3928360 4013989 4100026 4187525) (quad 4275449 4363781 4453524 4543692)))) (n (n (n (quad 4634268 4726204 4818565 4911334) (quad 5005412 5099915 5194826 5290995)) (n (quad 5387589 5484591 5582800 5681434) (quad 5780476 5880674 5981297 6082328))) (n (n (quad 6184464 6287025 6389994 6494017) (quad 6598465 6703321 6809180 6915464)) (n (quad 7022156 7129800 7237869 7346346) (quad 7455724 7565527 7675738 7786799)))))) (n (n (n (n (n (quad 7898285 8010179 8122872 8235990) (quad 8349516 8463790 8578489 8693596)) (n (quad 8809400 8925629 9042266 9159549) (quad 9277257 9395373 9514084 9633220))) (n (n (quad 9752764 9872852 9993365 10114286) (quad 10235700 10357539 10479786 10602475)) (n (quad 10725589 10849111 10973025 11097315) (quad 11221965 11346960 11472285 11597925)))) (n (n (n (quad 11723866 11850094 11976595 12103356) (quad 12230364 12357606 12485070 12612744)) (n (quad 12740616 12868675 12996910 13125310) (quad 13253865 13382565 13511400 13640361))) (n (n (quad 13769439 13898625 14027911 14157289) (quad 14286751 14416290 14545899 14675571)) (n (quad 14805300 14935080 15064905 15194770) (quad 15324670 15454600 15584556 15714534))))) (n (n (n (n (quad 15844530 15974541 16104564 16234596) (quad 16364635 16494679 16624726 16754775)) (n (quad 16884825 17014875 17144925 17274975) (quad 17405025 17535075 17665125 17795175))) (quadraticTree 4 17925225 130050 0)) (quadraticTree 5 20006025 130050 0)))) (quadraticTree 8 24167625 130050 0)) (quadraticTree 9 57460425 130050 0))
private def tail100_52 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122264 131495 141236 151504)) (n (quad 162316 173689 185640 198186) (quad 211344 225131 239564 254660))))) (n (n (n (n (quad 270436 286909 304096 322014) (quad 340680 360111 380324 401336)) (n (quad 423164 445825 469336 493714) (quad 518976 545139 572220 600236))) (n (n (quad 629204 659141 690064 721990) (quad 754936 788919 823956 860064)) (n (quad 897260 935561 974984 1015546) (quad 1057264 1100155 1144236 1189524)))) (n (n (n (quad 1236036 1283789 1332800 1383086) (quad 1434664 1487551 1541764 1597320)) (n (quad 1654236 1712529 1772216 1833314) (quad 1895840 1959811 2025244 2092156))) (n (n (quad 2160564 2230485 2301936 2374934) (quad 2449496 2525639 2603380 2682736)) (n (quad 2763724 2846361 2930664 3016650) (quad 3104336 3193739 3284876 3377764)))))) (n (n (n (n (n (quad 3472420 3568861 3667104 3767166) (quad 3869064 3972815 4078436 4185944)) (n (quad 4295356 4406689 4519960 4635186) (quad 4752384 4871571 4992764 5115980))) (n (n (quad 5241236 5368549 5497936 5629414) (quad 5763000 5898711 6036564 6176576)) (n (quad 6318764 6463145 6609735 6758550) (quad 6909606 7062918 7218501 7376370)))) (n (n (n (quad 7536539 7699022 7863833 8030985) (quad 8200491 8372364 8546616 8723259)) (n (quad 8902305 9083765 9267650 9453971) (quad 9642738 9833961 10027650 10223814))) (n (n (quad 10422462 10623603 10827245 11033396) (quad 11242064 11453256 11666979 11883240)) (n (quad 12102045 12323400 12547311 12773783) (quad 13002821 13234430 13468614 13705377))))) (n (n (n (n (quad 13944723 14186655 14431176 14678289) (quad 14927996 15180299 15435200 15692700)) (n (quad 15952800 16215501 16480803 16748706) (quad 17019210 17292315 17568021 17846328))) (quadraticTree 4 18127236 283509 2601)) (quadraticTree 5 22975500 325125 2601)))) (quadraticTree 8 34669596 408357 2601)) (quadraticTree 9 224105628 1074213 2601))
private theorem ranks100_52 : buildWUTables 100 52 = (base100_52, tail100_52) := by decide +kernel
private theorem start100_52 : tailBase 100 52 = (130050, 9125175, 7521650, 693101475) := by decide +kernel
private theorem plate100_52 : tailPlate 100 52 = (2601, 172975) := by decide +kernel
def c266_100_52 : Capacity 266 100 52 :=
  ⟨(base100_52, tail100_52),(564417, 88614336, 36408475, 16249086846),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c275_100_52 : Capacity 275 100 52 :=
  ⟨(base100_52, tail100_52),(587826, 94958175, 37965250, 17968423275),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c276_100_52 : Capacity 276 100 52 :=
  ⟨(base100_52, tail100_52),(590427, 95676051, 38138225, 18166557051),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c286_100_52 : Capacity 286 100 52 :=
  ⟨(base100_52, tail100_52),(616437, 102997866, 39867975, 20227862556),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c288_100_52 : Capacity 288 100 52 :=
  ⟨(base100_52, tail100_52),(621639, 104493441, 40213925, 20657841669),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c292_100_52 : Capacity 292 100 52 :=
  ⟨(base100_52, tail100_52),(632043, 107515803, 40905825, 21535850835),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c293_100_52 : Capacity 293 100 52 :=
  ⟨(base100_52, tail100_52),(634644, 108277896, 41078800, 21759144084),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c294_100_52 : Capacity 294 100 52 :=
  ⟨(base100_52, tail100_52),(637245, 109042590, 41251775, 21983964120),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c298_100_52 : Capacity 298 100 52 :=
  ⟨(base100_52, tail100_52),(647649, 112127376, 41943675, 22898616174),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c317_100_52 : Capacity 317 100 52 :=
  ⟨(base100_52, tail100_52),(697068, 127348428, 45230200, 27588182760),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c318_100_52 : Capacity 318 100 52 :=
  ⟨(base100_52, tail100_52),(699669, 128175546, 45403175, 27851206284),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c330_100_52 : Capacity 330 100 52 :=
  ⟨(base100_52, tail100_52),(730881, 138303840, 47478875, 31138209630),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c332_100_52 : Capacity 332 100 52 :=
  ⟨(base100_52, tail100_52),(736083, 140028303, 47824825, 31709870415),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c335_100_52 : Capacity 335 100 52 :=
  ⟨(base100_52, tail100_52),(743886, 142634505, 48343750, 32580347085),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c349_100_52 : Capacity 349 100 52 :=
  ⟨(base100_52, tail100_52),(780300, 155106300, 50765400, 36852528600),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c351_100_52 : Capacity 351 100 52 :=
  ⟨(base100_52, tail100_52),(785502, 156929601, 51111350, 37491596901),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c361_100_52 : Capacity 361 100 52 :=
  ⟨(base100_52, tail100_52),(811512, 166202166, 52841100, 40797480906),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c362_100_52 : Capacity 362 100 52 :=
  ⟨(base100_52, tail100_52),(814113, 167143728, 53014075, 41138326350),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c373_100_52 : Capacity 373 100 52 :=
  ⟨(base100_52, tail100_52),(842724, 177672576, 54916800, 45013228524),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c375_100_52 : Capacity 375 100 52 :=
  ⟨(base100_52, tail100_52),(847926, 179620725, 55262750, 45742811625),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c380_100_52 : Capacity 380 100 52 :=
  ⟨(base100_52, tail100_52),(860931, 184536615, 56127625, 47601044055),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c406_100_52 : Capacity 406 100 52 :=
  ⟨(base100_52, tail100_52),(928557, 211147446, 60624975, 58076210016),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c408_100_52 : Capacity 408 100 52 :=
  ⟨(base100_52, tail100_52),(933759, 213267261, 60970925, 58940035929),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c412_100_52 : Capacity 412 100 52 :=
  ⟨(base100_52, tail100_52),(944163, 217538103, 61662825, 60693229575),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩
def c413_100_52 : Capacity 413 100 52 :=
  ⟨(base100_52, tail100_52),(946764, 218612316, 61835800, 61136879544),ranks100_52,
    statsWU_of_cached (by decide) start100_52 plate100_52 (by decide +kernel),by decide⟩

private def base88_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2015 4070 6170) (quad 10276 14464 18735 25004)) (n (quad 31391 37899 46392 55038) (quad 63839 74610 85566 96708))) (n (n (quad 109802 123110 136632 152085) (quad 167778 183710 201549 219651)) (n (quad 238014 258257 278783 299589) (quad 322245 345201 368453 393522)))) (n (n (n (quad 418905 444597 472070 499868) (quad 527985 557844 588036 618554)) (n (quad 650772 683328 716214 750756) (quad 785639 820856 857683 894855))) (n (n (quad 932362 971435 1010853 1050610) (quad 1091884 1133507 1175467 1218900)) (n (quad 1262680 1306801 1352345 1398240) (quad 1444474 1492087 1540049 1588354))))) (n (n (n (n (quad 1637988 1687975 1738303 1789916) (quad 1841880 1894189 1947733 2001632)) (n (quad 2055874 2111307 2167093 2223226) (quad 2280500 2338131 2396107 2455180))) (n (n (quad 2514608 2574385 2635209 2696392) (quad 2757922 2820455 2883345 2946586)) (n (quad 3010780 3075335 3140239 3206052) (quad 3272224 3338749 3406133 3473880)))) (n (n (n (quad 3541978 3610891 3680165 3749794) (quad 3820188 3890947 3962059 4033892)) (n (quad 4106088 4178641 4251865 4325456) (quad 4399402 4473975 4548913 4624210))) (n (n (quad 4700084 4776327 4852927 4930060) (quad 5007560 5085421 5163765 5242480)) (n (quad 5321554 5401067 5480949 5561194) (quad 5641828 5722835 5804203 5885916)))))) (n (n (n (n (n (quad 5968001 6050403 6133149 6216224) (quad 6299615 6383307 6467328 6551622)) (n (quad 6636217 6721099 6806254 6891669) (quad 6977331 7063227 7149345 7235673))) (n (n (quad 7322199 7408912 7495801 7582855) (quad 7670064 7757418 7844907 7932522)) (n (quad 8020254 8108094 8196034 8284066) (quad 8372182 8460375 8548638 8636964)))) (n (n (n (quad 8725347 8813781 8902260 8990779) (quad 9079333 9167917 9256527 9345159)) (n (quad 9433809 9522474 9611151 9699837) (quad 9788530 9877228 9965929 10054632))) (quadraticTree 4 10143336 88704 0))) (quadraticTree 6 11562600 88704 0))) (quadraticTree 8 17239656 88704 0)) (quadraticTree 9 39947880 88704 0))
private def tail88_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76620 83134))) (n (n (quad 90050 97381 105144 113351) (quad 122020 131163 140798 150937)) (n (quad 161598 172793 184540 196851) (quad 209744 223231 237330 252053))))) (n (n (n (n (quad 267418 283437 300128 317503) (quad 335580 354371 373894 394161)) (n (quad 415190 436993 459588 482987) (quad 507208 532263 558170 584941))) (n (n (quad 612594 641141 670600 700983) (quad 732308 764587 797838 832073)) (n (quad 867310 903561 940844 979171) (quad 1018560 1059023 1100578 1143237)))) (n (n (n (quad 1187018 1231933 1278000 1325231) (quad 1373644 1423251 1474070 1526113)) (n (quad 1579398 1633937 1689748 1746843) (quad 1805240 1864951 1925994 1988381))) (n (n (quad 2052130 2117253 2183768 2251687) (quad 2321028 2391803 2464030 2537721)) (n (quad 2612894 2689561 2767740 2847443) (quad 2928688 3011487 3095858 3181813)))))) (n (n (n (n (n (quad 3269369 3358539 3449339 3541782) (quad 3635884 3731658 3829119 3928281)) (n (quad 4029158 4131764 4236113 4342218) (quad 4450092 4559748 4671198 4784454))) (n (n (quad 4899528 5016431 5135174 5255768) (quad 5378223 5502549 5628756 5756853)) (n (quad 5886849 6018753 6152573 6288317) (quad 6425993 6565608 6707169 6850683)))) (n (n (n (quad 6996156 7143594 7293003 7444388) (quad 7597754 7753106 7910448 8069784)) (n (quad 8231118 8394453 8559792 8727138) (quad 8896493 9067859 9241238 9416631))) (quadraticTree 4 9594039 179424 2016))) (quadraticTree 6 12706743 211680 2016))) (quadraticTree 8 30318519 340704 2016)) (quadraticTree 9 183340983 856800 2016))
private theorem ranks88_41 : buildWUTables 88 41 = (base88_41, tail88_41) := by decide +kernel
private theorem start88_41 : tailBase 88 41 = (88704, 5468568, 4495316, 365151528) := by decide +kernel
private theorem plate88_41 : tailPlate 88 41 = (2016, 117691) := by decide +kernel
def c222_88_41 : Capacity 222 88 41 :=
  ⟨(base88_41, tail88_41),(360864, 47653368, 20383601, 7317115848),ranks88_41,
    statsWU_of_cached (by decide) start88_41 plate88_41 (by decide +kernel),by decide⟩
def c227_88_41 : Capacity 227 88 41 :=
  ⟨(base88_41, tail88_41),(370944, 49921368, 20972056, 7827436008),ranks88_41,
    statsWU_of_cached (by decide) start88_41 plate88_41 (by decide +kernel),by decide⟩
def c228_88_41 : Capacity 228 88 41 :=
  ⟨(base88_41, tail88_41),(372960, 50381016, 21089747, 7932235752),ranks88_41,
    statsWU_of_cached (by decide) start88_41 plate88_41 (by decide +kernel),by decide⟩
def c229_88_41 : Capacity 229 88 41 :=
  ⟨(base88_41, tail88_41),(374976, 50842680, 21207438, 8037956808),ranks88_41,
    statsWU_of_cached (by decide) start88_41 plate88_41 (by decide +kernel),by decide⟩
def c266_88_41 : Capacity 266 88 41 :=
  ⟨(base88_41, tail88_41),(449568, 69341496, 25562005, 12634166664),ranks88_41,
    statsWU_of_cached (by decide) start88_41 plate88_41 (by decide +kernel),by decide⟩
private def base181_92 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 8371 16831 25380) (quad 42296 59387 76653 102279)) (n (quad 128163 154305 188797 223627) (quad 258795 302300 346220 390555))) (n (n (quad 443211 496356 549990 611926) (quad 674422 737478 808814 880778)) (n (quad 953370 1034217 1115757 1197990) (quad 1288450 1379665 1471635 1571801)))) (n (n (n (quad 1672781 1774575 1884531 1995357) (quad 2107053 2226874 2347618 2469285)) (n (quad 2599037 2729762 2861460 3001200) (quad 3141960 3283740 3433516 3584356))) (n (n (quad 3736260 3896111 4057067 4219128) (quad 4389084 4560183 4732425 4912507)) (n (quad 5093767 5276205 5466425 5657855) (quad 5850495 6050856 6252456 6455295))))) (n (n (n (n (quad 6665791 6877552 7090578 7311194) (quad 7533098 7756290 7987002 8219022)) (n (quad 8452350 8693125 8935225 9178650) (quad 9429446 9681581 9935055 10195821))) (n (n (quad 10457937 10721403 10992079 11264113) (quad 11537505 11818022 12099902 12383145)) (n (quad 12673425 12965070 13258080 13558036) (quad 13859357 14162043 14471584 14782489)))) (n (n (n (quad 15094760 15413794 15734192 16055956) (quad 16384392 16714191 17045357 17383103)) (n (quad 17722212 18062688 18409653 18757980) (quad 19107675 19463767 19821221 20180043))) (n (n (quad 20545171 20911660 21279518 21653590) (quad 22029023 22405825 22788750 23173035)) (n (quad 23558690 23950376 24343422 24737838) (quad 25138194 25539909 25942995 26351929)))))) (n (n (n (n (n (quad 26762222 27173886 27591307 28010086) (quad 28430237 28856053 29283227 29711773)) (n (quad 30145893 30581370 31018220 31460552) (quad 31904241 32349303 32799756 33251565))) (n (n (quad 33704748 34163230 34623068 35084280) (quad 35550700 36018475 36487625 36961891)) (n (quad 37437512 37914508 38396529 38879904) (quad 39364655 39854339 40345377 40837791)))) (n (n (n (quad 41335047 41833656 42333642 42838378) (quad 43344467 43851933 44364058 44877535)) (n (quad 45392390 45911812 46432586 46954738) (quad 47481366 48009345 48538703 49072445))) (n (n (quad 49607538 50144010 50684775 51226890) (quad 51770385 52318081 52867127 53417553)) (n (quad 53972089 54527974 55085240 55646524) (quad 56209157 56773171 57341112 57910401))))) (n (n (n (n (quad 58481072 59055578 59631432 60208668) (quad 60789648 61371975 61955685 62543047)) (n (quad 63131756 63721848 64315501 64910500) (quad 65506883 66106735 66707933 67310515))) (n (n (quad 67916475 68523780 69132470 69744446) (quad 70357767 70972473 71590374 72209619)) (n (quad 72830250 73453984 74079062 74705526) (quad 75335002 75965821 76598027 77233153)))) (n (n (n (quad 77869622 78507478 79148163 79790190) (quad 80433605 81079757 81727251 82376133)) (n (quad 83027661 83680530 84334788 84991600) (quad 85649753 86309295 86971300 87634645))) (n (n (quad 88299380 88966486 89634932 90304768) (quad 90976884 91650339 92325185 93002219)) (n (quad 93680592 94360356 95042217 95725416) (quad 96410007 97096603 97784537 98473863))))))) (n (n (n (n (n (n (quad 99165103 99857680 100551650 101247442) (quad 101944571 102643093 103343346 104044935)) (n (quad 104747918 105452540 106158498 106865850) (quad 107574750 108284985 108996615 109709701))) (n (n (quad 110424122 111139938 111857119 112575635) (quad 113295456 114016553 114738897 115462459)) (n (quad 116187211 116913125 117640173 118368328) (quad 119097563 119827851 120559166 121291482)))) (n (n (n (quad 122024773 122759014 123494180 124230246) (quad 124967188 125704982 126443604 127183031)) (n (quad 127923240 128664208 129405913 130148333) (quad 130891446 131635231 132379667 133124733))) (n (n (quad 133870409 134616675 135363511 136110898) (quad 136858817 137607249 138356176 139105580)) (n (quad 139855443 140605748 141356478 142107616) (quad 142859146 143611052 144363318 145115929))))) (n (n (n (n (quad 145868870 146622126 147375683 148129527) (quad 148883644 149638021 150392645 151147503)) (n (quad 151902583 152657873 153413361 154169036) (quad 154924887 155680903 156437074 157193390))) (n (n (quad 157949841 158706418 159463112 160219914) (quad 160976816 161733810 162490888 163248043)) (n (quad 164005268 164762556 165519901 166277297) (quad 167034738 167792219 168549735 169307281)))) (n (n (n (quad 170064853 170822447 171580059 172337686) (quad 173095325 173852973 174610628 175368288)) (n (quad 176125951 176883616 177641282 178398948) (quad 179156614 179914280 180671946 181429612))) (quadraticTree 4 182187278 757666 0)))) (quadraticTree 7 194309934 757666 0))) (quadraticTree 9 291291182 757666 0))
private def tail181_92 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255255))))) (n (n (n (n (quad 271216 287914 305371 323610) (quad 342654 362526 383250 404850)) (n (quad 427350 450775 475150 500500) (quad 526851 554229 582660 612171))) (n (n (quad 642789 674541 707455 741559) (quad 776881 813450 851295 890445)) (n (quad 930930 972780 1016025 1060696) (quad 1106823 1154437 1203568 1254247)))) (n (n (n (quad 1306504 1360370 1415875 1473050) (quad 1531925 1592531 1654898 1719057)) (n (quad 1785038 1852872 1922589 1994220) (quad 2067795 2143345 2220900 2300491))) (n (n (quad 2382148 2465902 2551783 2639822) (quad 2730049 2822495 2917190 3014165)) (n (quad 3113450 3215076 3319073 3425472) (quad 3534303 3645597 3759384 3875695)))))) (n (n (n (n (n (quad 3994560 4116010 4240075 4366786) (quad 4496173 4628267 4763098 4900697)) (n (quad 5041094 5184320 5330405 5479380) (quad 5631275 5786121 5943948 6104787))) (n (n (quad 6268668 6435622 6605679 6778870) (quad 6955225 7134775 7317550 7503581)) (n (quad 7692898 7885532 8081513 8280872) (quad 8483639 8689845 8899520 9112695)))) (n (n (n (quad 9329400 9549666 9773523 10001002) (quad 10232133 10466947 10705474 10947745)) (n (quad 11193790 11443640 11697325 11954876) (quad 12216323 12481697 12751028 13024347))) (n (n (quad 13301684 13583070 13868535 14158110) (quad 14451825 14749711 15051798 15358117)) (n (quad 15668698 15983572 16302769 16626320) (quad 16954255 17286605 17623400 17964671))))) (n (n (n (n (quad 18310448 18660762 19015643 19375122) (quad 19739229 20107995 20481450 20859625)) (n (quad 21242550 21630256 22022773 22420132) (quad 22822363 23229497 23641564 24058595))) (n (n (quad 24480620 24907670 25339775 25776966) (quad 26219273 26666727 27119358 27577197)) (n (quad 28040274 28508620 28982265 29461240) (quad 29945575 30435301 30930448 31431047)))) (n (n (n (quad 31937128 32448722 32965859 33488570) (quad 34016885 34550835 35090450 35635761)) (n (quad 36186798 36743592 37306173 37874572) (quad 38448819 39028945 39614980 40206955))) (n (n (quad 40804900 41408846 42018823 42634862) (quad 43256993 43885247 44519654 45160245)) (n (quad 45807050 46460100 47119425 47785056) (quad 48457023 49135357 49820088 50511247))))))) (n (n (n (n (n (n (quad 51208864 51912970 52623595 53340770) (quad 54064525 54794891 55531898 56275577)) (n (quad 57025958 57783072 58546949 59317620) (quad 60095115 60879465 61670700 62468851))) (n (n (quad 63273948 64086022 64905103 65731221) (quad 66564406 67404687 68252093 69106653)) (n (quad 69968395 70837347 71713537 72596992) (quad 73487739 74385805 75291216 76203998)))) (n (n (n (quad 77124177 78051778 78986826 79929346) (quad 80879362 81836898 82801978 83774625)) (n (quad 84754862 85742712 86738197 87741339) (quad 88752160 89770681 90796923 91830907))) (n (n (quad 92872653 93922181 94979511 96044662) (quad 97117653 98198503 99287230 100383852)) (n (quad 101488387 102600852 103721264 104849640) (quad 105985996 107130348 108282712 109443103))))) (n (n (n (n (quad 110611536 111788026 112972587 114165233) (quad 115365978 116574835 117791817 119016937)) (n (quad 120250207 121491639 122741245 123999036) (quad 125265023 126539217 127821628 129112266))) (n (n (quad 130411141 131718262 133033638 134357278) (quad 135689190 137029382 138377862 139734637)) (n (quad 141099714 142473100 143854801 145244823) (quad 146643172 148049853 149464871 150888231)))) (n (n (n (quad 152319937 153759993 155208403 156665170) (quad 158130297 159603787 161085642 162575864)) (n (quad 164074455 165581416 167096748 168620452) (quad 170152528 171692976 173241796 174798988))) (quadraticTree 4 176364552 1573936 8372)))) (quadraticTree 7 202552168 1707888 8372))) (quadraticTree 9 489209448 2779504 8372))
private theorem ranks181_92 : buildWUTables 181 92 = (base181_92, tail181_92) := by decide +kernel
private theorem start181_92 : tailBase 181 92 = (757666, 96633810, 79617720, 13325419380) := by decide +kernel
private theorem plate181_92 : tailPlate 181 92 = (8372, 1008826) := by decide +kernel
def c556_181_92 : Capacity 556 181 92 :=
  ⟨(base181_92, tail181_92),(3905538, 1256624642, 458936296, 477867907972),ranks181_92,
    statsWU_of_cached (by decide) start181_92 plate181_92 (by decide +kernel),by decide⟩

end
end Koala7049
