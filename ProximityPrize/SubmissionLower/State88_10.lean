import ProximityPrize.SubmissionLower.Proof08Tables
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book10_6:Plan:=pref 6 10 94 35 10 124675819233484200
private theorem ubook10_61:Covers book10_6 1 3 12 5:=
  checked 14 4114430030952829 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_62:Covers book10_6 1 6 12 7:=
  checked 132 1321287943499238 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_63:Covers book10_6 1 3 12 7:=
  byIndex 5 ubook10_61 ubook10_62
private theorem ubook10_64:Covers book10_6 13 3 24 7:=
  checked 115 3020078058373577 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_65:Covers book10_6 1 3 24 7:=
  byTotal 12 ubook10_63 ubook10_64
private theorem ubook10_66:Covers book10_6 1 8 24 11:=
  checked 171 4646540644553953 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_67:Covers book10_6 1 3 24 11:=
  byIndex 7 ubook10_65 ubook10_66
private theorem ubook10_68:Covers book10_6 25 3 47 11:=
  checked 168 9046150806164040 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_69:Covers book10_6 1 3 47 11:=
  byTotal 24 ubook10_67 ubook10_68
private theorem ubook10_610:Covers book10_6 1 12 47 19:=
  checked 211 26310024541046055 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_611:Covers book10_6 1 3 47 19:=
  byIndex 11 ubook10_69 ubook10_610
private theorem ubook10_612:Covers book10_6 48 3 71 11:=
  checked 214 10227794192656665 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_613:Covers book10_6 72 3 94 7:=
  checked 236 5117304591047954 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_614:Covers book10_6 72 8 94 11:=
  checked 249 11236955562787051 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_615:Covers book10_6 72 3 94 11:=
  byIndex 7 ubook10_613 ubook10_614
private theorem ubook10_616:Covers book10_6 48 3 94 11:=
  byTotal 71 ubook10_612 ubook10_615
private theorem ubook10_617:Covers book10_6 48 12 94 19:=
  checked 247 42024911348793481 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_618:Covers book10_6 48 3 94 19:=
  byIndex 11 ubook10_616 ubook10_617
private theorem ubook10_619:Covers book10_6 1 3 94 19:=
  byTotal 47 ubook10_611 ubook10_618
private theorem ubook10_620:Covers book10_6 1 20 24 35:=
  checked 244 56058612307349800 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_621:Covers book10_6 25 20 47 27:=
  checked 253 48403613963188756 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_622:Covers book10_6 25 28 47 35:=
  checked 263 71116399001485560 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_623:Covers book10_6 25 20 47 35:=
  byIndex 27 ubook10_621 ubook10_622
private theorem ubook10_624:Covers book10_6 1 20 47 35:=
  byTotal 24 ubook10_620 ubook10_623
private theorem ubook10_625:Covers book10_6 48 20 71 27:=
  checked 259 68120931396276099 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_626:Covers book10_6 48 28 59 35:=
  checked 267 84992678328646289 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_627:Covers book10_6 60 28 71 35:=
  checked 268 99650935312033398 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_628:Covers book10_6 48 28 71 35:=
  byTotal 59 ubook10_626 ubook10_627
private theorem ubook10_629:Covers book10_6 48 20 71 35:=
  byIndex 27 ubook10_625 ubook10_628
private theorem ubook10_630:Covers book10_6 72 20 83 23:=
  checked 264 48589270671161445 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_631:Covers book10_6 72 24 83 27:=
  checked 267 75823455472440445 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_632:Covers book10_6 72 20 83 27:=
  byIndex 23 ubook10_630 ubook10_631
private theorem ubook10_633:Covers book10_6 84 20 94 23:=
  checked 266 54144476592195490 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_634:Covers book10_6 84 24 94 27:=
  checked 269 84336801990016486 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_635:Covers book10_6 84 20 94 27:=
  byIndex 23 ubook10_633 ubook10_634
private theorem ubook10_636:Covers book10_6 72 20 94 27:=
  byTotal 83 ubook10_632 ubook10_635
private theorem ubook10_637:Covers book10_6 72 28 83 31:=
  checked 270 95404425195481345 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_638:Covers book10_6 72 32 83 35:=
  checked 272 112676148363680728 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_639:Covers book10_6 72 28 83 35:=
  byIndex 31 ubook10_637 ubook10_638
private theorem ubook10_640:Covers book10_6 84 28 89 29:=
  checked 271 83508014760118649 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_641:Covers book10_6 84 30 89 31:=
  checked 272 100804675542630902 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_642:Covers book10_6 84 28 89 31:=
  byIndex 29 ubook10_640 ubook10_641
private theorem ubook10_643:Covers book10_6 90 28 94 29:=
  checked 271 87850188704153203 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_644:Covers book10_6 90 30 94 31:=
  checked 272 106002515105762907 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_645:Covers book10_6 90 28 94 31:=
  byIndex 29 ubook10_643 ubook10_644
private theorem ubook10_646:Covers book10_6 84 28 94 31:=
  byTotal 89 ubook10_642 ubook10_645
private theorem ubook10_647:Covers book10_6 84 32 89 33:=
  checked 273 104891573577056294 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_648:Covers book10_6 84 34 89 35:=
  checked 274 119005628076624546 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_649:Covers book10_6 84 32 89 35:=
  byIndex 33 ubook10_647 ubook10_648
private theorem ubook10_650:Covers book10_6 90 32 94 33:=
  checked 273 110290520087435772 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_651:Covers book10_6 90 34 92 34:=
  checked 274 115034339370050361 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_652:Covers book10_6 90 35 92 35:=
  checked 274 122660084372897339 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_653:Covers book10_6 90 34 92 35:=
  byIndex 34 ubook10_651 ubook10_652
private theorem ubook10_654:Covers book10_6 93 34 94 34:=
  checked 274 117325108501181581 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_655:Covers book10_6 93 35 94 35:=
  checked 275 124551232259451492 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_656:Covers book10_6 93 34 94 35:=
  byIndex 34 ubook10_654 ubook10_655
private theorem ubook10_657:Covers book10_6 90 34 94 35:=
  byTotal 92 ubook10_653 ubook10_656
private theorem ubook10_658:Covers book10_6 90 32 94 35:=
  byIndex 33 ubook10_650 ubook10_657
private theorem ubook10_659:Covers book10_6 84 32 94 35:=
  byTotal 89 ubook10_649 ubook10_658
private theorem ubook10_660:Covers book10_6 84 28 94 35:=
  byIndex 31 ubook10_646 ubook10_659
private theorem ubook10_661:Covers book10_6 72 28 94 35:=
  byTotal 83 ubook10_639 ubook10_660
private theorem ubook10_662:Covers book10_6 72 20 94 35:=
  byIndex 27 ubook10_636 ubook10_661
private theorem ubook10_663:Covers book10_6 48 20 94 35:=
  byTotal 71 ubook10_629 ubook10_662
private theorem ubook10_664:Covers book10_6 1 20 94 35:=
  byTotal 47 ubook10_624 ubook10_663
private theorem ubook10_665:Covers book10_6 1 3 94 35:=
  byIndex 19 ubook10_619 ubook10_664
private theorem lbook10_61:LowCovers book10_6 1 2 94 18:=
  checkedLow 2888308376050311 rfl (by unfold Allows; decide)
private theorem lbook10_62:LowCovers book10_6 1 19 94 35:=
  checkedLow 10575395465448374 rfl (by unfold Allows; decide)
private theorem lbook10_63:LowCovers book10_6 1 2 94 35:=
  lowIndex 18 lbook10_61 lbook10_62
theorem book10_6_cert:Certified book10_6 ∧ LowCertified book10_6:=
  ⟨ubook10_665,lbook10_63⟩

def book10_11:Plan:=pref 11 10 72 33 10 86238049002980475
private theorem ubook10_111:Covers book10_11 1 3 18 6:=
  checked 68 3636785249039335 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_112:Covers book10_11 1 7 18 10:=
  checked 193 2861932003272053 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_113:Covers book10_11 1 3 18 10:=
  byIndex 6 ubook10_111 ubook10_112
private theorem ubook10_114:Covers book10_11 19 3 36 10:=
  checked 187 5750689932137412 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_115:Covers book10_11 1 3 36 10:=
  byTotal 18 ubook10_113 ubook10_114
private theorem ubook10_116:Covers book10_11 1 11 36 18:=
  checked 229 17830523699510638 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_117:Covers book10_11 1 3 36 18:=
  byIndex 10 ubook10_115 ubook10_116
private theorem ubook10_118:Covers book10_11 37 3 54 10:=
  checked 224 6906936864693445 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_119:Covers book10_11 55 3 72 6:=
  checked 242 3424945515254976 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1110:Covers book10_11 55 7 72 10:=
  checked 253 7906011356934587 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1111:Covers book10_11 55 3 72 10:=
  byIndex 6 ubook10_119 ubook10_1110
private theorem ubook10_1112:Covers book10_11 37 3 72 10:=
  byTotal 54 ubook10_118 ubook10_1111
private theorem ubook10_1113:Covers book10_11 37 11 54 18:=
  checked 254 22964175813789443 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1114:Covers book10_11 55 11 72 14:=
  checked 260 14206330898337331 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1115:Covers book10_11 55 15 72 18:=
  checked 265 28631280619571546 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1116:Covers book10_11 55 11 72 18:=
  byIndex 14 ubook10_1114 ubook10_1115
private theorem ubook10_1117:Covers book10_11 37 11 72 18:=
  byTotal 54 ubook10_1113 ubook10_1116
private theorem ubook10_1118:Covers book10_11 37 3 72 18:=
  byIndex 10 ubook10_1112 ubook10_1117
private theorem ubook10_1119:Covers book10_11 1 3 72 18:=
  byTotal 36 ubook10_117 ubook10_1118
private theorem ubook10_1120:Covers book10_11 1 19 36 26:=
  checked 256 30522774908211743 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1121:Covers book10_11 1 27 36 33:=
  checked 267 47606131820799304 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1122:Covers book10_11 1 19 36 33:=
  byIndex 26 ubook10_1120 ubook10_1121
private theorem ubook10_1123:Covers book10_11 37 19 54 26:=
  checked 266 41897601769350597 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1124:Covers book10_11 55 19 72 22:=
  checked 269 39898489623282790 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1125:Covers book10_11 55 23 72 26:=
  checked 272 53158696993046617 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1126:Covers book10_11 55 19 72 26:=
  byIndex 22 ubook10_1124 ubook10_1125
private theorem ubook10_1127:Covers book10_11 37 19 72 26:=
  byTotal 54 ubook10_1123 ubook10_1126
private theorem ubook10_1128:Covers book10_11 37 27 54 33:=
  checked 272 66114832976346579 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1129:Covers book10_11 55 27 63 30:=
  checked 274 70310498977685816 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1130:Covers book10_11 64 27 72 28:=
  checked 275 65024914454570354 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1131:Covers book10_11 64 29 68 30:=
  checked 276 74691071703399719 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1132:Covers book10_11 69 29 72 29:=
  checked 276 66354480298176877 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1133:Covers book10_11 69 30 72 30:=
  checked 277 78341802588138792 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1134:Covers book10_11 69 29 72 30:=
  byIndex 29 ubook10_1132 ubook10_1133
private theorem ubook10_1135:Covers book10_11 64 29 72 30:=
  byTotal 68 ubook10_1131 ubook10_1134
private theorem ubook10_1136:Covers book10_11 64 27 72 30:=
  byIndex 28 ubook10_1130 ubook10_1135
private theorem ubook10_1137:Covers book10_11 55 27 72 30:=
  byTotal 63 ubook10_1129 ubook10_1136
private theorem ubook10_1138:Covers book10_11 55 31 63 33:=
  checked 276 74559897020670698 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1139:Covers book10_11 64 31 68 33:=
  checked 277 79537853560241890 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1140:Covers book10_11 69 31 72 31:=
  checked 277 80154179569252075 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1141:Covers book10_11 69 32 72 32:=
  checked 277 81966556550365358 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1142:Covers book10_11 69 31 72 32:=
  byIndex 31 ubook10_1140 ubook10_1141
private theorem ubook10_1143:Covers book10_11 69 33 72 33:=
  checked 278 83414775712111793 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1144:Covers book10_11 69 31 72 33:=
  byIndex 32 ubook10_1142 ubook10_1143
private theorem ubook10_1145:Covers book10_11 64 31 72 33:=
  byTotal 68 ubook10_1139 ubook10_1144
private theorem ubook10_1146:Covers book10_11 55 31 72 33:=
  byTotal 63 ubook10_1138 ubook10_1145
private theorem ubook10_1147:Covers book10_11 55 27 72 33:=
  byIndex 30 ubook10_1137 ubook10_1146
private theorem ubook10_1148:Covers book10_11 37 27 72 33:=
  byTotal 54 ubook10_1128 ubook10_1147
private theorem ubook10_1149:Covers book10_11 37 19 72 33:=
  byIndex 26 ubook10_1127 ubook10_1148
private theorem ubook10_1150:Covers book10_11 1 19 72 33:=
  byTotal 36 ubook10_1122 ubook10_1149
private theorem ubook10_1151:Covers book10_11 1 3 72 33:=
  byIndex 18 ubook10_1119 ubook10_1150
private theorem lbook10_111:LowCovers book10_11 1 2 72 17:=
  checkedLow 1911559152682683 rfl (by unfold Allows; decide)
private theorem lbook10_112:LowCovers book10_11 1 18 72 33:=
  checkedLow 6807716943790347 rfl (by unfold Allows; decide)
private theorem lbook10_113:LowCovers book10_11 1 2 72 33:=
  lowIndex 17 lbook10_111 lbook10_112
theorem book10_11_cert:Certified book10_11 ∧ LowCertified book10_11:=
  ⟨ubook10_1151,lbook10_113⟩

def book10_15:Plan:=pref 15 10 60 31 9 59909955357867521
private theorem ubook10_151:Covers book10_15 1 3 15 10:=
  checked 138 3484676872700592 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_152:Covers book10_15 16 3 30 10:=
  checked 213 4120404685570422 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_153:Covers book10_15 1 3 30 10:=
  byTotal 15 ubook10_151 ubook10_152
private theorem ubook10_154:Covers book10_15 1 11 30 17:=
  checked 249 10043901787599277 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_155:Covers book10_15 1 3 30 17:=
  byIndex 10 ubook10_153 ubook10_154
private theorem ubook10_156:Covers book10_15 31 3 45 10:=
  checked 239 5325813818161616 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_157:Covers book10_15 46 3 60 6:=
  checked 252 2714576525478720 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_158:Covers book10_15 46 7 60 10:=
  checked 262 6310242321916429 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_159:Covers book10_15 46 3 60 10:=
  byIndex 6 ubook10_157 ubook10_158
private theorem ubook10_1510:Covers book10_15 31 3 60 10:=
  byTotal 45 ubook10_156 ubook10_159
private theorem ubook10_1511:Covers book10_15 31 11 60 17:=
  checked 264 17986110629052501 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1512:Covers book10_15 31 3 60 17:=
  byIndex 10 ubook10_1510 ubook10_1511
private theorem ubook10_1513:Covers book10_15 1 3 60 17:=
  byTotal 30 ubook10_155 ubook10_1512
private theorem ubook10_1514:Covers book10_15 1 18 30 24:=
  checked 266 23072407664913320 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1515:Covers book10_15 1 25 30 31:=
  checked 273 34451859878548188 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1516:Covers book10_15 1 18 30 31:=
  byIndex 24 ubook10_1514 ubook10_1515
private theorem ubook10_1517:Covers book10_15 31 18 45 24:=
  checked 273 32086788161618951 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1518:Covers book10_15 46 18 60 21:=
  checked 275 31398579960915548 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1519:Covers book10_15 46 22 60 24:=
  checked 277 41067876202502872 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1520:Covers book10_15 46 18 60 24:=
  byIndex 21 ubook10_1518 ubook10_1519
private theorem ubook10_1521:Covers book10_15 31 18 60 24:=
  byTotal 45 ubook10_1517 ubook10_1520
private theorem ubook10_1522:Covers book10_15 31 25 45 31:=
  checked 277 46932430022022383 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1523:Covers book10_15 46 25 53 28:=
  checked 279 47659928127866049 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1524:Covers book10_15 54 25 60 26:=
  checked 279 43041161097672174 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1525:Covers book10_15 54 27 57 28:=
  checked 280 50708119710239653 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1526:Covers book10_15 58 27 60 27:=
  checked 280 51822596754617130 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1527:Covers book10_15 58 28 60 28:=
  checked 281 52918323883221736 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1528:Covers book10_15 58 27 60 28:=
  byIndex 27 ubook10_1526 ubook10_1527
private theorem ubook10_1529:Covers book10_15 54 27 60 28:=
  byTotal 57 ubook10_1525 ubook10_1528
private theorem ubook10_1530:Covers book10_15 54 25 60 28:=
  byIndex 26 ubook10_1524 ubook10_1529
private theorem ubook10_1531:Covers book10_15 46 25 60 28:=
  byTotal 53 ubook10_1523 ubook10_1530
private theorem ubook10_1532:Covers book10_15 46 29 53 31:=
  checked 280 53646362603348038 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1533:Covers book10_15 54 29 60 30:=
  checked 281 55561625771382976 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1534:Covers book10_15 54 31 60 31:=
  checked 281 59791922591908420 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1535:Covers book10_15 54 29 60 31:=
  byIndex 30 ubook10_1533 ubook10_1534
private theorem ubook10_1536:Covers book10_15 46 29 60 31:=
  byTotal 53 ubook10_1532 ubook10_1535
private theorem ubook10_1537:Covers book10_15 46 25 60 31:=
  byIndex 28 ubook10_1531 ubook10_1536
private theorem ubook10_1538:Covers book10_15 31 25 60 31:=
  byTotal 45 ubook10_1522 ubook10_1537
private theorem ubook10_1539:Covers book10_15 31 18 60 31:=
  byIndex 24 ubook10_1521 ubook10_1538
private theorem ubook10_1540:Covers book10_15 1 18 60 31:=
  byTotal 30 ubook10_1516 ubook10_1539
private theorem ubook10_1541:Covers book10_15 1 3 60 31:=
  byIndex 17 ubook10_1513 ubook10_1540
private theorem lbook10_151:LowCovers book10_15 1 2 60 16:=
  checkedLow 1375190203779052 rfl (by unfold Allows; decide)
private theorem lbook10_152:LowCovers book10_15 1 17 60 31:=
  checkedLow 4803604876842340 rfl (by unfold Allows; decide)
private theorem lbook10_153:LowCovers book10_15 1 2 60 31:=
  lowIndex 16 lbook10_151 lbook10_152
theorem book10_15_cert:Certified book10_15 ∧ LowCertified book10_15:=
  ⟨ubook10_1541,lbook10_153⟩

def book10_18:Plan:=pref 18 10 51 27 8 38355120197398913
private theorem ubook10_181:Covers book10_18 1 3 26 9:=
  checked 190 3799800063989259 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_182:Covers book10_18 1 10 4 10:=
  checked 261 1108994242305441 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_183:Covers book10_18 1 11 4 11:=
  checked 264 1187376351570285 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_184:Covers book10_18 1 10 4 11:=
  byIndex 10 ubook10_182 ubook10_183
private theorem ubook10_185:Covers book10_18 5 10 7 10:=
  checked 263 1194716960322537 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_186:Covers book10_18 5 11 7 11:=
  checked 266 1271148574035384 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_187:Covers book10_18 5 10 7 11:=
  byIndex 10 ubook10_185 ubook10_186
private theorem ubook10_188:Covers book10_18 1 10 7 11:=
  byTotal 4 ubook10_184 ubook10_187
private theorem ubook10_189:Covers book10_18 1 12 7 12:=
  checked 266 2363677487910464 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1810:Covers book10_18 1 10 7 12:=
  byIndex 11 ubook10_188 ubook10_189
private theorem ubook10_1811:Covers book10_18 8 10 10 10:=
  checked 265 1278793823600604 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1812:Covers book10_18 8 11 10 11:=
  checked 267 1359449830149568 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1813:Covers book10_18 8 10 10 11:=
  byIndex 10 ubook10_1811 ubook10_1812
private theorem ubook10_1814:Covers book10_18 11 10 13 10:=
  checked 266 1416525088940727 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1815:Covers book10_18 11 11 13 11:=
  checked 268 1500382690726783 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1816:Covers book10_18 11 10 13 11:=
  byIndex 10 ubook10_1814 ubook10_1815
private theorem ubook10_1817:Covers book10_18 8 10 13 11:=
  byTotal 10 ubook10_1813 ubook10_1816
private theorem ubook10_1818:Covers book10_18 8 12 13 12:=
  checked 269 2662652167830561 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1819:Covers book10_18 8 10 13 12:=
  byIndex 11 ubook10_1817 ubook10_1818
private theorem ubook10_1820:Covers book10_18 1 10 13 12:=
  byTotal 7 ubook10_1810 ubook10_1819
private theorem ubook10_1821:Covers book10_18 1 13 13 15:=
  checked 268 4849876466093057 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1822:Covers book10_18 1 10 13 15:=
  byIndex 12 ubook10_1820 ubook10_1821
private theorem ubook10_1823:Covers book10_18 14 10 17 10:=
  checked 267 1812992713735688 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1824:Covers book10_18 14 11 17 11:=
  checked 269 1920288607927365 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1825:Covers book10_18 14 10 17 11:=
  byIndex 10 ubook10_1823 ubook10_1824
private theorem ubook10_1826:Covers book10_18 18 10 20 10:=
  checked 269 2095930083589371 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1827:Covers book10_18 18 11 20 11:=
  checked 271 2220024277835755 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1828:Covers book10_18 18 10 20 11:=
  byIndex 10 ubook10_1826 ubook10_1827
private theorem ubook10_1829:Covers book10_18 14 10 20 11:=
  byTotal 17 ubook10_1825 ubook10_1828
private theorem ubook10_1830:Covers book10_18 14 12 20 12:=
  checked 271 3532637349464612 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1831:Covers book10_18 14 10 20 12:=
  byIndex 11 ubook10_1829 ubook10_1830
private theorem ubook10_1832:Covers book10_18 21 10 23 10:=
  checked 270 2384400827480375 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1833:Covers book10_18 21 11 23 11:=
  checked 271 2537079214662857 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1834:Covers book10_18 21 10 23 11:=
  byIndex 10 ubook10_1832 ubook10_1833
private theorem ubook10_1835:Covers book10_18 24 10 26 10:=
  checked 271 2670211133978746 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1836:Covers book10_18 24 11 26 11:=
  checked 272 2841211720905643 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1837:Covers book10_18 24 10 26 11:=
  byIndex 10 ubook10_1835 ubook10_1836
private theorem ubook10_1838:Covers book10_18 21 10 26 11:=
  byTotal 23 ubook10_1834 ubook10_1837
private theorem ubook10_1839:Covers book10_18 21 12 26 12:=
  checked 273 4473453728766587 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1840:Covers book10_18 21 10 26 12:=
  byIndex 11 ubook10_1838 ubook10_1839
private theorem ubook10_1841:Covers book10_18 14 10 26 12:=
  byTotal 20 ubook10_1831 ubook10_1840
private theorem ubook10_1842:Covers book10_18 14 13 26 15:=
  checked 272 7170055427745320 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1843:Covers book10_18 14 10 26 15:=
  byIndex 12 ubook10_1841 ubook10_1842
private theorem ubook10_1844:Covers book10_18 1 10 26 15:=
  byTotal 13 ubook10_1822 ubook10_1843
private theorem ubook10_1845:Covers book10_18 1 3 26 15:=
  byIndex 9 ubook10_181 ubook10_1844
private theorem ubook10_1846:Covers book10_18 27 3 39 9:=
  checked 254 3988719765060445 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1847:Covers book10_18 40 3 51 6:=
  checked 263 2187254403509303 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1848:Covers book10_18 40 7 51 9:=
  checked 271 4787905628844291 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1849:Covers book10_18 40 3 51 9:=
  byIndex 6 ubook10_1847 ubook10_1848
private theorem ubook10_1850:Covers book10_18 27 3 51 9:=
  byTotal 39 ubook10_1846 ubook10_1849
private theorem ubook10_1851:Covers book10_18 27 10 30 10:=
  checked 272 3051798133766090 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1852:Covers book10_18 27 11 30 11:=
  checked 273 3247225951308651 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1853:Covers book10_18 27 10 30 11:=
  byIndex 10 ubook10_1851 ubook10_1852
private theorem ubook10_1854:Covers book10_18 31 10 33 10:=
  checked 273 3331874962933548 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1855:Covers book10_18 31 11 33 11:=
  checked 274 3545298002687556 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1856:Covers book10_18 31 10 33 11:=
  byIndex 10 ubook10_1854 ubook10_1855
private theorem ubook10_1857:Covers book10_18 27 10 33 11:=
  byTotal 30 ubook10_1853 ubook10_1856
private theorem ubook10_1858:Covers book10_18 27 12 33 12:=
  checked 274 5582713226483698 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1859:Covers book10_18 27 10 33 12:=
  byIndex 11 ubook10_1857 ubook10_1858
private theorem ubook10_1860:Covers book10_18 34 10 36 10:=
  checked 274 3609390995129485 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1861:Covers book10_18 34 11 36 11:=
  checked 275 3840630305017396 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1862:Covers book10_18 34 10 36 11:=
  byIndex 10 ubook10_1860 ubook10_1861
private theorem ubook10_1863:Covers book10_18 37 10 39 10:=
  checked 274 3901956495571621 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1864:Covers book10_18 37 11 39 11:=
  checked 275 4151922937947963 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1865:Covers book10_18 37 10 39 11:=
  byIndex 10 ubook10_1863 ubook10_1864
private theorem ubook10_1866:Covers book10_18 34 10 39 11:=
  byTotal 36 ubook10_1862 ubook10_1865
private theorem ubook10_1867:Covers book10_18 34 12 39 12:=
  checked 276 6491945245123040 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1868:Covers book10_18 34 10 39 12:=
  byIndex 11 ubook10_1866 ubook10_1867
private theorem ubook10_1869:Covers book10_18 27 10 39 12:=
  byTotal 33 ubook10_1859 ubook10_1868
private theorem ubook10_1870:Covers book10_18 27 13 39 15:=
  checked 275 10335565823070662 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1871:Covers book10_18 27 10 39 15:=
  byIndex 12 ubook10_1869 ubook10_1870
private theorem ubook10_1872:Covers book10_18 40 10 42 10:=
  checked 275 4175586321682572 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1873:Covers book10_18 40 11 42 11:=
  checked 276 4443086697397501 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1874:Covers book10_18 40 10 42 11:=
  byIndex 10 ubook10_1872 ubook10_1873
private theorem ubook10_1875:Covers book10_18 43 10 45 10:=
  checked 275 4466819534144795 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1876:Covers book10_18 43 11 45 11:=
  checked 276 4752962414256282 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1877:Covers book10_18 43 10 45 11:=
  byIndex 10 ubook10_1875 ubook10_1876
private theorem ubook10_1878:Covers book10_18 40 10 45 11:=
  byTotal 42 ubook10_1874 ubook10_1877
private theorem ubook10_1879:Covers book10_18 40 12 45 12:=
  checked 277 7417757096142984 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1880:Covers book10_18 40 10 45 12:=
  byIndex 11 ubook10_1878 ubook10_1879
private theorem ubook10_1881:Covers book10_18 46 10 48 10:=
  checked 276 4736574727154278 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1882:Covers book10_18 46 11 48 11:=
  checked 277 5040095725464351 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1883:Covers book10_18 46 10 48 11:=
  byIndex 10 ubook10_1881 ubook10_1882
private theorem ubook10_1884:Covers book10_18 49 10 51 10:=
  checked 276 5026482957688643 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1885:Covers book10_18 49 11 51 11:=
  checked 277 5348568487811626 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1886:Covers book10_18 49 10 51 11:=
  byIndex 10 ubook10_1884 ubook10_1885
private theorem ubook10_1887:Covers book10_18 46 10 51 11:=
  byTotal 48 ubook10_1883 ubook10_1886
private theorem ubook10_1888:Covers book10_18 46 12 51 12:=
  checked 278 8335152077874026 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1889:Covers book10_18 46 10 51 12:=
  byIndex 11 ubook10_1887 ubook10_1888
private theorem ubook10_1890:Covers book10_18 40 10 51 12:=
  byTotal 45 ubook10_1880 ubook10_1889
private theorem ubook10_1891:Covers book10_18 40 13 51 15:=
  checked 277 13226498120977504 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1892:Covers book10_18 40 10 51 15:=
  byIndex 12 ubook10_1890 ubook10_1891
private theorem ubook10_1893:Covers book10_18 27 10 51 15:=
  byTotal 39 ubook10_1871 ubook10_1892
private theorem ubook10_1894:Covers book10_18 27 3 51 15:=
  byIndex 9 ubook10_1850 ubook10_1893
private theorem ubook10_1895:Covers book10_18 1 3 51 15:=
  byTotal 26 ubook10_1845 ubook10_1894
private theorem ubook10_1896:Covers book10_18 1 16 26 27:=
  checked 273 21776846431877715 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1897:Covers book10_18 27 16 39 21:=
  checked 278 20560758992630488 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1898:Covers book10_18 40 16 51 18:=
  checked 279 19085319488823345 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_1899:Covers book10_18 40 19 51 21:=
  checked 281 26031432469296387 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_18100:Covers book10_18 40 16 51 21:=
  byIndex 18 ubook10_1898 ubook10_1899
private theorem ubook10_18101:Covers book10_18 27 16 51 21:=
  byTotal 39 ubook10_1897 ubook10_18100
private theorem ubook10_18102:Covers book10_18 27 22 39 27:=
  checked 281 29207347155726790 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_18103:Covers book10_18 40 22 45 24:=
  checked 282 30488659785323851 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_18104:Covers book10_18 46 22 51 23:=
  checked 283 27486131472396095 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_18105:Covers book10_18 46 24 51 24:=
  checked 283 34071155429725176 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_18106:Covers book10_18 46 22 51 24:=
  byIndex 23 ubook10_18104 ubook10_18105
private theorem ubook10_18107:Covers book10_18 40 22 51 24:=
  byTotal 45 ubook10_18103 ubook10_18106
private theorem ubook10_18108:Covers book10_18 40 25 45 27:=
  checked 283 32978610060854464 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_18109:Covers book10_18 46 25 48 26:=
  checked 284 33916824593990420 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_18110:Covers book10_18 49 25 51 25:=
  checked 284 34895784466652073 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_18111:Covers book10_18 49 26 51 26:=
  checked 284 35869106843968125 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_18112:Covers book10_18 49 25 51 26:=
  byIndex 25 ubook10_18110 ubook10_18111
private theorem ubook10_18113:Covers book10_18 46 25 51 26:=
  byTotal 48 ubook10_18109 ubook10_18112
private theorem ubook10_18114:Covers book10_18 46 27 51 27:=
  checked 284 36842429221284176 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_18115:Covers book10_18 46 25 51 27:=
  byIndex 26 ubook10_18113 ubook10_18114
private theorem ubook10_18116:Covers book10_18 40 25 51 27:=
  byTotal 45 ubook10_18108 ubook10_18115
private theorem ubook10_18117:Covers book10_18 40 22 51 27:=
  byIndex 24 ubook10_18107 ubook10_18116
private theorem ubook10_18118:Covers book10_18 27 22 51 27:=
  byTotal 39 ubook10_18102 ubook10_18117
private theorem ubook10_18119:Covers book10_18 27 16 51 27:=
  byIndex 21 ubook10_18101 ubook10_18118
private theorem ubook10_18120:Covers book10_18 1 16 51 27:=
  byTotal 26 ubook10_1896 ubook10_18119
private theorem ubook10_18121:Covers book10_18 1 3 51 27:=
  byIndex 15 ubook10_1895 ubook10_18120
private theorem lbook10_181:LowCovers book10_18 1 2 51 14:=
  checkedLow 870558422906550 rfl (by unfold Allows; decide)
private theorem lbook10_182:LowCovers book10_18 1 15 51 27:=
  checkedLow 3038926229318301 rfl (by unfold Allows; decide)
private theorem lbook10_183:LowCovers book10_18 1 2 51 27:=
  lowIndex 14 lbook10_181 lbook10_182
theorem book10_18_cert:Certified book10_18 ∧ LowCertified book10_18:=
  ⟨ubook10_18121,lbook10_183⟩

def book10_20:Plan:=pref 20 10 56 22 5 24707629121392976
private theorem ubook10_201:Covers book10_20 1 3 28 7:=
  checked 225 1614881935143077 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_202:Covers book10_20 1 8 28 12:=
  checked 266 4923498622323272 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_203:Covers book10_20 1 3 28 12:=
  byIndex 7 ubook10_201 ubook10_202
private theorem ubook10_204:Covers book10_20 29 3 56 7:=
  checked 268 2597535090210042 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_205:Covers book10_20 29 8 42 12:=
  checked 277 6910618515577379 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_206:Covers book10_20 43 8 49 12:=
  checked 280 7917272193772871 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_207:Covers book10_20 50 8 56 12:=
  checked 281 8976102557255670 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_208:Covers book10_20 43 8 56 12:=
  byTotal 49 ubook10_206 ubook10_207
private theorem ubook10_209:Covers book10_20 29 8 56 12:=
  byTotal 42 ubook10_205 ubook10_208
private theorem ubook10_2010:Covers book10_20 29 3 56 12:=
  byIndex 7 ubook10_204 ubook10_209
private theorem ubook10_2011:Covers book10_20 1 3 56 12:=
  byTotal 28 ubook10_203 ubook10_2010
private theorem ubook10_2012:Covers book10_20 1 13 28 22:=
  checked 277 13397331469275958 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2013:Covers book10_20 29 13 42 17:=
  checked 282 11654535082227163 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2014:Covers book10_20 43 13 49 17:=
  checked 283 13447373731600907 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2015:Covers book10_20 50 13 56 15:=
  checked 284 13968256881904820 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2016:Covers book10_20 50 16 56 17:=
  checked 285 15157104749596610 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2017:Covers book10_20 50 13 56 17:=
  byIndex 15 ubook10_2015 ubook10_2016
private theorem ubook10_2018:Covers book10_20 43 13 56 17:=
  byTotal 49 ubook10_2014 ubook10_2017
private theorem ubook10_2019:Covers book10_20 29 13 56 17:=
  byTotal 42 ubook10_2013 ubook10_2018
private theorem ubook10_2020:Covers book10_20 29 18 42 22:=
  checked 284 18968658059679778 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2021:Covers book10_20 43 18 49 20:=
  checked 285 17660772901881669 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2022:Covers book10_20 43 21 49 22:=
  checked 286 21766045868525676 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2023:Covers book10_20 43 18 49 22:=
  byIndex 20 ubook10_2021 ubook10_2022
private theorem ubook10_2024:Covers book10_20 50 18 56 20:=
  checked 285 20070422699611086 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2025:Covers book10_20 50 21 53 22:=
  checked 286 23459344087381821 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2026:Covers book10_20 54 21 56 21:=
  checked 286 22297789022766164 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2027:Covers book10_20 54 22 56 22:=
  checked 287 24621353982805313 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2028:Covers book10_20 54 21 56 22:=
  byIndex 21 ubook10_2026 ubook10_2027
private theorem ubook10_2029:Covers book10_20 50 21 56 22:=
  byTotal 53 ubook10_2025 ubook10_2028
private theorem ubook10_2030:Covers book10_20 50 18 56 22:=
  byIndex 20 ubook10_2024 ubook10_2029
private theorem ubook10_2031:Covers book10_20 43 18 56 22:=
  byTotal 49 ubook10_2023 ubook10_2030
private theorem ubook10_2032:Covers book10_20 29 18 56 22:=
  byTotal 42 ubook10_2020 ubook10_2031
private theorem ubook10_2033:Covers book10_20 29 13 56 22:=
  byIndex 17 ubook10_2019 ubook10_2032
private theorem ubook10_2034:Covers book10_20 1 13 56 22:=
  byTotal 28 ubook10_2012 ubook10_2033
private theorem ubook10_2035:Covers book10_20 1 3 56 22:=
  byIndex 12 ubook10_2011 ubook10_2034
private theorem lbook10_201:LowCovers book10_20 1 2 56 12:=
  checkedLow 701478341310108 rfl (by unfold Allows; decide)
private theorem lbook10_202:LowCovers book10_20 1 13 56 22:=
  checkedLow 2361413316318573 rfl (by unfold Allows; decide)
private theorem lbook10_203:LowCovers book10_20 1 2 56 22:=
  lowIndex 12 lbook10_201 lbook10_202
theorem book10_20_cert:Certified book10_20 ∧ LowCertified book10_20:=
  ⟨ubook10_2035,lbook10_203⟩

def book10_22:Plan:=pref 22 10 59 17 4 14272708828582935
private theorem ubook10_221:Covers book10_22 1 3 15 10:=
  checked 260 1636714400404434 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_222:Covers book10_22 16 3 30 6:=
  checked 276 1211242095335869 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_223:Covers book10_22 16 7 30 10:=
  checked 283 2877464106494049 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_224:Covers book10_22 16 3 30 10:=
  byIndex 6 ubook10_222 ubook10_223
private theorem ubook10_225:Covers book10_22 1 3 30 10:=
  byTotal 15 ubook10_221 ubook10_224
private theorem ubook10_226:Covers book10_22 1 11 30 17:=
  checked 284 7537952732920997 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_227:Covers book10_22 1 3 30 17:=
  byIndex 10 ubook10_225 ubook10_226
private theorem ubook10_228:Covers book10_22 31 3 45 6:=
  checked 281 1771728913772050 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_229:Covers book10_22 31 7 45 10:=
  checked 285 4244134107456466 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2210:Covers book10_22 31 3 45 10:=
  byIndex 6 ubook10_228 ubook10_229
private theorem ubook10_2211:Covers book10_22 46 3 59 6:=
  checked 284 2289181587773447 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2212:Covers book10_22 46 7 59 10:=
  checked 287 5494669639483356 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2213:Covers book10_22 46 3 59 10:=
  byIndex 6 ubook10_2211 ubook10_2212
private theorem ubook10_2214:Covers book10_22 31 3 59 10:=
  byTotal 45 ubook10_2210 ubook10_2213
private theorem ubook10_2215:Covers book10_22 31 11 45 14:=
  checked 287 7822817697197873 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2216:Covers book10_22 31 15 45 17:=
  checked 288 10940385890407723 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2217:Covers book10_22 31 11 45 17:=
  byIndex 14 ubook10_2215 ubook10_2216
private theorem ubook10_2218:Covers book10_22 46 11 52 14:=
  checked 288 8966787928899319 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2219:Covers book10_22 53 11 59 12:=
  checked 288 9127385426466081 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2220:Covers book10_22 53 13 59 14:=
  checked 289 10100709054822689 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2221:Covers book10_22 53 11 59 14:=
  byIndex 12 ubook10_2219 ubook10_2220
private theorem ubook10_2222:Covers book10_22 46 11 59 14:=
  byTotal 52 ubook10_2218 ubook10_2221
private theorem ubook10_2223:Covers book10_22 46 15 52 17:=
  checked 289 12534680354862428 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2224:Covers book10_22 53 15 59 16:=
  checked 289 12330728925009585 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2225:Covers book10_22 53 17 59 17:=
  checked 289 14176772018539932 rfl (by decide) (by unfold Allows; decide)
private theorem ubook10_2226:Covers book10_22 53 15 59 17:=
  byIndex 16 ubook10_2224 ubook10_2225
private theorem ubook10_2227:Covers book10_22 46 15 59 17:=
  byTotal 52 ubook10_2223 ubook10_2226
private theorem ubook10_2228:Covers book10_22 46 11 59 17:=
  byIndex 14 ubook10_2222 ubook10_2227
private theorem ubook10_2229:Covers book10_22 31 11 59 17:=
  byTotal 45 ubook10_2217 ubook10_2228
private theorem ubook10_2230:Covers book10_22 31 3 59 17:=
  byIndex 10 ubook10_2214 ubook10_2229
private theorem ubook10_2231:Covers book10_22 1 3 59 17:=
  byTotal 30 ubook10_227 ubook10_2230
private theorem lbook10_221:LowCovers book10_22 1 2 59 17:=
  checkedLow 1523597609722042 rfl (by unfold Allows; decide)
theorem book10_22_cert:Certified book10_22 ∧ LowCertified book10_22:=
  ⟨ubook10_2231,lbook10_221⟩


end
end Koala6979.Proof08
