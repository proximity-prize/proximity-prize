import ProximityPrize.SubmissionLower.Proof08Tables
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book11_6:Plan:=pref 6 11 70 33 10 84388491582744705
private theorem ubook11_61:Covers book11_6 1 3 18 6:=
  checked 68 3634506754509209 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_62:Covers book11_6 1 7 18 10:=
  checked 193 2870685307429296 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_63:Covers book11_6 1 3 18 10:=
  byIndex 6 ubook11_61 ubook11_62
private theorem ubook11_64:Covers book11_6 19 3 35 10:=
  checked 187 5567430294077478 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_65:Covers book11_6 1 3 35 10:=
  byTotal 18 ubook11_63 ubook11_64
private theorem ubook11_66:Covers book11_6 1 11 35 18:=
  checked 229 17434367881027673 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_67:Covers book11_6 1 3 35 18:=
  byIndex 10 ubook11_65 ubook11_66
private theorem ubook11_68:Covers book11_6 36 3 53 10:=
  checked 223 6749363225483309 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_69:Covers book11_6 54 3 70 6:=
  checked 241 3296194501552880 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_610:Covers book11_6 54 7 70 10:=
  checked 253 7583468856705627 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_611:Covers book11_6 54 3 70 10:=
  byIndex 6 ubook11_69 ubook11_610
private theorem ubook11_612:Covers book11_6 36 3 70 10:=
  byTotal 53 ubook11_68 ubook11_611
private theorem ubook11_613:Covers book11_6 36 11 53 18:=
  checked 254 22472517087194036 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_614:Covers book11_6 54 11 70 14:=
  checked 260 13657142660468739 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_615:Covers book11_6 54 15 70 18:=
  checked 265 27640053663349733 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_616:Covers book11_6 54 11 70 18:=
  byIndex 14 ubook11_614 ubook11_615
private theorem ubook11_617:Covers book11_6 36 11 70 18:=
  byTotal 53 ubook11_613 ubook11_616
private theorem ubook11_618:Covers book11_6 36 3 70 18:=
  byIndex 10 ubook11_612 ubook11_617
private theorem ubook11_619:Covers book11_6 1 3 70 18:=
  byTotal 35 ubook11_67 ubook11_618
private theorem ubook11_620:Covers book11_6 1 19 35 26:=
  checked 256 30123357184054676 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_621:Covers book11_6 1 27 35 33:=
  checked 267 47390245896697427 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_622:Covers book11_6 1 19 35 33:=
  byIndex 26 ubook11_620 ubook11_621
private theorem ubook11_623:Covers book11_6 36 19 53 26:=
  checked 266 41252055499959281 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_624:Covers book11_6 54 19 70 22:=
  checked 269 38614478405492903 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_625:Covers book11_6 54 23 70 26:=
  checked 272 51579804679251160 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_626:Covers book11_6 54 19 70 26:=
  byIndex 22 ubook11_624 ubook11_625
private theorem ubook11_627:Covers book11_6 36 19 70 26:=
  byTotal 53 ubook11_623 ubook11_626
private theorem ubook11_628:Covers book11_6 36 27 53 33:=
  checked 272 65480838386638929 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_629:Covers book11_6 54 27 62 28:=
  checked 274 56968425983516086 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_630:Covers book11_6 54 29 62 30:=
  checked 275 69165237094702628 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_631:Covers book11_6 54 27 62 30:=
  byIndex 28 ubook11_629 ubook11_630
private theorem ubook11_632:Covers book11_6 63 27 70 28:=
  checked 275 63225950011918174 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_633:Covers book11_6 63 29 66 30:=
  checked 276 72766425051757799 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_634:Covers book11_6 67 29 70 29:=
  checked 276 64533813728180729 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_635:Covers book11_6 67 30 70 30:=
  checked 277 76333578005633683 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_636:Covers book11_6 67 29 70 30:=
  byIndex 29 ubook11_634 ubook11_635
private theorem ubook11_637:Covers book11_6 63 29 70 30:=
  byTotal 66 ubook11_633 ubook11_636
private theorem ubook11_638:Covers book11_6 63 27 70 30:=
  byIndex 28 ubook11_632 ubook11_637
private theorem ubook11_639:Covers book11_6 54 27 70 30:=
  byTotal 62 ubook11_631 ubook11_638
private theorem ubook11_640:Covers book11_6 54 31 62 33:=
  checked 276 73723619778070362 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_641:Covers book11_6 63 31 66 33:=
  checked 277 77547315367996668 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_642:Covers book11_6 67 31 70 31:=
  checked 277 78118917806463455 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_643:Covers book11_6 67 32 70 32:=
  checked 277 79904257607293227 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_644:Covers book11_6 67 31 70 32:=
  byIndex 31 ubook11_642 ubook11_643
private theorem ubook11_645:Covers book11_6 67 33 70 33:=
  checked 278 81335056903458576 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_646:Covers book11_6 67 31 70 33:=
  byIndex 32 ubook11_644 ubook11_645
private theorem ubook11_647:Covers book11_6 63 31 70 33:=
  byTotal 66 ubook11_641 ubook11_646
private theorem ubook11_648:Covers book11_6 54 31 70 33:=
  byTotal 62 ubook11_640 ubook11_647
private theorem ubook11_649:Covers book11_6 54 27 70 33:=
  byIndex 30 ubook11_639 ubook11_648
private theorem ubook11_650:Covers book11_6 36 27 70 33:=
  byTotal 53 ubook11_628 ubook11_649
private theorem ubook11_651:Covers book11_6 36 19 70 33:=
  byIndex 26 ubook11_627 ubook11_650
private theorem ubook11_652:Covers book11_6 1 19 70 33:=
  byTotal 35 ubook11_622 ubook11_651
private theorem ubook11_653:Covers book11_6 1 3 70 33:=
  byIndex 18 ubook11_619 ubook11_652
private theorem lbook11_61:LowCovers book11_6 1 2 70 17:=
  checkedLow 1851872761457969 rfl (by unfold Allows; decide)
private theorem lbook11_62:LowCovers book11_6 1 18 70 33:=
  checkedLow 6564781530436065 rfl (by unfold Allows; decide)
private theorem lbook11_63:LowCovers book11_6 1 2 70 33:=
  lowIndex 17 lbook11_61 lbook11_62
theorem book11_6_cert:Certified book11_6 ∧ LowCertified book11_6:=
  ⟨ubook11_653,lbook11_63⟩

def book11_11:Plan:=pref 11 11 65 27 8 49020079833745216
private theorem ubook11_111:Covers book11_11 1 3 17 9:=
  checked 155 3211151904691231 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_112:Covers book11_11 18 3 33 9:=
  checked 226 3891736684310749 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_113:Covers book11_11 1 3 33 9:=
  byTotal 17 ubook11_111 ubook11_112
private theorem ubook11_114:Covers book11_11 1 10 3 11:=
  empty_tile (by decide)
private theorem ubook11_115:Covers book11_11 4 10 5 10:=
  checked 252 1230663511002491 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_116:Covers book11_11 4 11 5 11:=
  checked 256 1309656472090374 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_117:Covers book11_11 4 10 5 11:=
  byIndex 10 ubook11_115 ubook11_116
private theorem ubook11_118:Covers book11_11 1 10 5 11:=
  byTotal 3 ubook11_114 ubook11_117
private theorem ubook11_119:Covers book11_11 1 12 5 12:=
  checked 257 2436467120236357 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1110:Covers book11_11 1 10 5 12:=
  byIndex 11 ubook11_118 ubook11_119
private theorem ubook11_1111:Covers book11_11 6 10 9 10:=
  checked 254 1350120401419481 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1112:Covers book11_11 6 11 9 11:=
  checked 257 1432481264025935 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1113:Covers book11_11 6 10 9 11:=
  byIndex 10 ubook11_1111 ubook11_1112
private theorem ubook11_1114:Covers book11_11 6 12 9 12:=
  checked 260 2629235885164089 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1115:Covers book11_11 6 10 9 12:=
  byIndex 11 ubook11_1113 ubook11_1114
private theorem ubook11_1116:Covers book11_11 1 10 9 12:=
  byTotal 5 ubook11_1110 ubook11_1115
private theorem ubook11_1117:Covers book11_11 1 13 9 15:=
  checked 260 4843071856154583 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1118:Covers book11_11 1 10 9 15:=
  byIndex 12 ubook11_1116 ubook11_1117
private theorem ubook11_1119:Covers book11_11 10 10 13 10:=
  checked 256 1517530472640470 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1120:Covers book11_11 10 11 13 11:=
  checked 259 1601625553058807 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1121:Covers book11_11 10 10 13 11:=
  byIndex 10 ubook11_1119 ubook11_1120
private theorem ubook11_1122:Covers book11_11 10 12 13 12:=
  checked 262 2828827023367987 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1123:Covers book11_11 10 10 13 12:=
  byIndex 11 ubook11_1121 ubook11_1122
private theorem ubook11_1124:Covers book11_11 14 10 17 10:=
  checked 259 1906337533136124 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1125:Covers book11_11 14 11 17 11:=
  checked 261 2020633393322924 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1126:Covers book11_11 14 10 17 11:=
  byIndex 10 ubook11_1124 ubook11_1125
private theorem ubook11_1127:Covers book11_11 14 12 17 12:=
  checked 263 3225529921482389 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1128:Covers book11_11 14 10 17 12:=
  byIndex 11 ubook11_1126 ubook11_1127
private theorem ubook11_1129:Covers book11_11 10 10 17 12:=
  byTotal 13 ubook11_1123 ubook11_1128
private theorem ubook11_1130:Covers book11_11 10 13 17 15:=
  checked 264 5447637323539497 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1131:Covers book11_11 10 10 17 15:=
  byIndex 12 ubook11_1129 ubook11_1130
private theorem ubook11_1132:Covers book11_11 1 10 17 15:=
  byTotal 9 ubook11_1118 ubook11_1131
private theorem ubook11_1133:Covers book11_11 18 10 21 10:=
  checked 261 2294365519007206 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1134:Covers book11_11 18 11 21 11:=
  checked 263 2431509102130711 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1135:Covers book11_11 18 10 21 11:=
  byIndex 10 ubook11_1133 ubook11_1134
private theorem ubook11_1136:Covers book11_11 18 12 21 12:=
  checked 265 3854735639261276 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1137:Covers book11_11 18 10 21 12:=
  byIndex 11 ubook11_1135 ubook11_1136
private theorem ubook11_1138:Covers book11_11 22 10 25 10:=
  checked 262 2687302205895720 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1139:Covers book11_11 22 11 25 11:=
  checked 264 2847540845973446 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1140:Covers book11_11 22 10 25 11:=
  byIndex 10 ubook11_1138 ubook11_1139
private theorem ubook11_1141:Covers book11_11 22 12 25 12:=
  checked 266 4492219933843467 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1142:Covers book11_11 22 10 25 12:=
  byIndex 11 ubook11_1140 ubook11_1141
private theorem ubook11_1143:Covers book11_11 18 10 25 12:=
  byTotal 21 ubook11_1137 ubook11_1142
private theorem ubook11_1144:Covers book11_11 26 10 29 10:=
  checked 264 3062132885947152 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1145:Covers book11_11 26 11 29 11:=
  checked 266 3244522379675705 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1146:Covers book11_11 26 10 29 11:=
  byIndex 10 ubook11_1144 ubook11_1145
private theorem ubook11_1147:Covers book11_11 26 12 29 12:=
  checked 267 5123578706131701 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1148:Covers book11_11 26 10 29 12:=
  byIndex 11 ubook11_1146 ubook11_1147
private theorem ubook11_1149:Covers book11_11 30 10 33 10:=
  checked 266 3429702617397482 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1150:Covers book11_11 30 11 33 11:=
  checked 267 3650663989799478 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1151:Covers book11_11 30 10 33 11:=
  byIndex 10 ubook11_1149 ubook11_1150
private theorem ubook11_1152:Covers book11_11 30 12 33 12:=
  checked 269 5722671406194912 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1153:Covers book11_11 30 10 33 12:=
  byIndex 11 ubook11_1151 ubook11_1152
private theorem ubook11_1154:Covers book11_11 26 10 33 12:=
  byTotal 29 ubook11_1148 ubook11_1153
private theorem ubook11_1155:Covers book11_11 18 10 33 12:=
  byTotal 25 ubook11_1143 ubook11_1154
private theorem ubook11_1156:Covers book11_11 18 13 33 15:=
  checked 267 9225866190746159 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1157:Covers book11_11 18 10 33 15:=
  byIndex 12 ubook11_1155 ubook11_1156
private theorem ubook11_1158:Covers book11_11 1 10 33 15:=
  byTotal 17 ubook11_1132 ubook11_1157
private theorem ubook11_1159:Covers book11_11 1 3 33 15:=
  byIndex 9 ubook11_113 ubook11_1158
private theorem ubook11_1160:Covers book11_11 34 3 49 9:=
  checked 248 5089230363275860 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1161:Covers book11_11 50 3 65 6:=
  checked 259 2793052326404162 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1162:Covers book11_11 50 7 65 9:=
  checked 267 6111567592201226 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1163:Covers book11_11 50 3 65 9:=
  byIndex 6 ubook11_1161 ubook11_1162
private theorem ubook11_1164:Covers book11_11 34 3 65 9:=
  byTotal 49 ubook11_1160 ubook11_1163
private theorem ubook11_1165:Covers book11_11 34 10 37 10:=
  checked 267 3807781649791307 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1166:Covers book11_11 34 11 37 11:=
  checked 268 4052908366679706 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1167:Covers book11_11 34 10 37 11:=
  byIndex 10 ubook11_1165 ubook11_1166
private theorem ubook11_1168:Covers book11_11 34 12 37 12:=
  checked 270 6339144221021045 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1169:Covers book11_11 34 10 37 12:=
  byIndex 11 ubook11_1167 ubook11_1168
private theorem ubook11_1170:Covers book11_11 38 10 41 10:=
  checked 268 4182229720635213 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1171:Covers book11_11 38 11 41 11:=
  checked 269 4451345039133895 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1172:Covers book11_11 38 10 41 11:=
  byIndex 10 ubook11_1170 ubook11_1171
private theorem ubook11_1173:Covers book11_11 38 12 41 12:=
  checked 271 6949747108269872 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1174:Covers book11_11 38 10 41 12:=
  byIndex 11 ubook11_1172 ubook11_1173
private theorem ubook11_1175:Covers book11_11 34 10 41 12:=
  byTotal 37 ubook11_1169 ubook11_1174
private theorem ubook11_1176:Covers book11_11 42 10 45 10:=
  checked 269 4553122222194750 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1177:Covers book11_11 42 11 45 11:=
  checked 270 4845930933612695 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1178:Covers book11_11 42 10 45 11:=
  byIndex 10 ubook11_1176 ubook11_1177
private theorem ubook11_1179:Covers book11_11 42 12 45 12:=
  checked 272 7554563233053308 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1180:Covers book11_11 42 10 45 12:=
  byIndex 11 ubook11_1178 ubook11_1179
private theorem ubook11_1181:Covers book11_11 46 10 49 10:=
  checked 270 4920433825469466 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1182:Covers book11_11 46 11 49 11:=
  checked 271 5236749457277130 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1183:Covers book11_11 46 10 49 11:=
  byIndex 10 ubook11_1181 ubook11_1182
private theorem ubook11_1184:Covers book11_11 46 12 49 12:=
  checked 272 8191029685710833 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1185:Covers book11_11 46 10 49 12:=
  byIndex 11 ubook11_1183 ubook11_1184
private theorem ubook11_1186:Covers book11_11 42 10 49 12:=
  byTotal 45 ubook11_1180 ubook11_1185
private theorem ubook11_1187:Covers book11_11 34 10 49 12:=
  byTotal 41 ubook11_1175 ubook11_1186
private theorem ubook11_1188:Covers book11_11 34 13 49 15:=
  checked 271 13055982901756231 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1189:Covers book11_11 34 10 49 15:=
  byIndex 12 ubook11_1187 ubook11_1188
private theorem ubook11_1190:Covers book11_11 50 10 53 10:=
  checked 271 5284235466234891 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1191:Covers book11_11 50 11 53 11:=
  checked 272 5623902437709585 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1192:Covers book11_11 50 10 53 11:=
  byIndex 10 ubook11_1190 ubook11_1191
private theorem ubook11_1193:Covers book11_11 50 12 53 12:=
  checked 273 8787102520765762 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1194:Covers book11_11 50 10 53 12:=
  byIndex 11 ubook11_1192 ubook11_1193
private theorem ubook11_1195:Covers book11_11 54 10 57 10:=
  checked 272 5644610309697380 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1196:Covers book11_11 54 11 57 11:=
  checked 273 6007316318598049 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1197:Covers book11_11 54 10 57 11:=
  byIndex 10 ubook11_1195 ubook11_1196
private theorem ubook11_1198:Covers book11_11 54 12 57 12:=
  checked 274 9377520962347718 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1199:Covers book11_11 54 10 57 12:=
  byIndex 11 ubook11_1197 ubook11_1198
private theorem ubook11_11100:Covers book11_11 50 10 57 12:=
  byTotal 53 ubook11_1194 ubook11_1199
private theorem ubook11_11101:Covers book11_11 58 10 61 10:=
  checked 273 6001512024934504 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11102:Covers book11_11 58 11 61 11:=
  checked 274 6387086984168916 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11103:Covers book11_11 58 10 61 11:=
  byIndex 10 ubook11_11101 ubook11_11102
private theorem ubook11_11104:Covers book11_11 58 12 61 12:=
  checked 274 10008034913653284 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11105:Covers book11_11 58 10 61 12:=
  byIndex 11 ubook11_11103 ubook11_11104
private theorem ubook11_11106:Covers book11_11 62 10 65 10:=
  checked 273 6384431779765914 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11107:Covers book11_11 62 11 65 11:=
  checked 274 6794463741642016 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11108:Covers book11_11 62 10 65 11:=
  byIndex 10 ubook11_11106 ubook11_11107
private theorem ubook11_11109:Covers book11_11 62 12 65 12:=
  checked 275 10589943947528639 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11110:Covers book11_11 62 10 65 12:=
  byIndex 11 ubook11_11108 ubook11_11109
private theorem ubook11_11111:Covers book11_11 58 10 65 12:=
  byTotal 61 ubook11_11105 ubook11_11110
private theorem ubook11_11112:Covers book11_11 50 10 65 12:=
  byTotal 57 ubook11_11100 ubook11_11111
private theorem ubook11_11113:Covers book11_11 50 13 65 15:=
  checked 274 16818707887640804 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11114:Covers book11_11 50 10 65 15:=
  byIndex 12 ubook11_11112 ubook11_11113
private theorem ubook11_11115:Covers book11_11 34 10 65 15:=
  byTotal 49 ubook11_1189 ubook11_11114
private theorem ubook11_11116:Covers book11_11 34 3 65 15:=
  byIndex 9 ubook11_1164 ubook11_11115
private theorem ubook11_11117:Covers book11_11 1 3 65 15:=
  byTotal 33 ubook11_1159 ubook11_11116
private theorem ubook11_11118:Covers book11_11 1 16 33 27:=
  checked 266 27544384847916062 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11119:Covers book11_11 34 16 49 21:=
  checked 274 26023545840392232 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11120:Covers book11_11 50 16 65 18:=
  checked 276 24283276727424229 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11121:Covers book11_11 50 19 65 21:=
  checked 278 33142099103919099 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11122:Covers book11_11 50 16 65 21:=
  byIndex 18 ubook11_11120 ubook11_11121
private theorem ubook11_11123:Covers book11_11 34 16 65 21:=
  byTotal 49 ubook11_11119 ubook11_11122
private theorem ubook11_11124:Covers book11_11 34 22 49 27:=
  checked 278 36860368612073850 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11125:Covers book11_11 50 22 57 24:=
  checked 279 38674162552380132 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11126:Covers book11_11 58 22 61 23:=
  checked 280 33004442286483453 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11127:Covers book11_11 58 24 61 24:=
  checked 281 40775414156545457 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11128:Covers book11_11 58 22 61 24:=
  byIndex 23 ubook11_11126 ubook11_11127
private theorem ubook11_11129:Covers book11_11 62 22 65 23:=
  checked 280 35000453148838675 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11130:Covers book11_11 62 24 65 24:=
  checked 281 43215439346008676 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11131:Covers book11_11 62 22 65 24:=
  byIndex 23 ubook11_11129 ubook11_11130
private theorem ubook11_11132:Covers book11_11 58 22 65 24:=
  byTotal 61 ubook11_11128 ubook11_11131
private theorem ubook11_11133:Covers book11_11 50 22 65 24:=
  byTotal 57 ubook11_11125 ubook11_11132
private theorem ubook11_11134:Covers book11_11 50 25 57 27:=
  checked 281 41667309480623399 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11135:Covers book11_11 58 25 61 27:=
  checked 281 44310630849120954 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11136:Covers book11_11 62 25 65 25:=
  checked 281 44461610303211954 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11137:Covers book11_11 62 26 65 26:=
  checked 282 45507077950445690 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11138:Covers book11_11 62 25 65 26:=
  byIndex 25 ubook11_11136 ubook11_11137
private theorem ubook11_11139:Covers book11_11 62 27 65 27:=
  checked 282 46747866274372294 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_11140:Covers book11_11 62 25 65 27:=
  byIndex 26 ubook11_11138 ubook11_11139
private theorem ubook11_11141:Covers book11_11 58 25 65 27:=
  byTotal 61 ubook11_11135 ubook11_11140
private theorem ubook11_11142:Covers book11_11 50 25 65 27:=
  byTotal 57 ubook11_11134 ubook11_11141
private theorem ubook11_11143:Covers book11_11 50 22 65 27:=
  byIndex 24 ubook11_11133 ubook11_11142
private theorem ubook11_11144:Covers book11_11 34 22 65 27:=
  byTotal 49 ubook11_11124 ubook11_11143
private theorem ubook11_11145:Covers book11_11 34 16 65 27:=
  byIndex 21 ubook11_11123 ubook11_11144
private theorem ubook11_11146:Covers book11_11 1 16 65 27:=
  byTotal 33 ubook11_11118 ubook11_11145
private theorem ubook11_11147:Covers book11_11 1 3 65 27:=
  byIndex 15 ubook11_11117 ubook11_11146
private theorem lbook11_111:LowCovers book11_11 1 2 65 14:=
  checkedLow 1144092058446400 rfl (by unfold Allows; decide)
private theorem lbook11_112:LowCovers book11_11 1 15 65 27:=
  checkedLow 4157136767590359 rfl (by unfold Allows; decide)
private theorem lbook11_113:LowCovers book11_11 1 2 65 27:=
  lowIndex 14 lbook11_111 lbook11_112
theorem book11_11_cert:Certified book11_11 ∧ LowCertified book11_11:=
  ⟨ubook11_11147,lbook11_113⟩

def book11_14:Plan:=pref 14 11 46 21 6 20055195093958761
private theorem ubook11_141:Covers book11_14 1 3 23 7:=
  checked 207 1461569781069006 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_142:Covers book11_14 1 8 23 12:=
  checked 260 4236318928970614 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_143:Covers book11_14 1 3 23 12:=
  byIndex 7 ubook11_141 ubook11_142
private theorem ubook11_144:Covers book11_14 24 3 46 7:=
  checked 258 2209135437359478 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_145:Covers book11_14 24 8 35 12:=
  checked 272 5918875800777313 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_146:Covers book11_14 36 8 46 12:=
  checked 275 7564433595497018 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_147:Covers book11_14 24 8 46 12:=
  byTotal 35 ubook11_145 ubook11_146
private theorem ubook11_148:Covers book11_14 24 3 46 12:=
  byIndex 7 ubook11_144 ubook11_147
private theorem ubook11_149:Covers book11_14 1 3 46 12:=
  byTotal 23 ubook11_143 ubook11_148
private theorem ubook11_1410:Covers book11_14 1 13 23 21:=
  checked 272 10671465440741545 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1411:Covers book11_14 24 13 35 17:=
  checked 278 10019301506029738 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1412:Covers book11_14 36 13 46 15:=
  checked 280 11731437162919976 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1413:Covers book11_14 36 16 46 17:=
  checked 281 12741657626623925 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1414:Covers book11_14 36 13 46 17:=
  byIndex 15 ubook11_1412 ubook11_1413
private theorem ubook11_1415:Covers book11_14 24 13 46 17:=
  byTotal 35 ubook11_1411 ubook11_1414
private theorem ubook11_1416:Covers book11_14 24 18 35 21:=
  checked 281 14837505529298038 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1417:Covers book11_14 36 18 41 21:=
  checked 282 17049954393557175 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1418:Covers book11_14 42 18 44 19:=
  checked 283 16865159598218963 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1419:Covers book11_14 45 18 46 18:=
  checked 283 16923532322857599 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1420:Covers book11_14 45 19 46 19:=
  checked 283 17570431101028160 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1421:Covers book11_14 45 18 46 19:=
  byIndex 18 ubook11_1419 ubook11_1420
private theorem ubook11_1422:Covers book11_14 42 18 46 19:=
  byTotal 44 ubook11_1418 ubook11_1421
private theorem ubook11_1423:Covers book11_14 42 20 46 21:=
  checked 284 18781404881102232 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1424:Covers book11_14 42 18 46 21:=
  byIndex 19 ubook11_1422 ubook11_1423
private theorem ubook11_1425:Covers book11_14 36 18 46 21:=
  byTotal 41 ubook11_1417 ubook11_1424
private theorem ubook11_1426:Covers book11_14 24 18 46 21:=
  byTotal 35 ubook11_1416 ubook11_1425
private theorem ubook11_1427:Covers book11_14 24 13 46 21:=
  byIndex 17 ubook11_1415 ubook11_1426
private theorem ubook11_1428:Covers book11_14 1 13 46 21:=
  byTotal 23 ubook11_1410 ubook11_1427
private theorem ubook11_1429:Covers book11_14 1 3 46 21:=
  byIndex 12 ubook11_149 ubook11_1428
private theorem lbook11_141:LowCovers book11_14 1 2 46 21:=
  checkedLow 1692932144796033 rfl (by unfold Allows; decide)
theorem book11_14_cert:Certified book11_14 ∧ LowCertified book11_14:=
  ⟨ubook11_1429,lbook11_141⟩

def book11_16:Plan:=pref 16 11 53 12 2 5572751213071497
private theorem ubook11_161:Covers book11_16 1 3 14 7:=
  checked 242 744987585611102 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_162:Covers book11_16 15 3 27 7:=
  checked 266 1256065009750839 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_163:Covers book11_16 1 3 27 7:=
  byTotal 14 ubook11_161 ubook11_162
private theorem ubook11_164:Covers book11_16 1 8 27 12:=
  checked 273 2975339144858423 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_165:Covers book11_16 1 3 27 12:=
  byIndex 7 ubook11_163 ubook11_164
private theorem ubook11_166:Covers book11_16 28 3 40 5:=
  checked 274 460520713113947 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_167:Covers book11_16 28 6 40 7:=
  checked 279 1740015339059915 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_168:Covers book11_16 28 3 40 7:=
  byIndex 5 ubook11_166 ubook11_167
private theorem ubook11_169:Covers book11_16 41 3 53 5:=
  checked 279 596649571883979 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1610:Covers book11_16 41 6 53 7:=
  checked 282 2266020978491380 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1611:Covers book11_16 41 3 53 7:=
  byIndex 5 ubook11_169 ubook11_1610
private theorem ubook11_1612:Covers book11_16 28 3 53 7:=
  byTotal 40 ubook11_168 ubook11_1611
private theorem ubook11_1613:Covers book11_16 28 8 40 10:=
  checked 281 2709164894429359 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1614:Covers book11_16 28 11 40 12:=
  checked 283 4195343875735354 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1615:Covers book11_16 28 8 40 12:=
  byIndex 10 ubook11_1613 ubook11_1614
private theorem ubook11_1616:Covers book11_16 41 8 53 10:=
  checked 283 3545452174214020 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1617:Covers book11_16 41 11 47 12:=
  checked 285 4879203951858459 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1618:Covers book11_16 48 11 50 11:=
  checked 285 4204701655187081 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1619:Covers book11_16 48 12 50 12:=
  checked 286 5164972156982294 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1620:Covers book11_16 48 11 50 12:=
  byIndex 11 ubook11_1618 ubook11_1619
private theorem ubook11_1621:Covers book11_16 51 11 53 11:=
  checked 285 4454555295499159 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1622:Covers book11_16 51 12 53 12:=
  checked 286 5472672091931355 rfl (by decide) (by unfold Allows; decide)
private theorem ubook11_1623:Covers book11_16 51 11 53 12:=
  byIndex 11 ubook11_1621 ubook11_1622
private theorem ubook11_1624:Covers book11_16 48 11 53 12:=
  byTotal 50 ubook11_1620 ubook11_1623
private theorem ubook11_1625:Covers book11_16 41 11 53 12:=
  byTotal 47 ubook11_1617 ubook11_1624
private theorem ubook11_1626:Covers book11_16 41 8 53 12:=
  byIndex 10 ubook11_1616 ubook11_1625
private theorem ubook11_1627:Covers book11_16 28 8 53 12:=
  byTotal 40 ubook11_1615 ubook11_1626
private theorem ubook11_1628:Covers book11_16 28 3 53 12:=
  byIndex 7 ubook11_1612 ubook11_1627
private theorem ubook11_1629:Covers book11_16 1 3 53 12:=
  byTotal 27 ubook11_165 ubook11_1628
private theorem lbook11_161:LowCovers book11_16 1 2 53 12:=
  checkedLow 659855981552097 rfl (by unfold Allows; decide)
theorem book11_16_cert:Certified book11_16 ∧ LowCertified book11_16:=
  ⟨ubook11_1629,lbook11_161⟩


end
end Koala6979.Proof08
