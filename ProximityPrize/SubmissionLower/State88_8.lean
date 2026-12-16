import ProximityPrize.SubmissionLower.Proof08Tables
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book8_12:Plan:=pref 12 8 108 38 11 174808324061750838
private theorem ubook8_121:Covers book8_12 1 3 7 7:=
  checked 14 11819200087224610 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_122:Covers book8_12 8 3 14 7:=
  checked 27 8717087138765686 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_123:Covers book8_12 1 3 14 7:=
  byTotal 7 ubook8_121 ubook8_122
private theorem ubook8_124:Covers book8_12 1 8 14 11:=
  checked 144 3382124585678415 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_125:Covers book8_12 1 3 14 11:=
  byIndex 7 ubook8_123 ubook8_124
private theorem ubook8_126:Covers book8_12 15 3 27 11:=
  checked 89 10710670928422234 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_127:Covers book8_12 1 3 27 11:=
  byTotal 14 ubook8_125 ubook8_126
private theorem ubook8_128:Covers book8_12 1 12 27 20:=
  checked 193 18222945714265380 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_129:Covers book8_12 1 3 27 20:=
  byIndex 11 ubook8_127 ubook8_128
private theorem ubook8_1210:Covers book8_12 28 3 54 11:=
  checked 151 11852020667621915 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1211:Covers book8_12 28 12 54 20:=
  checked 224 29366503831337657 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1212:Covers book8_12 28 3 54 20:=
  byIndex 11 ubook8_1210 ubook8_1211
private theorem ubook8_1213:Covers book8_12 1 3 54 20:=
  byTotal 27 ubook8_129 ubook8_1212
private theorem ubook8_1214:Covers book8_12 1 21 27 38:=
  checked 236 74257841028596820 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1215:Covers book8_12 28 21 54 29:=
  checked 247 59520750305691386 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1216:Covers book8_12 28 30 54 38:=
  checked 259 98051348056946180 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1217:Covers book8_12 28 21 54 38:=
  byIndex 29 ubook8_1215 ubook8_1216
private theorem ubook8_1218:Covers book8_12 1 21 54 38:=
  byTotal 27 ubook8_1214 ubook8_1217
private theorem ubook8_1219:Covers book8_12 1 3 54 38:=
  byIndex 20 ubook8_1213 ubook8_1218
private theorem ubook8_1220:Covers book8_12 55 3 81 11:=
  checked 206 12477044023651767 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1221:Covers book8_12 55 12 81 20:=
  checked 240 39999990712063529 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1222:Covers book8_12 55 3 81 20:=
  byIndex 11 ubook8_1220 ubook8_1221
private theorem ubook8_1223:Covers book8_12 82 3 95 11:=
  checked 230 12867416912179526 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1224:Covers book8_12 96 3 108 7:=
  checked 238 6012409509878799 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1225:Covers book8_12 96 8 108 11:=
  checked 248 13380861993398897 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1226:Covers book8_12 96 3 108 11:=
  byIndex 7 ubook8_1224 ubook8_1225
private theorem ubook8_1227:Covers book8_12 82 3 108 11:=
  byTotal 95 ubook8_1223 ubook8_1226
private theorem ubook8_1228:Covers book8_12 82 12 108 20:=
  checked 250 50415298621333631 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1229:Covers book8_12 82 3 108 20:=
  byIndex 11 ubook8_1227 ubook8_1228
private theorem ubook8_1230:Covers book8_12 55 3 108 20:=
  byTotal 81 ubook8_1222 ubook8_1229
private theorem ubook8_1231:Covers book8_12 55 21 81 29:=
  checked 255 83717153385249866 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1232:Covers book8_12 55 30 68 38:=
  checked 263 118626562340862111 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1233:Covers book8_12 69 30 81 34:=
  checked 265 117831273179587121 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1234:Covers book8_12 69 35 81 38:=
  checked 268 136299583304052055 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1235:Covers book8_12 69 30 81 38:=
  byIndex 34 ubook8_1233 ubook8_1234
private theorem ubook8_1236:Covers book8_12 55 30 81 38:=
  byTotal 68 ubook8_1232 ubook8_1235
private theorem ubook8_1237:Covers book8_12 55 21 81 38:=
  byIndex 29 ubook8_1231 ubook8_1236
private theorem ubook8_1238:Covers book8_12 82 21 95 29:=
  checked 261 94766281484893641 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1239:Covers book8_12 96 21 108 25:=
  checked 263 81665746883420834 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1240:Covers book8_12 96 26 108 29:=
  checked 266 104746291733749022 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1241:Covers book8_12 96 21 108 29:=
  byIndex 25 ubook8_1239 ubook8_1240
private theorem ubook8_1242:Covers book8_12 82 21 108 29:=
  byTotal 95 ubook8_1238 ubook8_1241
private theorem ubook8_1243:Covers book8_12 82 30 95 34:=
  checked 267 135586545990160507 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1244:Covers book8_12 82 35 95 38:=
  checked 269 157411000218483607 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1245:Covers book8_12 82 30 95 38:=
  byIndex 34 ubook8_1243 ubook8_1244
private theorem ubook8_1246:Covers book8_12 96 30 108 32:=
  checked 268 128274384292263764 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1247:Covers book8_12 96 33 108 34:=
  checked 270 151034170929893555 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1248:Covers book8_12 96 30 108 34:=
  byIndex 32 ubook8_1246 ubook8_1247
private theorem ubook8_1249:Covers book8_12 96 35 102 36:=
  checked 271 148257497252311737 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1250:Covers book8_12 96 37 102 38:=
  checked 271 166805137840449021 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1251:Covers book8_12 96 35 102 38:=
  byIndex 36 ubook8_1249 ubook8_1250
private theorem ubook8_1252:Covers book8_12 103 35 108 36:=
  checked 271 156480355483537802 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1253:Covers book8_12 103 37 105 37:=
  checked 272 161052026784157168 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1254:Covers book8_12 103 38 105 38:=
  checked 272 170674563060724893 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1255:Covers book8_12 103 37 105 38:=
  byIndex 37 ubook8_1253 ubook8_1254
private theorem ubook8_1256:Covers book8_12 106 37 108 37:=
  checked 272 165389929329567311 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1257:Covers book8_12 106 38 108 38:=
  checked 273 174508649086663248 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1258:Covers book8_12 106 37 108 38:=
  byIndex 37 ubook8_1256 ubook8_1257
private theorem ubook8_1259:Covers book8_12 103 37 108 38:=
  byTotal 105 ubook8_1255 ubook8_1258
private theorem ubook8_1260:Covers book8_12 103 35 108 38:=
  byIndex 36 ubook8_1252 ubook8_1259
private theorem ubook8_1261:Covers book8_12 96 35 108 38:=
  byTotal 102 ubook8_1251 ubook8_1260
private theorem ubook8_1262:Covers book8_12 96 30 108 38:=
  byIndex 34 ubook8_1248 ubook8_1261
private theorem ubook8_1263:Covers book8_12 82 30 108 38:=
  byTotal 95 ubook8_1245 ubook8_1262
private theorem ubook8_1264:Covers book8_12 82 21 108 38:=
  byIndex 29 ubook8_1242 ubook8_1263
private theorem ubook8_1265:Covers book8_12 55 21 108 38:=
  byTotal 81 ubook8_1237 ubook8_1264
private theorem ubook8_1266:Covers book8_12 55 3 108 38:=
  byIndex 20 ubook8_1230 ubook8_1265
private theorem ubook8_1267:Covers book8_12 1 3 108 38:=
  byTotal 54 ubook8_1219 ubook8_1266
private theorem lbook8_121:LowCovers book8_12 1 2 108 20:=
  checkedLow 4170596133908112 rfl (by unfold Allows; decide)
private theorem lbook8_122:LowCovers book8_12 1 21 108 38:=
  checkedLow 14574596292764025 rfl (by unfold Allows; decide)
private theorem lbook8_123:LowCovers book8_12 1 2 108 38:=
  lowIndex 20 lbook8_121 lbook8_122
theorem book8_12_cert:Certified book8_12 ∧ LowCertified book8_12:=
  ⟨ubook8_1267,lbook8_123⟩

def book8_13:Plan:=pref 13 8 103 38 11 166742487149757415
private theorem ubook8_131:Covers book8_13 1 3 13 5:=
  checked 14 4467621427269709 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_132:Covers book8_13 1 6 13 7:=
  checked 105 1831749146248019 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_133:Covers book8_13 1 3 13 7:=
  byIndex 5 ubook8_131 ubook8_132
private theorem ubook8_134:Covers book8_13 1 8 13 11:=
  checked 151 2987663066107741 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_135:Covers book8_13 1 3 13 11:=
  byIndex 7 ubook8_133 ubook8_134
private theorem ubook8_136:Covers book8_13 14 3 26 11:=
  checked 92 9954149107770449 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_137:Covers book8_13 1 3 26 11:=
  byTotal 13 ubook8_135 ubook8_136
private theorem ubook8_138:Covers book8_13 27 3 52 11:=
  checked 154 11166407656547873 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_139:Covers book8_13 1 3 52 11:=
  byTotal 26 ubook8_137 ubook8_138
private theorem ubook8_1310:Covers book8_13 1 12 52 20:=
  checked 198 32543962672129115 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1311:Covers book8_13 1 3 52 20:=
  byIndex 11 ubook8_139 ubook8_1310
private theorem ubook8_1312:Covers book8_13 53 3 78 11:=
  checked 207 11946438781720231 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1313:Covers book8_13 79 3 103 7:=
  checked 231 5935777074501833 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1314:Covers book8_13 79 8 103 11:=
  checked 244 13005029893094389 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1315:Covers book8_13 79 3 103 11:=
  byIndex 7 ubook8_1313 ubook8_1314
private theorem ubook8_1316:Covers book8_13 53 3 103 11:=
  byTotal 78 ubook8_1312 ubook8_1315
private theorem ubook8_1317:Covers book8_13 53 12 103 20:=
  checked 242 49949405130073281 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1318:Covers book8_13 53 3 103 20:=
  byIndex 11 ubook8_1316 ubook8_1317
private theorem ubook8_1319:Covers book8_13 1 3 103 20:=
  byTotal 52 ubook8_1311 ubook8_1318
private theorem ubook8_1320:Covers book8_13 1 21 52 29:=
  checked 238 59818625328108794 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1321:Covers book8_13 1 30 52 38:=
  checked 255 96123918039746328 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1322:Covers book8_13 1 21 52 38:=
  byIndex 29 ubook8_1320 ubook8_1321
private theorem ubook8_1323:Covers book8_13 53 21 78 29:=
  checked 256 80241624737768917 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1324:Covers book8_13 79 21 103 25:=
  checked 261 78605150849510290 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1325:Covers book8_13 79 26 103 29:=
  checked 265 100368716913123615 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1326:Covers book8_13 79 21 103 29:=
  byIndex 25 ubook8_1324 ubook8_1325
private theorem ubook8_1327:Covers book8_13 53 21 103 29:=
  byTotal 78 ubook8_1323 ubook8_1326
private theorem ubook8_1328:Covers book8_13 53 30 65 38:=
  checked 264 112951273932402971 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1329:Covers book8_13 66 30 78 34:=
  checked 266 112953381389739168 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1330:Covers book8_13 66 35 78 38:=
  checked 269 130659168624698779 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1331:Covers book8_13 66 30 78 38:=
  byIndex 34 ubook8_1329 ubook8_1330
private theorem ubook8_1332:Covers book8_13 53 30 78 38:=
  byTotal 65 ubook8_1328 ubook8_1331
private theorem ubook8_1333:Covers book8_13 79 30 91 34:=
  checked 268 129332824143148536 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1334:Covers book8_13 92 30 103 32:=
  checked 269 121840440299348677 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1335:Covers book8_13 92 33 103 34:=
  checked 270 144096444151896544 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1336:Covers book8_13 92 30 103 34:=
  byIndex 32 ubook8_1334 ubook8_1335
private theorem ubook8_1337:Covers book8_13 79 30 103 34:=
  byTotal 91 ubook8_1333 ubook8_1336
private theorem ubook8_1338:Covers book8_13 79 35 91 38:=
  checked 270 150155870923204957 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1339:Covers book8_13 92 35 97 36:=
  checked 271 141069263123504567 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1340:Covers book8_13 92 37 97 38:=
  checked 272 158037613212702296 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1341:Covers book8_13 92 35 97 38:=
  byIndex 36 ubook8_1339 ubook8_1340
private theorem ubook8_1342:Covers book8_13 98 35 103 36:=
  checked 272 148645310796774168 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1343:Covers book8_13 98 37 100 38:=
  checked 273 161925207352705712 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1344:Covers book8_13 101 37 103 37:=
  checked 273 157112324573774249 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1345:Covers book8_13 101 38 103 38:=
  checked 273 166494624567965407 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1346:Covers book8_13 101 37 103 38:=
  byIndex 37 ubook8_1344 ubook8_1345
private theorem ubook8_1347:Covers book8_13 98 37 103 38:=
  byTotal 100 ubook8_1343 ubook8_1346
private theorem ubook8_1348:Covers book8_13 98 35 103 38:=
  byIndex 36 ubook8_1342 ubook8_1347
private theorem ubook8_1349:Covers book8_13 92 35 103 38:=
  byTotal 97 ubook8_1341 ubook8_1348
private theorem ubook8_1350:Covers book8_13 79 35 103 38:=
  byTotal 91 ubook8_1338 ubook8_1349
private theorem ubook8_1351:Covers book8_13 79 30 103 38:=
  byIndex 34 ubook8_1337 ubook8_1350
private theorem ubook8_1352:Covers book8_13 53 30 103 38:=
  byTotal 78 ubook8_1332 ubook8_1351
private theorem ubook8_1353:Covers book8_13 53 21 103 38:=
  byIndex 29 ubook8_1327 ubook8_1352
private theorem ubook8_1354:Covers book8_13 1 21 103 38:=
  byTotal 52 ubook8_1322 ubook8_1353
private theorem ubook8_1355:Covers book8_13 1 3 103 38:=
  byIndex 20 ubook8_1319 ubook8_1354
private theorem lbook8_131:LowCovers book8_13 1 2 103 20:=
  checkedLow 3959000261321867 rfl (by unfold Allows; decide)
private theorem lbook8_132:LowCovers book8_13 1 21 103 38:=
  checkedLow 13760776540765970 rfl (by unfold Allows; decide)
private theorem lbook8_133:LowCovers book8_13 1 2 103 38:=
  lowIndex 20 lbook8_131 lbook8_132
theorem book8_13_cert:Certified book8_13 ∧ LowCertified book8_13:=
  ⟨ubook8_1355,lbook8_133⟩

def book8_15:Plan:=pref 15 8 91 38 11 147073340830649079
private theorem ubook8_151:Covers book8_15 1 3 12 5:=
  checked 14 4114430030952829 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_152:Covers book8_15 1 6 12 7:=
  checked 123 1421763832711425 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_153:Covers book8_15 1 3 12 7:=
  byIndex 5 ubook8_151 ubook8_152
private theorem ubook8_154:Covers book8_15 13 3 23 7:=
  checked 105 3214440414061592 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_155:Covers book8_15 1 3 23 7:=
  byTotal 12 ubook8_153 ubook8_154
private theorem ubook8_156:Covers book8_15 1 8 23 11:=
  checked 165 4652132364486976 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_157:Covers book8_15 1 3 23 11:=
  byIndex 7 ubook8_155 ubook8_156
private theorem ubook8_158:Covers book8_15 24 3 46 11:=
  checked 158 9605858622152366 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_159:Covers book8_15 1 3 46 11:=
  byTotal 23 ubook8_157 ubook8_158
private theorem ubook8_1510:Covers book8_15 1 12 46 20:=
  checked 207 27439328873961109 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1511:Covers book8_15 1 3 46 20:=
  byIndex 11 ubook8_159 ubook8_1510
private theorem ubook8_1512:Covers book8_15 47 3 69 11:=
  checked 208 10510697409570415 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1513:Covers book8_15 70 3 91 7:=
  checked 231 5242157397170885 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1514:Covers book8_15 70 8 91 11:=
  checked 245 11434076075471602 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1515:Covers book8_15 70 3 91 11:=
  byIndex 7 ubook8_1513 ubook8_1514
private theorem ubook8_1516:Covers book8_15 47 3 91 11:=
  byTotal 69 ubook8_1512 ubook8_1515
private theorem ubook8_1517:Covers book8_15 47 12 91 20:=
  checked 244 43750072045713158 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1518:Covers book8_15 47 3 91 20:=
  byIndex 11 ubook8_1516 ubook8_1517
private theorem ubook8_1519:Covers book8_15 1 3 91 20:=
  byTotal 46 ubook8_1511 ubook8_1518
private theorem ubook8_1520:Covers book8_15 1 21 46 29:=
  checked 243 51846721003738763 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1521:Covers book8_15 1 30 46 38:=
  checked 258 84264939759411971 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1522:Covers book8_15 1 21 46 38:=
  byIndex 29 ubook8_1520 ubook8_1521
private theorem ubook8_1523:Covers book8_15 47 21 69 29:=
  checked 258 70492354999979621 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1524:Covers book8_15 70 21 91 25:=
  checked 263 68919524218201410 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1525:Covers book8_15 70 26 91 29:=
  checked 267 88033718468892954 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1526:Covers book8_15 70 21 91 29:=
  byIndex 25 ubook8_1524 ubook8_1525
private theorem ubook8_1527:Covers book8_15 47 21 91 29:=
  byTotal 69 ubook8_1523 ubook8_1526
private theorem ubook8_1528:Covers book8_15 47 30 69 34:=
  checked 266 100188587344675813 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1529:Covers book8_15 47 35 69 38:=
  checked 269 115911030189581647 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1530:Covers book8_15 47 30 69 38:=
  byIndex 34 ubook8_1528 ubook8_1529
private theorem ubook8_1531:Covers book8_15 70 30 80 34:=
  checked 269 113503867446277602 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1532:Covers book8_15 81 30 91 32:=
  checked 270 107371224830010788 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1533:Covers book8_15 81 33 91 34:=
  checked 272 126463701589735137 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1534:Covers book8_15 81 30 91 34:=
  byIndex 32 ubook8_1532 ubook8_1533
private theorem ubook8_1535:Covers book8_15 70 30 91 34:=
  byTotal 80 ubook8_1531 ubook8_1534
private theorem ubook8_1536:Covers book8_15 70 35 80 38:=
  checked 272 131233878069374982 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1537:Covers book8_15 81 35 86 36:=
  checked 273 124236885705606987 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1538:Covers book8_15 81 37 86 38:=
  checked 273 139804602028297104 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1539:Covers book8_15 81 35 86 38:=
  byIndex 36 ubook8_1537 ubook8_1538
private theorem ubook8_1540:Covers book8_15 87 35 91 36:=
  checked 273 131029339086102425 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1541:Covers book8_15 87 37 89 37:=
  checked 274 135636086405932233 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1542:Covers book8_15 87 38 89 38:=
  checked 274 143750278867117291 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1543:Covers book8_15 87 37 89 38:=
  byIndex 37 ubook8_1541 ubook8_1542
private theorem ubook8_1544:Covers book8_15 90 37 91 37:=
  checked 274 138502800403076581 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1545:Covers book8_15 90 38 91 38:=
  checked 274 146783263099057176 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1546:Covers book8_15 90 37 91 38:=
  byIndex 37 ubook8_1544 ubook8_1545
private theorem ubook8_1547:Covers book8_15 87 37 91 38:=
  byTotal 89 ubook8_1543 ubook8_1546
private theorem ubook8_1548:Covers book8_15 87 35 91 38:=
  byIndex 36 ubook8_1540 ubook8_1547
private theorem ubook8_1549:Covers book8_15 81 35 91 38:=
  byTotal 86 ubook8_1539 ubook8_1548
private theorem ubook8_1550:Covers book8_15 70 35 91 38:=
  byTotal 80 ubook8_1536 ubook8_1549
private theorem ubook8_1551:Covers book8_15 70 30 91 38:=
  byIndex 34 ubook8_1535 ubook8_1550
private theorem ubook8_1552:Covers book8_15 47 30 91 38:=
  byTotal 69 ubook8_1530 ubook8_1551
private theorem ubook8_1553:Covers book8_15 47 21 91 38:=
  byIndex 29 ubook8_1527 ubook8_1552
private theorem ubook8_1554:Covers book8_15 1 21 91 38:=
  byTotal 46 ubook8_1522 ubook8_1553
private theorem ubook8_1555:Covers book8_15 1 3 91 38:=
  byIndex 20 ubook8_1519 ubook8_1554
private theorem lbook8_151:LowCovers book8_15 1 2 91 20:=
  checkedLow 3451170167114879 rfl (by unfold Allows; decide)
private theorem lbook8_152:LowCovers book8_15 1 21 91 38:=
  checkedLow 11807609135970638 rfl (by unfold Allows; decide)
private theorem lbook8_153:LowCovers book8_15 1 2 91 38:=
  lowIndex 20 lbook8_151 lbook8_152
theorem book8_15_cert:Certified book8_15 ∧ LowCertified book8_15:=
  ⟨ubook8_1555,lbook8_153⟩

def book8_19:Plan:=pref 19 8 70 38 11 112105421129963327
private theorem ubook8_191:Covers book8_19 1 3 9 7:=
  checked 33 4582430605646888 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_192:Covers book8_19 10 3 18 7:=
  checked 127 2040388508031752 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_193:Covers book8_19 1 3 18 7:=
  byTotal 9 ubook8_191 ubook8_192
private theorem ubook8_194:Covers book8_19 1 8 18 11:=
  checked 192 3070955969927688 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_195:Covers book8_19 1 3 18 11:=
  byIndex 7 ubook8_193 ubook8_194
private theorem ubook8_196:Covers book8_19 19 3 35 11:=
  checked 171 6696855499607304 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_197:Covers book8_19 1 3 35 11:=
  byTotal 18 ubook8_195 ubook8_196
private theorem ubook8_198:Covers book8_19 1 12 35 20:=
  checked 225 19064836535334458 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_199:Covers book8_19 1 3 35 20:=
  byIndex 11 ubook8_197 ubook8_198
private theorem ubook8_1910:Covers book8_19 36 3 53 11:=
  checked 212 7896841575668134 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1911:Covers book8_19 54 3 70 7:=
  checked 233 3987008057358670 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1912:Covers book8_19 54 8 70 11:=
  checked 249 8623716785429090 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1913:Covers book8_19 54 3 70 11:=
  byIndex 7 ubook8_1911 ubook8_1912
private theorem ubook8_1914:Covers book8_19 36 3 70 11:=
  byTotal 53 ubook8_1910 ubook8_1913
private theorem ubook8_1915:Covers book8_19 36 12 70 20:=
  checked 250 32758187417427457 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1916:Covers book8_19 36 3 70 20:=
  byIndex 11 ubook8_1914 ubook8_1915
private theorem ubook8_1917:Covers book8_19 1 3 70 20:=
  byTotal 35 ubook8_199 ubook8_1916
private theorem ubook8_1918:Covers book8_19 1 21 35 29:=
  checked 254 37740554860211375 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1919:Covers book8_19 1 30 35 38:=
  checked 266 66017842578426980 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1920:Covers book8_19 1 21 35 38:=
  byIndex 29 ubook8_1918 ubook8_1919
private theorem ubook8_1921:Covers book8_19 36 21 53 29:=
  checked 264 52905400452974131 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1922:Covers book8_19 54 21 70 25:=
  checked 267 52191233224334830 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1923:Covers book8_19 54 26 70 29:=
  checked 271 66710453328063214 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1924:Covers book8_19 54 21 70 29:=
  byIndex 25 ubook8_1922 ubook8_1923
private theorem ubook8_1925:Covers book8_19 36 21 70 29:=
  byTotal 53 ubook8_1921 ubook8_1924
private theorem ubook8_1926:Covers book8_19 36 30 53 34:=
  checked 271 75652709146174908 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1927:Covers book8_19 36 35 53 38:=
  checked 273 87947696020713729 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1928:Covers book8_19 36 30 53 38:=
  byIndex 34 ubook8_1926 ubook8_1927
private theorem ubook8_1929:Covers book8_19 54 30 62 34:=
  checked 273 86750266810002880 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1930:Covers book8_19 63 30 70 32:=
  checked 274 81412243852135429 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1931:Covers book8_19 63 33 70 34:=
  checked 275 96357715337864142 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1932:Covers book8_19 63 30 70 34:=
  byIndex 32 ubook8_1930 ubook8_1931
private theorem ubook8_1933:Covers book8_19 54 30 70 34:=
  byTotal 62 ubook8_1929 ubook8_1932
private theorem ubook8_1934:Covers book8_19 54 35 62 38:=
  checked 275 100770440872553685 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1935:Covers book8_19 63 35 70 36:=
  checked 276 99840585257035009 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1936:Covers book8_19 63 37 66 38:=
  checked 276 106345818073034106 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1937:Covers book8_19 67 37 70 37:=
  checked 277 105548980807568733 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1938:Covers book8_19 67 38 70 38:=
  checked 277 111872376872182026 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1939:Covers book8_19 67 37 70 38:=
  byIndex 37 ubook8_1937 ubook8_1938
private theorem ubook8_1940:Covers book8_19 63 37 70 38:=
  byTotal 66 ubook8_1936 ubook8_1939
private theorem ubook8_1941:Covers book8_19 63 35 70 38:=
  byIndex 36 ubook8_1935 ubook8_1940
private theorem ubook8_1942:Covers book8_19 54 35 70 38:=
  byTotal 62 ubook8_1934 ubook8_1941
private theorem ubook8_1943:Covers book8_19 54 30 70 38:=
  byIndex 34 ubook8_1933 ubook8_1942
private theorem ubook8_1944:Covers book8_19 36 30 70 38:=
  byTotal 53 ubook8_1928 ubook8_1943
private theorem ubook8_1945:Covers book8_19 36 21 70 38:=
  byIndex 29 ubook8_1925 ubook8_1944
private theorem ubook8_1946:Covers book8_19 1 21 70 38:=
  byTotal 35 ubook8_1920 ubook8_1945
private theorem ubook8_1947:Covers book8_19 1 3 70 38:=
  byIndex 20 ubook8_1917 ubook8_1946
private theorem lbook8_191:LowCovers book8_19 1 2 70 20:=
  checkedLow 2562467502252650 rfl (by unfold Allows; decide)
private theorem lbook8_192:LowCovers book8_19 1 21 70 38:=
  checkedLow 8389566177578807 rfl (by unfold Allows; decide)
private theorem lbook8_193:LowCovers book8_19 1 2 70 38:=
  lowIndex 20 lbook8_191 lbook8_192
theorem book8_19_cert:Certified book8_19 ∧ LowCertified book8_19:=
  ⟨ubook8_1947,lbook8_193⟩

def book8_26:Plan:=pref 26 8 66 34 10 78981915005508706
private theorem ubook8_261:Covers book8_26 1 3 33 10:=
  checked 155 6557218704077589 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_262:Covers book8_26 1 11 33 18:=
  checked 254 14196269229572682 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_263:Covers book8_26 1 3 33 18:=
  byIndex 10 ubook8_261 ubook8_262
private theorem ubook8_264:Covers book8_26 34 3 50 10:=
  checked 248 5762966911125609 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_265:Covers book8_26 51 3 66 6:=
  checked 260 2964897534273940 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_266:Covers book8_26 51 7 66 10:=
  checked 267 6959426755439614 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_267:Covers book8_26 51 3 66 10:=
  byIndex 6 ubook8_265 ubook8_266
private theorem ubook8_268:Covers book8_26 34 3 66 10:=
  byTotal 50 ubook8_264 ubook8_267
private theorem ubook8_269:Covers book8_26 34 11 50 18:=
  checked 268 19921310337871652 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2610:Covers book8_26 51 11 66 14:=
  checked 272 12571391780045028 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2611:Covers book8_26 51 15 66 18:=
  checked 276 25239582011468071 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2612:Covers book8_26 51 11 66 18:=
  byIndex 14 ubook8_2610 ubook8_2611
private theorem ubook8_2613:Covers book8_26 34 11 66 18:=
  byTotal 50 ubook8_269 ubook8_2612
private theorem ubook8_2614:Covers book8_26 34 3 66 18:=
  byIndex 10 ubook8_268 ubook8_2613
private theorem ubook8_2615:Covers book8_26 1 3 66 18:=
  byTotal 33 ubook8_263 ubook8_2614
private theorem ubook8_2616:Covers book8_26 1 19 33 26:=
  checked 270 25204370589506426 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2617:Covers book8_26 1 27 33 34:=
  checked 277 43022187380653387 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2618:Covers book8_26 1 19 33 34:=
  byIndex 26 ubook8_2616 ubook8_2617
private theorem ubook8_2619:Covers book8_26 34 19 50 26:=
  checked 276 36524957216214199 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2620:Covers book8_26 51 19 66 22:=
  checked 278 35300747901738786 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2621:Covers book8_26 51 23 66 26:=
  checked 280 46983982121203779 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2622:Covers book8_26 51 19 66 26:=
  byIndex 22 ubook8_2620 ubook8_2621
private theorem ubook8_2623:Covers book8_26 34 19 66 26:=
  byTotal 50 ubook8_2619 ubook8_2622
private theorem ubook8_2624:Covers book8_26 34 27 50 34:=
  checked 280 61225582440729255 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2625:Covers book8_26 51 27 58 30:=
  checked 281 61651095076923899 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2626:Covers book8_26 59 27 66 28:=
  checked 282 57467155017504161 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2627:Covers book8_26 59 29 62 30:=
  checked 282 65453611360974668 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2628:Covers book8_26 63 29 66 29:=
  checked 283 58612350969913799 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2629:Covers book8_26 63 30 66 30:=
  checked 283 69223451668725363 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2630:Covers book8_26 63 29 66 30:=
  byIndex 29 ubook8_2628 ubook8_2629
private theorem ubook8_2631:Covers book8_26 59 29 66 30:=
  byTotal 62 ubook8_2627 ubook8_2630
private theorem ubook8_2632:Covers book8_26 59 27 66 30:=
  byIndex 28 ubook8_2626 ubook8_2631
private theorem ubook8_2633:Covers book8_26 51 27 66 30:=
  byTotal 58 ubook8_2625 ubook8_2632
private theorem ubook8_2634:Covers book8_26 51 31 58 34:=
  checked 282 69944563644770825 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2635:Covers book8_26 59 31 62 32:=
  checked 283 68109237081382983 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2636:Covers book8_26 63 31 66 31:=
  checked 283 70784243651033206 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2637:Covers book8_26 63 32 66 32:=
  checked 283 72345035633341049 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2638:Covers book8_26 63 31 66 32:=
  byIndex 31 ubook8_2636 ubook8_2637
private theorem ubook8_2639:Covers book8_26 59 31 66 32:=
  byTotal 62 ubook8_2635 ubook8_2638
private theorem ubook8_2640:Covers book8_26 59 33 62 34:=
  checked 283 74247870737490893 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2641:Covers book8_26 63 33 66 33:=
  checked 283 73905827615648892 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2642:Covers book8_26 63 34 66 34:=
  checked 284 78514467283426852 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2643:Covers book8_26 63 33 66 34:=
  byIndex 33 ubook8_2641 ubook8_2642
private theorem ubook8_2644:Covers book8_26 59 33 66 34:=
  byTotal 62 ubook8_2640 ubook8_2643
private theorem ubook8_2645:Covers book8_26 59 31 66 34:=
  byIndex 32 ubook8_2639 ubook8_2644
private theorem ubook8_2646:Covers book8_26 51 31 66 34:=
  byTotal 58 ubook8_2634 ubook8_2645
private theorem ubook8_2647:Covers book8_26 51 27 66 34:=
  byIndex 30 ubook8_2633 ubook8_2646
private theorem ubook8_2648:Covers book8_26 34 27 66 34:=
  byTotal 50 ubook8_2624 ubook8_2647
private theorem ubook8_2649:Covers book8_26 34 19 66 34:=
  byIndex 26 ubook8_2623 ubook8_2648
private theorem ubook8_2650:Covers book8_26 1 19 66 34:=
  byTotal 33 ubook8_2618 ubook8_2649
private theorem ubook8_2651:Covers book8_26 1 3 66 34:=
  byIndex 18 ubook8_2615 ubook8_2650
private theorem lbook8_261:LowCovers book8_26 1 2 66 18:=
  checkedLow 1943010340599843 rfl (by unfold Allows; decide)
private theorem lbook8_262:LowCovers book8_26 1 19 66 34:=
  checkedLow 6403451367448435 rfl (by unfold Allows; decide)
private theorem lbook8_263:LowCovers book8_26 1 2 66 34:=
  lowIndex 18 lbook8_261 lbook8_262
theorem book8_26_cert:Certified book8_26 ∧ LowCertified book8_26:=
  ⟨ubook8_2651,lbook8_263⟩


end
end Koala6979.Proof08
