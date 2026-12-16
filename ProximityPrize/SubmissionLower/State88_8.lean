import ProximityPrize.SubmissionLower.Proof08Tables
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6979.Proof08
noncomputable section
def book8_12:Plan:=pref 12 8 104 39 11 181379148484283588
private theorem ubook8_121:Covers book8_12 1 3 13 5:=
  checked 14 4467621427269709 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_122:Covers book8_12 1 6 13 7:=
  checked 55 3687962761465637 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_123:Covers book8_12 1 3 13 7:=
  byIndex 5 ubook8_121 ubook8_122
private theorem ubook8_124:Covers book8_12 14 3 26 7:=
  checked 39 10672813933822814 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_125:Covers book8_12 1 3 26 7:=
  byTotal 13 ubook8_123 ubook8_124
private theorem ubook8_126:Covers book8_12 1 8 26 12:=
  checked 111 12840871821296416 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_127:Covers book8_12 1 3 26 12:=
  byIndex 7 ubook8_125 ubook8_126
private theorem ubook8_128:Covers book8_12 27 3 52 7:=
  checked 115 6558090629662969 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_129:Covers book8_12 27 8 52 12:=
  checked 178 14877771661573158 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1210:Covers book8_12 27 3 52 12:=
  byIndex 7 ubook8_128 ubook8_129
private theorem ubook8_1211:Covers book8_12 1 3 52 12:=
  byTotal 26 ubook8_127 ubook8_1210
private theorem ubook8_1212:Covers book8_12 1 13 52 21:=
  checked 177 47271876749940324 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1213:Covers book8_12 1 3 52 21:=
  byIndex 12 ubook8_1211 ubook8_1212
private theorem ubook8_1214:Covers book8_12 53 3 78 7:=
  checked 180 5984171050748213 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1215:Covers book8_12 53 8 78 12:=
  checked 208 18534748074328753 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1216:Covers book8_12 53 3 78 12:=
  byIndex 7 ubook8_1214 ubook8_1215
private theorem ubook8_1217:Covers book8_12 79 3 104 7:=
  checked 209 6729753494098389 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1218:Covers book8_12 79 8 104 12:=
  checked 225 22468957691261843 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1219:Covers book8_12 79 3 104 12:=
  byIndex 7 ubook8_1217 ubook8_1218
private theorem ubook8_1220:Covers book8_12 53 3 104 12:=
  byTotal 78 ubook8_1216 ubook8_1219
private theorem ubook8_1221:Covers book8_12 53 13 78 21:=
  checked 224 53260431386338767 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1222:Covers book8_12 79 13 91 21:=
  checked 235 58449437344898131 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1223:Covers book8_12 92 13 104 17:=
  checked 239 35854954298591090 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1224:Covers book8_12 92 18 104 21:=
  checked 246 63057380862115406 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1225:Covers book8_12 92 13 104 21:=
  byIndex 17 ubook8_1223 ubook8_1224
private theorem ubook8_1226:Covers book8_12 79 13 104 21:=
  byTotal 91 ubook8_1222 ubook8_1225
private theorem ubook8_1227:Covers book8_12 53 13 104 21:=
  byTotal 78 ubook8_1221 ubook8_1226
private theorem ubook8_1228:Covers book8_12 53 3 104 21:=
  byIndex 12 ubook8_1220 ubook8_1227
private theorem ubook8_1229:Covers book8_12 1 3 104 21:=
  byTotal 52 ubook8_1213 ubook8_1228
private theorem ubook8_1230:Covers book8_12 1 22 52 30:=
  checked 221 77476338912113804 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1231:Covers book8_12 1 31 52 39:=
  checked 239 110125769836333373 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1232:Covers book8_12 1 22 52 39:=
  byIndex 30 ubook8_1230 ubook8_1231
private theorem ubook8_1233:Covers book8_12 53 22 78 30:=
  checked 241 102087780417590135 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1234:Covers book8_12 79 22 91 26:=
  checked 247 76613755013224411 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1235:Covers book8_12 79 27 91 30:=
  checked 252 112081871972588949 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1236:Covers book8_12 79 22 91 30:=
  byIndex 26 ubook8_1234 ubook8_1235
private theorem ubook8_1237:Covers book8_12 92 22 104 26:=
  checked 250 85865646492959568 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1238:Covers book8_12 92 27 104 30:=
  dualCheck 271 116830068108973352 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1239:Covers book8_12 92 22 104 30:=
  byIndex 26 ubook8_1237 ubook8_1238
private theorem ubook8_1240:Covers book8_12 79 22 104 30:=
  byTotal 91 ubook8_1236 ubook8_1239
private theorem ubook8_1241:Covers book8_12 53 22 104 30:=
  byTotal 78 ubook8_1233 ubook8_1240
private theorem ubook8_1242:Covers book8_12 53 31 65 39:=
  checked 251 127239993500714491 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1243:Covers book8_12 66 31 78 39:=
  dualCheck 276 134619819854768679 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1244:Covers book8_12 53 31 78 39:=
  byTotal 65 ubook8_1242 ubook8_1243
private theorem ubook8_1245:Covers book8_12 79 31 91 35:=
  checked 254 140841655810743272 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1246:Covers book8_12 79 36 91 39:=
  dualCheck 276 155264944374650269 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1247:Covers book8_12 79 31 91 39:=
  byIndex 35 ubook8_1245 ubook8_1246
private theorem ubook8_1248:Covers book8_12 92 31 98 33:=
  checked 256 143669938903291733 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1249:Covers book8_12 99 31 104 32:=
  checked 257 129983815556736211 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1250:Covers book8_12 99 33 104 33:=
  checked 258 150591496241844472 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1251:Covers book8_12 99 31 104 33:=
  byIndex 32 ubook8_1249 ubook8_1250
private theorem ubook8_1252:Covers book8_12 92 31 104 33:=
  byTotal 98 ubook8_1248 ubook8_1251
private theorem ubook8_1253:Covers book8_12 92 34 104 35:=
  checked 258 156831693341219313 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1254:Covers book8_12 92 31 104 35:=
  byIndex 33 ubook8_1252 ubook8_1253
private theorem ubook8_1255:Covers book8_12 92 36 98 37:=
  checked 259 159838059981015542 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1256:Covers book8_12 92 38 98 39:=
  dualCheck 271 169994689588159595 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1257:Covers book8_12 92 36 98 39:=
  byIndex 37 ubook8_1255 ubook8_1256
private theorem ubook8_1258:Covers book8_12 99 36 104 37:=
  dualCheck 271 160298654465235106 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1259:Covers book8_12 99 38 101 38:=
  checked 260 173485803373830866 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1260:Covers book8_12 99 39 101 39:=
  dualCheck 271 174864243972839524 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1261:Covers book8_12 99 38 101 39:=
  byIndex 38 ubook8_1259 ubook8_1260
private theorem ubook8_1262:Covers book8_12 102 38 104 38:=
  dualCheck 271 169878290164889758 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1263:Covers book8_12 102 39 103 39:=
  dualCheck 271 178110613562626143 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1264:Covers book8_12 104 39 104 39:=
  dualCheck 271 179733798357519452 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1265:Covers book8_12 102 39 104 39:=
  byTotal 103 ubook8_1263 ubook8_1264
private theorem ubook8_1266:Covers book8_12 102 38 104 39:=
  byIndex 38 ubook8_1262 ubook8_1265
private theorem ubook8_1267:Covers book8_12 99 38 104 39:=
  byTotal 101 ubook8_1261 ubook8_1266
private theorem ubook8_1268:Covers book8_12 99 36 104 39:=
  byIndex 37 ubook8_1258 ubook8_1267
private theorem ubook8_1269:Covers book8_12 92 36 104 39:=
  byTotal 98 ubook8_1257 ubook8_1268
private theorem ubook8_1270:Covers book8_12 92 31 104 39:=
  byIndex 35 ubook8_1254 ubook8_1269
private theorem ubook8_1271:Covers book8_12 79 31 104 39:=
  byTotal 91 ubook8_1247 ubook8_1270
private theorem ubook8_1272:Covers book8_12 53 31 104 39:=
  byTotal 78 ubook8_1244 ubook8_1271
private theorem ubook8_1273:Covers book8_12 53 22 104 39:=
  byIndex 30 ubook8_1241 ubook8_1272
private theorem ubook8_1274:Covers book8_12 1 22 104 39:=
  byTotal 52 ubook8_1232 ubook8_1273
private theorem ubook8_1275:Covers book8_12 1 3 104 39:=
  byIndex 21 ubook8_1229 ubook8_1274
private theorem lbook8_121:LowCovers book8_12 1 2 104 20:=
  checkedLow 4001319435839116 rfl (by unfold Allows; decide)
private theorem lbook8_122:LowCovers book8_12 1 21 104 39:=
  checkedLow 14606069768716968 rfl (by unfold Allows; decide)
private theorem lbook8_123:LowCovers book8_12 1 2 104 39:=
  lowIndex 20 lbook8_121 lbook8_122
theorem book8_12_cert:Certified book8_12 ∧ LowCertified book8_12:=
  ⟨ubook8_1275,lbook8_123⟩

def book8_13:Plan:=pref 13 8 103 39 11 179638499286632169
private theorem ubook8_131:Covers book8_13 1 3 13 5:=
  checked 14 4467621427269709 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_132:Covers book8_13 1 6 13 7:=
  checked 63 3181790669148875 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_133:Covers book8_13 1 3 13 7:=
  byIndex 5 ubook8_131 ubook8_132
private theorem ubook8_134:Covers book8_13 14 3 26 7:=
  checked 48 8496241379041812 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_135:Covers book8_13 1 3 26 7:=
  byTotal 13 ubook8_133 ubook8_134
private theorem ubook8_136:Covers book8_13 1 8 26 12:=
  checked 117 12112433619548936 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_137:Covers book8_13 1 3 26 12:=
  byIndex 7 ubook8_135 ubook8_136
private theorem ubook8_138:Covers book8_13 27 3 52 7:=
  checked 121 6201474115811959 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_139:Covers book8_13 27 8 52 12:=
  checked 182 14496546890924968 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1310:Covers book8_13 27 3 52 12:=
  byIndex 7 ubook8_138 ubook8_139
private theorem ubook8_1311:Covers book8_13 1 3 52 12:=
  byTotal 26 ubook8_137 ubook8_1310
private theorem ubook8_1312:Covers book8_13 1 13 52 21:=
  checked 181 46028198596405508 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1313:Covers book8_13 1 3 52 21:=
  byIndex 12 ubook8_1311 ubook8_1312
private theorem ubook8_1314:Covers book8_13 53 3 78 7:=
  checked 184 5835915662027442 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1315:Covers book8_13 53 8 78 12:=
  checked 211 18218945584485567 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1316:Covers book8_13 53 3 78 12:=
  byIndex 7 ubook8_1314 ubook8_1315
private theorem ubook8_1317:Covers book8_13 79 3 103 7:=
  checked 212 6554940391539112 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1318:Covers book8_13 79 8 103 12:=
  checked 227 22014902098647069 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1319:Covers book8_13 79 3 103 12:=
  byIndex 7 ubook8_1317 ubook8_1318
private theorem ubook8_1320:Covers book8_13 53 3 103 12:=
  byTotal 78 ubook8_1316 ubook8_1319
private theorem ubook8_1321:Covers book8_13 53 13 78 21:=
  checked 227 52373532353068064 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1322:Covers book8_13 79 13 103 17:=
  checked 237 35833684789705171 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1323:Covers book8_13 79 18 103 21:=
  checked 244 62988246048531992 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1324:Covers book8_13 79 13 103 21:=
  byIndex 17 ubook8_1322 ubook8_1323
private theorem ubook8_1325:Covers book8_13 53 13 103 21:=
  byTotal 78 ubook8_1321 ubook8_1324
private theorem ubook8_1326:Covers book8_13 53 3 103 21:=
  byIndex 12 ubook8_1320 ubook8_1325
private theorem ubook8_1327:Covers book8_13 1 3 103 21:=
  byTotal 52 ubook8_1313 ubook8_1326
private theorem ubook8_1328:Covers book8_13 1 22 52 30:=
  checked 223 76458741648763915 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1329:Covers book8_13 1 31 52 39:=
  checked 241 108654625142772578 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1330:Covers book8_13 1 22 52 39:=
  byIndex 30 ubook8_1328 ubook8_1329
private theorem ubook8_1331:Covers book8_13 53 22 78 30:=
  checked 243 100887989059194849 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1332:Covers book8_13 79 22 103 26:=
  checked 249 85342497570502337 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1333:Covers book8_13 79 27 103 30:=
  dualCheck 276 113060851952554041 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1334:Covers book8_13 79 22 103 30:=
  byIndex 26 ubook8_1332 ubook8_1333
private theorem ubook8_1335:Covers book8_13 53 22 103 30:=
  byTotal 78 ubook8_1331 ubook8_1334
private theorem ubook8_1336:Covers book8_13 53 31 65 39:=
  checked 252 126227678849637496 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1337:Covers book8_13 66 31 78 39:=
  dualCheck 276 134187661520420414 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1338:Covers book8_13 53 31 78 39:=
  byTotal 65 ubook8_1336 ubook8_1337
private theorem ubook8_1339:Covers book8_13 79 31 91 35:=
  checked 256 139236425364028819 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1340:Covers book8_13 92 31 97 33:=
  checked 257 141334821080160667 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1341:Covers book8_13 98 31 103 32:=
  checked 258 127966410633352306 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1342:Covers book8_13 98 33 103 33:=
  checked 259 148241386485147070 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1343:Covers book8_13 98 31 103 33:=
  byIndex 32 ubook8_1341 ubook8_1342
private theorem ubook8_1344:Covers book8_13 92 31 103 33:=
  byTotal 97 ubook8_1340 ubook8_1343
private theorem ubook8_1345:Covers book8_13 92 34 103 35:=
  checked 259 154379952990282889 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1346:Covers book8_13 92 31 103 35:=
  byIndex 33 ubook8_1344 ubook8_1345
private theorem ubook8_1347:Covers book8_13 79 31 103 35:=
  byTotal 91 ubook8_1339 ubook8_1346
private theorem ubook8_1348:Covers book8_13 79 36 91 39:=
  dualCheck 276 154832786040302004 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1349:Covers book8_13 92 36 97 37:=
  checked 260 157229750198698403 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1350:Covers book8_13 92 38 97 39:=
  dualCheck 271 167939684967354690 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1351:Covers book8_13 92 36 97 39:=
  byIndex 37 ubook8_1349 ubook8_1350
private theorem ubook8_1352:Covers book8_13 98 36 103 37:=
  dualCheck 271 158480100719238689 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1353:Covers book8_13 98 38 100 39:=
  dualCheck 271 172809239352034619 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1354:Covers book8_13 101 38 103 38:=
  dualCheck 271 167943511092399416 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1355:Covers book8_13 101 39 103 39:=
  dualCheck 271 177678793736714547 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1356:Covers book8_13 101 38 103 39:=
  byIndex 38 ubook8_1354 ubook8_1355
private theorem ubook8_1357:Covers book8_13 98 38 103 39:=
  byTotal 100 ubook8_1353 ubook8_1356
private theorem ubook8_1358:Covers book8_13 98 36 103 39:=
  byIndex 37 ubook8_1352 ubook8_1357
private theorem ubook8_1359:Covers book8_13 92 36 103 39:=
  byTotal 97 ubook8_1351 ubook8_1358
private theorem ubook8_1360:Covers book8_13 79 36 103 39:=
  byTotal 91 ubook8_1348 ubook8_1359
private theorem ubook8_1361:Covers book8_13 79 31 103 39:=
  byIndex 35 ubook8_1347 ubook8_1360
private theorem ubook8_1362:Covers book8_13 53 31 103 39:=
  byTotal 78 ubook8_1338 ubook8_1361
private theorem ubook8_1363:Covers book8_13 53 22 103 39:=
  byIndex 30 ubook8_1335 ubook8_1362
private theorem ubook8_1364:Covers book8_13 1 22 103 39:=
  byTotal 52 ubook8_1330 ubook8_1363
private theorem ubook8_1365:Covers book8_13 1 3 103 39:=
  byIndex 21 ubook8_1327 ubook8_1364
private theorem lbook8_131:LowCovers book8_13 1 2 103 20:=
  checkedLow 3959000261321867 rfl (by unfold Allows; decide)
private theorem lbook8_132:LowCovers book8_13 1 21 103 39:=
  checkedLow 14434322936200593 rfl (by unfold Allows; decide)
private theorem lbook8_133:LowCovers book8_13 1 2 103 39:=
  lowIndex 20 lbook8_131 lbook8_132
theorem book8_13_cert:Certified book8_13 ∧ LowCertified book8_13:=
  ⟨ubook8_1365,lbook8_133⟩

def book8_14:Plan:=pref 14 8 100 39 11 173786705559339687
private theorem ubook8_141:Covers book8_14 1 3 13 5:=
  checked 14 4467621427269709 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_142:Covers book8_14 1 6 13 7:=
  checked 72 2752260388206260 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_143:Covers book8_14 1 3 13 7:=
  byIndex 5 ubook8_141 ubook8_142
private theorem ubook8_144:Covers book8_14 14 3 25 7:=
  checked 57 6775207038840532 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_145:Covers book8_14 1 3 25 7:=
  byTotal 13 ubook8_143 ubook8_144
private theorem ubook8_146:Covers book8_14 1 8 25 12:=
  checked 124 10938192636382526 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_147:Covers book8_14 1 3 25 12:=
  byIndex 7 ubook8_145 ubook8_146
private theorem ubook8_148:Covers book8_14 26 3 50 7:=
  checked 124 5804127415424262 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_149:Covers book8_14 26 8 50 12:=
  checked 185 13684841786856614 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1410:Covers book8_14 26 3 50 12:=
  byIndex 7 ubook8_148 ubook8_149
private theorem ubook8_1411:Covers book8_14 1 3 50 12:=
  byTotal 25 ubook8_147 ubook8_1410
private theorem ubook8_1412:Covers book8_14 1 13 50 21:=
  checked 185 43204902641792917 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1413:Covers book8_14 1 3 50 21:=
  byIndex 12 ubook8_1411 ubook8_1412
private theorem ubook8_1414:Covers book8_14 51 3 75 7:=
  checked 185 5575986421346446 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1415:Covers book8_14 51 8 75 12:=
  checked 212 17421938896424156 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1416:Covers book8_14 51 3 75 12:=
  byIndex 7 ubook8_1414 ubook8_1415
private theorem ubook8_1417:Covers book8_14 76 3 100 7:=
  checked 212 6362468395555374 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1418:Covers book8_14 76 8 100 12:=
  checked 228 21259716758117248 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1419:Covers book8_14 76 3 100 12:=
  byIndex 7 ubook8_1417 ubook8_1418
private theorem ubook8_1420:Covers book8_14 51 3 100 12:=
  byTotal 75 ubook8_1416 ubook8_1419
private theorem ubook8_1421:Covers book8_14 51 13 75 21:=
  checked 228 50105806907422973 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1422:Covers book8_14 76 13 100 17:=
  checked 238 34608919084271166 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1423:Covers book8_14 76 18 100 21:=
  checked 245 60840347687630340 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1424:Covers book8_14 76 13 100 21:=
  byIndex 17 ubook8_1422 ubook8_1423
private theorem ubook8_1425:Covers book8_14 51 13 100 21:=
  byTotal 75 ubook8_1421 ubook8_1424
private theorem ubook8_1426:Covers book8_14 51 3 100 21:=
  byIndex 12 ubook8_1420 ubook8_1425
private theorem ubook8_1427:Covers book8_14 1 3 100 21:=
  byTotal 50 ubook8_1413 ubook8_1426
private theorem ubook8_1428:Covers book8_14 1 22 50 30:=
  checked 225 72796741174866530 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1429:Covers book8_14 1 31 50 39:=
  checked 243 103507292823056770 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1430:Covers book8_14 1 22 50 39:=
  byIndex 30 ubook8_1428 ubook8_1429
private theorem ubook8_1431:Covers book8_14 51 22 75 30:=
  checked 244 96551303628938338 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1432:Covers book8_14 76 22 100 26:=
  checked 249 82821664349301263 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1433:Covers book8_14 76 27 100 30:=
  dualCheck 276 109694756730067865 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1434:Covers book8_14 76 22 100 30:=
  byIndex 26 ubook8_1432 ubook8_1433
private theorem ubook8_1435:Covers book8_14 51 22 100 30:=
  byTotal 75 ubook8_1431 ubook8_1434
private theorem ubook8_1436:Covers book8_14 51 31 75 39:=
  dualCheck 281 126285642959980278 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1437:Covers book8_14 76 31 88 35:=
  checked 256 134595242278229447 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1438:Covers book8_14 89 31 94 33:=
  checked 258 136277387357814645 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1439:Covers book8_14 95 31 100 32:=
  checked 259 123610085794619765 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1440:Covers book8_14 95 33 100 33:=
  checked 260 143193977439923557 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1441:Covers book8_14 95 31 100 33:=
  byIndex 32 ubook8_1439 ubook8_1440
private theorem ubook8_1442:Covers book8_14 89 31 100 33:=
  byTotal 94 ubook8_1438 ubook8_1441
private theorem ubook8_1443:Covers book8_14 89 34 100 35:=
  checked 259 149797709292683678 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1444:Covers book8_14 89 31 100 35:=
  byIndex 33 ubook8_1442 ubook8_1443
private theorem ubook8_1445:Covers book8_14 76 31 100 35:=
  byTotal 88 ubook8_1437 ubook8_1444
private theorem ubook8_1446:Covers book8_14 76 36 88 39:=
  dualCheck 276 149636368201365680 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1447:Covers book8_14 89 36 94 37:=
  checked 260 152286992061899415 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1448:Covers book8_14 89 38 94 39:=
  dualCheck 271 162638310756763166 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1449:Covers book8_14 89 36 94 39:=
  byIndex 37 ubook8_1447 ubook8_1448
private theorem ubook8_1450:Covers book8_14 95 36 100 37:=
  dualCheck 271 153756866930816402 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1451:Covers book8_14 95 38 97 39:=
  dualCheck 271 167507865141443095 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1452:Covers book8_14 98 38 100 38:=
  dualCheck 271 162935579695468336 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1453:Covers book8_14 98 39 100 39:=
  dualCheck 271 172377419526123023 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1454:Covers book8_14 98 38 100 39:=
  byIndex 38 ubook8_1452 ubook8_1453
private theorem ubook8_1455:Covers book8_14 95 38 100 39:=
  byTotal 97 ubook8_1451 ubook8_1454
private theorem ubook8_1456:Covers book8_14 95 36 100 39:=
  byIndex 37 ubook8_1450 ubook8_1455
private theorem ubook8_1457:Covers book8_14 89 36 100 39:=
  byTotal 94 ubook8_1449 ubook8_1456
private theorem ubook8_1458:Covers book8_14 76 36 100 39:=
  byTotal 88 ubook8_1446 ubook8_1457
private theorem ubook8_1459:Covers book8_14 76 31 100 39:=
  byIndex 35 ubook8_1445 ubook8_1458
private theorem ubook8_1460:Covers book8_14 51 31 100 39:=
  byTotal 75 ubook8_1436 ubook8_1459
private theorem ubook8_1461:Covers book8_14 51 22 100 39:=
  byIndex 30 ubook8_1435 ubook8_1460
private theorem ubook8_1462:Covers book8_14 1 22 100 39:=
  byTotal 50 ubook8_1430 ubook8_1461
private theorem ubook8_1463:Covers book8_14 1 3 100 39:=
  byIndex 21 ubook8_1427 ubook8_1462
private theorem lbook8_141:LowCovers book8_14 1 2 100 20:=
  checkedLow 3832042737770120 rfl (by unfold Allows; decide)
private theorem lbook8_142:LowCovers book8_14 1 21 100 39:=
  checkedLow 13919082438651468 rfl (by unfold Allows; decide)
private theorem lbook8_143:LowCovers book8_14 1 2 100 39:=
  lowIndex 20 lbook8_141 lbook8_142
theorem book8_14_cert:Certified book8_14 ∧ LowCertified book8_14:=
  ⟨ubook8_1463,lbook8_143⟩

def book8_15:Plan:=pref 15 8 93 39 11 161946966529755753
private theorem ubook8_151:Covers book8_15 1 3 12 5:=
  checked 14 4114430030952829 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_152:Covers book8_15 1 6 12 7:=
  checked 81 2237470790645346 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_153:Covers book8_15 1 3 12 7:=
  byIndex 5 ubook8_151 ubook8_152
private theorem ubook8_154:Covers book8_15 13 3 24 7:=
  checked 59 6265042683227496 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_155:Covers book8_15 1 3 24 7:=
  byTotal 12 ubook8_153 ubook8_154
private theorem ubook8_156:Covers book8_15 1 8 24 12:=
  checked 131 9894050253381217 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_157:Covers book8_15 1 3 24 12:=
  byIndex 7 ubook8_155 ubook8_156
private theorem ubook8_158:Covers book8_15 25 3 47 7:=
  checked 127 5314089830675215 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_159:Covers book8_15 25 8 47 12:=
  checked 188 12639417953973307 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1510:Covers book8_15 25 3 47 12:=
  byIndex 7 ubook8_158 ubook8_159
private theorem ubook8_1511:Covers book8_15 1 3 47 12:=
  byTotal 24 ubook8_157 ubook8_1510
private theorem ubook8_1512:Covers book8_15 1 13 47 21:=
  checked 189 39711837510804698 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1513:Covers book8_15 1 3 47 21:=
  byIndex 12 ubook8_1511 ubook8_1512
private theorem ubook8_1514:Covers book8_15 48 3 70 7:=
  checked 184 5235296320249278 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1515:Covers book8_15 48 8 70 12:=
  checked 213 16179744132307166 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1516:Covers book8_15 48 3 70 12:=
  byIndex 7 ubook8_1514 ubook8_1515
private theorem ubook8_1517:Covers book8_15 71 3 93 7:=
  checked 211 5948379964813419 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1518:Covers book8_15 71 8 93 12:=
  checked 228 19778070207690983 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1519:Covers book8_15 71 3 93 12:=
  byIndex 7 ubook8_1517 ubook8_1518
private theorem ubook8_1520:Covers book8_15 48 3 93 12:=
  byTotal 70 ubook8_1516 ubook8_1519
private theorem ubook8_1521:Covers book8_15 48 13 70 21:=
  checked 229 46583545866738492 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1522:Covers book8_15 71 13 93 17:=
  checked 238 32203178882138798 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1523:Covers book8_15 71 18 93 21:=
  checked 246 56364024213956357 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1524:Covers book8_15 71 13 93 21:=
  byIndex 17 ubook8_1522 ubook8_1523
private theorem ubook8_1525:Covers book8_15 48 13 93 21:=
  byTotal 70 ubook8_1521 ubook8_1524
private theorem ubook8_1526:Covers book8_15 48 3 93 21:=
  byIndex 12 ubook8_1520 ubook8_1525
private theorem ubook8_1527:Covers book8_15 1 3 93 21:=
  byTotal 47 ubook8_1513 ubook8_1526
private theorem ubook8_1528:Covers book8_15 1 22 47 30:=
  checked 228 67545370118326093 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1529:Covers book8_15 1 31 47 39:=
  checked 244 97075670210992452 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1530:Covers book8_15 1 22 47 39:=
  byIndex 30 ubook8_1528 ubook8_1529
private theorem ubook8_1531:Covers book8_15 48 22 70 30:=
  checked 245 89846470050706008 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1532:Covers book8_15 71 22 93 26:=
  checked 250 76749059755024264 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1533:Covers book8_15 71 27 93 30:=
  dualCheck 276 102149302806918854 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1534:Covers book8_15 71 22 93 30:=
  byIndex 26 ubook8_1532 ubook8_1533
private theorem ubook8_1535:Covers book8_15 48 22 93 30:=
  byTotal 70 ubook8_1531 ubook8_1534
private theorem ubook8_1536:Covers book8_15 48 31 70 39:=
  dualCheck 281 118081904610239472 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1537:Covers book8_15 71 31 82 35:=
  checked 257 125065907630011108 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1538:Covers book8_15 83 31 88 33:=
  checked 258 127750380962269143 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1539:Covers book8_15 89 31 93 32:=
  checked 259 115123971987924349 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1540:Covers book8_15 89 33 93 33:=
  checked 260 133384258598057990 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1541:Covers book8_15 89 31 93 33:=
  byIndex 32 ubook8_1539 ubook8_1540
private theorem ubook8_1542:Covers book8_15 83 31 93 33:=
  byTotal 88 ubook8_1538 ubook8_1541
private theorem ubook8_1543:Covers book8_15 83 34 93 35:=
  checked 260 138909849989978453 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1544:Covers book8_15 83 31 93 35:=
  byIndex 33 ubook8_1542 ubook8_1543
private theorem ubook8_1545:Covers book8_15 71 31 93 35:=
  byTotal 82 ubook8_1537 ubook8_1544
private theorem ubook8_1546:Covers book8_15 71 36 82 39:=
  dualCheck 276 139675690857841298 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1547:Covers book8_15 83 36 88 37:=
  checked 261 142124385622038277 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1548:Covers book8_15 83 38 88 39:=
  dualCheck 271 152467382161491713 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1549:Covers book8_15 83 36 88 39:=
  byIndex 37 ubook8_1547 ubook8_1548
private theorem ubook8_1550:Covers book8_15 89 36 93 37:=
  dualCheck 271 143224273057542373 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1551:Covers book8_15 89 38 91 38:=
  checked 262 154750533594969289 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1552:Covers book8_15 89 39 91 39:=
  dualCheck 271 157336936546171642 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1553:Covers book8_15 89 38 91 39:=
  byIndex 38 ubook8_1551 ubook8_1552
private theorem ubook8_1554:Covers book8_15 92 38 93 38:=
  checked 263 157243611438577256 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1555:Covers book8_15 92 39 93 39:=
  dualCheck 271 160583306135958261 Duo.p3 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1556:Covers book8_15 92 38 93 39:=
  byIndex 38 ubook8_1554 ubook8_1555
private theorem ubook8_1557:Covers book8_15 89 38 93 39:=
  byTotal 91 ubook8_1553 ubook8_1556
private theorem ubook8_1558:Covers book8_15 89 36 93 39:=
  byIndex 37 ubook8_1550 ubook8_1557
private theorem ubook8_1559:Covers book8_15 83 36 93 39:=
  byTotal 88 ubook8_1549 ubook8_1558
private theorem ubook8_1560:Covers book8_15 71 36 93 39:=
  byTotal 82 ubook8_1546 ubook8_1559
private theorem ubook8_1561:Covers book8_15 71 31 93 39:=
  byIndex 35 ubook8_1545 ubook8_1560
private theorem ubook8_1562:Covers book8_15 48 31 93 39:=
  byTotal 70 ubook8_1536 ubook8_1561
private theorem ubook8_1563:Covers book8_15 48 22 93 39:=
  byIndex 30 ubook8_1535 ubook8_1562
private theorem ubook8_1564:Covers book8_15 1 22 93 39:=
  byTotal 47 ubook8_1530 ubook8_1563
private theorem ubook8_1565:Covers book8_15 1 3 93 39:=
  byIndex 21 ubook8_1527 ubook8_1564
private theorem lbook8_151:LowCovers book8_15 1 2 93 20:=
  checkedLow 3535808516149377 rfl (by unfold Allows; decide)
private theorem lbook8_152:LowCovers book8_15 1 21 93 39:=
  checkedLow 12716854611036843 rfl (by unfold Allows; decide)
private theorem lbook8_153:LowCovers book8_15 1 2 93 39:=
  lowIndex 20 lbook8_151 lbook8_152
theorem book8_15_cert:Certified book8_15 ∧ LowCertified book8_15:=
  ⟨ubook8_1565,lbook8_153⟩

def book8_18:Plan:=pref 18 8 75 39 11 131040086139157550
private theorem ubook8_181:Covers book8_18 1 3 10 5:=
  checked 14 3408047238319069 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_182:Covers book8_18 1 6 10 7:=
  checked 107 1377145905879319 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_183:Covers book8_18 1 3 10 7:=
  byIndex 5 ubook8_181 ubook8_182
private theorem ubook8_184:Covers book8_18 11 3 19 7:=
  checked 73 3938916050729363 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_185:Covers book8_18 1 3 19 7:=
  byTotal 10 ubook8_183 ubook8_184
private theorem ubook8_186:Covers book8_18 1 8 19 12:=
  checked 150 6793975183965205 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_187:Covers book8_18 1 3 19 12:=
  byIndex 7 ubook8_185 ubook8_186
private theorem ubook8_188:Covers book8_18 20 3 38 7:=
  checked 127 4294534231469953 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_189:Covers book8_18 20 8 38 12:=
  checked 193 9940975331402621 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1810:Covers book8_18 20 3 38 12:=
  byIndex 7 ubook8_188 ubook8_189
private theorem ubook8_1811:Covers book8_18 1 3 38 12:=
  byTotal 19 ubook8_187 ubook8_1810
private theorem ubook8_1812:Covers book8_18 1 13 38 21:=
  checked 201 30128016873668250 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1813:Covers book8_18 1 3 38 21:=
  byIndex 12 ubook8_1811 ubook8_1812
private theorem ubook8_1814:Covers book8_18 39 3 57 7:=
  checked 183 4286091495112593 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1815:Covers book8_18 39 8 57 12:=
  checked 215 13046891087328508 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1816:Covers book8_18 39 3 57 12:=
  byIndex 7 ubook8_1814 ubook8_1815
private theorem ubook8_1817:Covers book8_18 58 3 75 7:=
  checked 209 4846529549116550 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1818:Covers book8_18 58 8 75 12:=
  checked 229 15880799174702589 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1819:Covers book8_18 58 3 75 12:=
  byIndex 7 ubook8_1817 ubook8_1818
private theorem ubook8_1820:Covers book8_18 39 3 75 12:=
  byTotal 57 ubook8_1816 ubook8_1819
private theorem ubook8_1821:Covers book8_18 39 13 57 21:=
  checked 232 37478995367184730 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1822:Covers book8_18 58 13 75 17:=
  checked 240 25749782605543510 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1823:Covers book8_18 58 18 75 21:=
  checked 248 45130688418473221 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1824:Covers book8_18 58 13 75 21:=
  byIndex 17 ubook8_1822 ubook8_1823
private theorem ubook8_1825:Covers book8_18 39 13 75 21:=
  byTotal 57 ubook8_1821 ubook8_1824
private theorem ubook8_1826:Covers book8_18 39 3 75 21:=
  byIndex 12 ubook8_1820 ubook8_1825
private theorem ubook8_1827:Covers book8_18 1 3 75 21:=
  byTotal 38 ubook8_1813 ubook8_1826
private theorem ubook8_1828:Covers book8_18 1 22 38 30:=
  checked 235 53173855795366393 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1829:Covers book8_18 1 31 38 39:=
  checked 250 78637202346872107 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1830:Covers book8_18 1 22 38 39:=
  byIndex 30 ubook8_1828 ubook8_1829
private theorem ubook8_1831:Covers book8_18 39 22 57 30:=
  checked 248 72468364661723806 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1832:Covers book8_18 58 22 75 26:=
  checked 252 61495203593246926 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1833:Covers book8_18 58 27 75 30:=
  checked 256 90376782782347576 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1834:Covers book8_18 58 22 75 30:=
  byIndex 26 ubook8_1832 ubook8_1833
private theorem ubook8_1835:Covers book8_18 39 22 75 30:=
  byTotal 57 ubook8_1831 ubook8_1834
private theorem ubook8_1836:Covers book8_18 39 31 57 39:=
  byIndex 35 (checked 257 88291898822415330 rfl (by decide) (by unfold Allows; decide)) (checked 260 105939294424440828 rfl (by decide) (by unfold Allows; decide))
private theorem ubook8_1837:Covers book8_18 58 31 66 35:=
  checked 259 100255561251600456 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1838:Covers book8_18 67 31 75 33:=
  dualCheck 276 100617697090822976 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1839:Covers book8_18 67 34 75 35:=
  checked 262 111493459623386361 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1840:Covers book8_18 67 31 75 35:=
  byIndex 33 ubook8_1838 ubook8_1839
private theorem ubook8_1841:Covers book8_18 58 31 75 35:=
  byTotal 66 ubook8_1837 ubook8_1840
private theorem ubook8_1842:Covers book8_18 58 36 66 39:=
  checked 262 120190245689273651 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1843:Covers book8_18 67 36 75 37:=
  checked 263 120190643086211989 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1844:Covers book8_18 67 38 71 39:=
  dualCheck 276 120910264337973621 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1845:Covers book8_18 72 38 75 38:=
  checked 264 126814908671480013 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1846:Covers book8_18 72 39 75 39:=
  dualCheck 276 127262610344091033 Duo.p5 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1847:Covers book8_18 72 38 75 39:=
  byIndex 38 ubook8_1845 ubook8_1846
private theorem ubook8_1848:Covers book8_18 67 38 75 39:=
  byTotal 71 ubook8_1844 ubook8_1847
private theorem ubook8_1849:Covers book8_18 67 36 75 39:=
  byIndex 37 ubook8_1843 ubook8_1848
private theorem ubook8_1850:Covers book8_18 58 36 75 39:=
  byTotal 66 ubook8_1842 ubook8_1849
private theorem ubook8_1851:Covers book8_18 58 31 75 39:=
  byIndex 35 ubook8_1841 ubook8_1850
private theorem ubook8_1852:Covers book8_18 39 31 75 39:=
  byTotal 57 ubook8_1836 ubook8_1851
private theorem ubook8_1853:Covers book8_18 39 22 75 39:=
  byIndex 30 ubook8_1835 ubook8_1852
private theorem ubook8_1854:Covers book8_18 1 22 75 39:=
  byTotal 38 ubook8_1830 ubook8_1853
private theorem ubook8_1855:Covers book8_18 1 3 75 39:=
  byIndex 21 ubook8_1827 ubook8_1854
private theorem lbook8_181:LowCovers book8_18 1 2 75 20:=
  checkedLow 2774063374838895 rfl (by unfold Allows; decide)
private theorem lbook8_182:LowCovers book8_18 1 21 75 39:=
  checkedLow 9625411625742093 rfl (by unfold Allows; decide)
private theorem lbook8_183:LowCovers book8_18 1 2 75 39:=
  lowIndex 20 lbook8_181 lbook8_182
theorem book8_18_cert:Certified book8_18 ∧ LowCertified book8_18:=
  ⟨ubook8_1855,lbook8_183⟩

def book8_24:Plan:=pref 24 8 50 39 12 87495545874122609
private theorem ubook8_241:Covers book8_24 1 3 25 7:=
  byTotal 13 (checked 42 4929591211287177 rfl (by decide) (by unfold Allows; decide)) (checked 151 2325698968671942 rfl (by decide) (by unfold Allows; decide))
private theorem ubook8_242:Covers book8_24 1 8 25 12:=
  checked 190 6672939830383445 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_243:Covers book8_24 1 3 25 12:=
  byIndex 7 ubook8_241 ubook8_242
private theorem ubook8_244:Covers book8_24 26 3 50 7:=
  checked 190 3592162298127152 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_245:Covers book8_24 26 8 50 12:=
  checked 226 10744783655849552 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_246:Covers book8_24 26 3 50 12:=
  byIndex 7 ubook8_244 ubook8_245
private theorem ubook8_247:Covers book8_24 1 3 50 12:=
  byTotal 25 ubook8_243 ubook8_246
private theorem ubook8_248:Covers book8_24 1 13 25 21:=
  checked 226 17428030802501332 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_249:Covers book8_24 26 13 50 21:=
  byIndex 17 (checked 242 16993450254819166 rfl (by decide) (by unfold Allows; decide)) (checked 251 29692043368472922 rfl (by decide) (by unfold Allows; decide))
private theorem ubook8_2410:Covers book8_24 1 13 50 21:=
  byTotal 25 ubook8_248 ubook8_249
private theorem ubook8_2411:Covers book8_24 1 3 50 21:=
  byIndex 12 ubook8_247 ubook8_2410
private theorem ubook8_2412:Covers book8_24 1 22 25 30:=
  checked 250 39318507440152185 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2413:Covers book8_24 26 22 50 26:=
  checked 256 40295154008218243 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2414:Covers book8_24 26 27 50 30:=
  checked 261 59025884121034437 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2415:Covers book8_24 26 22 50 30:=
  byIndex 26 ubook8_2413 ubook8_2414
private theorem ubook8_2416:Covers book8_24 1 22 50 30:=
  byTotal 25 ubook8_2412 ubook8_2415
private theorem ubook8_2417:Covers book8_24 1 31 25 39:=
  checked 260 65604641241336237 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2418:Covers book8_24 26 31 38 35:=
  checked 263 57485220682555407 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2419:Covers book8_24 39 31 50 33:=
  byTotal 44 (checked 265 62628285237135597 rfl (by decide) (by unfold Allows; decide)) (dualCheck 281 65694130502887184 Duo.p7 rfl (by decide) (by unfold Allows; decide))
private theorem ubook8_2420:Covers book8_24 39 34 50 35:=
  checked 266 73184775212256411 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2421:Covers book8_24 39 31 50 35:=
  byIndex 33 ubook8_2419 ubook8_2420
private theorem ubook8_2422:Covers book8_24 26 31 50 35:=
  byTotal 38 ubook8_2418 ubook8_2421
private theorem ubook8_2423:Covers book8_24 26 36 38 39:=
  checked 266 70598705435403770 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2424:Covers book8_24 39 36 44 39:=
  checked 267 78689632965697611 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2425:Covers book8_24 45 36 47 37:=
  checked 268 80251859610397162 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2426:Covers book8_24 48 36 50 36:=
  dualCheck 281 78698359703572439 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2427:Covers book8_24 48 37 50 37:=
  dualCheck 281 80199577142074738 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2428:Covers book8_24 48 36 50 37:=
  byIndex 36 ubook8_2426 ubook8_2427
private theorem ubook8_2429:Covers book8_24 45 36 50 37:=
  byTotal 47 ubook8_2425 ubook8_2428
private theorem ubook8_2430:Covers book8_24 45 38 50 39:=
  dualCheck 281 83202012019079336 Duo.p7 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2431:Covers book8_24 45 36 50 39:=
  byIndex 37 ubook8_2429 ubook8_2430
private theorem ubook8_2432:Covers book8_24 39 36 50 39:=
  byTotal 44 ubook8_2424 ubook8_2431
private theorem ubook8_2433:Covers book8_24 26 36 50 39:=
  byTotal 38 ubook8_2423 ubook8_2432
private theorem ubook8_2434:Covers book8_24 26 31 50 39:=
  byIndex 35 ubook8_2422 ubook8_2433
private theorem ubook8_2435:Covers book8_24 1 31 50 39:=
  byTotal 25 ubook8_2417 ubook8_2434
private theorem ubook8_2436:Covers book8_24 1 22 50 39:=
  byIndex 30 ubook8_2416 ubook8_2435
private theorem ubook8_2437:Covers book8_24 1 3 50 39:=
  byIndex 21 ubook8_2411 ubook8_2436
private theorem lbook8_241:LowCovers book8_24 1 2 50 20:=
  checkedLow 1716084011907670 rfl (by unfold Allows; decide)
private theorem lbook8_242:LowCovers book8_24 1 21 50 39:=
  checkedLow 5331740812832718 rfl (by unfold Allows; decide)
private theorem lbook8_243:LowCovers book8_24 1 2 50 39:=
  lowIndex 20 lbook8_241 lbook8_242
theorem book8_24_cert:Certified book8_24 ∧ LowCertified book8_24:=
  ⟨ubook8_2437,lbook8_243⟩


end
end Koala6979.Proof08
