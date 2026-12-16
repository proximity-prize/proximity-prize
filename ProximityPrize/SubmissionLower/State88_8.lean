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
  checked 87 2246968120724941 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_123:Covers book8_12 1 3 13 7:=
  byIndex 5 ubook8_121 ubook8_122
private theorem ubook8_124:Covers book8_12 14 3 26 7:=
  checked 73 5390950182366310 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_125:Covers book8_12 1 3 26 7:=
  byTotal 13 ubook8_123 ubook8_124
private theorem ubook8_126:Covers book8_12 1 8 26 12:=
  checked 136 10289235888247760 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_127:Covers book8_12 1 3 26 12:=
  byIndex 7 ubook8_125 ubook8_126
private theorem ubook8_128:Covers book8_12 27 3 52 7:=
  checked 140 5285530666309980 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_129:Covers book8_12 27 8 52 12:=
  checked 196 13347311351413665 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1210:Covers book8_12 27 3 52 12:=
  byIndex 7 ubook8_128 ubook8_129
private theorem ubook8_1211:Covers book8_12 1 3 52 12:=
  byTotal 26 ubook8_127 ubook8_1210
private theorem ubook8_1212:Covers book8_12 1 13 52 21:=
  checked 194 42653672329299910 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1213:Covers book8_12 1 3 52 21:=
  byIndex 12 ubook8_1211 ubook8_1212
private theorem ubook8_1214:Covers book8_12 53 3 78 7:=
  checked 197 5404625667242451 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1215:Covers book8_12 53 8 78 12:=
  checked 222 17199994243861055 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1216:Covers book8_12 53 3 78 12:=
  byIndex 7 ubook8_1214 ubook8_1215
private theorem ubook8_1217:Covers book8_12 79 3 104 7:=
  checked 223 6245364813203034 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1218:Covers book8_12 79 8 104 12:=
  checked 237 21155258055665838 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1219:Covers book8_12 79 3 104 12:=
  byIndex 7 ubook8_1217 ubook8_1218
private theorem ubook8_1220:Covers book8_12 53 3 104 12:=
  byTotal 78 ubook8_1216 ubook8_1219
private theorem ubook8_1221:Covers book8_12 53 13 78 21:=
  checked 236 50152628296157581 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1222:Covers book8_12 79 13 91 21:=
  checked 246 55427316339713498 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1223:Covers book8_12 92 13 104 17:=
  checked 250 34020670351426906 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1224:Covers book8_12 92 18 104 21:=
  checked 255 60464553972461395 rfl (by decide) (by unfold Allows; decide)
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
  checked 233 72951903677719441 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1231:Covers book8_12 1 31 52 39:=
  checked 249 105087931395477510 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1232:Covers book8_12 1 22 52 39:=
  byIndex 30 ubook8_1230 ubook8_1231
private theorem ubook8_1233:Covers book8_12 53 22 78 30:=
  checked 251 97396367793742424 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1234:Covers book8_12 79 22 91 26:=
  checked 256 73482717316231926 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1235:Covers book8_12 79 27 91 30:=
  checked 260 108070972449363254 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1236:Covers book8_12 79 22 91 30:=
  byIndex 26 ubook8_1234 ubook8_1235
private theorem ubook8_1237:Covers book8_12 92 22 104 26:=
  checked 258 82760939666748770 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1238:Covers book8_12 92 27 104 30:=
  checked 262 121559676641156942 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1239:Covers book8_12 92 22 104 30:=
  byIndex 26 ubook8_1237 ubook8_1238
private theorem ubook8_1240:Covers book8_12 79 22 104 30:=
  byTotal 91 ubook8_1236 ubook8_1239
private theorem ubook8_1241:Covers book8_12 53 22 104 30:=
  byTotal 78 ubook8_1233 ubook8_1240
private theorem ubook8_1242:Covers book8_12 53 31 65 39:=
  checked 259 122712955356086000 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1243:Covers book8_12 66 31 78 39:=
  checked 261 143692417269373160 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1244:Covers book8_12 53 31 78 39:=
  byTotal 65 ubook8_1242 ubook8_1243
private theorem ubook8_1245:Covers book8_12 79 31 91 35:=
  checked 263 135239213195720083 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1246:Covers book8_12 79 36 91 39:=
  checked 265 162843264728016132 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1247:Covers book8_12 79 31 91 39:=
  byIndex 35 ubook8_1245 ubook8_1246
private theorem ubook8_1248:Covers book8_12 92 31 98 33:=
  checked 264 138596653178253319 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1249:Covers book8_12 99 31 104 32:=
  checked 265 125400541160277863 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1250:Covers book8_12 99 33 104 33:=
  checked 266 145303631223926515 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1251:Covers book8_12 99 31 104 33:=
  byIndex 32 ubook8_1249 ubook8_1250
private theorem ubook8_1252:Covers book8_12 92 31 104 33:=
  byTotal 98 ubook8_1248 ubook8_1251
private theorem ubook8_1253:Covers book8_12 92 34 104 35:=
  checked 266 151326128382174437 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1254:Covers book8_12 92 31 104 35:=
  byIndex 33 ubook8_1252 ubook8_1253
private theorem ubook8_1255:Covers book8_12 92 36 98 37:=
  checked 266 154932211901975401 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1256:Covers book8_12 92 38 98 39:=
  checked 267 172984178136804093 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1257:Covers book8_12 92 36 98 39:=
  byIndex 37 ubook8_1255 ubook8_1256
private theorem ubook8_1258:Covers book8_12 99 36 104 37:=
  checked 267 163122428404869651 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1259:Covers book8_12 99 38 101 38:=
  checked 268 167441882135920957 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1260:Covers book8_12 99 39 101 39:=
  checked 268 177162807666447908 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1261:Covers book8_12 99 38 101 39:=
  byIndex 38 ubook8_1259 ubook8_1260
private theorem ubook8_1262:Covers book8_12 102 38 104 38:=
  checked 268 172113226960701293 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1263:Covers book8_12 102 39 103 39:=
  checked 268 180452570145719697 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1264:Covers book8_12 104 39 104 39:=
  checked 269 181304158969230286 rfl (by decide) (by unfold Allows; decide)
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
  checked 95 2041382923095978 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_133:Covers book8_13 1 3 13 7:=
  byIndex 5 ubook8_131 ubook8_132
private theorem ubook8_134:Covers book8_13 14 3 26 7:=
  checked 82 4751900462981880 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_135:Covers book8_13 1 3 26 7:=
  byTotal 13 ubook8_133 ubook8_134
private theorem ubook8_136:Covers book8_13 1 8 26 12:=
  checked 143 9723825110197278 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_137:Covers book8_13 1 3 26 12:=
  byIndex 7 ubook8_135 ubook8_136
private theorem ubook8_138:Covers book8_13 27 3 52 7:=
  checked 146 5044263361336806 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_139:Covers book8_13 27 8 52 12:=
  checked 200 13030580845428334 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1310:Covers book8_13 27 3 52 12:=
  byIndex 7 ubook8_138 ubook8_139
private theorem ubook8_1311:Covers book8_13 1 3 52 12:=
  byTotal 26 ubook8_137 ubook8_1310
private theorem ubook8_1312:Covers book8_13 1 13 52 21:=
  checked 198 41605931559939701 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1313:Covers book8_13 1 3 52 21:=
  byIndex 12 ubook8_1311 ubook8_1312
private theorem ubook8_1314:Covers book8_13 53 3 78 7:=
  checked 201 5280615504923748 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1315:Covers book8_13 53 8 78 12:=
  checked 225 16921168655082341 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1316:Covers book8_13 53 3 78 12:=
  byIndex 7 ubook8_1314 ubook8_1315
private theorem ubook8_1317:Covers book8_13 79 3 103 7:=
  checked 226 6088443337794312 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1318:Covers book8_13 79 8 103 12:=
  checked 239 20736207430515531 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1319:Covers book8_13 79 3 103 12:=
  byIndex 7 ubook8_1317 ubook8_1318
private theorem ubook8_1320:Covers book8_13 53 3 103 12:=
  byTotal 78 ubook8_1316 ubook8_1319
private theorem ubook8_1321:Covers book8_13 53 13 78 21:=
  checked 239 49346121756367237 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1322:Covers book8_13 79 13 103 17:=
  checked 248 33986339925771722 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1323:Covers book8_13 79 18 103 21:=
  checked 254 60099102849368904 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1324:Covers book8_13 79 13 103 21:=
  byIndex 17 ubook8_1322 ubook8_1323
private theorem ubook8_1325:Covers book8_13 53 13 103 21:=
  byTotal 78 ubook8_1321 ubook8_1324
private theorem ubook8_1326:Covers book8_13 53 3 103 21:=
  byIndex 12 ubook8_1320 ubook8_1325
private theorem ubook8_1327:Covers book8_13 1 3 103 21:=
  byTotal 52 ubook8_1313 ubook8_1326
private theorem ubook8_1328:Covers book8_13 1 22 52 30:=
  checked 235 72013463531990285 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1329:Covers book8_13 1 31 52 39:=
  checked 251 103698927857835629 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1330:Covers book8_13 1 22 52 39:=
  byIndex 30 ubook8_1328 ubook8_1329
private theorem ubook8_1331:Covers book8_13 53 22 78 30:=
  checked 253 96272415846837815 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1332:Covers book8_13 79 22 103 26:=
  checked 258 81868000210507842 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1333:Covers book8_13 79 27 103 30:=
  checked 262 120216876680771772 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1334:Covers book8_13 79 22 103 30:=
  byIndex 26 ubook8_1332 ubook8_1333
private theorem ubook8_1335:Covers book8_13 53 22 103 30:=
  byTotal 78 ubook8_1331 ubook8_1334
private theorem ubook8_1336:Covers book8_13 53 31 65 39:=
  checked 261 121194185063585262 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1337:Covers book8_13 66 31 78 39:=
  checked 262 142623517444869359 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1338:Covers book8_13 53 31 78 39:=
  byTotal 65 ubook8_1336 ubook8_1337
private theorem ubook8_1339:Covers book8_13 79 31 91 35:=
  checked 264 134314354485622675 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1340:Covers book8_13 92 31 97 33:=
  checked 265 136349486245611942 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1341:Covers book8_13 98 31 103 32:=
  checked 266 123460349600579351 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1342:Covers book8_13 98 33 103 33:=
  checked 267 143042110997092581 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1343:Covers book8_13 98 31 103 33:=
  byIndex 32 ubook8_1341 ubook8_1342
private theorem ubook8_1344:Covers book8_13 92 31 103 33:=
  byTotal 97 ubook8_1340 ubook8_1343
private theorem ubook8_1345:Covers book8_13 92 34 103 35:=
  checked 267 148966580046665401 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1346:Covers book8_13 92 31 103 35:=
  byIndex 33 ubook8_1344 ubook8_1345
private theorem ubook8_1347:Covers book8_13 79 31 103 35:=
  byTotal 91 ubook8_1339 ubook8_1346
private theorem ubook8_1348:Covers book8_13 79 36 91 39:=
  checked 266 161697088796858724 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1349:Covers book8_13 92 36 97 37:=
  checked 268 151740110197894202 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1350:Covers book8_13 92 38 97 39:=
  checked 268 170151672118528305 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1351:Covers book8_13 92 36 97 39:=
  byIndex 37 ubook8_1349 ubook8_1350
private theorem ubook8_1352:Covers book8_13 98 36 103 37:=
  checked 268 160570627286733621 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1353:Covers book8_13 98 38 100 39:=
  checked 269 174322076325097348 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1354:Covers book8_13 101 38 103 38:=
  checked 269 169414693377151302 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1355:Covers book8_13 101 39 103 39:=
  checked 269 179234877663729381 rfl (by decide) (by unfold Allows; decide)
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
  checked 104 1848854314785595 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_143:Covers book8_14 1 3 13 7:=
  byIndex 5 ubook8_141 ubook8_142
private theorem ubook8_144:Covers book8_14 14 3 25 7:=
  checked 92 4032993457462284 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_145:Covers book8_14 1 3 25 7:=
  byTotal 13 ubook8_143 ubook8_144
private theorem ubook8_146:Covers book8_14 1 8 25 12:=
  checked 149 8939517086471063 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_147:Covers book8_14 1 3 25 12:=
  byIndex 7 ubook8_145 ubook8_146
private theorem ubook8_148:Covers book8_14 26 3 50 7:=
  checked 149 4741169134884055 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_149:Covers book8_14 26 8 50 12:=
  checked 203 12318053024150378 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1410:Covers book8_14 26 3 50 12:=
  byIndex 7 ubook8_148 ubook8_149
private theorem ubook8_1411:Covers book8_14 1 3 50 12:=
  byTotal 25 ubook8_147 ubook8_1410
private theorem ubook8_1412:Covers book8_14 1 13 50 21:=
  checked 203 38903196317131941 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1413:Covers book8_14 1 3 50 21:=
  byIndex 12 ubook8_1411 ubook8_1412
private theorem ubook8_1414:Covers book8_14 51 3 75 7:=
  checked 203 5019315365540398 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1415:Covers book8_14 51 8 75 12:=
  checked 226 16184828460669868 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1416:Covers book8_14 51 3 75 12:=
  byIndex 7 ubook8_1414 ubook8_1415
private theorem ubook8_1417:Covers book8_14 76 3 100 7:=
  checked 226 5909536337862734 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1418:Covers book8_14 76 8 100 12:=
  checked 240 20028564674528273 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1419:Covers book8_14 76 3 100 12:=
  byIndex 7 ubook8_1417 ubook8_1418
private theorem ubook8_1420:Covers book8_14 51 3 100 12:=
  byTotal 75 ubook8_1416 ubook8_1419
private theorem ubook8_1421:Covers book8_14 51 13 75 21:=
  checked 240 47216165732783655 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1422:Covers book8_14 76 13 100 17:=
  checked 249 32829371479580531 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1423:Covers book8_14 76 18 100 21:=
  checked 255 58055833290032083 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1424:Covers book8_14 76 13 100 21:=
  byIndex 17 ubook8_1422 ubook8_1423
private theorem ubook8_1425:Covers book8_14 51 13 100 21:=
  byTotal 75 ubook8_1421 ubook8_1424
private theorem ubook8_1426:Covers book8_14 51 3 100 21:=
  byIndex 12 ubook8_1420 ubook8_1425
private theorem ubook8_1427:Covers book8_14 1 3 100 21:=
  byTotal 50 ubook8_1413 ubook8_1426
private theorem ubook8_1428:Covers book8_14 1 22 50 30:=
  checked 238 68253076416738827 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1429:Covers book8_14 1 31 50 39:=
  checked 253 98802247544834423 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1430:Covers book8_14 1 22 50 39:=
  byIndex 30 ubook8_1428 ubook8_1429
private theorem ubook8_1431:Covers book8_14 51 22 75 30:=
  checked 254 92140379203733243 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1432:Covers book8_14 76 22 100 26:=
  checked 259 79084676216980865 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1433:Covers book8_14 76 27 100 30:=
  checked 262 116650578094701486 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1434:Covers book8_14 76 22 100 30:=
  byIndex 26 ubook8_1432 ubook8_1433
private theorem ubook8_1435:Covers book8_14 51 22 100 30:=
  byTotal 75 ubook8_1431 ubook8_1434
private theorem ubook8_1436:Covers book8_14 51 31 75 39:=
  checked 262 137122993899662830 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1437:Covers book8_14 76 31 88 35:=
  checked 265 129251779057877785 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1438:Covers book8_14 89 31 94 33:=
  checked 266 131476424541629725 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1439:Covers book8_14 95 31 100 32:=
  checked 267 119263628891784642 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1440:Covers book8_14 95 33 100 33:=
  checked 268 138178110480267512 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1441:Covers book8_14 95 31 100 33:=
  byIndex 32 ubook8_1439 ubook8_1440
private theorem ubook8_1442:Covers book8_14 89 31 100 33:=
  byTotal 94 ubook8_1438 ubook8_1441
private theorem ubook8_1443:Covers book8_14 89 34 100 35:=
  checked 267 144534957977957295 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1444:Covers book8_14 89 31 100 35:=
  byIndex 33 ubook8_1442 ubook8_1443
private theorem ubook8_1445:Covers book8_14 76 31 100 35:=
  byTotal 88 ubook8_1437 ubook8_1444
private theorem ubook8_1446:Covers book8_14 76 36 88 39:=
  checked 267 155598840027203816 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1447:Covers book8_14 89 36 94 37:=
  checked 268 146958815376057840 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1448:Covers book8_14 89 38 94 39:=
  checked 269 164064792788543054 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1449:Covers book8_14 89 36 94 39:=
  byIndex 37 ubook8_1447 ubook8_1448
private theorem ubook8_1450:Covers book8_14 95 36 100 37:=
  checked 269 155106944849060362 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1451:Covers book8_14 95 38 97 39:=
  checked 269 168977594127175088 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1452:Covers book8_14 98 38 100 38:=
  checked 270 163648089063457536 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1453:Covers book8_14 98 39 100 39:=
  checked 270 173131074207688510 rfl (by decide) (by unfold Allows; decide)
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
  checked 113 1559480591843126 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_153:Covers book8_15 1 3 12 7:=
  byIndex 5 ubook8_151 ubook8_152
private theorem ubook8_154:Covers book8_15 13 3 24 7:=
  checked 94 3781620174095158 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_155:Covers book8_15 1 3 24 7:=
  byTotal 12 ubook8_153 ubook8_154
private theorem ubook8_156:Covers book8_15 1 8 24 12:=
  checked 156 8159917754058860 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_157:Covers book8_15 1 3 24 12:=
  byIndex 7 ubook8_155 ubook8_156
private theorem ubook8_158:Covers book8_15 25 3 47 7:=
  checked 153 4326923845989736 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_159:Covers book8_15 25 8 47 12:=
  checked 205 11455773947075863 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1510:Covers book8_15 25 3 47 12:=
  byIndex 7 ubook8_158 ubook8_159
private theorem ubook8_1511:Covers book8_15 1 3 47 12:=
  byTotal 24 ubook8_157 ubook8_1510
private theorem ubook8_1512:Covers book8_15 1 13 47 21:=
  checked 207 35820322901481424 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1513:Covers book8_15 1 3 47 21:=
  byIndex 12 ubook8_1511 ubook8_1512
private theorem ubook8_1514:Covers book8_15 48 3 70 7:=
  checked 203 4683760751597726 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1515:Covers book8_15 48 8 70 12:=
  checked 227 15034518389502578 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1516:Covers book8_15 48 3 70 12:=
  byIndex 7 ubook8_1514 ubook8_1515
private theorem ubook8_1517:Covers book8_15 71 3 93 7:=
  checked 226 5494917686113247 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1518:Covers book8_15 71 8 93 12:=
  checked 240 18632106175044284 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1519:Covers book8_15 71 3 93 12:=
  byIndex 7 ubook8_1517 ubook8_1518
private theorem ubook8_1520:Covers book8_15 48 3 93 12:=
  byTotal 70 ubook8_1516 ubook8_1519
private theorem ubook8_1521:Covers book8_15 48 13 70 21:=
  checked 241 43903307556001264 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1522:Covers book8_15 71 13 93 17:=
  checked 249 30546124902382817 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1523:Covers book8_15 71 18 93 21:=
  checked 256 53790341841896336 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1524:Covers book8_15 71 13 93 21:=
  byIndex 17 ubook8_1522 ubook8_1523
private theorem ubook8_1525:Covers book8_15 48 13 93 21:=
  byTotal 70 ubook8_1521 ubook8_1524
private theorem ubook8_1526:Covers book8_15 48 3 93 21:=
  byIndex 12 ubook8_1520 ubook8_1525
private theorem ubook8_1527:Covers book8_15 1 3 93 21:=
  byTotal 47 ubook8_1513 ubook8_1526
private theorem ubook8_1528:Covers book8_15 1 22 47 30:=
  checked 240 63669607442434582 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1529:Covers book8_15 1 31 47 39:=
  checked 255 92240918048368149 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1530:Covers book8_15 1 22 47 39:=
  byIndex 30 ubook8_1528 ubook8_1529
private theorem ubook8_1531:Covers book8_15 48 22 70 30:=
  checked 255 85747801520637998 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1532:Covers book8_15 71 22 93 26:=
  checked 259 73626678702813625 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1533:Covers book8_15 71 27 93 30:=
  checked 263 108150707632171875 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1534:Covers book8_15 71 22 93 30:=
  byIndex 26 ubook8_1532 ubook8_1533
private theorem ubook8_1535:Covers book8_15 48 22 93 30:=
  byTotal 70 ubook8_1531 ubook8_1534
private theorem ubook8_1536:Covers book8_15 48 31 70 39:=
  checked 263 127671404023212075 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1537:Covers book8_15 71 31 82 35:=
  checked 265 120641187655799161 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1538:Covers book8_15 83 31 88 33:=
  checked 267 122697252260998022 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1539:Covers book8_15 89 31 93 32:=
  checked 267 111069626703992056 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1540:Covers book8_15 89 33 93 33:=
  checked 268 128704187575299993 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1541:Covers book8_15 89 31 93 33:=
  byIndex 32 ubook8_1539 ubook8_1540
private theorem ubook8_1542:Covers book8_15 83 31 93 33:=
  byTotal 88 ubook8_1538 ubook8_1541
private theorem ubook8_1543:Covers book8_15 83 34 93 35:=
  checked 268 134036604454542470 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1544:Covers book8_15 83 31 93 35:=
  byIndex 33 ubook8_1542 ubook8_1543
private theorem ubook8_1545:Covers book8_15 71 31 93 35:=
  byTotal 82 ubook8_1537 ubook8_1544
private theorem ubook8_1546:Covers book8_15 71 36 82 39:=
  checked 268 144615232345237837 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1547:Covers book8_15 83 36 88 37:=
  checked 269 137158023084086659 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1548:Covers book8_15 83 38 88 39:=
  checked 270 153134936105447171 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1549:Covers book8_15 83 36 88 39:=
  byIndex 37 ubook8_1547 ubook8_1548
private theorem ubook8_1550:Covers book8_15 89 36 93 37:=
  checked 269 144484200539796881 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1551:Covers book8_15 89 38 91 38:=
  checked 270 149359592770862242 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1552:Covers book8_15 89 39 91 39:=
  checked 270 158026032980297999 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1553:Covers book8_15 89 38 91 39:=
  byIndex 38 ubook8_1551 ubook8_1552
private theorem ubook8_1554:Covers book8_15 92 38 93 38:=
  checked 270 152446338818956450 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1555:Covers book8_15 92 39 93 39:=
  checked 271 160583306135958261 rfl (by decide) (by unfold Allows; decide)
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
  checked 140 1025344027768089 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_183:Covers book8_18 1 3 10 7:=
  byIndex 5 ubook8_181 ubook8_182
private theorem ubook8_184:Covers book8_18 11 3 19 7:=
  checked 111 2497613887383979 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_185:Covers book8_18 1 3 19 7:=
  byTotal 10 ubook8_183 ubook8_184
private theorem ubook8_186:Covers book8_18 1 8 19 12:=
  checked 176 5680978330468912 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_187:Covers book8_18 1 3 19 12:=
  byIndex 7 ubook8_185 ubook8_186
private theorem ubook8_188:Covers book8_18 20 3 38 7:=
  checked 157 3396817041979189 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_189:Covers book8_18 20 8 38 12:=
  checked 212 8928413050770297 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1810:Covers book8_18 20 3 38 12:=
  byIndex 7 ubook8_188 ubook8_189
private theorem ubook8_1811:Covers book8_18 1 3 38 12:=
  byTotal 19 ubook8_187 ubook8_1810
private theorem ubook8_1812:Covers book8_18 1 13 38 21:=
  checked 219 27301114495215234 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1813:Covers book8_18 1 3 38 21:=
  byIndex 12 ubook8_1811 ubook8_1812
private theorem ubook8_1814:Covers book8_18 39 3 57 7:=
  checked 204 3789178236177212 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1815:Covers book8_18 39 8 57 12:=
  checked 231 12005781859927188 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1816:Covers book8_18 39 3 57 12:=
  byIndex 7 ubook8_1814 ubook8_1815
private theorem ubook8_1817:Covers book8_18 58 3 75 7:=
  checked 226 4427845469728218 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1818:Covers book8_18 58 8 75 12:=
  checked 242 14889462723834779 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1819:Covers book8_18 58 3 75 12:=
  byIndex 7 ubook8_1817 ubook8_1818
private theorem ubook8_1820:Covers book8_18 39 3 75 12:=
  byTotal 57 ubook8_1816 ubook8_1819
private theorem ubook8_1821:Covers book8_18 39 13 57 21:=
  checked 245 35165205383763621 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1822:Covers book8_18 58 13 75 17:=
  checked 252 24315484394066692 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1823:Covers book8_18 58 18 75 21:=
  checked 258 43074737528628681 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1824:Covers book8_18 58 13 75 21:=
  byIndex 17 ubook8_1822 ubook8_1823
private theorem ubook8_1825:Covers book8_18 39 13 75 21:=
  byTotal 57 ubook8_1821 ubook8_1824
private theorem ubook8_1826:Covers book8_18 39 3 75 21:=
  byIndex 12 ubook8_1820 ubook8_1825
private theorem ubook8_1827:Covers book8_18 1 3 75 21:=
  byTotal 38 ubook8_1813 ubook8_1826
private theorem ubook8_1828:Covers book8_18 1 22 38 30:=
  checked 248 49928546096327684 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1829:Covers book8_18 1 31 38 39:=
  checked 260 75084812691678264 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1830:Covers book8_18 1 22 38 39:=
  byIndex 30 ubook8_1828 ubook8_1829
private theorem ubook8_1831:Covers book8_18 39 22 57 30:=
  checked 258 69169411728532846 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1832:Covers book8_18 58 22 75 26:=
  checked 262 58730117883916196 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1833:Covers book8_18 58 27 75 30:=
  checked 266 86365190475387513 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1834:Covers book8_18 58 22 75 30:=
  byIndex 26 ubook8_1832 ubook8_1833
private theorem ubook8_1835:Covers book8_18 39 22 75 30:=
  byTotal 57 ubook8_1831 ubook8_1834
private theorem ubook8_1836:Covers book8_18 39 31 57 39:=
  checked 266 103112451684164273 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1837:Covers book8_18 58 31 66 35:=
  checked 268 96274105941420385 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1838:Covers book8_18 67 31 75 33:=
  checked 269 103749816398341299 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1839:Covers book8_18 67 34 75 35:=
  checked 270 107578693731863916 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1840:Covers book8_18 67 31 75 35:=
  byIndex 33 ubook8_1838 ubook8_1839
private theorem ubook8_1841:Covers book8_18 58 31 75 35:=
  byTotal 66 ubook8_1837 ubook8_1840
private theorem ubook8_1842:Covers book8_18 58 36 66 39:=
  checked 270 115971640548027015 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1843:Covers book8_18 67 36 75 37:=
  checked 271 115983511501359091 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1844:Covers book8_18 67 38 71 39:=
  checked 272 123036635434454303 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1845:Covers book8_18 72 38 75 38:=
  checked 272 122389902023667495 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_1846:Covers book8_18 72 39 75 39:=
  checked 272 129500898857799065 rfl (by decide) (by unfold Allows; decide)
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
  checked 102 3585782783176789 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_242:Covers book8_24 1 8 25 12:=
  checked 217 5718671473530598 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_243:Covers book8_24 1 3 25 12:=
  byIndex 7 ubook8_241 ubook8_242
private theorem ubook8_244:Covers book8_24 26 3 50 7:=
  checked 217 3084280250057668 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_245:Covers book8_24 26 8 50 12:=
  checked 244 9817886786564096 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_246:Covers book8_24 26 3 50 12:=
  byIndex 7 ubook8_244 ubook8_245
private theorem ubook8_247:Covers book8_24 1 3 50 12:=
  byTotal 25 ubook8_243 ubook8_246
private theorem ubook8_248:Covers book8_24 1 13 25 21:=
  checked 244 15897529356409942 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_249:Covers book8_24 26 13 50 21:=
  checked 257 28862432931002384 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2410:Covers book8_24 1 13 50 21:=
  byTotal 25 ubook8_248 ubook8_249
private theorem ubook8_2411:Covers book8_24 1 3 50 21:=
  byIndex 12 ubook8_247 ubook8_2410
private theorem ubook8_2412:Covers book8_24 1 22 25 30:=
  checked 263 36952714807178346 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2413:Covers book8_24 26 22 50 26:=
  checked 268 38123466987190364 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2414:Covers book8_24 26 27 50 30:=
  checked 271 56384927194981194 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2415:Covers book8_24 26 22 50 30:=
  byIndex 26 ubook8_2413 ubook8_2414
private theorem ubook8_2416:Covers book8_24 1 22 50 30:=
  byTotal 25 ubook8_2412 ubook8_2415
private theorem ubook8_2417:Covers book8_24 1 31 25 39:=
  checked 270 62616182260076657 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2418:Covers book8_24 26 31 38 35:=
  checked 273 54903652961809295 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2419:Covers book8_24 39 31 50 33:=
  checked 274 67765335097262733 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2420:Covers book8_24 39 34 50 35:=
  checked 275 70262522115870495 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2421:Covers book8_24 39 31 50 35:=
  byIndex 33 ubook8_2419 ubook8_2420
private theorem ubook8_2422:Covers book8_24 26 31 50 35:=
  byTotal 38 ubook8_2418 ubook8_2421
private theorem ubook8_2423:Covers book8_24 26 36 38 39:=
  checked 275 67753447255051578 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2424:Covers book8_24 39 36 44 39:=
  checked 276 75538801013351246 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2425:Covers book8_24 45 36 47 37:=
  checked 276 77399671377847673 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2426:Covers book8_24 48 36 50 36:=
  checked 277 80103725876620745 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2427:Covers book8_24 48 37 50 37:=
  checked 277 81632083831223021 rfl (by decide) (by unfold Allows; decide)
private theorem ubook8_2428:Covers book8_24 48 36 50 37:=
  byIndex 36 ubook8_2426 ubook8_2427
private theorem ubook8_2429:Covers book8_24 45 36 50 37:=
  byTotal 47 ubook8_2425 ubook8_2428
private theorem ubook8_2430:Covers book8_24 45 38 50 39:=
  checked 277 84688799740427574 rfl (by decide) (by unfold Allows; decide)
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
