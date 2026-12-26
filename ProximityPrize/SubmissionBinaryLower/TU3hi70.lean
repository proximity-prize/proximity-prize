import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
namespace _FC829
abbrev a:=FQ.E.add
abbrev s:=FQ.E.sub
abbrev m:=FQ.E.mul
abbrev u:=FQ.E.mulr
abbrev n:=FQ.E.neg
abbrev v:=FQ.E.v
abbrev k:=FQ.E.k
abbrev L:=FQ.R.le
abbrev T:=FQ.R.lt
abbrev G:=FQ.R.ge
abbrev H:=FQ.R.gt
abbrev E:=FQ.R.eq
abbrev p:=FQ.C.mk
abbrev v0:=FQ.E.v 0
abbrev v1:=FQ.E.v 1
abbrev v2:=FQ.E.v 2
abbrev v3:=FQ.E.v 3
abbrev v4:=FQ.E.v 4
abbrev v5:=FQ.E.v 5
abbrev v6:=FQ.E.v 6
abbrev v7:=FQ.E.v 7
abbrev v8:=FQ.E.v 8
abbrev v9:=FQ.E.v 9
abbrev v10:=FQ.E.v 10
abbrev v11:=FQ.E.v 11
abbrev v12:=FQ.E.v 12
abbrev v13:=FQ.E.v 13
abbrev v14:=FQ.E.v 14
abbrev v15:=FQ.E.v 15
abbrev z0:=FQ.E.k 0
abbrev z1:=FQ.E.k 1
def r0:=L z0 (n (s (s v0 v1) (m 2 v2)))
def r1:=L z0 (s z1 v1)
def r2:=L z0 v0
def r3:=T v2 z0
def r4:=L z0 (s (n z1) (a (a (s (s (a (s (s (s (a (m 12 v0) (m 8 v1)) (m 12 v2)) (m 4 v3)) (m 7 v4)) (m 33 v5)) (m 8 v6)) (m 24 v7)) (m 4 (m 2 v8))) (m 8 v9)))
def r5:=L z0 v5
def r6:=L z0 (s v5 v6)
def r7:=L z0 (s (a (s (m 2 (s v10 v11)) v0) v1) v3)
def r8:=L z0 (n v4)
def r9:=L z0 v3
def r10:=L z0 (a (s (a (m 2 v8) v0) v1) v3)
def r11:=L z0 (a v9 (k 2))
def r12:=L z0 (a (s (m 4 v12) (s v10 v11)) (k 2))
def r13:=L z0 (s z1 v2)
def r14:=L z0 (a v0 v5)
def r15:=L z0 (s (a (s (s (m 2 v0) v3) (m 4 v7)) (m 3 v5)) v6)
def r16:=T v12 z0
def r17:=L z0 (n (s (a (s (m 2 (s v10 v11)) v0) v1) v3))
def r18:=L z0 (s (a v1 v5) v3)
def r19:=L z0 (n v7)
def r20:=L z0 (s (s (s v10 v11) (m 4 v12)) z1)
def r21:=L z0 v12
def r22:=T v2 z1
def r23:=L z0 (s (s v0 v1) (m 2 v2))
def r24:=L z0 (n v0)
def r25:=L z0 v2
def r26:=L z1 v1
def r27:=L z0 (s v0 (k 2))
def r28:=T v0 (k 3)
def r29:=L z1 v2
def r30:=L z0 (a (s (a (m 2 v3) v4) v0) v5)
def r31:=L z0 (n v5)
def r32:=T v3 z0
def r33:=T v4 (k 3)
def r34:=L z0 (s (a v0 v3) v4)
def r35:=L z0 (s v4 (k 2))
def r36:=T v3 z1
def r37:=L z0 (s (s v1 v2) (m 2 v10))
def r38:=L z0 (n (s (a (s (m 2 (s v11 v12)) v0) v1) v3))
def r39:=L z0 (s (s (s v11 v12) (m 4 v13)) z1)
def r40:=L z0 v10
def r41:=L z0 v8
def r42:=L z0 v13
def r43:=L (k 3) v1
def r44:=L z1 v5
def r45:=L z0 (a v8 z1)
def r46:=L (k 3) v0
def r47:=L z0 (a v9 z1)
def r48:=T v8 z0
def r49:=L z0 (s (a (s (m 2 (s v3 v4)) v5) v0) v6)
def r50:=L z0 (a (s z1 (s v3 v4)) (m 2 v7))
def r51:=L z0 v6
def r52:=L z0 (a v5 v8)
def r53:=T v7 z0
def r54:=T v8 z1
def r55:=L z0 (s (a (s (m 2 (s v0 v1)) v2) v3) v4)
def r56:=L z0 (s (a (s v2 v3) v4) z1)
def r57:=T (s v0 v1) z1
def r58:=L z0 (n (s (a (s (m 2 (s v0 v1)) v2) v3) v4))
def r59:=L z0 (s (s v0 v1) (m 2 v5))
def r60:=L z0 (s (a (s (n z1) v2) v3) v4)
def r61:=L z0 (n v1)
def r62:=L z0 v9
def r63:=L z0 (n v3)
def r64:=L z0 (n (s (s v1 v2) (m 2 v10)))
def r65:=L z0 (s (a (s (m 2 (s v11 v12)) v0) v1) v3)
def r66:=L z0 (s v3 (k 2))
def r67:=L z0 v7
def r68:=T (s v11 v12) z1
def r69:=T v10 z1
def r70:=L z1 (s v11 v12)
def r71:=L z1 v10
def r72:=L z0 (a (s z1 (s v10 v11)) (m 2 v12))
def r73:=L z0 (a (s (k 3) (s v0 v1)) (m 4 v3))
def r74:=L z0 (s v1 (k 2))
def r75:=L z0 (s (s z1 v5) v7)
def r76:=T v12 (n z1)
def r77:=L z0 (s (a v8 (s v10 v11)) (m 2 v12))
def r78:=L z0 (a (s (m 4 v13) (s v10 v11)) (k 2))
def r79:=T v13 z0
def r80:=L (n z1) v12
def r81:=L z0 (s (a (s (m 2 v8) v0) v1) v3)
def r82:=L z0 (a (s z1 (s v0 v1)) (m 2 v2))
def r83:=L z0 (s (s v0 v1) (m 4 v3))
def r84:=L z0 (s (a v8 (s v11 v12)) (m 2 v13))
def r85:=L z0 (n (s (s v1 v2) (m 2 v3)))
def r86:=L z0 (s (a (s (m 2 (s v4 v5)) v6) v1) v7)
def r87:=L z0 (a (s z1 (s v4 v5)) (m 2 v8))
def r88:=L z0 (a (s (s v6 v0) (m 2 v9)) (m 2 v7))
def r89:=L z0 (s (s z1 v11) v10)
def r90:=L z0 (a v6 v11)
def r91:=L z0 (s (s v1 v2) (m 2 v11))
def r92:=L z0 (a (s (s v0 v10) (m 2 v4)) (m 2 v3))
def r93:=T v1 (k 3)
def r94:=L z1 v11
def r95:=L z0 v11
def r96:=L z0 (a (s z1 (s v0 v1)) (m 2 v5))
def r97:=L z0 (a (s (m 2 v2) v3) (m 2 v4))
def r98:=T v3 (k 3)
def r99:=T v5 z0
def r100:=L z0 (a (s (m 2 v0) v1) (m 2 v3))
def r101:=T (s v10 v11) (n z1)
def r102:=L z0 (s (a (s (s (m 2 v2) v4) (m 4 v6)) (m 3 v7)) v5)
def r103:=L (k 3) v3
def r104:=T v7 z1
def r105:=L (n z1) (s v0 v1)
def r106:=L z1 v0
def r107:=L z1 v7
def r108:=L z0 (a v2 v4)
def r109:=L z0 (a (s (m 4 v5) (s v0 v1)) (k 2))
def r110:=T v1 z1
def r111:=L z0 (a v0 v3)
def r112:=L z0 (a (s (a (m 2 v0) v1) v2) v3)
def r113:=T v0 z0
def r114:=T v0 z1
def r115:=T (s v10 v11) z0
def r116:=L z0 (s v0 v1)
def r117:=L z1 v3
def r118:=T (s v10 v11) z1
def r119:=L z0 (s (a v3 v5) v4)
def r120:=T v2 (k 2)
def r121:=L z1 (s v0 v1)
def r122:=T v5 z1
def r123:=L (k 2) v0
def r124:=L z0 (a v5 v6)
def r125:=L z0 (a (s (m 4 v7) (s v3 v4)) (k 2))
def r126:=L (k 2) v10
def r127:=T v0 (k 2)
def r128:=L z0 (s (s v11 v12) (m 4 v13))
def r129:=L (n z1) (s v11 v12)
def r130:=L z0 (s (s v0 v1) (m 4 v2))
def r131:=T (s v0 v1) z0
def r132:=L (n z1) v13
def r133:=L z0 (a (s v0 z1) (m 2 v3))
def r134:=L z0 (a (s v5 z1) (m 2 v6))
def r135:=L z0 (s (a (s (s (m 2 v5) v6) (m 4 v8)) (m 3 v9)) v7)
def r136:=L z1 v8
def r137:=T v9 z1
def r138:=T (s v3 v4) z0
def r139:=L z0 (a (s (s (m 2 v5) (k 2)) v0) (m 2 v6))
def r140:=L z0 (s v11 v12)
def r141:=L z0 (s v4 (k 8))
def r142:=L z0 (s (a v3 v1) (m 2 v4))
def r143:=T v3 (k 7)
def r144:=L z0 (s (a (s (s (m 2 v10) v11) v0) v1) v3)
def r145:=L (k 7) v3
def r146:=L z0 (s v3 (k 8))
def r147:=L z0 (s v0 v3)
def r148:=T v2 (k 4)
def r149:=L z0 (s v1 v4)
def r150:=L (k 4) v10
def r151:=L z0 (n (s (a (s (s (m 2 v11) v12) v0) v1) v3))
def r152:=L z0 (n v12)
def r153:=T v0 (k 4)
def r154:=L z0 (a (s z1 v10) (m 2 v12))
def r155:=L z0 (n (s v4 (m 8 v13)))
def r156:=T v12 z1
def r157:=L (k 4) v0
def r158:=T v13 (k 2)
def r159:=L z0 (s (a v8 v11) (m 2 v13))
def r160:=L z0 (n (s v4 (m 8 v14)))
def r161:=L z1 v13
def r162:=T v14 (k 2)
def r163:=L z0 (s v4 (m 8 v10))
def r164:=L z0 (s (s z1 v1) v2)
def r165:=L z0 (s (a (s (s (m 2 v3) v4) (m 4 v2)) (m 3 v1)) v0)
def r166:=L (k 7) v4
def r167:=T v3 (k 6)
def r168:=L (k 6) v0
def r169:=T v3 (k 8)
def r170:=L (k 8) v3
def r171:=L z0 (s (a v8 v10) (m 2 v12))
def r172:=L z1 v12
def r173:=T v10 (k 3)
def r174:=L z0 (n (s (a (s (s (m 2 v3) v4) v5) v0) v6))
def r175:=L z0 (s (s z1 v8) v9)
def r176:=L z0 (s (a (s (s (m 2 v5) v6) (m 4 v9)) (m 3 v8)) v7)
def r177:=T v5 (k 7)
def r178:=L (k 4) v2
def r179:=L z1 v9
def r180:=L z0 (n (s v4 (m 8 v11)))
def r181:=L z0 (s v2 v7)
def r182:=L (k 7) v0
def r183:=T v11 (k 2)
def r184:=L z0 (s (a v1 v5) (m 2 v4))
def r185:=L z0 (n (a (s v0 v1) v3))
def r186:=L z0 (a (a (s (s (m 2 v11) v10) (m 2 v4)) v3) v1)
def r187:=L z0 (a (s (a v1 v5) v4) (m 2 v8))
def r188:=L z0 (a (s v9 v11) (k 2))
def r189:=L z0 (a (s v0 v1) v3)
def r190:=L z0 (a (a (s (m 4 v10) (m 2 v4)) v1) v5)
def r191:=L z0 (a (s v9 v10) (k 2))
def r192:=L (k 3) v10
def r193:=T v8 (k 2)
def r194:=L z0 (s (k 3) v10)
def r195:=L z0 (a (a (s (m 4 v11) (m 2 v4)) v1) v5)
def r196:=L z0 (s (k 3) v11)
def r197:=T v10 (k 2)
def r198:=L z0 (s v9 (k 3))
def r199:=L z0 (s v4 (m 8 v11))
def r200:=L z0 (a (a (s (m 4 v12) (m 2 v4)) v1) v5)
def r201:=L z0 (a (s v9 v12) (k 2))
def r202:=L (k 2) v11
def r203:=T v8 (k 4)
def r204:=L z0 (a (s (a v0 v4) v3) (m 2 v5))
def r205:=L z0 (s (s z1 v4) v6)
def r206:=T v5 (k 4)
def r207:=L z1 v6
def r208:=L z0 (s v1 v3)
def r209:=L z0 v4
def r210:=L z0 (a (s v5 v0) v6)
def r211:=L z0 (s (s z1 v7) v3)
def r212:=L z0 (s (a (s (s (m 2 v5) v6) (m 4 v3)) (m 3 v7)) v4)
def r213:=T v5 (k 3)
def r214:=L z0 (n (s v4 (m 8 v10)))
def r215:=L (k 4) v8
def r216:=T v4 (k 9)
def r217:=L z0 (n (s v0 (m 8 v1)))
def r218:=L (k 9) v0
def r219:=T v1 (k 2)
def r220:=T v12 (k 8)
def r221:=L z0 (n (a (s v4 v0) v5))
def r222:=L z0 (s (a (s (s (m 2 v4) v5) (m 4 v6)) (m 3 v7)) v3)
def r223:=L (k 8) v10
def r224:=L (k 8) v11
def r225:=L z0 (s (s z1 v6) v7)
def r226:=L z0 (s (a (s (s (m 2 v4) v5) (m 4 v7)) (m 3 v6)) v3)
def r227:=L (k 3) v12
def r228:=L (k 2) v8
def r229:=L z0 (a (s (s v3 (m 2 v4)) v10) v1)
def r230:=L z0 (s (a (s (s (m 2 v4) v5) v6) v1) v7)
def r231:=L z0 (s v8 (k 8))
def r232:=L z0 (a (s (s v7 (m 2 v8)) v0) v1)
def r233:=L z0 (a (s (k 3) v4) (m 4 v10))
def r234:=L z0 (s (s z1 v12) v11)
def r235:=L z0 (s (a (s (s (m 2 v6) v7) (m 4 v11)) (m 3 v12)) v9)
def r236:=L z0 (n (s (s v1 v2) (m 2 v11)))
def r237:=L z0 (s (a (s (s (m 2 v12) v13) v0) v1) v3)
def r238:=L z0 (a (s z1 v12) (m 2 v14))
def r239:=T v14 (k 3)
def r240:=T v11 (k 3)
def r241:=L z0 (a (s z1 v4) (m 2 v8))
def r242:=L z0 (a (s (s v7 (m 2 v10)) v0) v1)
def r243:=L z0 (s v10 (k 9))
def r244:=T v8 (k 3)
def r245:=L z0 (s v0 (m 4 v1))
def r246:=L z0 (a (s z1 v0) (m 2 v1))
def r247:=L z0 (s (s v0 (m 4 v2)) (k 2))
def r248:=L z0 (s (m 4 v11) v4)
def r249:=L z0 (s (s z1 v12) v10)
def r250:=L z0 (s (a (s (s (m 2 v6) v7) (m 4 v10)) (m 3 v12)) v9)
def r251:=L z0 (s v0 (m 4 v2))
def r252:=L (k 2) v2
def r253:=L z0 (a (s (s v6 (m 2 v4)) v0) v1)
def r254:=L z0 (s (a (s (s (m 2 v8) v6) (m 4 v7)) (m 3 v9)) v5)
def r255:=T v8 (k 5)
def r256:=T v3 (k 4)
def r257:=L z0 v1
def r258:=L z0 (s (a (s (s (m 2 v2) v3) (m 4 v1)) (m 3 v4)) v0)
def r259:=T v4 z1
def r260:=T v1 (k 9)
def r261:=T v0 (k 5)
def r262:=L (k 4) v11
def r263:=L z0 (s (a (s (s (m 2 v11) v12) v0) v1) v3)
def r264:=L z0 (s (a (s (s (m 2 v1) v2) (m 4 v3)) (m 3 v4)) v0)
def r265:=L (k 7) v2
def r266:=T v1 (k 5)
def r267:=L z0 (n (s (a (s (s (m 2 v0) v1) v2) v3) v4))
def r268:=L (k 9) v3
def r269:=T v2 (k 5)
def r270:=L z0 (a (s (k 3) v11) (m 4 v13))
def r271:=T v13 z1
def r272:=T v3 (k 9)
def r273:=L z0 (n (s v4 (m 8 v12)))
def r274:=T v12 (k 2)
def r275:=L z0 (n (s (a (s (s (m 2 v12) v13) v0) v1) v3))
def r276:=L z0 (n v13)
def r277:=T v3 (k 10)
def r278:=L (k 3) v11
def r279:=L z0 (a (s (k 3) v10) (m 4 v13))
def r280:=L (k 10) v3
def r281:=L z0 (s (a (s (s (m 2 v1) v2) v3) v4) v5)
def r282:=L z0 (s v6 (k 8))
def r283:=L z0 (a (s (s v5 (m 2 v6)) v0) v4)
def r284:=L z0 (a (s (k 3) v1) (m 4 v7))
def r285:=L (k 5) v3
def r286:=T v4 (k 8)
def r287:=L (k 8) v0
def r288:=L (k 5) v0
def r289:=L z0 (n (a (s (s v3 (m 2 v4)) v12) v1))
def r290:=L z0 (s z1 v12)
def r291:=L z0 (a (s (s v3 (m 2 v4)) v13) v1)
def r292:=L z0 (s v13 z1)
def r293:=L z0 (n (a (s (s v3 (m 2 v4)) v15) v1))
def r294:=L z0 (s z1 v15)
def r295:=L z0 (s (s v11 (m 4 v14)) z1)
def r296:=L z1 v14
def r297:=L z0 (s v0 (k 9))
def r298:=L z0 (s (s v0 (m 4 v1)) z1)
def r299:=L z0 (s (m 4 v1) v0)
def r300:=L z0 (s (s (a (m 2 v1) v5) (m 4 v7)) v3)
def r301:=L (k 2) v13
def r302:=L z0 (s v0 (m 2 v1))
def r303:=L (k 2) v1
def r304:=L z0 (s (m 4 v15) v11)
def r305:=T v15 (k 2)
def r306:=L z0 (a (s (s v3 (m 2 v4)) v14) v1)
def r307:=L z0 (s v14 z1)
def r308:=L z0 (a (s z1 v11) (m 2 v13))
def r309:=L z0 (s v4 (m 8 v14))
def r310:=T v13 (k 3)
def r311:=L (k 2) v14
def r312:=L z0 (s v11 (m 2 v13))
def r313:=L (k 3) v13
def r314:=T v1 (k 6)
def r315:=L z0 (n (s (a (s (s (m 2 v10) v11) v0) v1) v3))
def r316:=L z0 (s v10 (m 2 v12))
def r317:=L z0 (n v11)
def r318:=L z0 (s (a (a (s (a (m 4 v4) (m 4 v1)) (m 2 v2)) (m 5 v5)) (k 2)) (m 5 v3))
def r319:=L (k 6) v1
def r320:=T v2 (k 3)
def r321:=L z0 (s v0 (m 8 v1))
def r322:=L z0 (s (a (k 15) (m 16 v2)) v0)
def r323:=L z0 (a (s (s v1 (m 2 v2)) v0) v3)
def r324:=L z0 (s (s (a (m 2 v3) v4) (m 4 v5)) v1)
def r325:=L z0 (s v2 (m 16 v6))
def r326:=L z0 (s (s z1 v4) v5)
def r327:=T v3 (k 11)
def r328:=L z0 (a (s (s v7 (m 2 v9)) v0) v1)
def r329:=L z0 (s v9 (m 16 v10))
def r330:=L z0 (s (a (s (s (m 2 v6) v7) (m 4 v11)) (m 3 v12)) v8)
def r331:=T v4 (k 10)
def r332:=L (k 10) v0
def r333:=L (k 11) v3
def r334:=T v2 (k 11)
def r335:=L (k 11) v1
def r336:=L (k 5) v12
def r337:=T v0 (k 11)
def r338:=L z0 (s v4 (m 8 v5))
def r339:=L z0 (a (s (s v7 (m 2 v4)) v0) v1)
def r340:=L z0 (s (s z1 v9) v8)
def r341:=L z0 (s (a (s (s (m 2 v10) v7) (m 4 v8)) (m 3 v9)) v6)
def r342:=L (k 3) v5
def r343:=T v10 (k 11)
def r344:=L z0 (s (a v8 v12) (m 2 v14))
def r345:=T v12 (k 11)
def r346:=T v11 (k 6)
def r347:=L (k 5) v14
def r348:=L (k 11) v0
def r349:=L (k 11) v11
def r350:=T v3 (k 22)
def r351:=L z0 (n (s v3 (m 8 v4)))
def r352:=L z0 (s (a (a (s (a (m 4 v3) (m 4 v0)) (m 2 v1)) (m 5 v5)) (k 2)) (m 5 v6))
def r353:=L (k 22) v6
def r354:=T v2 (k 6)
def r355:=T v12 (k 3)
def r356:=L z0 (s (a (a (s (a (m 4 v4) (m 4 v1)) (m 2 v2)) (m 5 v7)) (k 2)) (m 5 v6))
def r357:=L z0 (s (s z1 v7) v8)
def r358:=L (k 10) v12
def r359:=L z0 (s v12 (m 4 v14))
def r360:=L (k 3) v14
def r361:=L z0 (s v4 (m 16 v11))
def r362:=T v3 (k 19)
def r363:=T v13 (k 4)
def r364:=L (k 19) v3
def r365:=L (k 6) v11
def r366:=L (k 4) v14
def r367:=T v12 (k 9)
def r368:=T v1 (k 13)
def r369:=L z0 (s v1 (m 8 v2))
def r370:=L z0 (a (s (s v3 (m 2 v1)) v0) v4)
def r371:=L z0 (s (s (a (m 2 v4) v5) (m 4 v6)) v3)
def r372:=L z0 (s (s z1 v5) v6)
def r373:=T v4 (k 13)
def r374:=L (k 3) v2
def r375:=L (k 13) v1
def r376:=L (k 9) v10
def r377:=T v4 (k 17)
def r378:=L z0 (s (a (s (s (m 2 v2) v4) (m 4 v7)) (m 3 v6)) v5)
def r379:=T v2 (k 12)
def r380:=L (k 13) v3
def r381:=L z0 (a (s (s v3 (m 2 v4)) v12) v1)
def r382:=L z0 (s v12 z1)
def r383:=L (k 12) v0
def r384:=T v10 (k 10)
def r385:=L (k 10) v10
def r386:=L (k 17) v0
def r387:=T v3 (k 31)
def r388:=T v4 (k 16)
def r389:=L (k 16) v0
def r390:=T v2 (k 8)
def r391:=L (k 31) v3
def r392:=T v2 (k 16)
def r393:=T v3 (k 32)
def r394:=L z0 (a (s (s v3 (m 2 v4)) v11) v1)
def r395:=L z0 (s v11 z1)
def r396:=L (k 32) v3
def r397:=T v4 (k 25)
def r398:=L (k 8) v13
def r399:=L (k 25) v0
def r400:=T v1 (k 4)
def r401:=L z0 (s (a (a (s (a (m 4 v1) (m 4 v4)) (m 2 v5)) (m 5 v6)) (k 2)) (m 5 v3))
def r402:=T v6 z1
def r403:=T v4 (k 22)
def r404:=L (k 22) v1
def r405:=T v11 (k 5)
def r406:=L (k 5) v11
@[reducible] def c0:List FQ.C:=[p [r24,r106] [1,1]]
@[reducible] def c1:List FQ.C:=[p [r217,r218,r219] [1,1,8],p [r245,r24,r26] [1,1,4],p [r217,r297,r219] [1,1,8],p [r298,r24,r26] [1,1,4],p [r298,r299] [1,1],p [r302,r24,r303] [1,1,2],p [r246,r332,r266] [1,1,2],p [r217,r386,r93] [1,1,8],p [r217,r399,r400] [1,1,8]]
@[reducible] def c2:List FQ.C:=[p [r0,r1,r2,r3] [1,1,1,2],p [r23,r24,r25,r26] [1,1,2,1],p [r0,r27,r1,r22] [1,1,1,2],p [r23,r28,r29,r26] [1,1,2,1],p [r0,r106,r110,r22] [1,1,1,2],p [r130,r25,r131] [1,4,1],p [r246,r247,r93,r29] [1,1,2,4],p [r246,r251,r93,r252] [1,1,2,4],p [r0,r1,r287,r148] [1,1,1,2],p [r246,r251,r29,r219] [1,1,4,2],p [r0,r1,r168,r320] [1,1,1,2],p [r321,r322,r22,r303] [1,1,16,8],p [r0,r1,r389,r390] [1,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [r23,r73,r25,r32] [1,1,2,4],p [r82,r83,r9,r3] [1,1,4,2],p [r112,r63,r113,r93,r29] [1,1,2,1,1],p [r0,r146,r147,r1,r148] [1,1,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [r0,r34,r35,r1,r36,r22] [1,1,1,1,1,2],p [r55,r56,r57] [1,1,2],p [r0,r34,r35,r1,r22,r36] [1,1,1,1,2,1],p [r2,r164,r165,r166,r29,r167] [1,3,1,1,7,2],p [r2,r257,r258,r145,r259,r148] [1,4,1,1,3,2],p [r2,r264,r117,r265,r266,r259] [1,1,4,1,2,3],p [r2,r257,r258,r391,r259,r392] [1,4,1,1,3,2]]
@[reducible] def c5:List FQ.C:=[p [r23,r30,r31,r25,r32,r26,r33] [1,1,1,2,2,1,1],p [r58,r59,r60,r5] [1,2,1,4],p [r55,r96,r97,r98,r99] [2,4,1,1,8],p [r55,r108,r109,r36,r99] [1,1,2,1,8],p [r58,r119,r120,r121,r122] [1,1,1,2,1]]
@[reducible] def c6:List FQ.C:=[p [r0,r49,r139,r1,r120,r138] [1,2,1,1,2,4],p [r0,r146,r204,r205,r1,r206,r207,r22] [1,1,1,1,1,2,1,2],p [r2,r323,r324,r325,r5,r326,r207,r327] [1,1,1,2,5,1,32,3],p [r0,r351,r352,r1,r353,r33,r122,r354] [4,4,1,2,5,32,5,8],p [r2,r369,r370,r371,r51,r372,r373,r374] [1,2,1,1,5,1,3,16],p [r2,r369,r370,r371,r51,r372,r388,r374] [1,2,1,1,5,1,3,16],p [r2,r369,r370,r401,r402,r178,r403,r44] [5,6,5,1,5,48,9,2]]
@[reducible] def c7:List FQ.C:=[p [r58,r5,r51,r102,r103,r104,r105,r22] [1,1,4,1,1,3,2,3],p [r58,r5,r51,r102,r22,r116,r117,r104] [1,1,4,1,3,2,1,3],p [r0,r49,r124,r125,r1,r120,r53] [1,1,1,2,1,2,8],p [r0,r49,r50,r124,r1,r53,r22] [1,1,2,1,1,4,2],p [r0,r49,r124,r125,r1,r53,r120] [1,1,1,2,1,8,2],p [r23,r208,r209,r210,r211,r212,r117,r29,r213] [1,1,1,1,3,1,8,2,3],p [r0,r9,r221,r51,r1,r222,r44,r22,r104] [2,1,2,4,2,1,3,4,3],p [r0,r9,r221,r225,r1,r226,r44,r107,r120] [2,1,2,3,2,1,3,7,4],p [r267,r61,r5,r51,r102,r268,r123,r269,r104] [1,1,1,4,1,1,2,3,3],p [r2,r281,r282,r25,r283,r284,r104,r285,r286] [1,1,2,1,1,2,8,1,2],p [r267,r61,r5,r51,r102,r333,r104,r332,r334] [1,1,1,4,1,1,3,2,3],p [r267,r61,r5,r225,r378,r107,r379,r218,r380] [1,1,1,3,1,7,3,2,1]]
@[reducible] def c8:List FQ.C:=[p [r0,r49,r50,r51,r1,r52,r53,r22,r54] [1,1,2,1,1,1,4,2,1],p [r2,r85,r338,r253,r356,r41,r357,r13,r342,r167] [5,9,6,5,1,5,5,7,48,18]]
@[reducible] def c9:List FQ.C:=[p [r4,r5,r6,r8,r19,r10,r74,r62,r13,r15,r41] [3,43,8,21,8,4,28,24,36,16,16],p [r4,r5,r6,r8,r18,r66,r62,r13,r15,r41] [1,5,2,7,8,10,8,12,6,8],p [r4,r5,r8,r18,r81,r66,r67,r62,r13,r15] [1,5,7,4,4,12,8,8,12,8],p [r4,r5,r6,r8,r81,r47,r13,r104,r43,r106] [1,25,8,7,4,8,12,24,4,16],p [r4,r5,r8,r9,r51,r81,r47,r13,r15,r107,r48] [1,3,7,14,2,8,8,12,10,16,8],p [r4,r5,r6,r8,r9,r47,r13,r15,r43,r41] [1,13,2,7,2,8,12,6,8,8],p [r4,r6,r45,r8,r9,r47,r13,r15,r43,r44] [1,2,8,7,2,8,12,6,8,13],p [r4,r5,r6,r8,r18,r19,r10,r47,r13,r123,r26] [1,17,8,7,8,24,4,8,12,8,4],p [r4,r6,r8,r18,r19,r10,r47,r13,r15,r26,r44] [1,4,7,4,8,4,8,12,4,8,13],p [r0,r49,r67,r134,r1,r135,r136,r137,r120,r138] [5,5,1,3,5,1,4,3,10,10],p [r4,r5,r6,r45,r141,r142,r11,r13,r15,r143] [1,13,2,8,9,8,8,12,6,6],p [r23,r174,r8,r67,r175,r176,r103,r177,r178,r26,r179] [1,1,1,1,3,1,2,3,2,1,7],p [r4,r5,r6,r45,r141,r184,r11,r75,r13,r14,r15] [1,13,4,8,9,8,8,8,12,4,4],p [r4,r6,r141,r189,r187,r67,r198,r13,r15,r203,r114] [1,1,4,3,11,4,8,12,7,14,5],p [r4,r5,r6,r185,r187,r198,r13,r15,r203,r106,r104] [1,12,5,1,7,8,12,3,6,7,12],p [r4,r5,r51,r185,r67,r198,r13,r15,r215,r117,r216] [1,3,2,8,16,8,12,10,8,14,7],p [r2,r85,r141,r5,r253,r67,r13,r254,r255,r137,r256] [1,1,2,1,1,4,1,1,2,3,2],p [r4,r5,r6,r45,r11,r13,r15,r104,r375,r377,r348] [1,17,4,8,8,12,4,8,8,7,4]]
@[reducible] def c10:List FQ.C:=[p [r4,r5,r6,r37,r45,r8,r18,r19,r11,r13,r40,r46] [1,21,8,4,8,7,4,24,8,8,8,12],p [r4,r5,r6,r37,r8,r18,r19,r10,r47,r13,r40,r48] [1,9,8,4,7,16,24,12,8,8,8,16],p [r4,r5,r6,r37,r8,r19,r10,r61,r62,r15,r40,r41] [3,43,8,36,21,8,4,8,24,16,72,16],p [r4,r5,r6,r37,r8,r19,r10,r63,r62,r15,r40] [1,17,4,12,7,8,4,4,8,4,24],p [r4,r6,r37,r8,r19,r10,r47,r13,r15,r40,r41,r44] [3,8,28,21,8,4,24,8,16,56,16,43],p [r4,r5,r6,r37,r8,r18,r19,r10,r47,r13,r15,r71] [1,13,4,8,7,4,8,4,8,4,4,16],p [r4,r5,r6,r37,r8,r63,r10,r11,r75,r15,r71] [1,25,4,12,7,4,4,8,8,4,24],p [r4,r5,r6,r37,r8,r9,r81,r61,r62,r14,r15,r40] [1,9,2,12,7,6,4,8,8,4,6,24],p [r4,r64,r8,r18,r81,r66,r67,r62,r13,r15,r69] [1,5,7,9,4,17,8,8,17,8,10],p [r4,r5,r6,r37,r8,r9,r81,r61,r100,r62,r15,r40] [1,13,2,12,7,2,4,6,2,8,6,24],p [r4,r5,r6,r37,r8,r18,r19,r10,r62,r15,r40,r110] [1,13,4,12,7,4,8,4,8,4,24,4],p [r4,r5,r6,r37,r8,r18,r19,r10,r11,r15,r22,r71] [1,13,4,8,7,4,8,4,8,4,4,16],p [r4,r5,r6,r37,r45,r8,r111,r19,r11,r13,r15,r126] [3,43,8,24,24,21,4,8,24,12,16,48],p [r4,r5,r6,r37,r8,r19,r81,r47,r13,r40,r106] [1,25,8,4,7,24,4,8,8,8,16],p [r4,r5,r6,r37,r8,r19,r81,r11,r13,r40,r123] [1,25,8,4,7,24,4,8,8,8,16],p [r4,r5,r6,r37,r8,r111,r19,r10,r47,r40,r32] [1,25,8,12,7,8,24,4,8,24,16],p [r4,r5,r6,r37,r45,r8,r18,r19,r47,r13,r40,r123] [1,21,8,4,8,7,4,24,8,8,8,12],p [r4,r5,r6,r37,r8,r63,r81,r133,r47,r13,r104,r71] [1,25,8,4,7,32,4,16,8,8,24,8],p [r4,r6,r37,r45,r8,r111,r63,r11,r75,r13,r71,r44] [1,8,8,8,7,12,16,8,24,4,16,49],p [r4,r5,r6,r37,r45,r149,r142,r11,r15,r150,r22] [1,13,2,3,8,3,2,8,6,6,9],p [r4,r5,r6,r45,r163,r149,r142,r11,r13,r15,r126] [1,13,2,8,3,6,2,8,12,6,24],p [r4,r5,r6,r37,r45,r142,r11,r75,r13,r150,r168,r169] [2,98,16,9,16,7,16,48,15,18,24,15],p [r4,r5,r6,r141,r189,r190,r187,r191,r75,r13,r15,r173] [3,23,8,23,4,16,12,24,8,36,16,40],p [r4,r5,r6,r141,r181,r189,r187,r191,r13,r15,r192,r193] [3,15,8,7,8,4,28,24,44,16,24,32],p [r4,r141,r189,r190,r187,r67,r191,r194,r75,r13,r15,r114] [1,13,4,8,4,11,8,24,3,12,8,8],p [r4,r5,r6,r64,r185,r187,r198,r75,r13,r203,r46,r197] [1,42,8,3,4,7,8,24,15,6,16,6],p [r4,r5,r6,r214,r189,r19,r198,r13,r215,r36,r197,r26] [1,25,8,7,12,24,8,12,8,16,56,20],p [r4,r6,r189,r190,r187,r191,r75,r13,r15,r223,r44,r26] [6,16,8,9,24,48,16,72,32,12,69,23],p [r4,r5,r6,r40,r45,r141,r229,r11,r13,r15,r143] [1,13,2,8,8,9,8,8,12,6,6],p [r4,r6,r40,r45,r141,r229,r11,r13,r15,r44,r272] [1,2,8,8,9,8,8,12,6,13,6],p [r2,r85,r338,r51,r339,r41,r340,r13,r341,r342,r167,r343] [1,1,2,1,1,7,3,1,1,16,2,2]]
@[reducible] def c11:List FQ.C:=[p [r2,r85,r86,r87,r62,r88,r40,r89,r13,r90,r48,r36] [1,2,2,4,2,1,1,1,2,1,8,4],p [r4,r5,r6,r40,r91,r45,r8,r81,r92,r47,r15,r93,r94] [1,13,2,2,12,4,3,2,2,8,6,6,24],p [r4,r5,r6,r40,r91,r8,r81,r61,r92,r62,r14,r15,r95] [1,12,2,3,12,1,4,8,3,8,1,6,24],p [r4,r5,r6,r7,r45,r8,r9,r47,r13,r14,r15,r101] [1,5,2,8,8,7,10,8,12,8,6,16],p [r4,r5,r6,r7,r8,r111,r10,r47,r13,r15,r114,r115] [1,13,2,12,7,10,4,8,12,6,2,24],p [r4,r5,r6,r7,r8,r19,r10,r47,r13,r118,r106,r26] [1,25,8,8,7,24,4,8,12,16,16,4],p [r4,r5,r6,r7,r8,r19,r10,r74,r62,r13,r15,r118] [3,43,8,8,21,8,12,28,24,36,16,16],p [r4,r5,r7,r8,r51,r10,r66,r67,r62,r13,r15,r118] [1,3,12,7,2,4,14,16,8,12,10,24],p [r4,r5,r6,r7,r45,r8,r111,r47,r13,r15,r101,r114] [1,13,2,8,8,7,10,8,12,6,16,2],p [r4,r5,r144,r45,r95,r51,r142,r11,r67,r13,r15,r145,r69] [4,33,18,32,18,1,14,32,36,48,33,21,36],p [r4,r5,r6,r37,r45,r180,r181,r11,r13,r15,r182,r183,r150] [1,17,4,8,8,7,8,8,12,4,4,56,16],p [r4,r5,r6,r40,r141,r185,r186,r187,r41,r67,r188,r13,r15] [3,27,4,12,11,4,12,8,8,8,24,36,20],p [r4,r6,r64,r141,r185,r195,r187,r188,r196,r75,r13,r197,r106] [1,8,45,87,4,45,4,8,172,24,57,90,16],p [r4,r5,r6,r37,r180,r181,r189,r187,r198,r15,r183,r40,r110] [3,31,8,44,9,8,4,12,24,16,72,88,28],p [r4,r5,r6,r163,r189,r19,r195,r187,r188,r13,r36,r126,r26] [1,19,8,1,12,24,2,4,8,12,16,8,14],p [r4,r5,r6,r37,r181,r189,r195,r187,r188,r198,r75,r36,r71] [2,82,16,29,5,24,3,8,12,4,43,32,58],p [r4,r5,r6,r37,r189,r195,r187,r188,r13,r15,r224,r71,r104] [6,53,16,23,8,9,24,48,49,32,12,46,16],p [r4,r5,r6,r40,r91,r45,r229,r11,r67,r15,r260,r261,r262] [2,20,1,7,24,16,7,16,12,15,15,6,48],p [r4,r5,r6,r37,r45,r180,r19,r11,r13,r15,r183,r288,r150] [1,17,4,8,8,7,8,8,4,4,56,4,16],p [r4,r5,r6,r40,r45,r229,r361,r11,r13,r15,r94,r362] [1,13,2,8,8,8,9,8,12,6,144,6],p [r4,r5,r6,r40,r45,r180,r229,r11,r15,r375,r22,r240] [1,13,2,2,8,3,2,8,6,6,12,24],p [r4,r5,r6,r40,r45,r199,r229,r300,r11,r67,r15,r22,r278] [1,11,2,4,8,1,4,2,8,8,6,12,8],p [r4,r315,r45,r317,r51,r11,r67,r13,r15,r376,r375,r377,r337] [1,7,8,7,3,8,20,12,11,14,15,7,17],p [r4,r5,r6,r40,r45,r199,r229,r11,r13,r15,r387,r278] [1,13,2,8,8,9,8,8,12,6,6,72],p [r4,r5,r6,r40,r91,r45,r229,r19,r11,r13,r224,r389,r393] [2,50,16,7,9,16,7,48,16,15,18,24,15],p [r4,r5,r6,r45,r163,r394,r395,r11,r13,r15,r393,r192] [1,13,2,8,9,8,8,8,12,6,6,72],p [r4,r5,r6,r40,r45,r180,r229,r11,r13,r15,r404,r405] [1,13,2,2,8,3,2,8,12,6,6,24],p [r4,r5,r6,r40,r45,r199,r229,r318,r11,r13,r15,r406] [3,29,6,16,24,3,16,2,24,32,18,24],p [r4,r6,r40,r91,r45,r229,r300,r11,r67,r13,r15,r224,r44] [2,4,7,3,16,7,3,16,12,21,12,6,23]]
@[reducible] def c12:List FQ.C:=[p [r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16] [1,5,2,12,7,10,4,8,24,12,8,6,96],p [r4,r5,r6,r17,r8,r18,r9,r19,r10,r11,r20,r21,r22] [1,5,8,8,7,20,4,24,4,8,16,64,12],p [r4,r5,r6,r17,r8,r18,r19,r10,r11,r20,r13,r43,r21] [1,9,8,8,7,16,24,4,8,16,12,4,64],p [r4,r64,r65,r8,r51,r66,r67,r62,r13,r15,r68,r69,r41] [1,2,10,7,3,17,20,8,14,11,20,4,8],p [r4,r5,r6,r37,r38,r8,r18,r19,r47,r13,r40,r70,r41] [1,9,8,4,12,7,16,24,8,8,8,24,8],p [r4,r5,r6,r7,r72,r8,r9,r10,r47,r13,r14,r15,r16] [1,5,2,12,24,7,10,4,8,12,8,6,48],p [r4,r5,r6,r7,r72,r45,r8,r9,r11,r13,r14,r15,r76] [1,5,2,8,16,8,7,10,8,12,8,6,32],p [r4,r5,r6,r17,r8,r74,r63,r81,r11,r20,r75,r13,r21] [1,49,8,16,7,20,16,4,8,32,24,12,128],p [r4,r5,r6,r7,r45,r8,r9,r47,r12,r13,r14,r15,r16] [1,5,2,8,8,7,10,8,16,12,8,6,64],p [r4,r5,r6,r17,r8,r74,r63,r81,r20,r47,r75,r13,r21] [1,49,8,16,7,20,16,4,32,8,24,12,128],p [r4,r5,r6,r17,r77,r8,r9,r81,r74,r62,r13,r15,r21] [1,13,2,2,4,7,2,2,8,8,12,6,8],p [r4,r5,r6,r17,r77,r8,r9,r74,r81,r62,r13,r15,r21] [1,13,2,2,4,7,2,8,2,8,12,6,8],p [r4,r5,r6,r7,r8,r111,r19,r10,r11,r12,r13,r15,r16] [3,43,8,36,21,28,8,12,24,72,36,16,288],p [r4,r5,r6,r17,r8,r18,r19,r11,r20,r13,r21,r41,r26] [1,9,8,12,7,16,24,8,24,12,96,8,4],p [r4,r5,r6,r17,r8,r18,r19,r10,r11,r20,r13,r21,r43] [1,9,8,8,7,16,24,4,8,16,12,64,4],p [r4,r6,r7,r8,r111,r19,r10,r11,r12,r13,r15,r16,r44] [3,8,36,21,28,8,12,24,72,36,16,288,43],p [r4,r6,r17,r8,r18,r19,r10,r11,r20,r13,r21,r26,r44] [1,8,8,7,16,24,4,8,16,12,64,4,9],p [r4,r5,r6,r7,r45,r8,r111,r47,r12,r13,r15,r16,r114] [1,13,2,8,8,7,10,8,16,12,6,64,2],p [r4,r5,r6,r7,r45,r8,r111,r62,r12,r13,r15,r16,r114] [1,13,2,8,8,7,10,8,16,12,6,64,2],p [r4,r5,r6,r7,r72,r8,r111,r10,r47,r13,r15,r9,r16] [1,13,2,12,24,7,8,4,8,12,6,2,48],p [r4,r5,r6,r37,r65,r8,r19,r10,r61,r62,r15,r40,r68] [3,43,8,36,8,21,8,12,8,24,16,72,16],p [r4,r5,r37,r38,r45,r8,r67,r47,r15,r129,r114,r71] [1,9,12,4,8,7,8,8,8,8,8,24],p [r4,r6,r37,r38,r45,r8,r18,r19,r47,r13,r40,r127,r70] [1,8,4,21,8,7,25,24,8,8,8,9,42],p [r4,r5,r6,r7,r72,r45,r8,r111,r11,r75,r13,r15,r76] [3,51,8,24,48,24,21,28,24,8,36,16,96],p [r4,r5,r6,r37,r38,r8,r63,r81,r11,r75,r15,r71,r140] [1,25,4,12,8,7,4,4,8,8,4,24,16],p [r4,r37,r151,r45,r152,r51,r142,r11,r67,r13,r15,r94,r150,r153] [2,16,7,16,7,6,7,16,40,8,22,14,32,27],p [r4,r5,r6,r144,r154,r45,r95,r142,r11,r13,r15,r156,r168,r170] [2,26,4,9,18,16,9,7,16,24,12,36,9,6],p [r4,r5,r6,r144,r171,r95,r142,r11,r13,r15,r172,r173,r168,r170] [2,26,4,9,16,9,7,16,24,12,32,34,9,6],p [r4,r5,r6,r37,r199,r181,r189,r200,r187,r201,r15,r202,r40,r110] [3,25,8,44,3,8,4,6,12,24,16,24,88,34],p [r4,r6,r64,r199,r189,r200,r187,r201,r75,r13,r15,r202,r220,r197] [3,8,23,69,4,39,12,24,8,59,16,552,132,46],p [r4,r5,r6,r37,r180,r189,r201,r75,r13,r15,r227,r228,r126,r183] [3,51,8,28,21,4,24,8,8,16,24,24,56,168],p [r4,r5,r6,r37,r199,r189,r200,r187,r201,r75,r13,r15,r126,r202] [3,33,8,10,3,4,6,12,24,8,26,16,20,24]]
@[reducible] def c13:List FQ.C:=[p [r2,r85,r230,r231,r5,r62,r232,r233,r95,r234,r13,r235,r98,r69] [3,5,2,6,2,1,3,4,7,3,5,1,10,16],p [r2,r85,r230,r241,r5,r62,r242,r95,r243,r234,r13,r235,r244,r98] [3,5,2,4,2,1,3,7,6,3,5,1,8,10],p [r2,r85,r230,r231,r5,r62,r232,r40,r248,r249,r13,r250,r98,r183] [3,5,2,6,2,1,3,7,4,3,5,1,10,16],p [r4,r144,r45,r273,r95,r51,r11,r67,r13,r15,r173,r274,r44,r268] [1,8,8,7,8,2,8,16,12,10,16,56,3,14],p [r4,r5,r6,r37,r45,r180,r289,r290,r11,r104,r183,r288,r150] [1,25,8,12,8,15,4,4,8,24,120,12,24],p [r2,r85,r230,r5,r41,r328,r329,r95,r234,r13,r330,r71,r167,r331] [3,5,2,2,1,3,6,7,3,5,1,96,10,4],p [r4,r5,r6,r40,r151,r45,r152,r229,r11,r13,r335,r349,r350,r104] [2,50,16,7,24,16,24,7,16,24,33,48,39,48],p [r4,r5,r6,r40,r91,r45,r273,r229,r11,r15,r365,r368,r355] [1,13,2,2,12,8,3,2,8,6,24,6,24],p [r4,r5,r6,r144,r45,r95,r181,r381,r382,r11,r13,r383,r384,r377] [1,25,8,6,8,6,24,2,2,8,36,18,12,3],p [r4,r5,r6,r315,r45,r317,r181,r289,r290,r11,r13,r385,r375,r377] [1,25,8,12,8,12,24,16,16,8,36,24,36,39],p [r4,r5,r6,r144,r154,r45,r95,r11,r13,r15,r389,r396,r397,r220] [1,13,2,8,16,8,8,8,12,6,8,10,7,32]]
@[reducible] def c14:List FQ.C:=[p [r4,r5,r6,r37,r38,r8,r18,r19,r11,r39,r13,r40,r41,r42] [1,9,8,4,12,7,16,24,8,24,8,8,8,96],p [r4,r6,r37,r38,r8,r18,r19,r10,r11,r39,r13,r40,r44,r42] [1,8,4,8,7,16,24,4,8,16,8,8,9,64],p [r4,r5,r6,r37,r38,r8,r18,r19,r39,r47,r13,r40,r41,r42] [1,9,8,4,12,7,16,24,24,8,8,8,8,96],p [r4,r5,r6,r7,r77,r8,r9,r11,r78,r13,r14,r15,r79,r80] [1,5,2,8,8,7,10,8,24,12,8,6,96,16],p [r4,r5,r6,r37,r38,r8,r18,r19,r81,r11,r39,r13,r40,r42] [1,9,8,4,16,7,16,24,4,8,32,8,8,128],p [r4,r5,r6,r37,r38,r8,r18,r19,r81,r47,r39,r13,r40,r42] [1,9,8,4,16,7,16,24,4,8,32,8,8,128],p [r4,r5,r6,r37,r38,r84,r8,r19,r63,r62,r15,r40,r42] [1,17,4,12,4,8,7,8,4,8,4,24,16],p [r4,r5,r6,r37,r38,r84,r8,r81,r47,r75,r13,r15,r42,r71] [3,51,8,28,8,16,21,4,24,8,8,16,32,56],p [r4,r5,r6,r37,r38,r8,r18,r19,r81,r39,r47,r13,r40,r42] [1,9,8,4,16,7,16,24,4,32,8,8,8,128],p [r4,r5,r6,r37,r38,r8,r18,r19,r10,r11,r39,r40,r110,r42] [1,9,8,12,8,7,16,24,4,8,16,24,8,64],p [r4,r6,r37,r38,r8,r18,r19,r81,r11,r39,r13,r40,r127,r42] [1,8,4,25,7,25,24,4,8,50,8,8,9,200],p [r4,r6,r37,r38,r8,r18,r81,r47,r39,r13,r15,r40,r42,r114] [1,2,10,19,7,13,4,8,38,2,6,20,152,15],p [r4,r5,r37,r38,r8,r81,r128,r67,r62,r15,r40,r42,r114] [1,9,12,8,7,4,16,8,8,8,24,64,8],p [r4,r5,r37,r38,r84,r8,r67,r62,r15,r40,r42,r114] [1,9,12,4,8,7,8,8,8,24,16,8],p [r4,r5,r6,r37,r38,r84,r8,r63,r19,r47,r15,r71,r132] [1,17,4,12,4,8,7,4,8,8,4,24,16],p [r4,r5,r6,r37,r38,r84,r8,r63,r11,r75,r15,r132,r126] [1,25,4,12,4,8,7,4,8,8,4,16,24],p [r4,r5,r6,r144,r154,r45,r155,r95,r142,r11,r13,r156,r104,r157,r158] [1,25,8,6,12,8,3,6,2,8,12,24,24,18,24],p [r4,r5,r6,r40,r263,r45,r155,r21,r229,r11,r13,r183,r104,r158,r157] [1,25,8,2,6,8,3,6,2,8,12,12,24,24,18],p [r4,r6,r40,r263,r45,r141,r21,r229,r11,r270,r67,r15,r271,r44,r22] [5,4,28,12,40,21,12,28,40,24,24,36,96,53,60],p [r4,r6,r40,r91,r275,r45,r276,r229,r11,r75,r277,r227,r278,r44,r29] [2,16,7,33,24,16,24,7,16,48,39,48,66,98,9],p [r4,r144,r45,r273,r95,r51,r11,r279,r67,r13,r15,r280,r274,r271,r44] [1,8,8,7,8,2,8,16,16,12,10,14,56,64,3],p [r4,r5,r144,r154,r45,r95,r51,r291,r292,r11,r13,r15,r107,r156,r145] [4,33,18,36,32,18,1,14,14,32,48,33,36,72,21],p [r4,r6,r40,r151,r159,r312,r141,r152,r229,r300,r11,r67,r13,r313,r314] [1,8,9,12,8,16,11,12,9,25,8,76,12,48,39],p [r4,r5,r6,r315,r171,r316,r155,r317,r318,r19,r11,r13,r227,r319,r158] [5,45,40,60,40,80,99,60,16,120,40,28,240,36,792],p [r4,r315,r171,r155,r317,r11,r67,r13,r15,r335,r44,r310,r336,r337] [1,4,8,7,4,8,8,12,8,12,9,56,16,8],p [r4,r6,r144,r45,r273,r95,r11,r279,r13,r335,r355,r44,r310,r104,r348] [1,8,4,8,7,4,8,8,12,4,56,25,32,24,16],p [r4,r5,r40,r263,r308,r45,r21,r51,r229,r11,r67,r13,r15,r363,r364] [4,33,14,18,36,32,18,1,14,32,36,48,33,72,21],p [r4,r5,r6,r37,r151,r159,r152,r300,r318,r11,r13,r15,r223,r397,r398] [5,65,20,32,20,40,20,10,2,40,24,20,64,43,80]]
@[reducible] def c15:List FQ.C:=[p [r4,r5,r6,r37,r151,r159,r45,r160,r152,r11,r13,r15,r161,r150,r104,r162] [3,43,8,28,4,8,16,21,4,24,8,16,16,56,8,168],p [r4,r40,r236,r237,r238,r45,r141,r42,r51,r229,r67,r62,r13,r15,r239,r240] [1,17,19,10,20,8,27,10,3,17,20,8,31,11,40,38],p [r4,r5,r6,r37,r151,r45,r155,r152,r295,r62,r75,r13,r15,r192,r158,r296] [3,51,8,28,4,24,21,4,8,24,8,8,16,56,168,32],p [r4,r5,r6,r37,r151,r159,r45,r160,r152,r300,r62,r13,r15,r192,r162,r301] [1,14,3,8,2,4,4,7,2,1,8,4,5,16,56,8],p [r4,r5,r6,r40,r263,r308,r45,r309,r21,r229,r11,r67,r13,r15,r310,r311] [5,53,4,28,12,24,40,21,12,28,40,24,60,36,48,168],p [r4,r5,r6,r40,r236,r237,r344,r42,r229,r11,r13,r345,r346,r347,r104,r348] [2,50,16,7,6,15,16,15,7,16,30,46,12,32,48,39],p [r4,r5,r6,r40,r236,r275,r344,r276,r229,r300,r11,r13,r346,r358,r347,r107] [2,11,16,7,45,24,16,24,7,39,16,69,90,32,32,108],p [r4,r6,r40,r236,r275,r45,r276,r229,r300,r318,r11,r359,r67,r13,r346,r360] [4,32,36,90,48,32,48,36,45,11,32,96,84,116,180,384],p [r4,r5,r6,r40,r91,r237,r344,r42,r229,r11,r67,r13,r15,r365,r366,r367] [2,24,3,7,7,2,16,2,7,16,4,17,13,14,32,20]]
@[reducible] def c16:List FQ.C:=[p [r4,r5,r6,r37,r151,r159,r160,r152,r181,r293,r294,r11,r75,r15,r161,r162,r150] [1,21,4,16,4,8,15,4,4,4,4,8,4,4,16,120,32],p [r4,r5,r6,r37,r151,r159,r160,r152,r19,r47,r304,r13,r15,r192,r162,r301,r305] [3,43,8,28,4,24,21,4,8,24,16,8,16,56,168,48,64],p [r4,r5,r6,r37,r263,r159,r21,r306,r307,r47,r67,r304,r13,r15,r192,r301,r305] [2,24,3,7,2,16,2,7,7,16,4,20,17,13,14,32,80],p [r4,r5,r6,r37,r151,r159,r312,r160,r152,r181,r293,r294,r11,r313,r162,r192] [1,25,8,36,12,8,16,39,12,24,16,16,8,48,312,72]]
end _FC829
private theorem _k0:FQ.allOk 1 _FC829.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FC829.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _FC829.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _FC829.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _FC829.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _FC829.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _FC829.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _FC829.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _FC829.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 10 _FC829.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _FC829.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 12 _FC829.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 13 _FC829.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 13 _FC829.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 14 _FC829.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 15 _FC829.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _FC829.c16=true:=by decide +kernel
end _FQCerts

set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem fru3hi70 (mid:Middle69 i v k r e w g a)
 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y)
 (adj:g=0 → u%4=3 → -1≤y) :
  0≤12*k+8*r-12*e-4*w-7*g+33*i-8*b-24*v+4*(2*D)+8*y:=by
 obtain ⟨st,an,zn,gd0,zd4,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd0 zd4
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have hu0:=h0z g0
  have hu3:=adj g0
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*(u-z/2)-k+r-w ∧ 0≤ -(2*(u-z/2)-k+r-w):=by clear * - ord zd4;omega
  have h13: 0≤ D+(u-z/2)-2*((u-z/2)/2):=by clear * - lo zd4;omega
  have h14: 0≤ (u-z/2)-2*((u-z/2)/2) ∧ 0≤ 1-(u-z/2)+2*((u-z/2)/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g ∧ 0≤ -(g):=by clear * - g0;omega
  have h17: 0≤ r+i-w:=by clear * - wi;omega
  have h18: 0≤ w ∨ 0≤ k+w:=by clear * - zero;omega
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ 2*D+k-r+w ∨ 0≤ 2*D-k+r-w:=by clear * - zl;omega
  have h22: 0≤ -v ∨ 0≤ k-1+2*w ∧ 0≤ 1-2*w-k ∨ 0≤ 2*k-2-r+2*w:=by clear * - mt iv ii;omega
  have h23: 0≤ -r ∨ 0≤ r-2 ∨ 0≤ -w ∨ 0≤ w-2:=by clear * - avoid;omega
  have h24: 0≤ k-a-2*g+2*w ∨ 0≤ 2*k-r+2*w:=by clear * - ms;omega
  have h27: 0≤ y+2:=by clear * - hl;omega
  have h28: 0≤ (u-z/2)-4*((u-z/2)/4) ∧ 0≤ 3-(u-z/2)+4*((u-z/2)/4):=by clear * - ii;omega
  have h29: 0≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0≤ y+1:=by clear * - hu1 zd4;omega
  have h30: 0≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0≤ y:=by clear * - hu0 zd4;omega
  have h31: 0≤ 4*((u-z/2)/4)-(u-z/2)+2 ∨ 0≤ y+1:=by clear * - hu3 zd4;omega
  have h32: 0≤ k-r+w-1 ∨ 0≤ -1-k+r-w ∨ 0≤ y:=by clear * - hu0 zd4 ord;omega
  by_contra! bad64
  have bad: 0≤ -1-(12*k+8*r-12*e-4*w-7*g+33*i-8*b-24*v+4*(2*D)+8*y):=by clear * - bad64;omega
  rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
  ·exact FQ.f3 _k2 0 h11.2 h6 h7 hh0
  ·rcases h18 with h18|h18
   ·rcases h21 with h21|h21
    ·rcases h19 with h19|h19
     ·rcases h31 with h31|h31
      ·rcases h29 with h29|h29
       ·rcases lt_or_ge ((u-z/2)/4) (0) with hh7|hh7
        ·exact FQ.f13 _k12 0 bad h0 h1 h12.1 h16.2 h18 h21 h27 h31 h6 h8 h9 hh7
        ·rcases lt_or_ge e (1) with hh8|hh8
         ·exact FQ.f13 _k12 1 bad h0 h1 h12.2 h16.2 h17 h18 h19 h21 h27 h29 hh7 hh8
         ·rcases lt_or_ge k (3) with hh9|hh9
          ·rcases lt_or_ge i (1) with hh10|hh10
           ·rcases lt_or_ge r (3) with hh11|hh11
            ·rcases lt_or_ge D (0) with hh12|hh12
             ·rcases h23 with h23|h23|h23|h23
              ·exact FQ.f3 _k2 1 h11.1 h23 hh0 hh8
              ·rcases lt_or_ge ((r-e)/2) (1) with hh14|hh14
               ·exact FQ.f3 _k2 2 h11.2 h23 h6 hh14
               ·exact FQ.f3 _k2 3 h11.1 hh11 hh14 hh8
              ·exact FQ.f6 _k5 0 h11.1 h21 h23 hh0 hh12 hh8 hh9
              ·rcases lt_or_ge ((r-e)/2) (1) with hh14|hh14
               ·exact FQ.f5 _k4 0 h11.2 h17 h23 h6 hh10 hh14
               ·exact FQ.f3 _k2 3 h11.1 hh11 hh14 hh8
             ·exact FQ.f14 _k14 0 bad h0 h1 h11.1 h12.2 h16.2 h17 h19 h27 h29 h6 hh0 hh12 hh7
            ·exact FQ.f13 _k12 2 bad h0 h1 h12.2 h16.2 h17 h19 h21 h27 h29 h6 hh11 hh7
           ·exact FQ.f14 _k14 1 bad h1 h11.1 h12.2 h16.2 h17 h19 h21 h27 h29 h6 hh0 hh10 hh7
          ·exact FQ.f11 _k10 0 bad h0 h1 h11.1 h15 h16.2 h17 h19 h27 h6 hh0 hh9
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·rcases lt_or_ge D (0) with hh8|hh8
         ·exact FQ.f11 _k10 1 bad h0 h1 h11.1 h16.2 h17 h19 h21 h29 h6 hh0 hh8
         ·rcases lt_or_ge i (1) with hh9|hh9
          ·rcases lt_or_ge ((u-z/2)/2) (0) with hh10|hh10
           ·exact FQ.f9 _k8 0 h11.2 h12.1 h14.2 h18 h6 h8 hh10 hh7 hh9
           ·rcases lt_or_ge (u-z/2) (1) with hh11|hh11
            ·rcases h32 with h32|h32|h32
             ·exact FQ.f5 _k4 1 h12.1 h32 hh11
             ·exact FQ.f6 _k5 1 h12.2 h14.1 h32 hh10
             ·rcases h23 with h23|h23|h23|h23
              ·exact FQ.f11 _k10 2 bad h0 h1 h11.1 h16.2 h19 h21 h23 h32 h9 hh0 hh8
              ·exact FQ.f3 _k2 2 h11.2 h23 h6 hh7
              ·exact FQ.f11 _k10 3 bad h0 h1 h11.1 h16.2 h19 h21 h23 h32 h9 hh0
              ·exact FQ.f13 _k12 3 bad h11.2 h12.1 h16.2 h2 h23 h3 h32 h6 h9 hh11 hh7 hh8
            ·exact FQ.f13 _k12 4 bad h0 h1 h11.1 h12.2 h16.2 h17 h19 h29 h6 hh0 hh11 hh8
          ·exact FQ.f11 _k10 4 bad h1 h11.1 h16.2 h19 h21 h29 h6 h9 hh0 hh8 hh9
        ·exact FQ.f11 _k10 5 bad h0 h1 h11.1 h16.2 h17 h19 h21 h29 h6 h9 hh7
      ·rcases lt_or_ge D (0) with hh5|hh5
       ·exact FQ.f11 _k10 1 bad h0 h1 h11.1 h16.2 h17 h19 h21 h31 h6 hh0 hh5
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh6|hh6
        ·exact FQ.f13 _k12 5 bad h0 h1 h12.1 h14.2 h16.2 h18 h21 h31 h6 h8 h9 hh6
        ·rcases lt_or_ge ((u-z/2)/4) (0) with hh7|hh7
         ·exact FQ.f4 _k3 0 h14.1 h28.2 hh6 hh7
         ·rcases h30 with h30|h30
          ·exact FQ.f14 _k14 2 bad h0 h1 h11.1 h12.2 h16.2 h17 h19 h30 h31 h6 hh0 hh5 hh7
          ·rcases h23 with h23|h23|h23|h23
           ·exact FQ.f11 _k10 2 bad h0 h1 h11.1 h16.2 h19 h21 h23 h30 h9 hh0 hh5
           ·exact FQ.f10 _k9 0 bad h0 h1 h16.2 h19 h21 h23 h30 h6 h9 hh5
           ·exact FQ.f11 _k10 3 bad h0 h1 h11.1 h16.2 h19 h21 h23 h30 h9 hh0
           ·exact FQ.f10 _k9 1 bad h0 h1 h16.2 h17 h23 h30 h6 h9 hh5
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·exact FQ.f3 _k2 2 h11.2 h19.1 h6 hh4
      ·exact FQ.f11 _k10 6 bad h0 h1 h11.1 h16.2 h19.2 h21 h27 h4 h9 hh4
    ·rcases h31 with h31|h31
     ·rcases h29 with h29|h29
      ·rcases lt_or_ge ((u-z/2)/4) (0) with hh5|hh5
       ·rcases lt_or_ge ((u-z/2)/2) (-1) with hh6|hh6
        ·exact FQ.f13 _k12 6 bad h0 h1 h12.1 h14.2 h15 h16.2 h18 h27 h6 h8 h9 hh6
        ·exact FQ.f14 _k14 3 bad h0 h1 h12.1 h13 h16.2 h18 h27 h31 h6 h8 h9 hh5 hh6
       ·rcases h19 with h19|h19
        ·exact FQ.f14 _k14 4 bad h0 h1 h11.1 h12.2 h16.2 h17 h19 h21 h27 h29 h6 hh0 hh5
        ·exact FQ.f13 _k12 7 bad h0 h1 h12.2 h16.2 h19.1 h19.2 h21 h27 h29 h4 h6 hh5
      ·rcases lt_or_ge ((u-z/2)/4) (0) with hh5|hh5
       ·exact FQ.f13 _k12 8 bad h0 h1 h12.1 h15 h16.2 h18 h29 h31 h6 h8 h9 hh5
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh6|hh6
        ·exact FQ.f4 _k3 1 h14.2 h28.1 hh5 hh6
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·rcases h30 with h30|h30
          ·rcases h19 with h19|h19
           ·exact FQ.f14 _k14 5 bad h0 h1 h11.1 h12.2 h16.2 h17 h19 h21 h29 h30 h6 hh0 hh5
           ·exact FQ.f3 _k2 2 h11.2 h19.1 h6 hh7
          ·rcases h23 with h23|h23|h23|h23
           ·exact FQ.f11 _k10 7 bad h0 h1 h11.1 h16.2 h18 h21 h23 h30 h8 h9 hh0
           ·exact FQ.f3 _k2 2 h11.2 h23 h6 hh7
           ·rcases h19 with h19|h19
            ·exact FQ.f14 _k14 6 bad h0 h1 h11.1 h12.2 h13 h16.2 h19 h23 h30 h9 hh0 hh6
            ·exact FQ.f3 _k2 2 h11.2 h19.1 h6 hh7
           ·exact FQ.f11 _k10 8 bad h11.2 h16.2 h17 h21 h23 h3 h30 h6 h9 hh7
         ·exact FQ.f14 _k14 7 bad h0 h1 h11.1 h12.2 h13 h16.2 h21 h29 h4 h6 h9 hh6 hh7
     ·rcases lt_or_ge r (3) with hh4|hh4
      ·rcases h24 with h24|h24
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·exact FQ.f12 _k11 0 h10 h11.2 h12.1 h14.2 h16.1 h24 h3 h4 h6 h8 hh6 hh7
         ·exact FQ.f12 _k11 1 bad h0 h1 h10 h11.1 h15 h16.2 h21 h24 h31 h9 hh4 hh7
        ·rcases lt_or_ge ((u-z/2)/4) (0) with hh7|hh7
         ·exact FQ.f4 _k3 0 h14.1 h28.2 hh6 hh7
         ·rcases h30 with h30|h30
          ·rcases h19 with h19|h19
           ·exact FQ.f14 _k14 8 bad h0 h1 h11.1 h12.2 h16.2 h17 h19 h21 h30 h31 h6 hh0 hh7
           ·exact FQ.f13 _k12 9 bad h0 h1 h12.2 h16.2 h19.1 h19.2 h21 h30 h31 h4 h6 hh7
          ·rcases h23 with h23|h23|h23|h23
           ·exact FQ.f12 _k11 2 bad h0 h1 h10 h11.1 h16.2 h21 h23 h24 h30 h8 h9 hh0
           ·exact FQ.f13 _k12 10 bad h0 h1 h12.2 h13 h16.2 h18 h21 h23 h30 h6 h9 hh6
           ·rcases h19 with h19|h19
            ·exact FQ.f14 _k14 6 bad h0 h1 h11.1 h12.2 h13 h16.2 h19 h23 h30 h9 hh0 hh6
            ·exact FQ.f13 _k12 11 bad h0 h1 h12.2 h13 h16.2 h18 h19.1 h21 h30 h6 h9 hh6
           ·exact FQ.f10 _k9 2 bad h0 h16.2 h17 h21 h23 h3 h30 h6 h9
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh6|hh6
        ·exact FQ.f6 _k5 2 h12.1 h14.2 h24 hh4 hh6
        ·rcases lt_or_ge ((u-z/2)/4) (0) with hh7|hh7
         ·exact FQ.f4 _k3 0 h14.1 h28.2 hh6 hh7
         ·rcases h30 with h30|h30
          ·rcases h19 with h19|h19
           ·exact FQ.f14 _k14 8 bad h0 h1 h11.1 h12.2 h16.2 h17 h19 h21 h30 h31 h6 hh0 hh7
           ·exact FQ.f13 _k12 9 bad h0 h1 h12.2 h16.2 h19.1 h19.2 h21 h30 h31 h4 h6 hh7
          ·rcases h23 with h23|h23|h23|h23
           ·exact FQ.f11 _k10 9 bad h0 h1 h11.1 h16.2 h18 h21 h23 h24 h30 h9 hh0
           ·exact FQ.f13 _k12 10 bad h0 h1 h12.2 h13 h16.2 h18 h21 h23 h30 h6 h9 hh6
           ·rcases h19 with h19|h19
            ·exact FQ.f14 _k14 6 bad h0 h1 h11.1 h12.2 h13 h16.2 h19 h23 h30 h9 hh0 hh6
            ·exact FQ.f13 _k12 11 bad h0 h1 h12.2 h13 h16.2 h18 h19.1 h21 h30 h6 h9 hh6
           ·exact FQ.f10 _k9 2 bad h0 h16.2 h17 h21 h23 h3 h30 h6 h9
      ·rcases lt_or_ge i (1) with hh6|hh6
       ·rcases lt_or_ge D (0) with hh7|hh7
        ·rcases lt_or_ge (u-z/2) (-1) with hh8|hh8
         ·exact FQ.f12 _k11 3 bad h0 h1 h12.1 h15 h16.2 h18 h31 h6 h8 h9 hh8
         ·rcases lt_or_ge k (1) with hh9|hh9
          ·exact FQ.f8 _k7 0 h12.2 h2 h3 h9 hh4 hh6 hh8 hh9
          ·rcases lt_or_ge v (1) with hh10|hh10
           ·exact FQ.f10 _k9 3 bad h0 h1 h16.2 h21 h31 h6 hh10 hh4 hh9
           ·exact FQ.f10 _k9 4 bad h0 h16.2 h18 h2 h21 h31 h6 h9 hh10 hh7
        ·exact FQ.f10 _k9 5 bad h0 h1 h16.2 h18 h31 h6 h9 hh4 hh7
       ·exact FQ.f10 _k9 6 bad h1 h15 h16.2 h18 h31 h6 h9 hh4 hh6
   ·rcases h19 with h19|h19
    ·rcases lt_or_ge k (3) with hh3|hh3
     ·rcases h31 with h31|h31
      ·rcases h21 with h21|h21
       ·rcases lt_or_ge r (1) with hh7|hh7
        ·rcases h30 with h30|h30
         ·rcases lt_or_ge ((u-z/2)/4) (0) with hh9|hh9
          ·exact FQ.f6 _k5 3 h12.1 h18 h31 hh7 hh9
          ·exact FQ.f14 _k14 9 bad h0 h1 h11.1 h12.2 h16.2 h17 h19 h21 h27 h30 hh0 hh7 hh9
         ·exact FQ.f11 _k10 10 bad h0 h1 h11.1 h16.2 h17 h19 h21 h30 h9 hh0 hh7
        ·rcases lt_or_ge e (1) with hh8|hh8
         ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
          ·exact FQ.f3 _k2 4 h11.2 hh7 hh8 hh9
          ·exact FQ.f11 _k10 11 bad h0 h1 h11.1 h16.2 h17 h19 h21 h27 h9 hh8 hh9
         ·rcases lt_or_ge i (1) with hh9|hh9
          ·rcases h29 with h29|h29
           ·rcases lt_or_ge ((u-z/2)/4) (0) with hh11|hh11
            ·exact FQ.f13 _k12 12 bad h0 h1 h12.1 h16.2 h18 h19 h21 h27 h31 h6 h9 hh11
            ·rcases lt_or_ge r (3) with hh12|hh12
             ·rcases lt_or_ge D (0) with hh13|hh13
              ·rcases h23 with h23|h23|h23|h23
               ·exact FQ.f1 _k0 0 h23 hh7
               ·rcases lt_or_ge ((r-e)/2) (1) with hh15|hh15
                ·exact FQ.f3 _k2 2 h11.2 h23 h6 hh15
                ·exact FQ.f3 _k2 3 h11.1 hh12 hh15 hh8
               ·exact FQ.f4 _k3 2 h21 h23 hh13 hh3 hh7
               ·rcases lt_or_ge ((r-e)/2) (1) with hh15|hh15
                ·exact FQ.f5 _k4 2 h11.2 h17 h23 h6 hh15 hh9
                ·exact FQ.f3 _k2 3 h11.1 hh12 hh15 hh8
              ·exact FQ.f13 _k12 13 bad h0 h1 h12.2 h16.2 h17 h19 h27 h29 h6 hh11 hh13 hh7
             ·exact FQ.f13 _k12 14 bad h0 h1 h12.2 h16.2 h17 h19 h21 h27 h29 h6 hh11 hh12
           ·rcases lt_or_ge k (2) with hh11|hh11
            ·rcases lt_or_ge (u-z/2) (1) with hh12|hh12
             ·rcases lt_or_ge k (1) with hh13|hh13
              ·rcases lt_or_ge (u-z/2) (0) with hh14|hh14
               ·exact FQ.f12 _k11 4 bad h0 h1 h12.1 h16.2 h18 h21 h29 h6 h9 hh13 hh14
               ·exact FQ.f8 _k7 1 h12.2 h2 h3 h9 hh13 hh14 hh7 hh9
              ·exact FQ.f12 _k11 5 bad h0 h1 h12.1 h16.2 h19 h21 h29 h6 hh12 hh13 hh7
             ·exact FQ.f6 _k5 4 h12.2 h17 hh11 hh12 hh9
            ·exact FQ.f10 _k9 7 bad h0 h1 h16.2 h17 h19 h21 h29 h6 hh11 hh7
          ·rcases h29 with h29|h29
           ·rcases lt_or_ge ((u-z/2)/4) (0) with hh11|hh11
            ·exact FQ.f13 _k12 15 bad h1 h12.1 h16.2 h18 h19 h21 h27 h31 h6 h9 hh11 hh9
            ·exact FQ.f13 _k12 16 bad h1 h12.2 h16.2 h17 h19 h21 h27 h29 h6 hh11 hh7 hh9
           ·exact FQ.f10 _k9 8 bad h1 h16.2 h17 h19 h21 h29 h6 h9 hh7 hh9
       ·rcases lt_or_ge k (2) with hh7|hh7
        ·rcases h29 with h29|h29
         ·rcases lt_or_ge ((u-z/2)/4) (0) with hh9|hh9
          ·rcases lt_or_ge ((r-e)/2) (2) with hh10|hh10
           ·exact FQ.f8 _k7 2 h11.2 h12.1 h18 h31 h6 hh10 hh9
           ·exact FQ.f11 _k10 12 bad h0 h1 h11.1 h15 h16.2 h18 h19 h27 h6 h9 hh10
          ·exact FQ.f14 _k14 10 bad h1 h11.1 h12.2 h16.2 h17 h19 h21 h27 h29 h6 hh0 hh7 hh9
         ·rcases lt_or_ge k (1) with hh9|hh9
          ·rcases h30 with h30|h30
           ·rcases lt_or_ge ((u-z/2)/4) (0) with hh11|hh11
            ·exact FQ.f13 _k12 17 bad h0 h1 h12.1 h15 h16.2 h18 h29 h31 h6 h9 hh11 hh9
            ·exact FQ.f14 _k14 11 bad h1 h11.1 h12.2 h16.2 h17 h21 h29 h30 h6 h9 hh0 hh11 hh9
           ·rcases lt_or_ge ((u-z/2)/4) (0) with hh11|hh11
            ·exact FQ.f13 _k12 18 bad h0 h1 h12.1 h15 h16.2 h18 h30 h31 h6 h9 hh11 hh9
            ·exact FQ.f14 _k14 12 bad h0 h11.1 h12.2 h16.2 h21 h28.1 h3 h30 h9 hh0 hh11 hh9
          ·exact FQ.f11 _k10 13 bad h0 h1 h11.1 h16.2 h19 h21 h29 h6 hh0 hh9
        ·exact FQ.f11 _k10 14 bad h0 h1 h11.1 h16.2 h19 h21 h27 h6 hh0 hh7
      ·rcases lt_or_ge k (2) with hh5|hh5
       ·rcases lt_or_ge (u-z/2) (1) with hh6|hh6
        ·rcases h21 with h21|h21
         ·rcases lt_or_ge w (0) with hh8|hh8
          ·exact FQ.f11 _k10 15 bad h0 h1 h11.1 h16.2 h18 h19 h21 h31 hh0 hh8
          ·rcases lt_or_ge ((u-z/2)/2) (0) with hh9|hh9
           ·exact FQ.f13 _k12 19 bad h0 h1 h12.1 h14.2 h16.2 h18 h21 h31 h6 h9 hh8 hh9
           ·rcases h32 with h32|h32|h32
            ·exact FQ.f5 _k4 1 h12.1 h32 hh6
            ·exact FQ.f6 _k5 1 h12.2 h14.1 h32 hh9
            ·rcases h23 with h23|h23|h23|h23
             ·exact FQ.f13 _k12 20 bad h0 h1 h11.1 h12.1 h16.2 h19 h21 h23 h32 h9 hh0 hh6
             ·exact FQ.f12 _k11 6 bad h0 h1 h12.1 h16.2 h19 h21 h23 h32 h6 h9 hh6
             ·exact FQ.f11 _k10 3 bad h0 h1 h11.1 h16.2 h19 h21 h23 h32 h9 hh0
             ·exact FQ.f12 _k11 7 bad h0 h12.1 h16.2 h2 h21 h23 h3 h32 h6 h9 hh6
         ·rcases lt_or_ge k (1) with hh8|hh8
          ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
           ·rcases lt_or_ge ((u-z/2)/2) (0) with hh10|hh10
            ·exact FQ.f8 _k7 3 h11.2 h12.1 h14.2 h18 h6 hh10 hh9
            ·rcases h32 with h32|h32|h32
             ·exact FQ.f5 _k4 1 h12.1 h32 hh6
             ·exact FQ.f6 _k5 1 h12.2 h14.1 h32 hh10
             ·exact FQ.f14 _k14 13 bad h0 h11.1 h12.2 h13 h16.2 h3 h32 h9 hh0 hh10 hh8
           ·rcases lt_or_ge (u-z/2) (-1) with hh10|hh10
            ·exact FQ.f12 _k11 8 bad h0 h1 h12.1 h15 h16.2 h18 h31 h6 h9 hh10 hh8
            ·exact FQ.f13 _k12 21 bad h0 h11.1 h12.2 h15 h16.2 h3 h31 h9 hh10 hh8 hh9
          ·exact FQ.f11 _k10 13 bad h0 h1 h11.1 h16.2 h19 h21 h31 h6 hh0 hh8
        ·exact FQ.f13 _k12 22 bad h1 h11.1 h12.2 h15 h16.2 h17 h19 h31 h6 hh0 hh5 hh6
       ·exact FQ.f11 _k10 16 bad h0 h1 h11.1 h15 h16.2 h17 h19 h31 h6 hh0 hh5
     ·exact FQ.f11 _k10 0 bad h0 h1 h11.1 h15 h16.2 h17 h19 h27 h6 hh0 hh3
    ·rcases lt_or_ge ((r-e)/2) (1) with hh3|hh3
     ·exact FQ.f3 _k2 2 h11.2 h19.1 h6 hh3
     ·rcases h21 with h21|h21
      ·exact FQ.f11 _k10 6 bad h0 h1 h11.1 h16.2 h19.2 h21 h27 h4 h9 hh3
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge ((u-z/2)/2) (-1) with hh6|hh6
        ·exact FQ.f13 _k12 23 bad h0 h1 h12.1 h14.2 h15 h16.2 h18 h27 h4 h6 h9 hh6
        ·rcases lt_or_ge ((r-e)/2) (2) with hh7|hh7
         ·rcases lt_or_ge (u-z/2) (0) with hh8|hh8
          ·rcases h31 with h31|h31
           ·rcases lt_or_ge ((u-z/2)/4) (0) with hh10|hh10
            ·exact FQ.f8 _k7 4 h11.2 h12.1 h18 h31 h6 hh10 hh7
            ·exact FQ.f3 _k2 5 h28.1 hh10 hh8
           ·rcases h22 with h22|h22|h22
            ·exact FQ.f14 _k14 14 bad h0 h1 h11.1 h12.2 h13 h16.2 h19.2 h22 h31 h9 hh3 hh6
            ·rcases lt_or_ge v (1) with hh11|hh11
             ·exact FQ.f11 _k10 17 bad h0 h1 h11.1 h16.2 h19.2 h21 h22.1 h31 h6 hh11 hh3
             ·exact FQ.f10 _k9 9 h11.2 h12.1 h2 h22.1 h6 h9 hh11 hh5 hh7 hh8
            ·exact FQ.f7 _k6 0 h11.2 h12.1 h22 h6 hh7 hh8
          ·exact FQ.f13 _k12 24 bad h0 h1 h11.1 h12.2 h16.2 h19.2 h21 h27 h4 h9 hh3 hh8
         ·exact FQ.f14 _k14 15 bad h0 h1 h11.1 h12.2 h13 h16.2 h19.2 h27 h4 h9 hh6 hh7
       ·exact FQ.f11 _k10 18 bad h1 h11.1 h15 h16.2 h18 h19.2 h27 h4 h6 hh3 hh5
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*u-z-k+r-w ∧ 0≤ -(2*u-z-k+r-w):=by clear * - ord zd4;omega
  have h13: 0≤ D+u-2*(u/2):=by clear * - lo;omega
  have h14: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h21: 0≤ w+r-2*g ∨ 0≤ r+i-2*g:=by clear * - far;omega
  have h28: 0≤ y+2:=by clear * - hl;omega
  by_contra! bad64
  have bad: 0≤ -1-(12*k+8*r-12*e-4*w-7*g+33*i-8*b-24*v+4*(2*D)+8*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·rcases lt_or_ge w (7) with hh2|hh2
   ·exact FQ.f10 _k9 10 bad h0 h1 h15 h16 h21 h28 h6 h9 hh2
   ·rcases lt_or_ge u (1) with hh3|hh3
    ·exact FQ.f12 _k11 9 bad h0 h12.1 h15 h18.1 h2 h21 h28 h3 h6 h9 hh2 hh3
    ·rcases lt_or_ge ((r-e)/2) (4) with hh5|hh5
     ·exact FQ.f4 _k3 3 h11.2 h16 h20 h6 hh5
     ·rcases lt_or_ge e (1) with hh6|hh6
      ·exact FQ.f11 _k10 19 bad h0 h1 h11.1 h15 h20 h21 h28 h9 hh5 hh6
      ·rcases lt_or_ge v (1) with hh7|hh7
       ·rcases lt_or_ge k (4) with hh8|hh8
        ·exact FQ.f13 _k12 25 bad h11.1 h12.2 h15 h18.2 h2 h21 h28 h3 h6 h9 hh3 hh5 hh8
        ·rcases lt_or_ge (g/8) (2) with hh9|hh9
         ·rcases lt_or_ge (u/2) (1) with hh10|hh10
          ·exact FQ.f14 _k14 16 bad h0 h1 h12.1 h14.2 h15 h17.2 h18.1 h21 h28 h6 hh10 hh7 hh8 hh9
          ·exact FQ.f15 _k15 0 bad h0 h1 h11.1 h12.2 h13 h15 h17.2 h18.2 h28 h6 h9 hh10 hh5 hh7 hh9
         ·exact FQ.f11 _k10 20 bad h0 h1 h15 h17.1 h20 h21 h28 h6 h9 hh9
       ·rcases lt_or_ge k (6) with hh8|hh8
        ·exact FQ.f5 _k4 3 h2 h4 h9 hh2 hh7 hh8
        ·rcases lt_or_ge w (8) with hh9|hh9
         ·exact FQ.f11 _k10 21 bad h0 h1 h11.1 h15 h21 h28 h4 h6 hh5 hh8 hh9
         ·rcases lt_or_ge (u/2) (1) with hh10|hh10
          ·exact FQ.f13 _k12 26 bad h0 h1 h12.1 h14.2 h15 h18.1 h21 h28 h6 h9 hh10 hh8 hh9
          ·rcases lt_or_ge u (3) with hh11|hh11
           ·exact FQ.f13 _k12 27 bad h0 h1 h12.1 h13 h18.1 h21 h28 h6 h9 hh10 hh11 hh8 hh9
           ·rcases lt_or_ge k (7) with hh12|hh12
            ·exact FQ.f10 _k9 11 h11.1 h12.2 h18.2 h2 h4 h9 hh11 hh12 hh5 hh6 hh7
            ·rcases lt_or_ge (g/8) (2) with hh15|hh15
             ·exact FQ.f12 _k11 10 bad h0 h1 h11.1 h15 h17.2 h19 h28 h6 h9 hh12 hh15 hh5
             ·exact FQ.f11 _k10 20 bad h0 h1 h15 h17.1 h20 h21 h28 h6 h9 hh15
  ·exact FQ.f10 _k9 12 bad h0 h1 h15 h16 h21 h28 h4 h6 h8 h9
 ·have near:=hnu un np
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ k-r+w ∧ 0≤ -(k-r+w):=by clear * - kn;omega
  have h23: 0≤ -v ∨ 0≤ r-2:=by clear * - vr iv ii;omega
  have h24: 0≤ 2*n-a-2*g+w+r ∨ 0≤ 4*n-2*g+r+i:=by clear * - nv0;omega
  have h25: 0≤ r+i-g+2*D:=by clear * - lg;omega
  have h26: 0≤ D:=by clear * - lo un;omega
  have h34: 0≤ y-n+2:=by clear * - near;omega
  have h35: 0≤ 3-n ∨ 0≤ y-3:=by clear * - near;omega
  by_contra! bad64
  have bad: 0≤ -1-(12*k+8*r-12*e-4*w-7*g+33*i-8*b-24*v+4*(2*D)+8*y):=by clear * - bad64;omega
  rcases h24 with h24|h24
  ·exact FQ.f12 _k11 11 bad h0 h1 h10 h16 h20.2 h24 h25 h26 h3 h34 h6 h9
  ·rcases lt_or_ge n (3) with hh2|hh2
   ·exact FQ.f11 _k10 22 bad h0 h1 h16 h20.1 h24 h25 h34 h4 h6 h9 hh2
   ·rcases lt_or_ge D (2) with hh3|hh3
    ·exact FQ.f11 _k10 23 bad h0 h1 h16 h19 h20.1 h25 h34 h6 h9 hh2 hh3
    ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
     ·rcases h35 with h35|h35
      ·rcases lt_or_ge k (1) with hh6|hh6
       ·exact FQ.f11 _k10 24 bad h16 h20.1 h24 h25 h3 h34 h35 h4 h6 h9 hh6
       ·exact FQ.f12 _k11 12 bad h1 h11.2 h16 h20.2 h24 h25 h34 h35 h4 h6 hh4 hh6
      ·rcases lt_or_ge ((r-e)/2) (0) with hh8|hh8
       ·exact FQ.f3 _k2 0 h11.2 h6 h7 hh8
       ·rcases lt_or_ge r (1) with hh9|hh9
        ·rcases lt_or_ge (g/8) (2) with hh10|hh10
         ·exact FQ.f12 _k11 13 bad h0 h1 h11.1 h17.2 h19 h20.1 h25 h35 h9 hh10 hh8 hh9
         ·exact FQ.f13 _k12 28 bad h0 h1 h11.1 h17.1 h19 h20.1 h24 h25 h34 h9 hh10 hh8 hh9
        ·rcases lt_or_ge D (4) with hh10|hh10
         ·rcases lt_or_ge k (1) with hh11|hh11
          ·exact FQ.f10 _k9 13 bad h1 h16 h20.1 h25 h3 h35 h6 h9 hh10 hh11
          ·rcases lt_or_ge v (1) with hh12|hh12
           ·exact FQ.f10 _k9 14 bad h0 h1 h20.2 h25 h35 h6 h9 hh10 hh11 hh12
           ·rcases lt_or_ge ((r-e)/2) (1) with hh13|hh13
            ·exact FQ.f7 _k6 1 h11.2 h16 h25 h4 h6 hh10 hh12 hh13
            ·rcases lt_or_ge k (3) with hh14|hh14
             ·exact FQ.f8 _k7 5 h11.1 h19 h2 h20.1 h4 h9 hh12 hh13 hh14
             ·exact FQ.f11 _k10 25 bad h0 h1 h11.2 h20.2 h25 h35 h4 h6 hh10 hh14 hh4
         ·rcases lt_or_ge w (1) with hh11|hh11
          ·rcases h23 with h23|h23
           ·rcases lt_or_ge (g/8) (2) with hh13|hh13
            ·exact FQ.f11 _k10 26 bad h0 h1 h17.2 h20.1 h23 h35 h6 hh10 hh11 hh13 hh9
            ·exact FQ.f12 _k11 14 bad h0 h1 h17.1 h20.1 h23 h24 h25 h34 h6 hh11 hh13 hh9
           ·rcases lt_or_ge ((r-e)/2) (1) with hh13|hh13
            ·exact FQ.f3 _k2 2 h11.2 h23 h6 hh13
            ·exact FQ.f12 _k11 15 bad h0 h1 h11.1 h19 h20.1 h24 h25 h34 h35 h4 hh11 hh13
          ·rcases lt_or_ge g (9) with hh12|hh12
           ·exact FQ.f10 _k9 15 bad h0 h2 h20.2 h3 h35 h6 h9 hh10 hh11 hh12
           ·rcases lt_or_ge (g/8) (2) with hh13|hh13
            ·exact FQ.f2 _k1 0 h17.2 hh12 hh13
            ·rcases lt_or_ge n (8) with hh14|hh14
             ·exact FQ.f13 _k12 29 bad h1 h11.2 h17.1 h20.1 h24 h25 h34 h4 h6 h9 hh13 hh14 hh4
             ·rcases lt_or_ge ((r-e)/2) (1) with hh15|hh15
              ·rcases lt_or_ge i (1) with hh16|hh16
               ·exact FQ.f8 _k7 6 h11.2 h2 h20.2 h3 h6 h9 hh11 hh15 hh16
               ·exact FQ.f11 _k10 27 bad h1 h20.1 h24 h25 h34 h4 h6 h9 hh14 hh16 hh9
              ·rcases lt_or_ge v (1) with hh16|hh16
               ·exact FQ.f12 _k11 16 bad h0 h1 h11.1 h20.1 h24 h25 h34 h6 h9 hh14 hh15 hh16
               ·exact FQ.f8 _k7 7 h11.2 h2 h20.2 h4 h6 h9 hh11 hh16 hh4
     ·rcases lt_or_ge (g/8) (2) with hh5|hh5
      ·exact FQ.f13 _k12 30 bad h0 h1 h11.1 h17.2 h20.1 h34 h4 h6 h9 hh2 hh3 hh4 hh5
      ·exact FQ.f13 _k12 31 bad h0 h1 h11.1 h17.1 h20.1 h24 h25 h34 h4 h6 h9 hh4 hh5
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*u-z-k+r-w ∧ 0≤ -(2*u-z-k+r-w):=by clear * - ord zd4;omega
  have h13: 0≤ D+u-2*(u/2):=by clear * - lo;omega
  have h14: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0≤ 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0≤ 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - va iv ii;omega
  have h26: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h27: 0≤ y+2:=by clear * - hl;omega
  have h28: 0≤ u-4*(u/4) ∧ 0≤ 3-u+4*(u/4):=by clear * - ii;omega
  have h29: 0≤ u-4*(u/4)-1 ∨ 0≤ y+1:=by clear * - hu1;omega
  have h30: 0≤ y ∨ 0≤ g-9 ∨ 0≤ -u ∨ 0≤ u-4*(u/4)-2 ∨ 0≤ 4*(u/4)-u:=by clear * - hs ge gd0;omega
  by_contra! bad64
  have bad: 0≤ -1-(12*k+8*r-12*e-4*w-7*g+33*i-8*b-24*v+4*(2*D)+8*y):=by clear * - bad64;omega
  rcases lt_or_ge (g/16) (1) with hh0|hh0
  ·rcases lt_or_ge (u/2) (3) with hh1|hh1
   ·rcases lt_or_ge w (7) with hh2|hh2
    ·exact FQ.f11 _k10 28 bad h0 h1 h10 h15 h16 h20.1 h27 h6 h9 hh2
    ·rcases lt_or_ge ((r-e)/2) (3) with hh3|hh3
     ·rcases lt_or_ge (u/4) (1) with hh4|hh4
      ·exact FQ.f13 _k13 0 h10 h11.2 h12.1 h16 h18.1 h2 h20.1 h28.2 h3 h4 h6 h9 hh3 hh4
      ·rcases h30 with h30|h30|h30|h30|h30
       ·exact FQ.f15 _k15 1 bad h10 h11.2 h12.1 h14.2 h15 h16 h18.1 h2 h20.1 h3 h30 h6 h9 hh1 hh3
       ·exact FQ.f13 _k13 1 h10 h11.2 h12.1 h14.2 h18.1 h2 h20.1 h3 h30 h4 h6 h9 hh1 hh3
       ·exact FQ.f2 _k1 1 h28.1 h30 hh4
       ·exact FQ.f3 _k2 6 h14.2 h30 hh1 hh4
       ·rcases lt_or_ge (u/4) (2) with hh6|hh6
        ·exact FQ.f13 _k13 2 h10 h11.2 h12.1 h16 h18.1 h2 h20.1 h3 h30 h4 h6 h9 hh3 hh6
        ·exact FQ.f3 _k2 7 h14.2 h28.1 hh1 hh6
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·rcases lt_or_ge (u/4) (1) with hh5|hh5
       ·rcases lt_or_ge k (5) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·rcases lt_or_ge ((r-e)/2) (4) with hh8|hh8
          ·exact FQ.f10 _k9 16 h10 h11.2 h16 h2 h20.1 h3 h6 h9 hh6 hh7 hh8
          ·rcases lt_or_ge k (4) with hh9|hh9
           ·exact FQ.f5 _k4 4 h2 h3 h9 hh2 hh7 hh9
           ·rcases lt_or_ge r (9) with hh10|hh10
            ·exact FQ.f12 _k11 17 bad h0 h1 h10 h11.1 h15 h20.1 h27 h3 h9 hh10 hh6 hh8
            ·rcases lt_or_ge u (2) with hh11|hh11
             ·rcases lt_or_ge v (1) with hh13|hh13
              ·exact FQ.f14 _k14 17 bad h0 h1 h10 h12.1 h15 h17.2 h18.1 h20.1 h27 h6 hh11 hh13 hh4 hh9
              ·exact FQ.f5 _k4 5 h2 h9 hh13 hh2 hh6 hh7
             ·exact FQ.f8 _k7 8 h12.2 h18.2 h2 h3 h9 hh10 hh11 hh6 hh7
         ·rcases lt_or_ge e (1) with hh8|hh8
          ·exact FQ.f14 _k14 18 bad h1 h10 h12.1 h15 h16 h18.1 h20.1 h27 h28.2 h3 h9 hh5 hh7 hh8
          ·rcases lt_or_ge w (9) with hh9|hh9
           ·exact FQ.f11 _k10 29 bad h1 h10 h15 h16 h20.1 h27 h6 h9 hh7 hh9
           ·rcases lt_or_ge w (10) with hh10|hh10
            ·rcases lt_or_ge u (3) with hh11|hh11
             ·exact FQ.f13 _k13 3 bad h12.1 h15 h17.2 h18.1 h2 h27 h3 h6 h9 hh11 hh4 hh7 hh9
             ·exact FQ.f14 _k14 19 bad h1 h10 h11.1 h12.2 h15 h18.2 h20.1 h27 h4 hh10 hh11 hh3 hh7 hh8
            ·exact FQ.f14 _k14 20 bad h12.1 h15 h17.2 h18.1 h2 h27 h28.2 h3 h6 h9 hh10 hh4 hh5 hh7
        ·rcases lt_or_ge r (8) with hh7|hh7
         ·exact FQ.f8 _k7 9 h10 h12.1 h16 h18.1 h20.1 h28.2 hh5 hh6 hh7
         ·rcases lt_or_ge ((r-e)/2) (4) with hh8|hh8
          ·exact FQ.f3 _k2 8 h11.2 h6 hh7 hh8
          ·rcases h23 with h23|h23
           ·exact FQ.f12 _k11 18 bad h0 h1 h11.1 h15 h17.2 h23 h27 h6 h9 hh4 hh6 hh8
           ·rcases lt_or_ge v (1) with hh10|hh10
            ·exact FQ.f13 _k13 4 bad h0 h1 h11.1 h15 h17.2 h20.2 h23.2 h27 hh10 hh4 hh6 hh8
            ·rcases lt_or_ge (u/2) (1) with hh11|hh11
             ·exact FQ.f14 _k14 21 bad h0 h12.1 h14.2 h15 h18.1 h2 h20.1 h23.1 h27 h6 h9 hh10 hh11 hh2
             ·exact FQ.f16 _k16 0 bad h0 h1 h11.1 h12.2 h13 h17.2 h18.2 h19 h20.2 h23.2 h27 h4 h9 hh11 hh4 hh8
       ·rcases h29 with h29|h29
        ·rcases h30 with h30|h30|h30|h30|h30
         ·exact FQ.f15 _k15 2 bad h0 h1 h11.1 h12.2 h15 h17.2 h18.2 h29 h30 h4 h6 h9 hh3 hh4 hh5
         ·exact FQ.f2 _k1 2 h17.2 h30 hh4
         ·exact FQ.f2 _k1 3 h29 h30 hh5
         ·exact FQ.f3 _k2 6 h14.2 h30 hh1 hh5
         ·exact FQ.f2 _k1 4 h29 h30
        ·rcases lt_or_ge (u/2) (2) with hh7|hh7
         ·exact FQ.f3 _k2 9 h14.2 h28.1 hh5 hh7
         ·rcases h30 with h30|h30|h30|h30|h30
          ·exact FQ.f15 _k15 3 bad h0 h1 h11.1 h12.2 h13 h15 h17.2 h18.2 h21 h30 h6 h9 hh3 hh4 hh7
          ·exact FQ.f2 _k1 2 h17.2 h30 hh4
          ·exact FQ.f2 _k1 5 h14.1 h30 hh7
          ·exact FQ.f3 _k2 6 h14.2 h30 hh1 hh5
          ·rcases lt_or_ge (u/4) (2) with hh9|hh9
           ·rcases h23 with h23|h23
            ·exact FQ.f16 _k16 1 bad h0 h1 h11.1 h12.2 h13 h17.2 h18.2 h23 h29 h30 h6 h9 hh3 hh4 hh7 hh9
            ·exact FQ.f16 _k16 2 bad h0 h1 h11.1 h12.1 h13 h18.1 h20.1 h23.1 h29 h3 h30 h6 h9 hh3 hh7 hh9
           ·exact FQ.f3 _k2 7 h14.2 h28.1 hh1 hh9
      ·exact FQ.f15 _k15 4 bad h0 h1 h10 h12.1 h14.2 h15 h17.1 h18.1 h20.1 h27 h3 h6 h9 hh1 hh4
   ·rcases lt_or_ge r (6) with hh3|hh3
    ·exact FQ.f14 _k14 22 bad h1 h10 h12.2 h13 h14.1 h16 h18.2 h20.1 h21 h27 h3 h6 hh1 hh3
    ·rcases lt_or_ge (g/8) (2) with hh4|hh4
     ·rcases h23 with h23|h23
      ·exact FQ.f14 _k14 23 bad h0 h1 h12.2 h13 h14.1 h17.2 h18.2 h22 h23 h27 h6 hh1 hh3 hh4
      ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
       ·exact FQ.f3 _k2 10 h11.2 h6 hh3 hh7
       ·exact FQ.f16 _k16 3 bad h0 h1 h11.1 h12.2 h13 h14.1 h17.2 h18.2 h19 h20.2 h23.2 h27 hh1 hh4 hh7
     ·exact FQ.f3 _k2 11 h17.1 h26.2 hh0 hh4
  ·rcases lt_or_ge r (11) with hh1|hh1
   ·exact FQ.f7 _k6 2 h10 h20.1 h21 h26.1 h3 h4 hh0 hh1
   ·rcases lt_or_ge ((r-e)/2) (6) with hh2|hh2
    ·rcases lt_or_ge u (10) with hh3|hh3
     ·exact FQ.f13 _k13 5 h10 h11.2 h12.1 h18.1 h2 h20.1 h26.1 h3 h4 h6 h9 hh0 hh2 hh3
     ·rcases lt_or_ge (u/2) (5) with hh4|hh4
      ·exact FQ.f2 _k1 6 h14.2 hh3 hh4
      ·rcases lt_or_ge (u/4) (3) with hh6|hh6
       ·rcases lt_or_ge v (1) with hh7|hh7
        ·rcases lt_or_ge k (11) with hh9|hh9
         ·rcases lt_or_ge i (1) with hh10|hh10
          ·exact FQ.f8 _k7 10 h12.2 h18.2 h2 h3 h9 hh1 hh10 hh3 hh9
          ·rcases lt_or_ge (g/8) (3) with hh11|hh11
           ·exact FQ.f14 _k14 24 bad h12.2 h13 h17.2 h18.2 h27 h3 h6 h9 hh1 hh10 hh11 hh4 hh9
           ·exact FQ.f11 _k10 30 h10 h11.2 h17.1 h2 h20.1 h3 h4 h6 h9 hh11 hh2 hh9
         ·rcases lt_or_ge u (11) with hh10|hh10
          ·exact FQ.f15 _k15 5 bad h0 h1 h10 h11.2 h12.1 h13 h18.1 h20.1 h27 h6 hh10 hh2 hh4 hh7 hh9
          ·rcases lt_or_ge w (22) with hh11|hh11
           ·exact FQ.f13 _k13 6 bad h0 h1 h10 h12.2 h15 h18.2 h20.1 h27 h6 hh1 hh10 hh11 hh7
           ·rcases lt_or_ge (g/8) (3) with hh12|hh12
            ·rcases lt_or_ge i (1) with hh13|hh13
             ·exact FQ.f7 _k6 3 h11.2 h17.2 h22 h6 hh11 hh12 hh13 hh2
             ·exact FQ.f14 _k14 25 bad h1 h12.1 h15 h17.2 h18.1 h27 h28.2 h6 hh1 hh12 hh13 hh6 hh7 hh9
            ·exact FQ.f9 _k8 1 h10 h11.2 h17.1 h20.1 h22 h3 h4 h6 hh12 hh2
        ·exact FQ.f15 _k15 6 bad h0 h1 h10 h11.2 h12.2 h13 h18.2 h20.1 h21 h27 h6 hh2 hh3 hh4 hh7
       ·exact FQ.f15 _k15 7 bad h1 h10 h11.2 h12.2 h15 h18.2 h20.1 h21 h22 h27 h28.1 h3 h6 hh2 hh6
    ·rcases lt_or_ge (u/2) (4) with hh3|hh3
     ·rcases lt_or_ge w (19) with hh4|hh4
      ·exact FQ.f12 _k11 19 bad h0 h1 h10 h15 h20.1 h26.1 h27 h6 h9 hh0 hh4
      ·exact FQ.f14 _k14 26 bad h0 h10 h12.1 h14.2 h15 h18.1 h2 h20.1 h27 h3 h6 h9 hh3 hh4
     ·rcases lt_or_ge u (9) with hh5|hh5
      ·exact FQ.f15 _k15 8 bad h0 h1 h10 h11.1 h12.1 h13 h18.1 h20.1 h27 h3 h6 h9 hh2 hh3 hh5
      ·rcases lt_or_ge r (13) with hh6|hh6
       ·rcases lt_or_ge (g/8) (3) with hh7|hh7
        ·exact FQ.f13 _k13 7 bad h0 h1 h10 h11.1 h15 h17.2 h20.1 h27 h9 hh2 hh6 hh7
        ·exact FQ.f7 _k6 4 h10 h17.1 h20.1 h21 h3 h4 hh6 hh7
       ·rcases lt_or_ge e (1) with hh7|hh7
        ·rcases lt_or_ge (g/8) (3) with hh8|hh8
         ·exact FQ.f12 _k11 20 bad h0 h1 h10 h15 h17.2 h20.1 h27 h9 hh6 hh7 hh8
         ·exact FQ.f12 _k11 21 bad h0 h1 h10 h15 h17.1 h20.1 h21 h27 h3 h9 hh7 hh8
        ·rcases lt_or_ge g (17) with hh8|hh8
         ·rcases lt_or_ge k (11) with hh9|hh9
          ·exact FQ.f12 _k11 22 bad h12.2 h15 h18.2 h2 h27 h3 h6 h9 hh5 hh6 hh8 hh9
          ·rcases lt_or_ge v (1) with hh10|hh10
           ·exact FQ.f10 _k9 17 bad h0 h1 h15 h27 h6 h9 hh10 hh6 hh8 hh9
           ·rcases h23 with h23|h23
            ·exact FQ.f1 _k0 0 h23 hh10
            ·rcases lt_or_ge k (12) with hh12|hh12
             ·exact FQ.f8 _k7 11 h12.2 h18.2 h2 h4 h9 hh10 hh12 hh5 hh6
             ·rcases lt_or_ge u (10) with hh13|hh13
              ·exact FQ.f13 _k13 8 bad h0 h1 h12.1 h15 h18.1 h19 h20.1 h23.1 h27 h6 hh12 hh13 hh8
              ·exact FQ.f13 _k13 9 bad h0 h1 h12.2 h15 h18.2 h19 h20.2 h23.2 h27 h6 hh13 hh6 hh8
         ·rcases lt_or_ge (g/8) (3) with hh9|hh9
          ·exact FQ.f2 _k1 7 h17.2 hh8 hh9
          ·rcases lt_or_ge w (31) with hh10|hh10
           ·exact FQ.f12 _k11 23 bad h0 h1 h10 h15 h17.1 h20.1 h27 h6 h9 hh10 hh9
           ·rcases lt_or_ge r (16) with hh11|hh11
            ·exact FQ.f7 _k6 5 h10 h17.1 h20.1 h21 h3 h4 hh11 hh9
            ·rcases lt_or_ge ((r-e)/2) (8) with hh12|hh12
             ·exact FQ.f3 _k2 12 h11.2 h6 hh11 hh12
             ·rcases lt_or_ge i (1) with hh13|hh13
              ·rcases lt_or_ge k (16) with hh14|hh14
               ·exact FQ.f5 _k4 6 h2 h3 h9 hh10 hh13 hh14
               ·rcases lt_or_ge w (32) with hh15|hh15
                ·rcases h23 with h23|h23
                 ·exact FQ.f12 _k11 24 bad h0 h1 h10 h11.1 h15 h20.1 h23 h27 h6 hh12 hh14 hh15
                 ·exact FQ.f12 _k11 25 bad h0 h1 h15 h17.1 h20.1 h23.1 h27 h6 h9 hh15 hh9
                ·rcases lt_or_ge g (25) with hh16|hh16
                 ·rcases lt_or_ge (u/2) (8) with hh17|hh17
                  ·exact FQ.f13 _k13 10 bad h0 h1 h12.1 h14.2 h15 h18.1 h27 h6 h9 hh14 hh15 hh16 hh17
                  ·exact FQ.f14 _k14 27 bad h0 h1 h11.1 h12.2 h13 h18.2 h21 h22 h27 h6 h9 hh12 hh16 hh17
                 ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                  ·exact FQ.f2 _k1 8 h17.2 hh16 hh17
                  ·rcases lt_or_ge r (22) with hh18|hh18
                   ·exact FQ.f7 _k6 6 h10 h17.1 h20.1 h22 hh13 hh17 hh18 hh7
                   ·rcases lt_or_ge (g/8) (5) with hh19|hh19
                    ·exact FQ.f12 _k11 26 bad h0 h1 h10 h15 h17.2 h20.1 h27 h6 h9 hh18 hh19
                    ·exact FQ.f12 _k11 27 bad h0 h1 h10 h15 h17.1 h20.1 h22 h27 h6 h9 hh19
              ·exact FQ.f12 _k11 28 bad h1 h10 h11.1 h15 h20.1 h21 h27 h3 h6 h9 hh12 hh13
end ProximityPrize.SubmissionBinaryLower.T60
