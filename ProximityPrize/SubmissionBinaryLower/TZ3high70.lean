import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
namespace _FC832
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
abbrev v16:=FQ.E.v 16
abbrev v17:=FQ.E.v 17
abbrev z0:=FQ.E.k 0
abbrev z1:=FQ.E.k 1
def r0:=L z0 (n (s (s v0 v1) (m 2 v2)))
def r1:=L z0 (s z1 v1)
def r2:=L z0 v0
def r3:=T v2 z0
def r4:=L z0 (s (a (k 15) (m 16 v1)) v0)
def r5:=T v1 z0
def r6:=L z0 (s (n z1) (a (a (a (s (s (a (s (s (s (a (m 64 v0) (m 15 v1)) (m 49 v2)) (m 30 v3)) (m 12 v4)) (m 160 v5)) (m 60 v6)) (m 92 v7)) (m 8 (m 2 v8))) (m 7 (m 16 v9))) (m 9 v10)))
def r7:=L z0 v5
def r8:=L z0 (s v5 v6)
def r9:=L z0 (n v4)
def r10:=L z0 (s (a v1 v5) v3)
def r11:=L z0 v3
def r12:=L z0 (a (s (a (m 2 v8) v0) v1) v3)
def r13:=L z0 v10
def r14:=L z0 (a v0 v5)
def r15:=L z0 (s (a (s (s (m 2 v0) v3) (m 4 v7)) (m 3 v5)) v6)
def r16:=L z0 v9
def r17:=T v2 z1
def r18:=L z0 (n v0)
def r19:=L z1 v0
def r20:=L z0 (s (n v5) v7)
def r21:=L z0 (s z1 v2)
def r22:=T v8 z0
def r23:=L z0 (s (s v1 v2) (m 2 v11))
def r24:=L z0 (n v3)
def r25:=L z0 v11
def r26:=L z1 v2
def r27:=T v8 z1
def r28:=L z0 (s (a (s (m 2 (s v3 v4)) v5) v0) v6)
def r29:=L z0 v6
def r30:=L z0 (s (n v7) v8)
def r31:=L z0 v8
def r32:=L z0 (a v5 v7)
def r33:=T (s v3 v4) z0
def r34:=L z1 v11
def r35:=L z0 (n (s (a (s (m 2 (s v12 v13)) v0) v1) v3))
def r36:=L z1 v8
def r37:=L z0 (s v12 v13)
def r38:=L z0 (s v0 z1)
def r39:=L z0 (s (n v0) v1)
def r40:=L z0 v1
def r41:=L z0 (s (a (s (m 2 (s v11 v12)) v0) v1) v3)
def r42:=L z0 (a (s z1 (s v11 v12)) (m 2 v13))
def r43:=L z0 v4
def r44:=L z0 (a (s (s v0 v14) (m 2 v4)) (m 2 v3))
def r45:=L z0 (s v14 (k 2))
def r46:=L z0 v7
def r47:=T v13 z0
def r48:=L z0 (a (s (m 2 v0) v1) (m 2 v3))
def r49:=L z0 (s (s v0 v1) (m 2 v2))
def r50:=L z0 (n (s (a (s (m 2 (s v3 v4)) v5) v0) v6))
def r51:=L z0 (s (s v3 v4) (m 2 v7))
def r52:=L z0 (s (n v9) v10)
def r53:=L z0 (s (a (s (s (m 2 v5) v6) (m 4 v10)) (m 3 v9)) v8)
def r54:=L z0 v2
def r55:=L z1 v1
def r56:=T v5 z1
def r57:=T (s v11 v12) z1
def r58:=L z0 (n (s (a (s (m 2 (s v11 v12)) v0) v1) v3))
def r59:=L z1 (s v11 v12)
def r60:=L z0 (s (a (s (m 2 v8) v0) v1) v3)
def r61:=L z0 (n v2)
def r62:=L z0 (a v8 z1)
def r63:=T v13 (n z1)
def r64:=L z0 (s (a v8 (s v11 v12)) (m 2 v13))
def r65:=T (s v11 v12) (n z1)
def r66:=L (n z1) v13
def r67:=T v0 z1
def r68:=L (n z1) (s v12 v13)
def r69:=L z0 (a v0 v3)
def r70:=L z0 (a v5 v6)
def r71:=T v3 z0
def r72:=L z0 (s (a (s (m 2 (s v0 v1)) v2) v3) v4)
def r73:=L z0 (a (s z1 (s v0 v1)) (m 2 v5))
def r74:=L z0 (a v2 v4)
def r75:=T v5 (n z1)
def r76:=T v3 (k 5)
def r77:=L z0 (s (n v8) v9)
def r78:=L z0 (s (a (s (s (m 2 v5) v6) (m 4 v9)) (m 3 v8)) v7)
def r79:=L (n z1) (s v3 v4)
def r80:=L (k 5) v1
def r81:=L z0 (s v3 v4)
def r82:=L z0 (s v0 (k 8))
def r83:=L z0 (s v3 (k 8))
def r84:=L z0 (s v0 v3)
def r85:=T v2 (k 4)
def r86:=L z0 (s v4 (k 8))
def r87:=L z0 (s (a v3 v1) (m 2 v4))
def r88:=T v0 (k 4)
def r89:=L z0 (s v1 v4)
def r90:=L (k 4) v11
def r91:=T v1 (k 9)
def r92:=L z0 (n (s (s v1 v2) (m 2 v11)))
def r93:=L z0 (s (a (s (s (m 2 v12) v13) v0) v1) v3)
def r94:=L z0 v13
def r95:=T v11 (k 5)
def r96:=L (k 4) v0
def r97:=T v12 (k 2)
def r98:=T v7 z1
def r99:=L (k 5) v11
def r100:=L z0 (s (a (s (s (m 2 v11) v12) v0) v1) v3)
def r101:=L z0 v12
def r102:=T v11 (k 2)
def r103:=L z1 v7
def r104:=L z0 (a (s z1 v0) (m 2 v1))
def r105:=L (k 2) v0
def r106:=T v1 z1
def r107:=L z0 (n (s (a (s (s (m 2 v11) v12) v0) v1) v3))
def r108:=L z0 (s (a v8 v11) (m 2 v13))
def r109:=L z0 (n (s v4 (m 8 v14)))
def r110:=L z0 (n v12)
def r111:=T v14 (k 2)
def r112:=L (k 9) v1
def r113:=L z1 v13
def r114:=L z0 (s v4 (m 8 v11))
def r115:=L z0 (s (a (k 15) (m 16 v9)) v4)
def r116:=L (k 2) v11
def r117:=L z0 (n (s (a (s (s (m 2 v0) v1) v2) v3) v4))
def r118:=L z0 (n v1)
def r119:=L z0 (s (a (s (s (m 2 v2) v4) (m 4 v6)) (m 3 v7)) v5)
def r120:=T v2 (k 5)
def r121:=L (k 9) v3
def r122:=L z0 (n (s v4 (m 8 v11)))
def r123:=L (k 5) v0
def r124:=L z0 (s (a (a (n v3) (m 2 v4)) v15) v1)
def r125:=L z0 (n v15)
def r126:=L z0 (s v7 z1)
def r127:=L z0 (s v10 z1)
def r128:=L z1 v5
def r129:=L z0 (s (a v1 v5) (m 2 v4))
def r130:=L z0 (n (s v0 (m 8 v1)))
def r131:=L z0 (s v0 (k 9))
def r132:=T v1 (k 2)
def r133:=L z0 (s v0 (m 8 v1))
def r134:=L z0 (s (a (k 15) (m 16 v2)) v0)
def r135:=L (k 2) v1
def r136:=L z0 (a (s v0 v1) v3)
def r137:=L z0 (a (s (a v1 v5) v4) (m 2 v8))
def r138:=L z1 v9
def r139:=T v4 (k 22)
def r140:=L (k 22) v0
def r141:=T v1 (k 3)
def r142:=L z0 (s v4 (m 8 v12))
def r143:=T v11 z1
def r144:=T v8 (k 12)
def r145:=L (k 3) v12
def r146:=L (k 12) v8
def r147:=T v4 (k 25)
def r148:=L (k 25) v0
def r149:=T v1 (k 4)
def r150:=L z0 (s (s z1 v5) v7)
def r151:=L (k 4) v12
def r152:=T v0 z0
def r153:=L z0 (n (a (s v0 v1) v3))
def r154:=T v8 (k 16)
def r155:=L z0 (s v1 v3)
def r156:=L z0 (a (s v5 v0) v6)
def r157:=L z0 (s (s z1 v7) v3)
def r158:=L z0 (s (a (s (s (m 2 v5) v6) (m 4 v3)) (m 3 v7)) v4)
def r159:=L z1 v3
def r160:=L z0 (n (s v4 (m 8 v12)))
def r161:=L (k 16) v8
def r162:=T v12 (k 4)
def r163:=L (k 4) v1
def r164:=T v2 (k 2)
def r165:=L (k 2) v9
def r166:=L z0 (a (a (s (s (m 2 v12) v11) (m 2 v4)) v3) v1)
def r167:=L z0 (s (k 3) v12)
def r168:=L z0 (s v8 (k 6))
def r169:=T v4 (k 9)
def r170:=L (k 9) v0
def r171:=L z0 (s v1 (k 8))
def r172:=L z0 (n (a (s v2 v3) v4))
def r173:=L z0 (a (a (s (s (m 2 v5) v0) (m 2 v1)) v4) v3)
def r174:=T v5 (k 8)
def r175:=T v3 (k 2)
def r176:=L (k 2) v12
def r177:=T v11 (k 6)
def r178:=T v8 (k 3)
def r179:=L (k 6) v11
def r180:=L z0 (s v8 (k 2))
def r181:=L z0 (n (s (s v1 v2) (m 2 v3)))
def r182:=L z0 (n (a (s v5 v1) v6))
def r183:=L z0 (a (a (s (s (m 2 v7) v0) (m 2 v4)) v6) v1)
def r184:=L z0 (s (k 3) v7)
def r185:=T v3 (k 3)
def r186:=L z0 (s (s v1 v2) (m 2 v12))
def r187:=L z0 (a (a (s (s (m 2 v13) v11) (m 2 v4)) v3) v1)
def r188:=L z0 (s (k 3) v13)
def r189:=T v0 (k 3)
def r190:=L (k 3) v0
def r191:=L z0 (s v0 (k 6))
def r192:=L z0 (s v2 v7)
def r193:=T v13 (k 8)
def r194:=L z1 v12
def r195:=L (k 3) v8
def r196:=L (k 3) v1
def r197:=L z0 (n v7)
def r198:=T v3 z1
def r199:=L z0 (n (a (s v3 v0) v4))
def r200:=L z1 v4
def r201:=T v12 (k 3)
def r202:=T v8 (k 11)
def r203:=L (k 3) v11
def r204:=L (k 11) v8
def r205:=L z0 (s v0 (k 2))
def r206:=T v8 (k 10)
def r207:=L (k 10) v8
def r208:=T v4 (k 23)
def r209:=L (k 23) v0
def r210:=L z0 (s (k 3) v0)
def r211:=L (k 8) v0
def r212:=T v11 (k 3)
def r213:=L z0 (a (a (s (m 4 v11) (m 2 v4)) v1) v5)
def r214:=T v11 (k 4)
def r215:=T v8 (k 4)
def r216:=L z0 (s v3 (m 8 v4))
def r217:=L z0 (a (s (a v0 v5) v3) (m 2 v6))
def r218:=T v6 (k 4)
def r219:=L (k 2) v4
def r220:=L z0 (a (a (s (m 4 v12) (m 2 v4)) v1) v5)
def r221:=L z0 (a (s v4 v0) v5)
def r222:=L z0 (s (a (s (s (m 2 v4) v5) (m 4 v6)) (m 3 v7)) v3)
def r223:=L (k 2) v2
def r224:=T v4 (k 2)
def r225:=T v0 (k 2)
def r226:=T v1 (k 6)
def r227:=L (k 6) v0
def r228:=T v2 (k 3)
def r229:=L (k 5) v3
def r230:=L (k 4) v8
def r231:=L (k 3) v3
def r232:=L z0 (a (s (s v3 (m 2 v4)) v11) v1)
def r233:=T v12 (k 6)
def r234:=T v12 (k 5)
def r235:=L z0 (s (a (s (s (m 2 v1) v2) v3) v4) v5)
def r236:=L z0 (s v6 (k 8))
def r237:=L z0 (a (s (s v5 (m 2 v6)) v0) v4)
def r238:=L z0 (s (a (s (s (m 2 v3) v5) (m 4 v8)) (m 3 v9)) v7)
def r239:=T v4 (k 8)
def r240:=T v9 z1
def r241:=T v1 (k 8)
def r242:=L z0 (n (a (s (s v3 (m 2 v4)) v13) v1))
def r243:=L z0 (n v13)
def r244:=L z0 (s v5 z1)
def r245:=L z0 (n (s v4 (m 8 v13)))
def r246:=T v13 (k 2)
def r247:=L z0 (n (s (a (s (s (m 2 v12) v13) v0) v1) v3))
def r248:=T v0 (k 6)
def r249:=L z0 (a (s (k 3) v0) (m 4 v1))
def r250:=L z0 (n (s (s v1 v2) (m 2 v12)))
def r251:=L z0 (s (a (s (s (m 2 v13) v14) v0) v1) v3)
def r252:=L z0 (s (a v8 v13) (m 2 v15))
def r253:=L z0 v14
def r254:=L z0 (s v4 (k 9))
def r255:=T v13 (k 5)
def r256:=L (k 2) v15
def r257:=L z0 (n (s (a (s (s (m 2 v13) v14) v0) v1) v3))
def r258:=L z0 (n v14)
def r259:=L (k 4) v13
def r260:=L z0 (s (s v0 (m 4 v1)) z1)
def r261:=T v0 (k 5)
def r262:=L (k 5) v12
def r263:=L z0 (s v4 (m 8 v14))
def r264:=L (k 2) v14
def r265:=L z0 (s (s (a (m 2 v1) v5) (m 4 v7)) v3)
def r266:=L (k 6) v12
def r267:=L z0 (a (s (k 3) v12) (m 4 v15))
def r268:=T v15 z1
def r269:=L z0 (s v0 (m 4 v2))
def r270:=T v3 (k 10)
def r271:=L z0 (a (s z1 v12) (m 2 v14))
def r272:=T v14 (k 3)
def r273:=L z0 (n (s v3 (m 8 v4)))
def r274:=L z0 (n (a (s (s v5 (m 2 v3)) v6) v0))
def r275:=L z0 (n v6)
def r276:=L (k 3) v2
def r277:=L (k 10) v5
def r278:=L z0 (a (s z1 v11) (m 2 v13))
def r279:=T v13 (k 3)
def r280:=L (k 10) v3
def r281:=L z0 (n (s v4 (m 8 v15)))
def r282:=T v15 (k 2)
def r283:=L z0 (s (a v8 v12) (m 2 v14))
def r284:=L z0 (n (a (s (s v3 (m 2 v4)) v16) v1))
def r285:=L z0 (s z1 v16)
def r286:=L z0 (s (s v12 (m 4 v17)) z1)
def r287:=L z1 v17
def r288:=L z0 (s v4 (m 8 v15))
def r289:=L z0 (s v12 (m 2 v14))
def r290:=L z0 (s (a (a (s (a (m 4 v4) (m 4 v1)) (m 2 v2)) (m 5 v5)) (k 2)) (m 5 v3))
def r291:=L (k 3) v14
def r292:=T v3 (k 19)
def r293:=L z0 (a (s (k 3) v12) (m 4 v14))
def r294:=L (k 19) v3
def r295:=L z0 (s v11 (m 2 v13))
@[reducible] def c0:List FQ.C:=[p [r18,r19] [1,1],p [r38,r67] [1,1],p [r191,r189] [1,1],p [r210,r211] [1,1],p [r210,r96] [1,1],p [r191,r88] [1,1]]
@[reducible] def c1:List FQ.C:=[p [r2,r4,r5] [1,1,16],p [r38,r39,r40] [1,1,1],p [r82,r4,r5] [1,1,16],p [r104,r105,r106] [1,1,2],p [r130,r131,r132] [1,1,8],p [r130,r140,r141] [1,1,8],p [r130,r148,r149] [1,1,8],p [r130,r170,r132] [1,1,8],p [r130,r141,r140] [1,8,1],p [r130,r209,r141] [1,1,8],p [r130,r132,r170] [1,8,1],p [r104,r96,r132] [1,1,2],p [r249,r96,r106] [1,1,4],p [r260,r261,r55] [1,1,4]]
@[reducible] def c2:List FQ.C:=[p [r0,r1,r2,r3] [1,1,1,2],p [r133,r134,r135,r17] [1,1,8,16],p [r133,r134,r163,r164] [1,1,8,16],p [r133,r134,r164,r163] [1,1,16,8],p [r0,r1,r105,r17] [1,1,1,2],p [r0,r205,r1,r17] [1,1,1,2],p [r133,r134,r17,r135] [1,1,16,8],p [r0,r1,r227,r228] [1,1,1,2],p [r0,r1,r211,r85] [1,1,1,2],p [r104,r269,r26,r132] [1,1,4,2],p [r104,r269,r223,r149] [1,1,4,2]]
@[reducible] def c3:List FQ.C:=[p [r0,r83,r84,r1,r85] [1,1,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [r0,r199,r1,r200,r17,r159] [1,1,1,1,2,1]]
@[reducible] def c5:List FQ.C:=[p [r72,r73,r74,r75,r76] [1,2,1,4,1],p [r2,r171,r172,r173,r26,r174,r175] [1,2,1,1,1,2,2]]
@[reducible] def c6:List FQ.C:=[p [r0,r28,r70,r1,r33,r17] [1,1,1,1,2,2],p [r0,r28,r70,r1,r17,r33] [1,1,1,1,2,2],p [r49,r273,r274,r275,r224,r276,r277,r55] [1,2,1,1,16,2,1,1]]
@[reducible] def c7:List FQ.C:=[p [r117,r118,r7,r29,r119,r120,r98,r121,r105] [1,1,1,4,1,3,3,1,2],p [r49,r155,r43,r156,r157,r158,r54,r159,r56] [1,1,1,1,3,1,2,8,3],p [r2,r181,r86,r182,r183,r184,r21,r185,r128] [1,2,2,1,1,2,2,4,1],p [r0,r216,r217,r46,r150,r1,r218,r164,r219] [1,1,1,1,1,1,2,2,8],p [r49,r11,r221,r29,r40,r222,r98,r223,r224] [1,1,1,4,1,1,3,2,3]]
@[reducible] def c8:List FQ.C:=[p [r0,r28,r29,r30,r31,r1,r32,r17,r33] [1,1,1,1,1,1,1,2,2],p [r0,r28,r29,r30,r31,r1,r32,r33,r17] [1,1,1,1,1,1,1,2,2]]
@[reducible] def c9:List FQ.C:=[p [r49,r50,r46,r77,r16,r78,r26,r79,r55,r56] [1,1,1,3,7,1,2,2,1,3],p [r49,r50,r46,r77,r16,r78,r54,r55,r56,r81] [1,1,1,3,7,1,2,1,3,2],p [r2,r235,r236,r54,r46,r237,r31,r238,r149,r239,r240] [3,2,6,2,1,3,4,1,4,5,3]]
@[reducible] def c10:List FQ.C:=[p [r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17] [1,21,37,12,23,8,8,9,10,23,112,49],p [r6,r7,r8,r9,r10,r12,r13,r20,r21,r15,r16,r22] [1,53,45,12,49,34,9,32,49,15,112,52],p [r49,r50,r51,r31,r52,r13,r53,r54,r55,r46,r56] [1,1,2,1,3,7,1,2,1,4,3],p [r6,r7,r8,r9,r11,r60,r13,r61,r40,r14,r15,r16] [1,28,37,12,1,8,9,49,7,26,23,112],p [r6,r7,r8,r9,r10,r11,r60,r13,r61,r15,r16,r19] [1,47,37,12,7,8,8,9,49,23,112,26],p [r6,r7,r8,r9,r10,r69,r12,r13,r14,r15,r16,r17] [1,29,37,12,23,8,8,9,2,23,112,49],p [r49,r50,r51,r31,r52,r13,r53,r54,r56,r55,r46] [1,1,2,1,3,7,1,2,3,1,4],p [r6,r7,r8,r9,r10,r69,r60,r13,r14,r15,r16,r17] [1,29,37,12,7,8,8,9,18,23,112,49],p [r6,r7,r8,r62,r9,r13,r46,r21,r14,r15,r16,r80] [1,36,30,16,12,9,28,49,4,30,112,15],p [r6,r7,r8,r62,r86,r87,r13,r46,r21,r15,r16,r88] [1,10,15,16,18,15,9,88,49,45,112,26],p [r6,r7,r8,r62,r86,r129,r115,r13,r46,r21,r14,r15] [1,21,30,16,25,15,7,9,28,49,4,30],p [r6,r7,r8,r153,r197,r137,r115,r13,r21,r198,r19,r138] [1,92,60,7,92,8,4,9,49,23,71,48],p [r6,r7,r8,r153,r197,r13,r168,r21,r15,r16,r19,r169] [1,70,45,15,32,9,16,49,15,112,49,12],p [r6,r7,r8,r153,r137,r13,r21,r15,r138,r208,r19] [1,46,37,7,8,9,49,23,112,4,25],p [r6,r7,r8,r153,r197,r137,r115,r13,r21,r138,r198,r19] [1,92,60,7,92,8,4,9,49,48,23,71],p [r6,r7,r8,r153,r137,r46,r13,r21,r15,r215,r190,r138] [1,34,33,3,12,16,9,49,27,8,13,112],p [r6,r7,r8,r153,r13,r180,r21,r16,r98,r226,r169,r105] [1,100,60,30,9,16,49,112,92,15,12,94],p [r6,r7,r8,r153,r46,r13,r180,r21,r15,r16,r229,r169] [2,42,41,30,132,18,32,98,79,224,49,24],p [r6,r7,r8,r153,r137,r13,r21,r15,r208,r19,r138] [1,46,37,7,8,9,49,23,4,25,112],p [r6,r7,r8,r153,r197,r13,r21,r15,r204,r147,r19,r138] [1,70,45,15,32,9,49,15,16,12,49,112],p [r6,r7,r8,r153,r137,r115,r13,r21,r15,r165,r19] [1,46,37,7,8,4,9,49,23,48,25],p [r6,r7,r8,r153,r197,r13,r21,r15,r138,r204,r147,r19] [1,70,45,15,32,9,49,15,112,16,12,49]]
@[reducible] def c11:List FQ.C:=[p [r6,r7,r8,r23,r9,r12,r13,r24,r20,r25,r16,r26,r27] [1,192,60,79,12,64,9,94,92,158,112,30,112],p [r6,r7,r8,r23,r9,r12,r13,r24,r21,r14,r15,r16,r34] [1,44,37,23,12,8,9,15,26,10,23,112,46],p [r6,r7,r8,r23,r9,r69,r60,r13,r20,r21,r25,r16,r71] [1,192,60,7,12,72,8,9,92,42,14,112,94],p [r6,r7,r8,r23,r62,r89,r87,r13,r46,r15,r16,r90,r91] [1,36,28,49,16,8,2,9,36,32,112,98,44],p [r6,r7,r8,r62,r114,r87,r10,r115,r13,r46,r21,r15,r116] [2,59,56,32,24,17,13,14,18,72,98,64,192],p [r6,r7,r8,r62,r122,r13,r61,r46,r15,r16,r123,r102,r112] [1,40,30,16,12,9,49,28,30,112,4,96,15],p [r6,r7,r8,r62,r122,r127,r46,r21,r15,r16,r123,r102,r112] [1,40,30,16,12,9,28,49,30,112,4,96,15],p [r6,r7,r8,r62,r114,r89,r87,r115,r13,r46,r21,r15,r116] [1,36,28,16,12,13,2,7,9,36,49,32,96],p [r6,r8,r23,r62,r89,r13,r46,r21,r15,r16,r90,r96,r128] [1,30,3,16,12,9,28,46,30,112,6,4,40],p [r6,r8,r23,r136,r137,r46,r13,r21,r15,r25,r67,r138,r139] [1,14,23,16,8,92,9,26,46,46,44,112,4],p [r6,r8,r23,r136,r46,r13,r21,r15,r25,r146,r147,r67,r138] [1,10,35,20,108,9,14,50,70,16,12,56,112],p [r6,r23,r136,r137,r115,r46,r13,r150,r21,r15,r34,r67,r138] [1,37,30,8,4,176,9,28,12,60,74,86,48],p [r6,r8,r23,r136,r137,r115,r46,r13,r21,r15,r25,r67,r165] [1,14,23,16,8,4,92,9,26,46,46,44,48],p [r6,r23,r29,r136,r46,r13,r168,r15,r16,r25,r67,r169,r56] [1,49,4,34,164,9,16,64,112,98,98,12,32],p [r6,r8,r23,r136,r46,r13,r168,r21,r15,r16,r25,r169,r128] [3,86,49,4,100,27,48,98,94,336,98,36,112],p [r6,r8,r23,r136,r137,r115,r46,r13,r21,r15,r25,r165,r67] [1,14,23,16,8,4,92,9,26,46,46,48,44],p [r6,r7,r8,r23,r136,r137,r115,r46,r13,r180,r21,r15,r179] [3,97,86,34,4,15,21,100,27,18,113,94,68],p [r6,r7,r8,r122,r46,r13,r168,r21,r15,r16,r102,r19,r196] [1,40,30,12,28,9,16,49,30,112,96,4,15],p [r6,r7,r8,r114,r136,r137,r46,r13,r21,r15,r202,r203,r138] [3,63,86,13,4,49,100,27,147,94,50,104,336],p [r6,r7,r8,r23,r137,r115,r46,r13,r21,r15,r34,r165,r19] [1,32,30,7,8,4,28,9,42,30,14,48,4],p [r6,r7,r8,r23,r137,r46,r13,r21,r15,r34,r206,r19,r138] [1,28,30,3,12,28,9,46,30,6,8,4,112],p [r6,r7,r8,r23,r46,r13,r21,r15,r34,r207,r208,r19,r138] [1,40,30,15,28,9,34,30,30,16,12,4,112],p [r6,r7,r8,r114,r136,r137,r46,r13,r21,r15,r203,r202,r138] [3,63,86,13,4,49,100,27,147,94,104,50,336],p [r6,r7,r8,r23,r46,r13,r21,r15,r34,r204,r147,r19,r138] [1,40,30,15,28,9,34,30,30,16,12,4,112],p [r6,r7,r8,r114,r136,r137,r46,r13,r21,r15,r138,r203,r202] [3,63,86,13,4,49,100,27,147,94,336,104,50],p [r6,r7,r8,r23,r46,r13,r21,r15,r138,r34,r204,r147,r19] [1,40,30,15,28,9,34,30,112,30,16,12,4],p [r6,r7,r8,r122,r153,r137,r13,r21,r15,r138,r212,r19] [1,46,37,4,7,8,9,49,23,112,32,25],p [r6,r7,r8,r23,r46,r13,r21,r15,r138,r204,r147,r19,r34] [1,40,30,15,28,9,34,30,112,16,12,4,30],p [r6,r7,r8,r23,r137,r115,r46,r13,r21,r15,r165,r19,r34] [1,32,30,7,8,4,28,9,42,30,48,4,14],p [r6,r86,r136,r213,r137,r46,r13,r150,r21,r15,r16,r67,r214] [1,70,30,37,8,213,9,65,49,60,112,86,148],p [r6,r8,r23,r136,r137,r46,r13,r21,r15,r25,r139,r67,r138] [1,14,23,16,8,92,9,26,46,46,4,44,112],p [r6,r114,r136,r137,r115,r46,r13,r150,r21,r15,r215,r116,r189] [1,40,30,45,7,213,9,65,49,60,74,320,86]]
@[reducible] def c12:List FQ.C:=[p [r6,r114,r136,r137,r115,r46,r13,r150,r21,r15,r116,r215,r225] [1,40,30,45,7,213,9,65,49,60,320,74,86],p [r6,r8,r114,r153,r137,r115,r13,r150,r21,r226,r116,r215,r105] [1,60,187,30,192,7,9,92,49,207,1496,368,94],p [r6,r7,r8,r23,r136,r137,r13,r15,r16,r98,r203,r76,r215] [1,70,51,49,46,12,9,9,112,56,98,67,8],p [r6,r7,r8,r114,r136,r137,r46,r13,r21,r15,r116,r138,r215] [3,63,86,13,4,49,100,27,147,94,104,336,50],p [r6,r7,r8,r114,r136,r137,r115,r13,r21,r15,r103,r116,r215] [3,63,86,34,4,49,21,27,147,94,100,272,50],p [r6,r7,r8,r86,r136,r213,r13,r21,r15,r16,r230,r214,r185] [1,21,37,54,18,33,9,49,23,112,16,132,25],p [r6,r8,r153,r213,r46,r13,r21,r15,r16,r230,r214,r231,r225] [1,13,9,6,96,9,49,47,112,16,24,26,21],p [r6,r7,r8,r153,r213,r13,r21,r15,r16,r230,r214,r231,r105] [1,48,37,9,6,9,49,23,112,16,24,2,27],p [r6,r7,r8,r122,r153,r137,r13,r21,r15,r212,r19,r138] [1,46,37,4,7,8,9,49,23,32,25,112],p [r6,r25,r62,r86,r232,r13,r46,r150,r21,r15,r16,r88,r241] [1,30,16,48,30,9,168,20,49,60,112,56,15],p [r6,r7,r8,r25,r62,r86,r232,r13,r46,r21,r15,r16,r88] [1,10,15,15,16,18,15,9,88,49,45,112,26],p [r6,r7,r8,r25,r62,r86,r232,r13,r21,r15,r16,r248,r103] [1,10,15,15,16,18,15,9,49,45,112,26,88],p [r6,r8,r25,r62,r86,r232,r265,r13,r46,r21,r16,r227,r226] [1,60,70,16,128,70,100,9,308,49,112,64,255]]
@[reducible] def c13:List FQ.C:=[p [r6,r7,r8,r41,r9,r13,r20,r21,r15,r16,r57,r31,r19] [1,102,45,15,12,9,32,49,15,112,30,16,49],p [r6,r7,r8,r58,r9,r10,r13,r20,r21,r15,r16,r59,r31] [1,53,45,34,12,49,9,32,49,15,112,68,16],p [r6,r7,r8,r41,r9,r60,r13,r20,r21,r15,r16,r19,r57] [1,102,45,7,12,8,9,32,49,15,112,49,14],p [r6,r7,r8,r58,r9,r10,r60,r13,r20,r21,r15,r16,r59] [1,53,45,42,12,49,8,9,32,49,15,112,84],p [r6,r7,r8,r41,r9,r13,r20,r21,r15,r16,r19,r57,r31] [1,102,45,15,12,9,32,49,15,112,49,30,16],p [r6,r7,r8,r100,r62,r86,r101,r87,r13,r21,r15,r16,r102,r103] [5,154,127,26,80,38,26,49,45,245,173,560,52,232],p [r6,r8,r92,r142,r136,r137,r46,r13,r21,r15,r143,r144,r138,r145] [3,86,63,76,4,112,100,27,210,94,126,176,336,608],p [r6,r23,r142,r136,r137,r115,r46,r13,r150,r21,r15,r25,r151,r152] [1,37,3,30,8,7,176,9,28,12,60,74,24,86],p [r6,r8,r92,r142,r153,r137,r115,r13,r21,r98,r143,r151,r2,r154] [1,60,115,95,30,100,7,9,164,92,230,760,94,184],p [r6,r8,r23,r160,r136,r46,r13,r21,r15,r25,r67,r138,r161,r162] [1,10,35,12,20,108,9,14,50,70,56,112,16,96],p [r6,r25,r86,r136,r166,r137,r46,r13,r167,r150,r21,r15,r16,r67] [2,37,66,23,37,16,352,18,74,56,98,120,224,135],p [r6,r8,r92,r142,r136,r137,r46,r13,r21,r15,r145,r143,r144,r138] [3,86,63,76,4,112,100,27,210,94,608,126,176,336],p [r6,r8,r92,r142,r136,r137,r115,r46,r13,r21,r15,r176,r177,r178] [3,86,63,97,4,112,21,100,27,210,94,776,126,176],p [r6,r7,r8,r23,r142,r136,r137,r115,r46,r13,r21,r15,r176,r179] [3,88,86,25,9,4,24,21,100,27,122,94,72,50],p [r6,r7,r8,r25,r153,r166,r46,r13,r180,r167,r21,r15,r16,r190] [1,46,33,6,9,6,16,9,16,12,49,27,112,19],p [r6,r7,r8,r25,r86,r153,r166,r46,r13,r167,r21,r15,r16,r195] [5,154,127,49,38,26,49,232,45,98,245,173,560,80],p [r6,r7,r8,r23,r160,r137,r46,r13,r21,r15,r34,r201,r19,r138] [1,32,30,7,4,8,28,9,42,30,14,32,4,112],p [r6,r7,r8,r23,r160,r46,r13,r21,r15,r34,r162,r204,r19,r138] [1,40,30,15,12,28,9,34,30,30,96,16,4,112],p [r6,r7,r8,r23,r160,r46,r13,r168,r21,r15,r16,r19,r34,r97] [1,40,30,15,12,28,9,16,34,30,112,4,30,96],p [r6,r8,r23,r160,r136,r46,r13,r21,r15,r25,r162,r67,r138,r161] [1,10,35,12,20,108,9,14,50,70,96,56,112,16],p [r6,r8,r92,r142,r153,r137,r115,r13,r21,r154,r98,r143,r151,r2] [1,60,115,95,30,100,7,9,164,184,92,230,760,94],p [r6,r8,r23,r160,r136,r46,r13,r21,r15,r25,r161,r162,r67,r138] [1,10,35,12,20,108,9,14,50,70,16,96,56,112],p [r6,r8,r92,r86,r153,r220,r137,r13,r167,r150,r21,r16,r19,r102] [1,60,207,364,30,184,8,9,736,92,256,112,94,414],p [r6,r8,r23,r160,r46,r13,r180,r21,r15,r16,r128,r97,r19,r116] [1,30,15,12,28,9,16,34,30,112,40,96,4,30],p [r6,r7,r8,r23,r160,r136,r13,r180,r21,r15,r16,r103,r97,r116] [3,112,86,49,36,4,27,48,98,94,336,100,288,98],p [r6,r7,r8,r23,r160,r46,r13,r168,r21,r15,r16,r97,r19,r34] [1,40,30,15,12,28,9,16,34,30,112,96,4,30],p [r6,r8,r23,r62,r160,r13,r244,r46,r21,r15,r16,r97,r96,r90] [1,30,15,16,12,9,40,28,34,30,112,96,4,30],p [r6,r7,r8,r25,r62,r142,r232,r115,r13,r46,r21,r15,r248,r176] [1,10,15,15,16,25,15,7,9,88,49,45,26,200],p [r6,r7,r8,r23,r62,r160,r13,r126,r21,r15,r16,r97,r203,r280] [1,36,28,15,16,12,9,36,34,32,112,96,30,2],p [r6,r7,r8,r25,r62,r142,r232,r290,r13,r46,r21,r15,r138,r176] [9,259,252,83,144,6,83,13,81,324,415,288,1008,48]]
@[reducible] def c14:List FQ.C:=[p [r6,r7,r8,r23,r35,r9,r13,r24,r20,r25,r16,r26,r36,r37] [1,192,60,79,64,12,9,94,92,158,112,30,16,128],p [r6,r7,r8,r41,r42,r9,r12,r48,r13,r46,r21,r15,r16,r47] [3,112,86,118,236,36,24,49,27,100,147,94,336,472],p [r6,r7,r8,r41,r42,r62,r9,r11,r13,r21,r14,r15,r16,r63] [1,21,37,15,30,16,12,8,9,49,33,23,112,60],p [r6,r7,r8,r41,r64,r9,r11,r13,r21,r14,r15,r16,r65,r66] [1,21,37,15,16,12,8,9,49,33,23,112,46,32],p [r6,r23,r35,r62,r9,r29,r13,r20,r46,r15,r16,r67,r34,r68] [1,49,34,16,12,4,9,32,196,64,112,98,98,68],p [r6,r23,r35,r9,r29,r60,r13,r20,r46,r15,r25,r16,r67,r37] [1,49,42,12,4,8,9,32,196,64,98,112,98,84],p [r6,r7,r8,r23,r35,r9,r13,r24,r20,r25,r16,r37,r26,r36] [1,192,60,79,64,12,9,94,92,158,112,128,30,16],p [r6,r7,r8,r41,r64,r9,r13,r21,r14,r15,r16,r66,r65,r11] [1,21,37,15,16,12,9,49,33,23,112,32,46,8],p [r6,r7,r8,r92,r93,r62,r94,r87,r13,r21,r16,r95,r96,r97,r98] [1,100,60,27,36,16,36,6,9,76,112,54,100,72,92],p [r6,r7,r8,r23,r93,r62,r94,r87,r13,r46,r21,r15,r16,r99,r97] [3,100,80,19,8,48,8,18,27,124,128,100,336,38,16],p [r6,r8,r25,r186,r136,r187,r46,r13,r180,r188,r21,r15,r16,r145,r189] [1,10,6,23,14,6,108,9,16,12,26,50,112,46,50],p [r6,r7,r8,r25,r186,r192,r153,r187,r137,r13,r16,r19,r193,r194,r141] [1,92,60,2,141,92,32,2,8,9,112,96,4,282,168],p [r6,r8,r25,r142,r136,r187,r115,r46,r13,r21,r15,r176,r88,r193,r195] [2,20,35,60,5,35,14,216,18,98,100,480,77,70,32],p [r6,r7,r8,r25,r142,r153,r187,r115,r13,r21,r15,r176,r96,r193,r195] [1,54,37,4,3,11,4,7,9,49,23,24,29,8,16],p [r6,r7,r8,r25,r142,r153,r187,r115,r46,r13,r168,r21,r15,r176,r193] [5,154,127,49,73,26,49,35,232,45,80,245,173,584,98],p [r6,r25,r93,r62,r86,r94,r232,r13,r46,r150,r21,r15,r16,r233,r226] [1,86,56,16,160,56,86,9,168,20,49,60,112,112,127],p [r6,r7,r8,r25,r93,r62,r86,r94,r232,r13,r46,r15,r16,r234,r17] [5,154,127,49,26,80,38,26,49,45,232,173,560,52,245],p [r6,r8,r25,r93,r62,r94,r232,r13,r150,r21,r16,r96,r162,r241,r128] [1,60,6,36,16,36,6,9,92,49,112,100,72,27,192],p [r6,r7,r8,r23,r62,r160,r242,r13,r243,r21,r16,r97,r96,r98,r90] [1,100,60,45,16,72,30,9,30,4,112,576,64,92,90],p [r6,r7,r8,r100,r62,r245,r101,r127,r21,r15,r16,r246,r96,r98,r102] [1,70,45,15,16,12,15,9,49,15,112,96,49,32,30],p [r6,r25,r247,r62,r243,r232,r265,r13,r46,r150,r21,r15,r16,r248,r266] [1,6,57,16,57,6,33,9,333,53,49,60,112,113,114]]
@[reducible] def c15:List FQ.C:=[p [r6,r7,r8,r41,r42,r43,r12,r44,r13,r45,r46,r21,r15,r16,r47] [5,154,127,115,230,38,40,49,45,49,232,245,173,560,460],p [r6,r7,r8,r107,r108,r109,r110,r10,r13,r46,r21,r15,r16,r111,r112,r113] [1,34,32,8,16,12,8,10,9,20,49,28,112,96,13,32],p [r6,r7,r8,r107,r108,r62,r109,r110,r13,r126,r21,r15,r16,r111,r112,r113] [3,112,86,4,8,40,36,4,27,100,147,94,336,288,49,16],p [r6,r7,r8,r23,r247,r62,r109,r243,r127,r46,r21,r15,r16,r111,r176,r90] [3,112,86,49,4,48,36,4,27,100,98,94,336,288,8,98],p [r6,r7,r8,r25,r186,r251,r253,r232,r13,r46,r180,r21,r15,r16,r255,r145] [3,100,80,18,19,8,8,18,27,124,48,128,100,336,16,38],p [r6,r8,r23,r247,r62,r109,r243,r13,r46,r21,r15,r16,r248,r262,r203,r111] [1,10,35,20,16,12,20,9,108,14,50,112,56,40,70,96],p [r6,r25,r247,r62,r263,r243,r232,r115,r13,r46,r150,r21,r15,r248,r262,r264] [2,45,15,32,80,15,45,14,18,336,40,98,120,127,30,640],p [r6,r7,r8,r25,r93,r271,r62,r94,r232,r13,r46,r15,r16,r227,r272,r17] [1,46,33,6,9,18,16,9,6,9,16,27,112,19,36,49],p [r6,r8,r100,r278,r62,r109,r101,r13,r244,r150,r21,r15,r16,r227,r111,r279] [1,45,15,30,16,12,15,9,102,32,49,15,112,49,96,60],p [r6,r7,r8,r25,r93,r62,r94,r232,r115,r13,r293,r46,r21,r15,r294,r111] [4,94,87,10,50,64,50,10,28,36,100,244,196,153,73,400],p [r6,r7,r8,r107,r108,r295,r109,r110,r265,r290,r13,r21,r15,r16,r259,r111] [8,167,361,274,128,420,360,274,65,66,72,260,119,896,1096,2880]]
@[reducible] def c16:List FQ.C:=[p [r6,r7,r8,r107,r108,r109,r110,r124,r13,r125,r21,r15,r16,r123,r111,r112,r113] [1,54,37,8,16,42,8,15,9,15,49,23,112,10,336,38,32],p [r6,r8,r25,r250,r251,r252,r253,r232,r13,r46,r254,r21,r15,r16,r162,r255,r256] [1,10,56,77,36,16,36,56,9,108,100,126,50,112,154,88,32],p [r6,r8,r25,r186,r257,r252,r258,r232,r13,r46,r21,r15,r16,r248,r151,r259,r256] [1,10,6,23,14,16,14,6,9,108,26,50,112,50,46,12,32],p [r6,r7,r8,r25,r93,r62,r109,r94,r232,r13,r267,r21,r15,r16,r227,r268,r111] [1,54,37,4,11,16,4,11,4,9,22,49,23,112,29,88,32],p [r6,r7,r8,r25,r93,r62,r263,r94,r232,r115,r13,r267,r46,r21,r15,r268,r264] [5,154,127,49,26,80,73,26,49,35,45,52,232,245,173,208,584],p [r6,r7,r8,r25,r186,r257,r252,r258,r232,r13,r21,r15,r16,r227,r145,r256,r270] [1,54,37,6,17,8,16,8,6,9,32,23,112,10,34,32,21],p [r6,r7,r8,r92,r93,r271,r62,r281,r94,r197,r127,r21,r16,r227,r282,r214,r272] [1,100,60,15,30,60,16,12,30,92,9,64,112,94,96,30,120],p [r6,r7,r8,r23,r247,r283,r62,r281,r243,r127,r46,r21,r15,r16,r282,r90,r264] [3,112,86,49,4,8,40,36,4,27,100,98,94,336,288,98,16],p [r6,r7,r8,r23,r93,r271,r281,r94,r13,r180,r21,r15,r16,r227,r282,r203,r272] [1,54,37,8,7,14,12,7,9,16,41,23,112,25,96,16,28],p [r6,r7,r8,r25,r93,r271,r62,r288,r94,r232,r115,r13,r46,r21,r15,r256,r272] [5,154,127,49,26,52,80,73,26,49,35,45,232,245,173,584,104],p [r6,r7,r8,r23,r247,r283,r289,r281,r243,r290,r13,r21,r15,r16,r203,r291,r282] [1,29,37,13,18,16,20,32,18,5,9,26,23,112,26,72,256],p [r6,r7,r8,r25,r247,r283,r288,r243,r232,r115,r13,r46,r21,r15,r292,r291,r256] [1,44,32,23,8,16,41,8,23,7,9,20,49,28,33,32,328]]
@[reducible] def c17:List FQ.C:=[p [r6,r7,r8,r23,r247,r283,r281,r243,r284,r285,r127,r286,r15,r16,r282,r203,r287,r264,r26] [1,54,37,58,18,16,62,18,25,25,9,20,23,112,496,116,80,32,9]]
end _FC832
private theorem _k0:FQ.allOk 1 _FC832.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FC832.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _FC832.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _FC832.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _FC832.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _FC832.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _FC832.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _FC832.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _FC832.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 10 _FC832.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _FC832.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 12 _FC832.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 12 _FC832.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 13 _FC832.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 14 _FC832.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 15 _FC832.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _FC832.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 18 _FC832.c17=true:=by decide +kernel
end _FQCerts

set_option autoImplicit false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem frz3high70 (pol:g=0 → w≤0 ∨ 1 ≤ i ∨ 2≤ a) (src:g=0 → e=1 → i+v=0) (mid:Middle69 i v k r e w g a) (ft:Frame 3 1 i b v k r e w g a z u n D) (hf:HFlat g z u n (2*D))
  (rise:g=8→z=0→u%4=0→2≤D) (yn:0≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤ y) :
  0≤64*k+15*r-49*e-30*w-12*g+160*i-60*b-92*v+8*(2*D)+7*(g-g%16)+9*y:=by
 obtain ⟨st,an,zn,gd0,zd4,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 norm_num at ord cs gd0 zd4
 unfold HFlat at hf
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have pl:=pol g0
  have sc:=src g0
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*(u-z/2)-k+r-w ∧ 0≤ -(2*(u-z/2)-k+r-w):=by clear * - ord zd4;omega
  have h13: 0≤ D+(u-z/2)-2*((u-z/2)/2):=by clear * - lo zd4;omega
  have h14: 0≤ (u-z/2)-2*((u-z/2)/2) ∧ 0≤ 1-(u-z/2)+2*((u-z/2)/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g ∧ 0≤ -(g):=by clear * - g0;omega
  have h17: 0≤ r+i-w:=by clear * - wi;omega
  have h18: 0≤ w ∨ 0≤ k+w:=by clear * - zero;omega
  have h21: 0≤ 2*D+k-r+w ∨ 0≤ 2*D-k+r-w:=by clear * - zl;omega
  have h24: 0≤ k-a-2*g+2*w ∨ 0≤ 2*k-r+2*w:=by clear * - ms;omega
  have h26: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h27: 0≤ y:=by clear * - yn;omega
  have h28: 0≤ -w ∨ 0≤ i-1 ∨ 0≤ a-2:=by clear * - pl;omega
  have h29: 0≤ -e ∨ 0≤ -i-v:=by clear * - sc eu;omega
  by_contra! bad64
  have bad: 0≤ -1-(64*k+15*r-49*e-30*w-12*g+160*i-60*b-92*v+8*(2*D)+7*(16*(g/16))+9*y):=by clear * - bad64;omega
  rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
  ·exact FQ.f3 _k2 0 h11.2 h6 h7 hh0
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·exact FQ.f2 _k1 0 h16.1 h26.2 hh1
   ·rcases h18 with h18|h18
    ·rcases h21 with h21|h21
     ·rcases lt_or_ge e (1) with hh4|hh4
      ·exact FQ.f11 _k10 0 bad h0 h1 h16.2 h17 h18 h21 h27 h8 h9 hh1 hh4
      ·rcases h29 with h29|h29
       ·exact FQ.f1 _k0 0 h29 hh4
       ·rcases lt_or_ge D (0) with hh6|hh6
        ·exact FQ.f11 _k10 1 bad h0 h1 h16.2 h17 h21 h27 h29 h6 h9 hh1 hh6
        ·rcases h28 with h28|h28|h28
         ·rcases lt_or_ge D (1) with hh8|hh8
          ·exact FQ.f12 _k11 0 bad h0 h1 h11.1 h16.2 h21 h27 h28 h29 hh0 hh1 hh4 hh8
          ·rcases lt_or_ge (u-z/2) (0) with hh9|hh9
           ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
            ·exact FQ.f9 _k8 0 h11.2 h12.1 h18 h29 h3 h6 h8 hh10 hh9
            ·exact FQ.f12 _k11 1 bad h0 h1 h11.1 h16.2 h21 h27 h28 h6 h8 h9 hh1 hh10
           ·exact FQ.f14 _k14 0 bad h0 h1 h11.1 h12.2 h16.2 h27 h28 h29 hh0 hh1 hh4 hh8 hh9
         ·exact FQ.f2 _k1 1 h28 h29 h3
         ·rcases lt_or_ge ((u-z/2)/2) (0) with hh8|hh8
          ·rcases h24 with h24|h24
           ·exact FQ.f15 _k15 0 bad h0 h1 h12.1 h14.2 h16.1 h21 h24 h27 h28 h3 h6 h9 hh1 hh8
           ·exact FQ.f14 _k14 1 bad h0 h1 h12.1 h14.2 h16.2 h21 h24 h27 h3 h6 h9 hh1 hh8
          ·rcases lt_or_ge k (1) with hh9|hh9
           ·exact FQ.f11 _k10 2 h11.1 h12.2 h14.1 h2 h29 h3 h9 hh0 hh4 hh8 hh9
           ·rcases lt_or_ge (u-z/2) (1) with hh10|hh10
            ·exact FQ.f13 _k13 0 bad h0 h1 h12.1 h16.2 h27 h29 h6 h9 hh1 hh10 hh6 hh9
            ·exact FQ.f13 _k13 1 bad h0 h1 h12.2 h16.2 h17 h27 h29 h6 h9 hh1 hh10 hh6
     ·rcases lt_or_ge k (1) with hh4|hh4
      ·rcases h29 with h29|h29
       ·exact FQ.f11 _k10 3 bad h0 h1 h16.2 h18 h21 h27 h29 h7 h8 h9 hh1
       ·rcases lt_or_ge (u-z/2) (0) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·exact FQ.f9 _k8 1 h11.2 h12.1 h18 h29 h3 h6 h8 hh6 hh7
         ·rcases lt_or_ge (u-z/2) (-1) with hh8|hh8
          ·rcases lt_or_ge ((u-z/2)/2) (-1) with hh9|hh9
           ·exact FQ.f14 _k14 2 bad h0 h1 h12.1 h14.2 h15 h16.2 h18 h27 h6 h8 h9 hh1 hh9
           ·exact FQ.f14 _k14 3 bad h0 h1 h12.1 h13 h16.2 h18 h27 h6 h8 h9 hh1 hh8 hh9
          ·exact FQ.f14 _k14 4 bad h11.1 h12.2 h15 h16.2 h2 h27 h29 h3 h9 hh1 hh4 hh7 hh8
        ·exact FQ.f14 _k14 5 bad h11.1 h12.2 h16.2 h2 h21 h27 h29 h3 h9 hh0 hh1 hh4 hh6
      ·rcases h29 with h29|h29
       ·exact FQ.f11 _k10 4 bad h0 h1 h16.2 h17 h18 h21 h27 h29 h9 hh1 hh4
       ·rcases lt_or_ge (u-z/2) (1) with hh6|hh6
        ·exact FQ.f13 _k13 2 bad h0 h1 h12.1 h16.2 h21 h27 h29 h6 h9 hh1 hh4 hh6
        ·exact FQ.f13 _k13 3 bad h0 h1 h12.2 h16.2 h17 h21 h27 h29 h6 h9 hh1 hh6
    ·rcases h21 with h21|h21
     ·rcases lt_or_ge e (1) with hh4|hh4
      ·exact FQ.f11 _k10 5 bad h0 h1 h16.2 h17 h18 h21 h27 h8 h9 hh1 hh4
      ·rcases h29 with h29|h29
       ·exact FQ.f1 _k0 0 h29 hh4
       ·rcases lt_or_ge D (0) with hh7|hh7
        ·exact FQ.f11 _k10 1 bad h0 h1 h16.2 h17 h21 h27 h29 h6 h9 hh1 hh7
        ·rcases h28 with h28|h28|h28
         ·rcases lt_or_ge D (1) with hh9|hh9
          ·exact FQ.f12 _k11 0 bad h0 h1 h11.1 h16.2 h21 h27 h28 h29 hh0 hh1 hh4 hh9
          ·rcases lt_or_ge (u-z/2) (0) with hh10|hh10
           ·rcases lt_or_ge ((r-e)/2) (1) with hh11|hh11
            ·exact FQ.f7 _k6 0 h11.2 h12.1 h18 h6 hh10 hh11
            ·exact FQ.f12 _k11 1 bad h0 h1 h11.1 h16.2 h21 h27 h28 h6 h8 h9 hh1 hh11
           ·exact FQ.f14 _k14 6 bad h0 h1 h11.1 h12.2 h16.2 h27 h28 h29 hh0 hh1 hh10 hh4 hh9
         ·exact FQ.f2 _k1 1 h28 h29 h3
         ·rcases lt_or_ge ((u-z/2)/2) (0) with hh9|hh9
          ·rcases h24 with h24|h24
           ·exact FQ.f15 _k15 0 bad h0 h1 h12.1 h14.2 h16.1 h21 h24 h27 h28 h3 h6 h9 hh1 hh9
           ·exact FQ.f14 _k14 1 bad h0 h1 h12.1 h14.2 h16.2 h21 h24 h27 h3 h6 h9 hh1 hh9
          ·rcases lt_or_ge k (1) with hh10|hh10
           ·exact FQ.f11 _k10 6 h11.1 h12.2 h14.1 h2 h29 h3 h9 hh0 hh10 hh4 hh9
           ·rcases lt_or_ge (u-z/2) (1) with hh11|hh11
            ·exact FQ.f13 _k13 4 bad h0 h1 h12.1 h16.2 h27 h29 h6 h9 hh1 hh10 hh11 hh7
            ·exact FQ.f13 _k13 1 bad h0 h1 h12.2 h16.2 h17 h27 h29 h6 h9 hh1 hh11 hh7
     ·rcases lt_or_ge e (1) with hh4|hh4
      ·exact FQ.f11 _k10 7 bad h0 h1 h16.2 h17 h18 h21 h27 h8 h9 hh1 hh4
      ·rcases h29 with h29|h29
       ·exact FQ.f1 _k0 0 h29 hh4
       ·rcases lt_or_ge w (0) with hh6|hh6
        ·exact FQ.f12 _k11 2 bad h0 h1 h11.1 h16.2 h18 h21 h27 h29 h6 hh0 hh1 hh6
        ·rcases lt_or_ge k (1) with hh7|hh7
         ·rcases lt_or_ge (u-z/2) (0) with hh8|hh8
          ·rcases lt_or_ge r (5) with hh9|hh9
           ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
            ·exact FQ.f7 _k6 1 h11.2 h12.1 h18 h6 hh10 hh8
            ·rcases lt_or_ge ((u-z/2)/2) (-1) with hh11|hh11
             ·exact FQ.f6 _k5 0 h12.1 h14.2 h18 hh11 hh9
             ·rcases lt_or_ge (u-z/2) (-1) with hh12|hh12
              ·exact FQ.f14 _k14 7 bad h0 h1 h12.1 h13 h16.2 h27 h6 h8 h9 hh1 hh11 hh12 hh6
              ·exact FQ.f10 _k9 0 h11.1 h12.2 h2 h29 h3 h9 hh10 hh12 hh4 hh7
           ·exact FQ.f11 _k10 8 bad h0 h1 h15 h16.2 h27 h3 h6 h8 h9 hh1 hh9
          ·exact FQ.f10 _k9 1 h11.1 h12.2 h2 h29 h3 h9 hh0 hh4 hh7 hh8
         ·rcases lt_or_ge (u-z/2) (1) with hh8|hh8
          ·exact FQ.f13 _k13 2 bad h0 h1 h12.1 h16.2 h21 h27 h29 h6 h9 hh1 hh7 hh8
          ·exact FQ.f13 _k13 3 bad h0 h1 h12.2 h16.2 h17 h21 h27 h29 h6 h9 hh1 hh8
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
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
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h21: 0≤ w+r-2*g ∨ 0≤ r+i-2*g:=by clear * - far;omega
  have h23: 0≤ r+i-w ∨ 0≤ w-2*g-a+r ∧ 0≤ -w+2*g+a-r:=by clear * - wf;omega
  have h27: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h28: 0≤ y:=by clear * - yn;omega
  have h29: 0≤ -e ∨ 0≤ -a ∨ 0≤ i-1 ∨ 0≤ v-1 ∨ 0≤ y-1:=by clear * - ex ge eu ii vn;omega
  by_contra! bad64
  have bad: 0≤ -1-(64*k+15*r-49*e-30*w-12*g+160*i-60*b-92*v+8*(2*D)+7*(16*(g/16))+9*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·exact FQ.f2 _k1 2 h16 h27.2 hh1
   ·rcases lt_or_ge ((r-e)/2) (4) with hh2|hh2
    ·exact FQ.f4 _k3 0 h11.2 h16 h20 h6 hh2
    ·rcases lt_or_ge k (4) with hh3|hh3
     ·exact FQ.f11 _k10 9 bad h0 h1 h15 h16 h21 h28 h3 h6 h9 hh1 hh3
     ·rcases lt_or_ge i (1) with hh4|hh4
      ·rcases lt_or_ge r (9) with hh5|hh5
       ·exact FQ.f12 _k11 3 bad h0 h1 h11.1 h15 h20 h21 h28 h3 h9 hh1 hh2 hh5
       ·rcases lt_or_ge u (2) with hh8|hh8
        ·rcases lt_or_ge v (1) with hh9|hh9
         ·rcases lt_or_ge ((r-e)/2) (5) with hh10|hh10
          ·exact FQ.f14 _k14 8 bad h0 h1 h11.2 h12.1 h15 h18.1 h21 h28 h6 hh1 hh10 hh3 hh8 hh9
          ·exact FQ.f14 _k14 9 bad h0 h1 h11.1 h12.1 h15 h18.1 h21 h28 h3 h6 h9 hh1 hh10 hh8
         ·exact FQ.f13 _k13 5 bad h0 h1 h12.1 h15 h16 h18.1 h21 h28 h6 h9 hh1 hh8 hh9
        ·rcases lt_or_ge (u/2) (1) with hh9|hh9
         ·exact FQ.f2 _k1 3 h14.2 hh8 hh9
         ·rcases h23 with h23|h23
          ·rcases lt_or_ge (g/8) (2) with hh11|hh11
           ·exact FQ.f15 _k15 1 bad h0 h1 h12.2 h13 h17.2 h18.2 h23 h28 h3 h6 h9 hh1 hh11 hh5 hh9
           ·exact FQ.f12 _k11 4 bad h0 h1 h15 h17.1 h21 h23 h27.2 h28 h3 h6 h9 hh11
          ·rcases lt_or_ge k (5) with hh11|hh11
           ·exact FQ.f8 _k7 0 h12.2 h18.2 h2 h3 h9 hh11 hh4 hh5 hh8
           ·rcases lt_or_ge (g/8) (2) with hh12|hh12
            ·rcases h29 with h29|h29|h29|h29|h29
             ·exact FQ.f12 _k11 5 bad h0 h1 h15 h17.2 h28 h29 h3 h9 hh1 hh11 hh12 hh5
             ·exact FQ.f16 _k16 0 bad h0 h1 h12.2 h13 h17.2 h18.2 h23.2 h28 h29 h6 h9 hh1 hh11 hh12 hh5 hh9
             ·exact FQ.f1 _k0 1 h29 hh4
             ·exact FQ.f15 _k15 2 bad h0 h1 h12.2 h13 h15 h17.2 h18.2 h28 h29 h6 h9 hh1 hh12 hh5 hh9
             ·exact FQ.f12 _k11 6 bad h0 h1 h15 h17.2 h29 h3 h6 h9 hh1 hh11 hh12 hh5
            ·exact FQ.f12 _k11 7 bad h0 h1 h15 h17.1 h20 h21 h27.2 h28 h3 h6 h9 hh12
      ·exact FQ.f12 _k11 8 bad h1 h11.1 h15 h20 h28 h3 h6 h9 hh1 hh2 hh3 hh4
  ·exact FQ.f11 _k10 10 bad h0 h1 h15 h16 h21 h27.2 h28 h3 h6 h8 h9
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h5: 0≤ e:=by clear * - en;omega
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
  have h29: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h30: 0≤ y:=by clear * - yn;omega
  have h34: 0≤ g-9 ∨ 0≤ D-2:=by clear * - hf zz un np ge gd0;omega
  have h35: 0≤ g-9 ∨ 0≤ 3-n ∨ 0≤ D-6:=by clear * - hf zz un np ge gd0;omega
  by_contra! bad64
  have bad: 0≤ -1-(64*k+15*r-49*e-30*w-12*g+160*i-60*b-92*v+8*(2*D)+7*(16*(g/16))+9*y):=by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·exact FQ.f2 _k1 2 h16 h29.2 hh0
  ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
   ·exact FQ.f3 _k2 0 h11.2 h6 h7 hh1
   ·rcases h24 with h24|h24
    ·rcases lt_or_ge k (1) with hh3|hh3
     ·rcases h35 with h35|h35|h35
      ·rcases lt_or_ge (g/8) (2) with hh5|hh5
       ·exact FQ.f2 _k1 4 h17.2 h35 hh5
       ·rcases lt_or_ge (g/16) (1) with hh6|hh6
        ·exact FQ.f3 _k2 1 h17.1 h29.2 hh5 hh6
        ·rcases lt_or_ge D (16) with hh7|hh7
         ·rcases lt_or_ge g (22) with hh8|hh8
          ·exact FQ.f12 _k11 9 bad h1 h11.1 h20.1 h25 h3 h30 h6 h9 hh1 hh3 hh6 hh8
          ·rcases lt_or_ge (g/8) (3) with hh9|hh9
           ·exact FQ.f2 _k1 5 h17.2 hh8 hh9
           ·rcases lt_or_ge v (1) with hh10|hh10
            ·rcases lt_or_ge ((r-e)/2) (1) with hh11|hh11
             ·rcases lt_or_ge D (12) with hh12|hh12
              ·exact FQ.f13 _k13 6 bad h1 h11.2 h17.1 h20.1 h25 h3 h30 h6 h9 hh11 hh12 hh6 hh9
              ·rcases lt_or_ge g (25) with hh13|hh13
               ·exact FQ.f12 _k11 10 bad h1 h11.1 h20.1 h3 h30 h6 h9 hh1 hh12 hh13 hh3 hh6
               ·rcases lt_or_ge (g/8) (4) with hh14|hh14
                ·exact FQ.f2 _k1 6 h17.2 hh13 hh14
                ·rcases lt_or_ge k (0) with hh15|hh15
                 ·exact FQ.f13 _k13 7 bad h11.1 h17.1 h20.1 h25 h29.2 h3 h30 h4 h6 h9 hh1 hh14 hh15
                 ·exact FQ.f13 _k13 8 bad h1 h11.2 h17.1 h20.2 h25 h29.2 h30 h6 hh10 hh11 hh14 hh15 hh7
             ·exact FQ.f12 _k11 11 bad h11.1 h20.1 h25 h29.2 h3 h30 h4 h6 h9 hh11 hh3 hh6
            ·exact FQ.f8 _k7 1 h11.1 h19 h2 h20.1 h4 h9 hh1 hh10 hh3
         ·rcases lt_or_ge (g/8) (4) with hh8|hh8
          ·exact FQ.f13 _k13 9 bad h1 h11.1 h17.2 h20.1 h3 h30 h6 h9 hh1 hh3 hh6 hh7 hh8
          ·rcases lt_or_ge (g/16) (2) with hh9|hh9
           ·exact FQ.f3 _k2 2 h17.1 h29.2 hh8 hh9
           ·exact FQ.f12 _k11 12 bad h1 h11.1 h20.1 h25 h29.2 h3 h30 h6 h9 hh1 hh3 hh9
      ·exact FQ.f13 _k13 10 bad h10 h16 h20.1 h24 h25 h3 h30 h35 h4 h6 h9 hh0 hh3
      ·rcases lt_or_ge g (9) with hh5|hh5
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·exact FQ.f12 _k11 13 bad h11.1 h2 h20.1 h3 h30 h35 h9 hh0 hh1 hh3 hh5 hh6
        ·exact FQ.f12 _k11 14 bad h1 h11.1 h20.1 h3 h30 h35 h6 h9 hh0 hh1 hh5 hh6
       ·rcases lt_or_ge (g/8) (2) with hh6|hh6
        ·exact FQ.f2 _k1 7 h17.2 hh5 hh6
        ·rcases lt_or_ge (g/16) (1) with hh7|hh7
         ·exact FQ.f3 _k2 1 h17.1 h29.2 hh6 hh7
         ·rcases lt_or_ge D (16) with hh8|hh8
          ·rcases lt_or_ge g (22) with hh9|hh9
           ·exact FQ.f12 _k11 9 bad h1 h11.1 h20.1 h25 h3 h30 h6 h9 hh1 hh3 hh7 hh9
           ·rcases lt_or_ge (g/8) (3) with hh10|hh10
            ·exact FQ.f2 _k1 8 h17.2 hh10 hh9
            ·rcases lt_or_ge v (1) with hh11|hh11
             ·rcases lt_or_ge ((r-e)/2) (1) with hh12|hh12
              ·rcases lt_or_ge D (12) with hh13|hh13
               ·exact FQ.f13 _k13 11 bad h1 h11.2 h17.1 h20.1 h25 h3 h30 h6 h9 hh10 hh12 hh13 hh7
               ·rcases lt_or_ge g (25) with hh14|hh14
                ·exact FQ.f12 _k11 10 bad h1 h11.1 h20.1 h3 h30 h6 h9 hh1 hh13 hh14 hh3 hh7
                ·rcases lt_or_ge (g/8) (4) with hh15|hh15
                 ·exact FQ.f2 _k1 6 h17.2 hh14 hh15
                 ·rcases lt_or_ge k (0) with hh16|hh16
                  ·exact FQ.f13 _k13 7 bad h11.1 h17.1 h20.1 h25 h29.2 h3 h30 h4 h6 h9 hh1 hh15 hh16
                  ·exact FQ.f13 _k13 8 bad h1 h11.2 h17.1 h20.2 h25 h29.2 h30 h6 hh11 hh12 hh15 hh16 hh8
              ·exact FQ.f12 _k11 11 bad h11.1 h20.1 h25 h29.2 h3 h30 h4 h6 h9 hh12 hh3 hh7
             ·exact FQ.f8 _k7 1 h11.1 h19 h2 h20.1 h4 h9 hh1 hh11 hh3
          ·rcases lt_or_ge (g/8) (4) with hh9|hh9
           ·exact FQ.f13 _k13 9 bad h1 h11.1 h17.2 h20.1 h3 h30 h6 h9 hh1 hh3 hh7 hh8 hh9
           ·rcases lt_or_ge (g/16) (2) with hh10|hh10
            ·exact FQ.f3 _k2 3 h17.1 h29.2 hh10 hh9
            ·exact FQ.f12 _k11 15 bad h1 h11.1 h20.1 h25 h29.2 h3 h30 h6 h9 hh1 hh10 hh3
     ·rcases lt_or_ge n (8) with hh5|hh5
      ·rcases lt_or_ge r (2) with hh6|hh6
       ·exact FQ.f6 _k5 1 h10 h16 h20.2 h24 hh3 hh5 hh6
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·exact FQ.f3 _k2 4 h11.2 h6 hh6 hh7
        ·rcases lt_or_ge D (3) with hh8|hh8
         ·rcases h34 with h34|h34
          ·rcases lt_or_ge (g/8) (2) with hh12|hh12
           ·exact FQ.f2 _k1 4 h17.2 h34 hh12
           ·rcases lt_or_ge ((r-e)/2) (6) with hh13|hh13
            ·exact FQ.f13 _k13 12 bad h1 h11.2 h17.1 h20.1 h25 h29.2 h3 h30 h6 h9 hh12 hh13 hh8
            ·exact FQ.f13 _k13 13 bad h0 h1 h11.1 h17.1 h20.1 h25 h29.2 h3 h30 h6 h9 hh12 hh13
          ·rcases h35 with h35|h35|h35
           ·rcases lt_or_ge (g/8) (2) with hh13|hh13
            ·exact FQ.f2 _k1 4 h17.2 h35 hh13
            ·rcases lt_or_ge ((r-e)/2) (6) with hh14|hh14
             ·exact FQ.f13 _k13 12 bad h1 h11.2 h17.1 h20.1 h25 h29.2 h3 h30 h6 h9 hh13 hh14 hh8
             ·exact FQ.f12 _k11 16 bad h0 h1 h11.1 h20.1 h25 h29.2 h3 h30 h34 h6 h9 hh14
           ·rcases lt_or_ge ((r-e)/2) (3) with hh13|hh13
            ·exact FQ.f8 _k7 2 h10 h11.2 h16 h20.2 h24 h35 h6 hh13 hh3
            ·rcases lt_or_ge k (3) with hh14|hh14
             ·exact FQ.f14 _k14 10 bad h1 h10 h11.1 h20.1 h24 h3 h30 h34 h35 h6 h9 hh0 hh13 hh14
             ·exact FQ.f13 _k13 14 bad h0 h1 h10 h20.2 h24 h3 h30 h34 h35 h6 h9 hh0 hh14
           ·exact FQ.f1 _k0 2 h35 hh8
         ·rcases lt_or_ge r (3) with hh9|hh9
          ·exact FQ.f14 _k14 11 bad h0 h1 h10 h11.1 h19 h20.2 h24 h25 h30 hh0 hh3 hh5 hh7 hh9
          ·rcases h35 with h35|h35|h35
           ·rcases lt_or_ge (g/8) (2) with hh11|hh11
            ·exact FQ.f2 _k1 4 h17.2 h35 hh11
            ·rcases lt_or_ge k (4) with hh12|hh12
             ·exact FQ.f14 _k14 12 bad h1 h10 h17.1 h20.1 h24 h29.2 h3 h30 h6 h9 hh11 hh12 hh5 hh8
             ·exact FQ.f14 _k14 13 bad h0 h1 h10 h17.1 h20.2 h24 h29.2 h30 h6 h9 hh11 hh12 hh5 hh8
           ·exact FQ.f13 _k13 15 bad h0 h1 h10 h16 h20.2 h24 h3 h30 h35 h6 h9 hh0 hh8
           ·rcases lt_or_ge (g/8) (2) with hh11|hh11
            ·exact FQ.f12 _k11 17 bad h0 h1 h17.2 h3 h30 h35 h6 h9 hh0 hh11 hh3 hh9
            ·exact FQ.f14 _k14 14 bad h0 h1 h10 h17.1 h20.2 h24 h29.2 h3 h30 h35 h6 h9 hh11 hh5
      ·rcases h35 with h35|h35|h35
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·exact FQ.f2 _k1 4 h17.2 h35 hh7
        ·rcases lt_or_ge (g/16) (1) with hh8|hh8
         ·exact FQ.f3 _k2 1 h17.1 h29.2 hh7 hh8
         ·rcases h23 with h23|h23
          ·rcases lt_or_ge w (1) with hh12|hh12
           ·exact FQ.f11 _k10 11 bad h0 h1 h20.2 h23 h25 h29.2 h30 h6 hh12 hh3 hh8
           ·rcases lt_or_ge ((r-e)/2) (1) with hh13|hh13
            ·exact FQ.f5 _k4 0 h11.2 h20.2 h6 hh12 hh13 hh3
            ·rcases lt_or_ge (g/8) (4) with hh16|hh16
             ·rcases lt_or_ge D (11) with hh17|hh17
              ·rcases lt_or_ge (g/8) (3) with hh18|hh18
               ·exact FQ.f13 _k13 16 bad h0 h1 h11.1 h17.2 h25 h3 h30 h6 h9 hh13 hh18 hh3 hh8
               ·exact FQ.f12 _k11 18 bad h0 h1 h17.1 h20.1 h25 h3 h30 h6 h9 hh17 hh18 hh8
              ·exact FQ.f13 _k13 17 bad h0 h1 h11.1 h17.2 h3 h30 h6 h9 hh13 hh16 hh17 hh3 hh8
             ·rcases lt_or_ge (g/16) (2) with hh17|hh17
              ·exact FQ.f3 _k2 2 h17.1 h29.2 hh16 hh17
              ·exact FQ.f12 _k11 19 bad h0 h1 h11.1 h25 h29.2 h3 h30 h6 h9 hh13 hh17 hh3
          ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
           ·exact FQ.f3 _k2 5 h11.2 h23 h6 hh10
           ·rcases lt_or_ge D (10) with hh12|hh12
            ·exact FQ.f12 _k11 20 bad h0 h1 h11.1 h25 h3 h30 h6 h9 hh10 hh12 hh3 hh8
            ·rcases lt_or_ge g (23) with hh13|hh13
             ·exact FQ.f12 _k11 21 bad h0 h1 h11.1 h3 h30 h6 h9 hh10 hh12 hh13 hh3 hh8
             ·rcases lt_or_ge (g/8) (3) with hh14|hh14
              ·exact FQ.f2 _k1 9 h17.2 hh13 hh14
              ·rcases lt_or_ge D (11) with hh16|hh16
               ·exact FQ.f12 _k11 22 bad h0 h1 h17.1 h20.1 h25 h3 h30 h6 h9 hh14 hh16 hh8
               ·rcases lt_or_ge g (25) with hh17|hh17
                ·exact FQ.f12 _k11 23 bad h0 h1 h11.1 h3 h30 h6 h9 hh10 hh16 hh17 hh3 hh8
                ·rcases lt_or_ge (g/8) (4) with hh18|hh18
                 ·exact FQ.f2 _k1 6 h17.2 hh17 hh18
                 ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                  ·exact FQ.f3 _k2 2 h17.1 h29.2 hh18 hh19
                  ·exact FQ.f12 _k11 19 bad h0 h1 h11.1 h25 h29.2 h3 h30 h6 h9 hh10 hh19 hh3
       ·exact FQ.f1 _k0 3 h35 hh5
       ·rcases h23 with h23|h23
        ·rcases lt_or_ge g (9) with hh8|hh8
         ·exact FQ.f11 _k10 12 bad h0 h1 h20.2 h23 h30 h35 h6 h9 hh0 hh3 hh8
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·exact FQ.f2 _k1 7 h17.2 hh8 hh9
          ·rcases lt_or_ge (g/16) (1) with hh10|hh10
           ·exact FQ.f3 _k2 6 h17.1 h29.2 hh10 hh9
           ·rcases lt_or_ge g (23) with hh14|hh14
            ·exact FQ.f11 _k10 13 bad h0 h1 h20.2 h25 h30 h6 h9 hh10 hh14 hh3
            ·rcases lt_or_ge w (1) with hh15|hh15
             ·exact FQ.f11 _k10 14 bad h0 h1 h20.2 h23 h25 h29.2 h30 h6 hh10 hh15 hh3
             ·rcases lt_or_ge ((r-e)/2) (1) with hh16|hh16
              ·exact FQ.f5 _k4 0 h11.2 h20.2 h6 hh15 hh16 hh3
              ·rcases lt_or_ge (g/8) (3) with hh18|hh18
               ·exact FQ.f2 _k1 9 h17.2 hh14 hh18
               ·rcases lt_or_ge D (11) with hh20|hh20
                ·exact FQ.f12 _k11 24 bad h0 h1 h17.1 h20.1 h25 h3 h30 h6 h9 hh10 hh18 hh20
                ·rcases lt_or_ge g (25) with hh21|hh21
                 ·exact FQ.f12 _k11 25 bad h0 h1 h11.1 h3 h30 h6 h9 hh10 hh16 hh20 hh21 hh3
                 ·rcases lt_or_ge (g/8) (4) with hh22|hh22
                  ·exact FQ.f2 _k1 6 h17.2 hh21 hh22
                  ·rcases lt_or_ge (g/16) (2) with hh23|hh23
                   ·exact FQ.f3 _k2 2 h17.1 h29.2 hh22 hh23
                   ·exact FQ.f12 _k11 19 bad h0 h1 h11.1 h25 h29.2 h3 h30 h6 h9 hh16 hh23 hh3
        ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
         ·exact FQ.f3 _k2 5 h11.2 h23 h6 hh8
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·exact FQ.f13 _k13 18 bad h0 h1 h11.1 h17.2 h3 h30 h35 h6 h9 hh0 hh3 hh8 hh9
          ·rcases lt_or_ge (g/16) (1) with hh10|hh10
           ·exact FQ.f3 _k2 6 h17.1 h29.2 hh10 hh9
           ·rcases lt_or_ge (g/8) (3) with hh12|hh12
            ·exact FQ.f12 _k11 26 bad h0 h1 h17.2 h20.2 h25 h30 h6 h9 hh10 hh12 hh3
            ·rcases lt_or_ge D (11) with hh14|hh14
             ·exact FQ.f12 _k11 24 bad h0 h1 h17.1 h20.1 h25 h3 h30 h6 h9 hh10 hh12 hh14
             ·rcases lt_or_ge g (25) with hh15|hh15
              ·exact FQ.f12 _k11 27 bad h0 h1 h11.1 h3 h30 h6 h9 hh10 hh14 hh15 hh3 hh8
              ·rcases lt_or_ge (g/8) (4) with hh16|hh16
               ·exact FQ.f2 _k1 6 h17.2 hh15 hh16
               ·rcases lt_or_ge (g/16) (2) with hh17|hh17
                ·exact FQ.f3 _k2 2 h17.1 h29.2 hh16 hh17
                ·exact FQ.f12 _k11 28 bad h0 h1 h11.1 h25 h29.2 h3 h30 h6 h9 hh17 hh3 hh8
    ·rcases lt_or_ge k (1) with hh3|hh3
     ·rcases lt_or_ge n (4) with hh4|hh4
      ·exact FQ.f12 _k11 29 bad h16 h20.1 h24 h25 h3 h30 h4 h6 h9 hh0 hh3 hh4
      ·rcases h35 with h35|h35|h35
       ·rcases lt_or_ge (g/8) (2) with hh6|hh6
        ·exact FQ.f2 _k1 4 h17.2 h35 hh6
        ·rcases lt_or_ge (g/16) (1) with hh7|hh7
         ·exact FQ.f3 _k2 1 h17.1 h29.2 hh6 hh7
         ·rcases lt_or_ge D (16) with hh9|hh9
          ·rcases lt_or_ge g (22) with hh10|hh10
           ·exact FQ.f12 _k11 30 bad h1 h11.1 h20.1 h25 h3 h30 h6 h9 hh1 hh10 hh3 hh7
           ·rcases lt_or_ge (g/8) (3) with hh11|hh11
            ·exact FQ.f2 _k1 5 h17.2 hh10 hh11
            ·rcases lt_or_ge v (1) with hh12|hh12
             ·rcases lt_or_ge ((r-e)/2) (1) with hh13|hh13
              ·rcases lt_or_ge D (12) with hh14|hh14
               ·exact FQ.f13 _k13 11 bad h1 h11.2 h17.1 h20.1 h25 h3 h30 h6 h9 hh11 hh13 hh14 hh7
               ·rcases lt_or_ge g (25) with hh15|hh15
                ·exact FQ.f12 _k11 10 bad h1 h11.1 h20.1 h3 h30 h6 h9 hh1 hh14 hh15 hh3 hh7
                ·rcases lt_or_ge (g/8) (4) with hh16|hh16
                 ·exact FQ.f2 _k1 6 h17.2 hh15 hh16
                 ·rcases lt_or_ge k (0) with hh17|hh17
                  ·exact FQ.f13 _k13 7 bad h11.1 h17.1 h20.1 h25 h29.2 h3 h30 h4 h6 h9 hh1 hh16 hh17
                  ·exact FQ.f13 _k13 8 bad h1 h11.2 h17.1 h20.2 h25 h29.2 h30 h6 hh12 hh13 hh16 hh17 hh9
              ·exact FQ.f12 _k11 11 bad h11.1 h20.1 h25 h29.2 h3 h30 h4 h6 h9 hh13 hh3 hh7
             ·exact FQ.f8 _k7 1 h11.1 h19 h2 h20.1 h4 h9 hh1 hh12 hh3
          ·rcases lt_or_ge (g/8) (4) with hh10|hh10
           ·exact FQ.f13 _k13 19 bad h1 h11.1 h17.2 h20.1 h3 h30 h6 h9 hh1 hh10 hh3 hh7 hh9
           ·rcases lt_or_ge (g/16) (2) with hh11|hh11
            ·exact FQ.f3 _k2 2 h17.1 h29.2 hh10 hh11
            ·exact FQ.f12 _k11 15 bad h1 h11.1 h20.1 h25 h29.2 h3 h30 h6 h9 hh1 hh11 hh3
       ·exact FQ.f1 _k0 4 h35 hh4
       ·rcases lt_or_ge g (9) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·exact FQ.f12 _k11 13 bad h11.1 h2 h20.1 h3 h30 h35 h9 hh0 hh1 hh3 hh6 hh7
         ·exact FQ.f12 _k11 14 bad h1 h11.1 h20.1 h3 h30 h35 h6 h9 hh0 hh1 hh6 hh7
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·exact FQ.f2 _k1 7 h17.2 hh6 hh7
         ·rcases lt_or_ge (g/16) (1) with hh8|hh8
          ·exact FQ.f3 _k2 1 h17.1 h29.2 hh7 hh8
          ·rcases lt_or_ge D (16) with hh10|hh10
           ·rcases lt_or_ge g (22) with hh11|hh11
            ·exact FQ.f12 _k11 30 bad h1 h11.1 h20.1 h25 h3 h30 h6 h9 hh1 hh11 hh3 hh8
            ·rcases lt_or_ge (g/8) (3) with hh12|hh12
             ·exact FQ.f2 _k1 5 h17.2 hh11 hh12
             ·rcases lt_or_ge v (1) with hh13|hh13
              ·rcases lt_or_ge ((r-e)/2) (1) with hh14|hh14
               ·rcases lt_or_ge D (12) with hh15|hh15
                ·exact FQ.f13 _k13 11 bad h1 h11.2 h17.1 h20.1 h25 h3 h30 h6 h9 hh12 hh14 hh15 hh8
                ·rcases lt_or_ge g (25) with hh16|hh16
                 ·exact FQ.f12 _k11 10 bad h1 h11.1 h20.1 h3 h30 h6 h9 hh1 hh15 hh16 hh3 hh8
                 ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                  ·exact FQ.f2 _k1 6 h17.2 hh16 hh17
                  ·rcases lt_or_ge k (0) with hh18|hh18
                   ·exact FQ.f13 _k13 7 bad h11.1 h17.1 h20.1 h25 h29.2 h3 h30 h4 h6 h9 hh1 hh17 hh18
                   ·exact FQ.f13 _k13 20 bad h1 h11.2 h17.1 h20.2 h25 h29.2 h30 h6 hh10 hh13 hh14 hh17 hh18
               ·exact FQ.f12 _k11 11 bad h11.1 h20.1 h25 h29.2 h3 h30 h4 h6 h9 hh14 hh3 hh8
              ·exact FQ.f8 _k7 1 h11.1 h19 h2 h20.1 h4 h9 hh1 hh13 hh3
           ·rcases lt_or_ge (g/8) (4) with hh11|hh11
            ·exact FQ.f13 _k13 21 bad h1 h11.1 h17.2 h20.1 h3 h30 h6 h9 hh1 hh10 hh11 hh3 hh8
            ·rcases lt_or_ge (g/16) (2) with hh12|hh12
             ·exact FQ.f3 _k2 2 h17.1 h29.2 hh11 hh12
             ·exact FQ.f12 _k11 15 bad h1 h11.1 h20.1 h25 h29.2 h3 h30 h6 h9 hh1 hh12 hh3
     ·rcases lt_or_ge D (4) with hh5|hh5
      ·rcases h34 with h34|h34
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·exact FQ.f2 _k1 4 h17.2 h34 hh7
        ·rcases lt_or_ge k (3) with hh8|hh8
         ·exact FQ.f12 _k11 31 bad h17.1 h20.1 h25 h29.2 h3 h30 h4 h6 h9 hh5 hh7 hh8
         ·rcases lt_or_ge (g/16) (1) with hh9|hh9
          ·exact FQ.f3 _k2 1 h17.1 h29.2 hh7 hh9
          ·exact FQ.f11 _k10 15 bad h0 h1 h20.2 h25 h3 h30 h6 h9 hh5 hh8 hh9
       ·rcases lt_or_ge ((r-e)/2) (2) with hh7|hh7
        ·rcases h35 with h35|h35|h35
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·exact FQ.f2 _k1 4 h17.2 h35 hh9
          ·exact FQ.f8 _k7 3 h11.2 h17.1 h25 h3 h4 h6 hh5 hh7 hh9
         ·exact FQ.f13 _k13 22 bad h1 h11.2 h16 h20.2 h24 h25 h30 h35 h4 h6 hh0 hh3 hh7
         ·exact FQ.f1 _k0 5 h35 hh5
        ·rcases lt_or_ge k (2) with hh9|hh9
         ·rcases lt_or_ge i (1) with hh10|hh10
          ·exact FQ.f8 _k7 4 h11.1 h2 h20.1 h3 h5 h9 hh10 hh7 hh9
          ·rcases lt_or_ge (g/8) (2) with hh11|hh11
           ·exact FQ.f13 _k13 23 bad h1 h11.1 h17.2 h3 h30 h34 h6 h9 hh0 hh10 hh11 hh3 hh7
           ·exact FQ.f12 _k12 0 bad h17.1 h20.1 h25 h29.2 h3 h30 h4 h6 h9 hh11 hh5 hh9
         ·rcases lt_or_ge v (1) with hh10|hh10
          ·rcases lt_or_ge r (6) with hh11|hh11
           ·rcases lt_or_ge g (9) with hh12|hh12
            ·exact FQ.f11 _k10 16 bad h0 h1 h20.2 h30 h34 h6 hh0 hh10 hh11 hh12 hh9
            ·rcases lt_or_ge (g/8) (2) with hh13|hh13
             ·exact FQ.f2 _k1 7 h17.2 hh12 hh13
             ·exact FQ.f12 _k12 1 bad h1 h17.1 h20.2 h25 h29.2 h30 h4 h6 hh11 hh13 hh5 hh9
           ·rcases lt_or_ge ((r-e)/2) (3) with hh12|hh12
            ·exact FQ.f3 _k2 7 h11.2 h6 hh11 hh12
            ·rcases lt_or_ge w (5) with hh13|hh13
             ·exact FQ.f12 _k12 2 bad h0 h1 h11.1 h20.1 h25 h30 h9 hh0 hh10 hh12 hh13 hh5
             ·rcases lt_or_ge g (9) with hh14|hh14
              ·exact FQ.f11 _k10 17 bad h0 h1 h20.2 h3 h30 h34 h6 h9 hh0 hh13 hh14
              ·rcases lt_or_ge (g/8) (2) with hh15|hh15
               ·exact FQ.f2 _k1 7 h17.2 hh14 hh15
               ·rcases lt_or_ge (g/16) (1) with hh16|hh16
                ·exact FQ.f3 _k2 1 h17.1 h29.2 hh15 hh16
                ·exact FQ.f12 _k12 3 bad h0 h1 h17.1 h20.1 h25 h3 h30 h6 h9 hh15 hh16 hh5
          ·rcases lt_or_ge (g/8) (2) with hh11|hh11
           ·exact FQ.f13 _k13 24 bad h0 h1 h11.1 h17.2 h20.1 h30 h34 h6 h9 hh0 hh10 hh11 hh7
           ·exact FQ.f12 _k12 4 bad h0 h1 h17.1 h20.1 h25 h29.2 h30 h6 h9 hh10 hh11 hh5
      ·rcases lt_or_ge n (4) with hh6|hh6
       ·rcases lt_or_ge w (3) with hh7|hh7
        ·exact FQ.f12 _k12 5 bad h0 h1 h16 h20.1 h24 h30 h6 h9 hh0 hh5 hh6 hh7
        ·rcases lt_or_ge k (2) with hh8|hh8
         ·exact FQ.f12 _k12 6 bad h1 h20.2 h24 h3 h30 h6 h9 hh0 hh5 hh6 hh7 hh8
         ·exact FQ.f12 _k12 7 bad h0 h1 h20.2 h24 h30 h6 h9 hh0 hh5 hh6 hh7 hh8
       ·rcases h35 with h35|h35|h35
        ·rcases lt_or_ge (g/8) (2) with hh8|hh8
         ·exact FQ.f2 _k1 4 h17.2 h35 hh8
         ·rcases lt_or_ge (g/16) (1) with hh9|hh9
          ·exact FQ.f3 _k2 1 h17.1 h29.2 hh8 hh9
          ·rcases h23 with h23|h23
           ·rcases lt_or_ge g (23) with hh13|hh13
            ·exact FQ.f11 _k10 18 bad h0 h1 h20.2 h25 h30 h6 h9 hh13 hh3 hh9
            ·rcases lt_or_ge (g/8) (3) with hh14|hh14
             ·exact FQ.f2 _k1 9 h17.2 hh13 hh14
             ·rcases lt_or_ge D (11) with hh16|hh16
              ·exact FQ.f12 _k11 22 bad h0 h1 h17.1 h20.1 h25 h3 h30 h6 h9 hh14 hh16 hh9
              ·rcases lt_or_ge g (25) with hh17|hh17
               ·exact FQ.f11 _k10 19 bad h0 h1 h20.2 h23 h30 h6 h9 hh16 hh17 hh3 hh9
               ·rcases lt_or_ge (g/8) (4) with hh18|hh18
                ·exact FQ.f2 _k1 6 h17.2 hh17 hh18
                ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                 ·exact FQ.f3 _k2 2 h17.1 h29.2 hh18 hh19
                 ·exact FQ.f11 _k10 20 bad h0 h1 h20.2 h25 h29.2 h30 h6 h9 hh19 hh3
           ·rcases lt_or_ge ((r-e)/2) (1) with hh11|hh11
            ·exact FQ.f3 _k2 5 h11.2 h23 h6 hh11
            ·rcases lt_or_ge (g/8) (3) with hh13|hh13
             ·exact FQ.f12 _k12 8 bad h0 h1 h17.2 h20.2 h25 h30 h6 h9 hh13 hh3 hh9
             ·rcases lt_or_ge D (11) with hh15|hh15
              ·exact FQ.f12 _k11 22 bad h0 h1 h17.1 h20.1 h25 h3 h30 h6 h9 hh13 hh15 hh9
              ·rcases lt_or_ge g (25) with hh16|hh16
               ·exact FQ.f12 _k11 23 bad h0 h1 h11.1 h3 h30 h6 h9 hh11 hh15 hh16 hh3 hh9
               ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                ·exact FQ.f2 _k1 6 h17.2 hh16 hh17
                ·rcases lt_or_ge (g/16) (2) with hh18|hh18
                 ·exact FQ.f3 _k2 2 h17.1 h29.2 hh17 hh18
                 ·exact FQ.f12 _k11 19 bad h0 h1 h11.1 h25 h29.2 h3 h30 h6 h9 hh11 hh18 hh3
        ·exact FQ.f1 _k0 4 h35 hh6
        ·rcases h23 with h23|h23
         ·rcases lt_or_ge g (9) with hh9|hh9
          ·exact FQ.f11 _k10 12 bad h0 h1 h20.2 h23 h30 h35 h6 h9 hh0 hh3 hh9
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·exact FQ.f2 _k1 10 h17.2 hh10 hh9
           ·rcases lt_or_ge (g/16) (1) with hh11|hh11
            ·exact FQ.f3 _k2 1 h17.1 h29.2 hh10 hh11
            ·rcases lt_or_ge g (23) with hh14|hh14
             ·exact FQ.f11 _k10 13 bad h0 h1 h20.2 h25 h30 h6 h9 hh11 hh14 hh3
             ·rcases lt_or_ge (g/8) (3) with hh15|hh15
              ·exact FQ.f2 _k1 9 h17.2 hh14 hh15
              ·rcases lt_or_ge D (11) with hh17|hh17
               ·exact FQ.f12 _k11 24 bad h0 h1 h17.1 h20.1 h25 h3 h30 h6 h9 hh11 hh15 hh17
               ·rcases lt_or_ge g (25) with hh18|hh18
                ·exact FQ.f11 _k10 21 bad h0 h1 h20.2 h23 h30 h6 h9 hh11 hh17 hh18 hh3
                ·rcases lt_or_ge (g/8) (4) with hh19|hh19
                 ·exact FQ.f2 _k1 6 h17.2 hh18 hh19
                 ·rcases lt_or_ge (g/16) (2) with hh20|hh20
                  ·exact FQ.f3 _k2 2 h17.1 h29.2 hh19 hh20
                  ·exact FQ.f11 _k10 20 bad h0 h1 h20.2 h25 h29.2 h30 h6 h9 hh20 hh3
         ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
          ·exact FQ.f3 _k2 5 h11.2 h23 h6 hh9
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·exact FQ.f13 _k13 25 bad h0 h1 h11.1 h17.2 h3 h30 h35 h6 h9 hh0 hh10 hh3 hh9
           ·rcases lt_or_ge (g/16) (1) with hh11|hh11
            ·exact FQ.f3 _k2 1 h17.1 h29.2 hh10 hh11
            ·rcases lt_or_ge (g/8) (3) with hh13|hh13
             ·exact FQ.f12 _k11 26 bad h0 h1 h17.2 h20.2 h25 h30 h6 h9 hh11 hh13 hh3
             ·rcases lt_or_ge D (11) with hh15|hh15
              ·exact FQ.f12 _k11 24 bad h0 h1 h17.1 h20.1 h25 h3 h30 h6 h9 hh11 hh13 hh15
              ·rcases lt_or_ge g (25) with hh16|hh16
               ·exact FQ.f12 _k11 27 bad h0 h1 h11.1 h3 h30 h6 h9 hh11 hh15 hh16 hh3 hh9
               ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                ·exact FQ.f2 _k1 6 h17.2 hh16 hh17
                ·rcases lt_or_ge (g/16) (2) with hh18|hh18
                 ·exact FQ.f3 _k2 2 h17.1 h29.2 hh17 hh18
                 ·exact FQ.f12 _k11 28 bad h0 h1 h11.1 h25 h29.2 h3 h30 h6 h9 hh18 hh3 hh9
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
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0≤ 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0≤ 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - va iv ii;omega
  have h26: 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g:=by clear * - ii;omega
  have h27: 0≤ y:=by clear * - yn;omega
  have h28: 0≤ -e ∨ 0≤ -a ∨ 0≤ i-1 ∨ 0≤ v-1 ∨ 0≤ y-1:=by clear * - ex ge eu ii vn;omega
  have h29: 0≤ u-4*(u/4) ∧ 0≤ 3-u+4*(u/4):=by clear * - ii;omega
  have h30: 0≤ g-9 ∨ 0≤ u-4*(u/4)-1 ∨ 0≤ D-2:=by clear * - rise zz ge gd0;omega
  by_contra! bad64
  have bad: 0≤ -1-(64*k+15*r-49*e-30*w-12*g+160*i-60*b-92*v+8*(2*D)+7*(16*(g/16))+9*y):=by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·exact FQ.f2 _k1 2 h16 h26.2 hh0
  ·rcases lt_or_ge k (6) with hh1|hh1
   ·rcases lt_or_ge u (6) with hh2|hh2
    ·rcases lt_or_ge r (6) with hh3|hh3
     ·exact FQ.f14 _k14 15 bad h10 h12.1 h15 h16 h18.1 h20.1 h27 h3 h4 h6 h9 hh0 hh2 hh3
     ·rcases lt_or_ge u (5) with hh4|hh4
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·exact FQ.f14 _k14 16 bad h0 h1 h10 h12.1 h15 h16 h18.1 h20.1 h27 h3 h9 hh0 hh4 hh5
       ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
        ·exact FQ.f3 _k2 7 h11.2 h6 hh3 hh6
        ·rcases lt_or_ge u (4) with hh7|hh7
         ·rcases lt_or_ge r (8) with hh8|hh8
          ·rcases lt_or_ge i (1) with hh9|hh9
           ·exact FQ.f10 _k9 2 h10 h12.1 h16 h18.1 h2 h20.1 h3 h9 hh7 hh8 hh9
           ·rcases lt_or_ge k (4) with hh10|hh10
            ·exact FQ.f12 _k12 9 bad h10 h15 h16 h20.1 h27 h3 h4 h6 h9 hh0 hh10 hh8
            ·exact FQ.f14 _k14 17 bad h1 h10 h12.1 h15 h18.1 h20.1 h27 h4 h6 hh0 hh10 hh7 hh8 hh9
          ·rcases lt_or_ge ((r-e)/2) (4) with hh9|hh9
           ·exact FQ.f3 _k2 8 h11.2 h6 hh8 hh9
           ·rcases lt_or_ge (g/8) (2) with hh10|hh10
            ·rcases lt_or_ge k (4) with hh11|hh11
             ·exact FQ.f12 _k12 10 bad h0 h1 h10 h15 h16 h20.1 h27 h3 h6 h9 hh0 hh11
             ·rcases lt_or_ge v (1) with hh16|hh16
              ·rcases h28 with h28|h28|h28|h28|h28
               ·exact FQ.f1 _k0 0 h28 hh5
               ·exact FQ.f14 _k14 18 bad h0 h1 h11.1 h15 h17.2 h20.2 h27 h28 h6 hh0 hh10 hh11 hh16 hh9
               ·exact FQ.f13 _k13 26 bad h1 h11.1 h15 h17.2 h27 h28 h3 h6 h9 hh0 hh10 hh11 hh9
               ·exact FQ.f1 _k0 1 h28 hh16
               ·rcases lt_or_ge u (2) with hh18|hh18
                ·exact FQ.f14 _k14 19 bad h0 h1 h12.1 h15 h17.2 h18.1 h28 h6 h9 hh0 hh10 hh11 hh16 hh18
                ·exact FQ.f15 _k15 3 bad h0 h1 h11.1 h12.2 h15 h17.2 h18.2 h28 h3 h6 h9 hh0 hh10 hh18 hh9
              ·exact FQ.f12 _k12 11 bad h0 h1 h10 h15 h16 h20.1 h27 h6 h9 hh0 hh1 hh16
            ·exact FQ.f13 _k13 27 bad h0 h1 h10 h15 h17.1 h20.1 h26.2 h27 h3 h6 h9 hh1 hh10
         ·rcases lt_or_ge (u/2) (2) with hh8|hh8
          ·exact FQ.f2 _k1 11 h14.2 hh7 hh8
          ·rcases lt_or_ge (u/4) (1) with hh9|hh9
           ·exact FQ.f2 _k1 12 h29.2 hh7 hh9
           ·rcases h30 with h30|h30|h30
            ·rcases lt_or_ge ((r-e)/2) (4) with hh11|hh11
             ·exact FQ.f16 _k16 1 bad h1 h10 h11.2 h12.1 h13 h18.1 h20.1 h27 h3 h30 h6 h9 hh0 hh11 hh4 hh8
             ·exact FQ.f16 _k16 2 bad h1 h10 h11.1 h12.2 h13 h18.2 h20.1 h27 h3 h6 h9 hh0 hh1 hh11 hh7 hh8
            ·exact FQ.f2 _k1 13 h30 hh4 hh9
            ·exact FQ.f15 _k15 4 bad h0 h1 h10 h11.1 h12.1 h18.1 h20.1 h27 h3 h30 h6 h9 hh0 hh4 hh6
      ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
       ·exact FQ.f3 _k2 7 h11.2 h6 hh3 hh6
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·exact FQ.f15 _k15 5 bad h1 h11.1 h12.2 h15 h17.2 h18.2 h27 h3 h6 h9 hh0 hh1 hh4 hh6 hh7
        ·exact FQ.f15 _k15 6 bad h10 h12.2 h15 h17.1 h18.2 h20.1 h26.2 h27 h3 h4 h6 h9 hh1 hh4 hh7
    ·exact FQ.f14 _k14 20 bad h10 h12.2 h15 h18.2 h20.1 h21 h27 h3 h4 h6 h9 hh0 hh1 hh2
   ·rcases lt_or_ge r (6) with hh2|hh2
    ·exact FQ.f12 _k12 12 bad h1 h10 h15 h16 h20.1 h21 h27 h3 h6 hh0 hh1 hh2
    ·rcases lt_or_ge ((r-e)/2) (3) with hh3|hh3
     ·exact FQ.f3 _k2 7 h11.2 h6 hh2 hh3
     ·rcases lt_or_ge (u/4) (1) with hh4|hh4
      ·rcases lt_or_ge (g/8) (2) with hh5|hh5
       ·exact FQ.f16 _k16 3 bad h0 h1 h10 h12.1 h15 h17.2 h18.1 h20.1 h27 h29.2 h6 h9 hh0 hh1 hh4 hh5
       ·exact FQ.f16 _k16 4 bad h0 h1 h10 h12.1 h15 h17.1 h18.1 h20.1 h26.2 h27 h29.2 h3 h6 h9 hh4 hh5
      ·rcases lt_or_ge (u/2) (2) with hh5|hh5
       ·exact FQ.f3 _k2 9 h14.2 h29.1 hh4 hh5
       ·rcases lt_or_ge w (10) with hh6|hh6
        ·exact FQ.f16 _k16 5 bad h0 h1 h10 h11.1 h12.2 h13 h18.2 h20.1 h27 h6 h9 hh0 hh1 hh3 hh5 hh6
        ·rcases lt_or_ge (u/4) (2) with hh7|hh7
         ·rcases lt_or_ge (u/2) (3) with hh8|hh8
          ·rcases lt_or_ge e (1) with hh9|hh9
           ·exact FQ.f15 _k15 7 bad h0 h1 h10 h12.1 h14.2 h15 h18.1 h20.1 h27 h3 h9 hh0 hh1 hh8 hh9
           ·rcases lt_or_ge (g/8) (2) with hh10|hh10
            ·rcases h30 with h30|h30|h30
             ·exact FQ.f2 _k1 4 h17.2 h30 hh10
             ·rcases h28 with h28|h28|h28|h28|h28
              ·exact FQ.f1 _k0 0 h28 hh9
              ·exact FQ.f7 _k6 2 h11.1 h17.2 h20.2 h28 hh10 hh3 hh6 hh9
              ·exact FQ.f15 _k15 8 bad h1 h12.1 h14.2 h15 h17.2 h18.1 h27 h28 h4 h6 h9 hh0 hh1 hh10 hh8
              ·exact FQ.f13 _k13 28 bad h0 h1 h11.1 h15 h17.2 h27 h28 h6 h9 hh0 hh10 hh3 hh6
              ·rcases h23 with h23|h23
               ·rcases lt_or_ge ((r-e)/2) (4) with hh14|hh14
                ·exact FQ.f16 _k16 6 bad h0 h1 h11.2 h12.1 h14.2 h15 h17.2 h18.1 h23 h28 h6 hh0 hh1 hh10 hh14 hh8
                ·exact FQ.f16 _k16 7 bad h0 h1 h11.1 h12.2 h13 h15 h17.2 h18.2 h28 h3 h6 h9 hh0 hh10 hh14 hh5
               ·exact FQ.f18 _k17 0 bad h0 h1 h11.1 h12.2 h13 h17.2 h18.2 h20.2 h23.2 h28 h30 h9 hh0 hh10 hh3 hh4 hh5 hh9
             ·exact FQ.f16 _k16 8 bad h0 h1 h11.1 h12.1 h14.2 h17.2 h18.1 h27 h30 h6 h9 hh0 hh1 hh10 hh3 hh8
            ·exact FQ.f16 _k16 9 bad h0 h1 h10 h12.1 h14.2 h15 h17.1 h18.1 h20.1 h26.2 h27 h3 h6 h9 hh10 hh8
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·exact FQ.f16 _k16 10 bad h0 h1 h11.1 h12.2 h13 h14.1 h17.2 h18.2 h22 h27 h6 h9 hh0 hh3 hh8 hh9
           ·rcases lt_or_ge w (19) with hh10|hh10
            ·exact FQ.f16 _k16 11 bad h0 h1 h10 h12.2 h13 h17.1 h18.2 h20.1 h26.2 h27 h3 h6 h9 hh10 hh8 hh9
            ·exact FQ.f15 _k15 9 bad h0 h1 h10 h12.1 h15 h18.1 h20.1 h26.2 h27 h29.2 h3 h6 h9 hh10 hh7
         ·rcases lt_or_ge (u/2) (4) with hh8|hh8
          ·exact FQ.f3 _k2 10 h14.2 h29.1 hh7 hh8
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·exact FQ.f15 _k15 10 bad h0 h1 h12.2 h13 h14.1 h17.2 h18.2 h21 h22 h27 h6 h9 hh0 hh8 hh9
           ·rcases lt_or_ge (g/16) (1) with hh10|hh10
            ·exact FQ.f3 _k2 6 h17.1 h26.2 hh10 hh9
            ·exact FQ.f13 _k13 29 bad h0 h1 h10 h15 h17.1 h20.1 h22 h27 h3 h6 h9 hh10 hh9
end ProximityPrize.SubmissionBinaryLower.T60
