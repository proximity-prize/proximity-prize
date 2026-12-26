import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
namespace _FC733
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
abbrev z0:=FQ.E.k 0
abbrev z1:=FQ.E.k 1
def r0:=L z0 (s (n z1) (a (s (a (s (s (a (s (s (s (a (m 3002 v0) (m 1925 v1)) (m 751 v2)) (m 847 v3)) (m 2088 v4)) (m 6000 v5)) (m 956 v6)) (m 5999 v7)) (m 1174 v8)) (m 9700 v9)) (m 914 v10)))
def r1:=L z0 (a v8 z1)
def r2:=L z0 (a (s (s z1 (a (s v0 v1) v3)) v2) (m 4 v11))
def r3:=L z0 (s (a v0 v5) (m 2 v9))
def r4:=L z0 (s (s (a (s (s (m 2 v0) v3) (m 4 v7)) (m 3 v5)) v6) (m 3 v9))
def r5:=L z0 (a v10 (k 2))
def r6:=L z0 (n v4)
def r7:=L z0 v3
def r8:=L z0 (n v7)
def r9:=L z0 (s (s z1 v5) v7)
def r10:=L z0 v2
def r11:=T v1 (k 2)
def r12:=T v11 z0
def r13:=L z0 (s (a (a (s v0 v1) v2) v3) (m 4 v4))
def r14:=L z0 (a (s (s z1 (a (s v0 v1) v2)) v3) (m 2 v5))
def r15:=L z0 v4
def r16:=T v5 z0
def r17:=L z0 (s v5 v6)
def r18:=L z0 (a (s z1 (a (s v0 v1) v3)) (m 2 v11))
def r19:=L z0 (s (a (a v10 (m 2 (a (s v0 v1) v3))) (m 2 v2)) (m 4 v12))
def r20:=L z0 (s z1 v2)
def r21:=L z0 v12
def r22:=L z0 v5
def r23:=L z0 (s v1 v2)
def r24:=L z0 (s (a v8 (a (s v0 v1) v3)) (m 2 v11))
def r25:=L z0 v6
def r26:=L z0 (n v9)
def r27:=L z0 v7
def r28:=L z0 (s (a v1 v5) v3)
def r29:=L z0 v11
def r30:=T (a v0 v5) z1
def r31:=L z0 (s (a v1 v5) (m 3 v9))
def r32:=L z1 (a v0 v5)
def r33:=L z0 (s (a v0 v5) (k 3))
def r34:=L z0 (s v0 (k 2))
def r35:=L z0 (s (a v1 v2) (m 3 v0))
def r36:=L z0 (s (s z1 v2) v3)
def r37:=L z0 (a (s (s z1 (a (s v0 v1) v2)) v3) (m 4 v4))
def r38:=L z0 (a v2 v0)
def r39:=T v4 z0
def r40:=L z0 (s (a (a v10 (m 2 (a (s v0 v1) v3))) (m 2 v2)) (m 4 v11))
def r41:=L z0 (a v8 (a (s v0 v1) v3))
def r42:=L z0 (s v8 (a (s v0 v1) v3))
def r43:=T v0 (k 2)
def r44:=L z0 (n (s (s v0 v1) (m 2 v2)))
def r45:=L z0 (s z1 v1)
def r46:=L (k 2) v0
def r47:=T v2 z1
def r48:=L z0 (s (s v1 v2) (m 2 v11))
def r49:=L (k 2) v1
def r50:=L z1 v11
def r51:=T v9 z1
def r52:=L z0 (n v0)
def r53:=L z1 v0
def r54:=T v3 (k 2)
def r55:=L z0 (s v0 v1)
def r56:=L z0 (n (s (s v2 v3) (m 2 v4)))
def r57:=L z0 (a (s (s z1 (a (s v5 v2) v6)) v3) (m 4 v7))
def r58:=L z0 (s (a v5 v0) (k 3))
def r59:=L z0 (n v8)
def r60:=L z0 (s (s z1 v0) v8)
def r61:=T v4 (k 2)
def r62:=T v7 z1
def r63:=T (s (s (a (s (m 2 v5) v6) (m 3 v0)) v1) (m 4 v8)) (k 4)
def r64:=L z1 v4
def r65:=T v5 (k 2)
def r66:=L (k 2) v11
def r67:=T (s (s (a (s (m 2 v0) v3) (m 3 v5)) v6) (m 4 v7)) (k 4)
def r68:=T v9 (k 2)
def r69:=T v11 z1
def r70:=L (k 2) v3
def r71:=L (k 4) (s (s (a (s (m 2 v0) v3) (m 3 v5)) v6) (m 4 v7))
def r72:=L z0 (s (a v8 (a (s v0 v1) v3)) (m 2 v12))
def r73:=L z1 v12
def r74:=L z0 (a (s (s z1 (a (s v0 v1) v3)) v2) (m 2 v11))
def r75:=L z0 (n (s (s v1 v2) (m 2 v11)))
def r76:=L z0 (a (s (s z1 (a (s v0 v1) v3)) v2) (m 2 v12))
def r77:=L (k 2) v9
def r78:=T v11 (k 3)
def r79:=T v12 z1
def r80:=T (a v0 v5) (k 5)
def r81:=L (k 3) v11
def r82:=L (k 5) (a v0 v5)
def r83:=T v9 (k 3)
def r84:=L (k 3) v9
def r85:=L z0 (s v9 (k 2))
def r86:=L z1 v9
def r87:=T v3 z1
def r88:=L z1 v3
def r89:=L z0 (s (a (a (s v0 v1) v3) v2) (m 4 v12))
def r90:=L z0 (a v3 v0)
def r91:=L z0 (a (s z1 (a (s v0 v1) v3)) (m 2 v12))
def r92:=T v11 (k 2)
def r93:=L z0 (s (a (s v0 v1) v2) (m 2 v3))
def r94:=L z0 (a (s (s z1 (a (s v0 v1) v2)) v4) (m 4 v5))
def r95:=T v5 z1
def r96:=T (a v0 v5) (k 4)
def r97:=L (k 2) v12
def r98:=L (k 4) (a v0 v5)
def r99:=L z0 (s (a v0 v3) (m 3 v4))
def r100:=L z0 (a (s (s z1 (a (s v5 v0) v6)) v1) (m 2 v7))
def r101:=L z0 v8
def r102:=L z0 (a v9 (a (s v5 v0) v6))
def r103:=L z0 (s (s z1 v3) v8)
def r104:=T v2 (k 3)
def r105:=T v9 z0
def r106:=L (k 2) v4
def r107:=L (k 3) v0
def r108:=L z0 (s v3 (k 2))
def r109:=L z0 (s (a v0 v4) (m 3 v3))
def r110:=L z0 (s (s z1 v4) v8)
def r111:=L z0 (s (a v0 v3) z1)
def r112:=L z0 (s v3 (k 32))
def r113:=L z0 (s v0 v3)
def r114:=T v2 (k 16)
def r115:=L z0 (s v4 (k 32))
def r116:=L z0 (s (s (a v1 v5) (m 2 v4)) (m 3 v9))
def r117:=L z0 (s (a v3 v1) (m 2 v4))
def r118:=L z0 (s v11 (m 4 v9))
def r119:=L z0 (s (s (a v3 v1) v11) (m 2 v4))
def r120:=L z0 (s v12 (m 4 v9))
def r121:=L z0 (s (s (a v3 v1) v12) (m 2 v4))
def r122:=L z0 (s v1 v4)
def r123:=L z0 (s (s (a (a v1 (m 2 v4)) (m 2 v5)) (m 2 v3)) v2)
def r124:=L (k 16) v11
def r125:=L z0 (s (s (a (a (a (m 8 v1) (m 8 v4)) (m 10 v5)) (k 4)) (m 10 v3)) (m 4 v2))
def r126:=L z1 v2
def r127:=T (a v0 v5) (k 34)
def r128:=L (k 34) (a v0 v5)
def r129:=T (a (s v0 v1) v3) (k 53)
def r130:=L z0 (a (s (s z1 (a (s v0 v1) v2)) v3) (m 2 v4))
def r131:=L (k 53) (a (s v0 v1) v2)
def r132:=T v4 (k 27)
def r133:=L z0 (s (a (a v5 (m 2 (a (s v0 v1) v2))) (m 2 v3)) (m 4 v6))
def r134:=T v4 (k 14)
def r135:=L (k 27) v6
def r136:=T v5 (n z1)
def r137:=L (k 14) v4
def r138:=T v5 (k 28)
def r139:=L z0 (n (s v4 (m 32 v11)))
def r140:=L z0 (s (a (a v10 (m 2 (a (s v0 v1) v3))) (m 2 v2)) (m 4 v13))
def r141:=L (k 28) v13
def r142:=L z0 (s v4 (m 32 v11))
def r143:=L (n z1) v10
def r144:=L z0 (a (s v0 v1) v3)
def r145:=L z0 (s (a (s (s (m 2 v0) v3) (m 4 v7)) (m 3 v5)) v6)
def r146:=L z0 (n (a (s v0 v1) v3))
def r147:=L z0 (a (a (s (s (a v8 z1) v11) (m 2 v4)) v3) v1)
def r148:=L z0 (s (a (a (s (a (m 2 v8) (k 2)) (m 2 v4)) v1) v5) (m 3 v9))
def r149:=L z0 (a (s v10 v8) (k 8))
def r150:=L z0 (s (a v1 v5) (m 2 v4))
def r151:=T v9 (k 12)
def r152:=L (k 12) v9
def r153:=L z0 (s v2 z1)
def r154:=L z0 (s v3 z1)
def r155:=L z0 (s (a (s (m 2 v1) (m 3 v3)) (m 3 v5)) (m 4 v7))
def r156:=L z0 (s (s (a (s (m 3 v0) v1) (m 3 v5)) (m 4 v7)) v6)
def r157:=L z0 (s (a (a (s (a v8 z1) (m 2 v4)) v3) v1) (m 4 v9))
def r158:=L z0 (a (s v10 v4) (m 2 v2))
def r159:=L z0 (a (s (a v1 v5) v4) v8)
def r160:=L z0 (s (a v0 v5) v2)
def r161:=L z0 (s (a v0 v5) (m 3 v7))
def r162:=L z0 (s (s (a v1 v5) (m 3 v9)) (k 6))
def r163:=L z0 v0
def r164:=L z0 (s (s (a (s (s (m 2 v1) v2) (m 4 v3)) (m 3 v4)) v0) (m 3 v5))
def r165:=L z0 (s (s z1 v4) v3)
def r166:=L z0 (a (s v1 v6) v2)
def r167:=L z0 (s (s (a v6 v4) (m 3 v5)) (k 2))
def r168:=T (s (a v1 v4) (m 2 v5)) z1
def r169:=T (s (a v0 v1) (m 2 v2)) z1
def r170:=L z1 (a v0 v1)
def r171:=L z0 (s (a v0 v1) (k 3))
def r172:=T v2 (k 2)
def r173:=L z0 (s v8 v4)
def r174:=L z1 (s (a v0 v5) (m 2 v9))
def r175:=L z0 (a (s v8 v4) (k 2))
def r176:=L z0 (s (s (a v1 v5) (m 3 v9)) (k 2))
def r177:=L z0 (s (a (s v10 (m 2 v8)) v4) (m 2 v2))
def r178:=L z0 (s v2 v5)
def r179:=L z0 (a (s (s v3 (m 2 v4)) v11) v1)
def r180:=T (a v0 v5) (k 21)
def r181:=L (k 21) (a v0 v5)
def r182:=T v3 (k 42)
def r183:=L (k 42) v3
def r184:=T v12 (k 21)
def r185:=L z0 (a (s (s v3 (m 2 v4)) v12) v1)
def r186:=L (k 21) v13
def r187:=T v11 (k 11)
def r188:=L (k 11) v4
def r189:=T v5 (k 22)
def r190:=L z0 (s (a (a (s v0 v1) v3) v2) (m 2 v12))
def r191:=L z0 (s (a (a (s (a (m 4 v4) (m 4 v1)) (m 2 v2)) (m 5 v5)) (k 2)) (m 5 v3))
def r192:=L (k 22) v12
def r193:=T (a v0 v5) (k 22)
def r194:=L z0 (s (a (a v0 (m 2 (a (s v1 v2) v3))) (m 2 v4)) (m 4 v5))
def r195:=L z0 (s z1 v4)
def r196:=L (k 22) v5
def r197:=T v0 z0
def r198:=T (a (s v1 v2) v3) (k 44)
def r199:=L z0 (a (s z1 (a (s v0 v1) v2)) (m 2 v3))
def r200:=L (k 44) (a (s v0 v1) v2)
def r201:=T v3 (k 22)
def r202:=L z0 (s v13 (m 4 v9))
def r203:=L z0 (s (a (a v10 (m 2 (a (s v0 v1) v3))) (m 2 v2)) (m 4 v14))
def r204:=L z0 (a (s (s v3 (m 2 v4)) v13) v1)
def r205:=L z0 (s (s (a (m 2 v1) v5) (m 4 v7)) v3)
def r206:=L (k 22) v14
def r207:=L (k 44) (a (s v0 v1) v3)
def r208:=L z0 (s v4 (m 32 v12))
def r209:=T (a v0 v5) (k 24)
def r210:=L (k 22) v11
def r211:=L (k 24) (a v0 v5)
def r212:=T v3 (k 45)
def r213:=L z0 (s (a z1 (m 2 v0)) v1)
def r214:=L z0 (s v1 (m 4 v2))
def r215:=L (k 45) v3
def r216:=T v12 (k 23)
def r217:=L (k 23) v13
def r218:=T v10 z0
def r219:=L z0 (s v12 (m 2 v13))
def r220:=L (k 2) v13
def r221:=L z0 (s v3 (m 4 v4))
def r222:=L z0 (s v6 (k 32))
def r223:=L z0 (a (s (s v7 (m 2 v6)) v3) v0)
def r224:=L z0 (s (s z1 v8) v5)
def r225:=L z0 (s (a (a (s (a (m 4 v6) (m 4 v0)) (m 2 v1)) (m 5 v8)) (k 2)) (m 5 v7))
def r226:=T v2 (k 13)
def r227:=L z0 (a (s (s z1 (a (s v0 v1) v3)) v2) (m 2 v13))
def r228:=T v13 (k 23)
def r229:=L (k 23) v6
def r230:=T v4 (k 12)
def r231:=L (k 12) v4
def r232:=T v5 (k 24)
def r233:=L z0 (s (a (a v4 (m 2 (a (s v0 v1) v2))) (m 2 v5)) (m 4 v6))
def r234:=L z0 (s z1 v5)
def r235:=L (k 24) v6
def r236:=T v3 (k 24)
def r237:=L z0 (s (a v0 (a (s v1 v2) v3)) (m 2 v4))
def r238:=L z0 (s v6 (m 4 v7))
def r239:=L z0 (s (s (a (s (s (m 2 v1) v3) (m 4 v8)) (m 3 v9)) v5) (m 3 v7))
def r240:=L z0 (s v10 v9)
def r241:=L z0 (a (s (s v3 (m 2 v11)) v6) v2)
def r242:=L z0 (s (a (a (s (a (m 4 v11) (m 4 v2)) (m 2 v10)) (m 5 v9)) (k 2)) (m 5 v3))
def r243:=L (k 2) v7
def r244:=L (k 24) v4
def r245:=T (a v1 v9) (k 28)
def r246:=L (k 24) v12
def r247:=L (k 28) (a v0 v5)
def r248:=T v11 (k 14)
def r249:=L (k 14) v11
def r250:=T (a v0 v5) (k 29)
def r251:=L (k 29) (a v0 v5)
def r252:=T v1 (k 29)
def r253:=L (k 24) v11
def r254:=T v8 z0
def r255:=L (k 29) v1
def r256:=T v3 (k 49)
def r257:=L (k 49) v3
def r258:=T v12 (k 25)
def r259:=L (k 25) v6
def r260:=T v4 (k 13)
def r261:=L (k 13) v4
def r262:=T v5 (k 26)
def r263:=L (k 26) v5
def r264:=T (a (s v1 v2) v3) (k 52)
def r265:=L (k 52) (a (s v0 v1) v2)
def r266:=T v3 (k 26)
def r267:=L (k 26) v12
def r268:=L z0 (a (s (s z1 (a (s v1 v2) v3)) v5) (m 2 v6))
def r269:=L (k 26) v4
def r270:=L z1 v5
def r271:=T v6 (k 27)
def r272:=L (k 13) v11
def r273:=L (k 22) (a v0 v5)
def r274:=L z0 v10
@[reducible] def c0:List FQ.C:=[p [r34,r43] [1,1],p [r52,r53] [1,1],p [r52,r46] [1,1],p [r52,r107] [1,1],p [r34,r52] [1,1]]
@[reducible] def c1:List FQ.C:=[p [r44,r45,r46,r47] [1,1,1,2],p [r169,r47,r170] [1,2,1],p [r171,r169,r172] [1,1,2],p [r44,r34,r45,r47] [1,1,1,2],p [r213,r214,r126,r43] [1,1,4,2]]
@[reducible] def c2:List FQ.C:=[p [r34,r35,r7,r36,r11] [3,1,1,1,1],p [r44,r112,r113,r45,r114] [1,1,1,1,2],p [r199,r200,r201] [1,1,2],p [r199,r265,r266] [1,1,2]]
@[reducible] def c3:List FQ.C:=[p [r37,r38,r7,r11,r39] [1,1,1,1,4],p [r130,r88,r131,r132] [1,1,1,2],p [r130,r154,r131,r132] [1,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [r13,r14,r15,r16] [1,1,4,2],p [r13,r14,r64,r65] [1,1,4,2],p [r93,r94,r15,r88,r95] [1,1,1,2,4],p [r13,r14,r16,r15] [1,1,2,4],p [r13,r14,r137,r138] [1,1,4,2],p [r13,r14,r188,r189] [1,1,4,2],p [r194,r195,r196,r197,r198] [1,2,4,1,2],p [r13,r14,r231,r232] [1,1,4,2],p [r13,r14,r261,r262] [1,1,4,2],p [r194,r195,r263,r264,r197] [1,2,4,2,1]]
@[reducible] def c5:List FQ.C:=[p [r37,r133,r134,r135,r136] [2,1,8,4,1],p [r163,r164,r7,r165,r166,r167,r168] [1,1,5,1,1,1,3],p [r37,r133,r229,r230,r16] [2,1,4,8,1],p [r199,r233,r234,r235,r236,r39] [2,1,2,4,4,1],p [r37,r133,r259,r260,r16] [2,1,4,8,1],p [r237,r268,r197,r269,r270,r271] [1,1,1,2,1,2],p [r37,r133,r135,r134,r16] [2,1,4,8,1]]
@[reducible] def c6:List FQ.C:=[p [r55,r56,r57,r58,r59,r60,r61,r62,r63] [1,1,1,3,3,1,2,4,1],p [r44,r221,r22,r222,r223,r224,r225,r45,r106,r226] [9,5,5,6,5,5,1,7,20,18]]
@[reducible] def c7:List FQ.C:=[p [r44,r99,r100,r101,r102,r103,r104,r105,r62,r106] [1,1,1,1,1,1,2,1,2,3],p [r44,r108,r109,r100,r101,r102,r110,r104,r105,r62] [1,3,1,1,1,1,1,2,1,2]]
@[reducible] def c8:List FQ.C:=[p [r0,r22,r17,r23,r1,r26,r31,r5,r6,r28,r8,r32] [1,868,956,751,1174,8719,327,914,2088,847,5999,3002],p [r0,r17,r1,r33,r31,r5,r6,r28,r8,r9,r20,r11] [3,2868,3522,9006,9700,2742,6264,2541,11882,6115,2253,6466],p [r0,r22,r17,r3,r33,r31,r8,r5,r6,r41,r20,r54] [2,234,1912,403,3253,6198,11998,1828,4176,2348,1502,4042],p [r0,r22,r17,r1,r4,r31,r8,r5,r6,r20,r82,r83] [1,117,109,1174,847,1925,2611,914,2088,751,1308,1384],p [r0,r1,r25,r4,r31,r8,r5,r6,r41,r9,r20,r84] [1,738,327,1283,2361,657,914,2088,436,210,751,1232],p [r0,r22,r17,r33,r31,r8,r5,r6,r41,r20,r54,r68] [1,117,956,1828,3099,5999,914,2088,1174,751,2021,403],p [r0,r22,r17,r1,r31,r8,r5,r6,r28,r20,r98,r68] [1,117,956,1174,1078,5999,914,2088,847,751,3002,6466],p [r0,r22,r17,r1,r33,r31,r8,r5,r6,r42,r20,r68] [1,117,956,327,3849,1078,5999,914,2088,847,751,6466],p [r0,r22,r1,r25,r3,r4,r5,r115,r8,r116,r117,r20] [1,226,1174,199,692,1155,914,1762,1379,1617,308,751],p [r0,r1,r25,r4,r5,r115,r8,r144,r116,r9,r20,r145] [3,3522,981,2617,2742,7902,1971,1308,7083,630,2253,1232],p [r0,r25,r4,r5,r115,r8,r144,r148,r116,r9,r20,r145] [3,981,2617,2742,7902,1971,1308,1761,5322,630,2253,1232],p [r0,r25,r4,r31,r115,r8,r144,r148,r149,r9,r117,r20] [3,1289,4157,2411,1848,1355,692,3132,2742,14,924,2253],p [r0,r22,r17,r1,r3,r4,r5,r115,r8,r150,r20,r151] [1,117,109,1174,1308,847,914,1762,2611,1925,751,4543],p [r0,r22,r17,r1,r3,r4,r5,r115,r8,r116,r20,r152] [1,117,109,1174,1308,847,914,1762,2611,1925,751,1232],p [r0,r1,r25,r4,r5,r115,r8,r144,r116,r9,r20,r152] [1,1174,327,1283,914,2634,657,436,2361,210,751,1232],p [r0,r25,r4,r5,r115,r8,r144,r148,r116,r9,r20,r152] [1,327,1283,914,2634,657,436,587,1774,210,751,1232],p [r0,r25,r4,r31,r115,r8,r144,r148,r149,r9,r150,r20] [3,981,3849,2719,2464,1971,1308,3132,2742,630,1232,2253],p [r0,r22,r1,r25,r3,r4,r5,r115,r116,r9,r117,r20] [1,1605,1174,199,692,1155,914,1762,1617,1379,308,751],p [r0,r22,r1,r25,r4,r5,r115,r144,r116,r9,r20,r145] [3,1971,3522,981,2617,2742,7902,1308,7083,2601,2253,1232],p [r0,r22,r25,r4,r5,r115,r144,r148,r116,r9,r20,r145] [3,1971,981,2617,2742,7902,1308,1761,5322,2601,2253,1232],p [r0,r22,r25,r4,r31,r115,r144,r148,r149,r9,r117,r20] [3,1355,1289,4157,2411,1848,692,3132,2742,1369,924,2253],p [r0,r22,r17,r1,r3,r4,r5,r115,r9,r150,r20,r151] [1,2728,109,1174,1308,847,914,1762,2611,1925,751,4543],p [r0,r22,r17,r1,r3,r4,r5,r115,r116,r9,r20,r152] [1,2728,109,1174,1308,847,914,1762,1925,2611,751,1232],p [r0,r22,r1,r25,r4,r5,r115,r144,r116,r9,r20,r152] [1,657,1174,327,1283,914,2634,436,2361,867,751,1232],p [r0,r22,r25,r4,r5,r115,r144,r148,r116,r9,r20,r152] [1,657,327,1283,914,2634,436,587,1774,867,751,1232],p [r0,r22,r25,r4,r31,r115,r144,r148,r149,r9,r150,r20] [3,1971,981,3849,2719,2464,1308,3132,2742,2601,1232,2253],p [r0,r22,r25,r4,r27,r5,r149,r115,r155,r156,r20,r157] [45,33048,22178,60504,45981,30213,10917,33534,13786,4694,33795,63747],p [r0,r23,r25,r3,r4,r31,r158,r144,r159,r160,r30] [8,3414,4350,9079,11998,7816,7312,5222,9392,17218,31499],p [r0,r22,r25,r4,r27,r149,r158,r115,r155,r160,r20,r157] [23,17830,10188,32176,15991,4641,16381,31643,6316,4694,45341,31643],p [r0,r25,r4,r158,r9,r144,r156,r161,r20,r148,r162] [12,1953,12439,10968,549,2275,986,5913,30948,7044,19317],p [r0,r22,r17,r23,r31,r158,r146,r8,r20,r148,r174] [3,1583,2868,1232,241,2742,2541,17997,6505,1761,11547],p [r0,r22,r25,r4,r158,r9,r144,r20,r148,r176,r86] [1,657,327,1283,914,867,436,2579,587,1774,1232]]
@[reducible] def c9:List FQ.C:=[p [r0,r22,r17,r33,r31,r8,r158,r146,r20,r173,r174] [1,117,956,616,1078,5999,914,847,2579,1174,3233],p [r0,r22,r25,r4,r27,r149,r177,r115,r155,r156,r148,r157] [126,54846,55817,150567,53370,67851,47313,121959,26038,25706,94221,121959],p [r0,r25,r4,r177,r8,r178,r144,r10,r156,r148,r162] [3,981,2617,2742,2601,630,76,2601,1232,4503,2580],p [r0,r22,r17,r177,r8,r146,r159,r10,r148,r175,r174] [3,351,2868,2742,17997,2541,1232,3231,2002,3770,11547],p [r0,r17,r4,r177,r153,r146,r8,r155,r148,r145,r174] [3,1950,37,2742,3231,570,12921,351,4503,881,7740],p [r0,r25,r4,r177,r153,r9,r144,r156,r161,r148,r162] [12,1953,12439,10968,12924,549,2275,986,5913,18012,8349],p [r0,r25,r3,r4,r31,r177,r144,r159,r10,r161,r173] [3,351,183,3219,6359,2742,678,94,3231,1707,8912]]
@[reducible] def c10:List FQ.C:=[p [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12] [1,1174,2326,3416,956,914,2088,2435,1891,284,1575,401,9304],p [r0,r22,r23,r25,r26,r4,r40,r27,r6,r28,r41,r29,r30] [1,2151,2579,545,5197,1501,914,5,2088,2348,1174,3656,3002],p [r0,r22,r23,r25,r26,r4,r40,r27,r6,r42,r29,r30] [1,2151,2579,545,5197,1501,914,5,2088,1174,3656,654],p [r0,r22,r48,r1,r25,r4,r26,r5,r6,r41,r9,r49,r50] [1,3018,751,738,327,1283,5851,914,2088,436,867,1610,1502],p [r0,r22,r48,r1,r25,r4,r8,r5,r6,r41,r49,r50,r51] [1,2151,751,738,327,1283,867,914,2088,436,1610,1502,5851],p [r0,r22,r17,r1,r4,r31,r8,r40,r6,r28,r20,r66,r67] [3,351,1107,3522,4705,4995,10953,2742,6264,6264,7737,10968,2944],p [r0,r22,r17,r48,r1,r33,r4,r8,r5,r6,r10,r66,r67] [3,6126,327,5775,3522,3924,9700,7833,2742,6264,3522,11550,7159],p [r0,r18,r1,r25,r33,r8,r5,r6,r20,r68,r69,r70,r71] [1,1925,1174,117,2781,1707,914,2088,751,9700,3850,2151,1073],p [r0,r25,r3,r4,r31,r8,r74,r5,r6,r41,r10,r12,r70] [1,117,1862,1073,919,1707,2180,914,2088,1174,1429,4360,1232],p [r0,r1,r25,r4,r31,r40,r27,r6,r9,r20,r77,r80,r50] [1,1174,1719,2675,3753,914,6303,2088,1602,2579,9584,4176,3656],p [r0,r22,r3,r85,r4,r31,r8,r74,r5,r6,r41,r10,r12] [1,117,981,1232,956,2034,2175,1065,914,2088,1174,314,2130],p [r0,r1,r25,r85,r4,r31,r40,r27,r6,r9,r20,r80,r50] [1,1174,1719,9584,2675,3753,914,6303,2088,1602,2579,4176,3656],p [r0,r22,r48,r1,r25,r3,r4,r26,r5,r6,r7,r49,r50] [4,5993,3004,4696,2175,10,5999,20783,3656,8352,2611,4696,6008],p [r0,r22,r48,r1,r25,r3,r4,r5,r6,r7,r49,r50,r51] [4,5993,3004,4696,2175,10,5999,3656,8352,2611,4696,6008,20783],p [r0,r22,r17,r1,r2,r3,r8,r5,r6,r7,r10,r86,r12] [1,117,956,1174,1925,4927,5999,914,2088,1078,1174,154,7700],p [r0,r22,r17,r2,r33,r8,r5,r6,r42,r69,r68,r88] [1,117,956,751,4927,5999,914,2088,1174,3004,9700,1078],p [r0,r22,r48,r1,r25,r3,r4,r5,r6,r90,r49,r50,r30] [8,17208,6008,9392,4350,20803,11998,7312,16704,5222,9392,12016,26005],p [r0,r22,r48,r1,r25,r4,r5,r6,r41,r9,r49,r50,r51] [1,3018,751,738,327,1283,914,2088,436,867,1610,1502,5851],p [r0,r22,r25,r2,r4,r31,r5,r6,r90,r41,r9,r86,r12] [1,670,327,751,1283,2348,914,2088,13,1174,867,1193,3004],p [r0,r22,r17,r48,r1,r33,r4,r8,r5,r6,r10,r66,r68] [1,2042,109,1925,1174,1308,847,2611,914,2088,1174,3850,7159],p [r0,r1,r25,r4,r31,r40,r27,r6,r9,r20,r50,r80,r77] [1,1174,1719,2675,3753,914,6303,2088,1602,2579,3656,4176,9584],p [r0,r17,r75,r1,r4,r31,r5,r6,r9,r20,r78,r82,r77] [1,109,2728,1174,847,4653,914,2088,2611,3479,5456,1308,6800],p [r0,r75,r3,r4,r31,r5,r6,r41,r9,r20,r78,r101,r77] [1,2292,981,956,4326,914,2088,109,2175,3043,4584,1065,8108],p [r0,r22,r17,r48,r1,r4,r31,r8,r5,r6,r81,r82,r83] [1,868,109,751,1174,847,1174,2611,914,2088,1502,1308,3637],p [r0,r1,r25,r85,r4,r31,r40,r27,r6,r9,r20,r50,r80] [1,1174,1719,9584,2675,3753,914,6303,2088,1602,2579,3656,4176],p [r0,r17,r75,r1,r85,r4,r31,r5,r6,r9,r20,r78,r82] [1,109,2728,1174,6800,847,4653,914,2088,2611,3479,5456,1308],p [r0,r75,r3,r85,r4,r31,r5,r6,r41,r9,r20,r78,r101] [1,2292,981,8108,956,4326,914,2088,109,2175,3043,4584,1065],p [r0,r22,r17,r48,r1,r5,r6,r8,r42,r49,r50,r32,r51] [1,1195,956,751,327,914,2088,5999,847,327,1502,3849,9700],p [r0,r22,r48,r1,r25,r4,r5,r6,r7,r49,r50,r32,r51] [4,5993,3004,4696,2175,5999,3656,8352,2611,4696,6008,10,20803],p [r0,r22,r48,r1,r25,r4,r5,r6,r111,r9,r49,r50,r51] [1,3018,751,1174,327,1283,914,2088,436,867,1174,1502,5851],p [r0,r22,r17,r1,r3,r31,r8,r74,r5,r6,r42,r12,r77] [1,117,956,1078,3849,1078,5999,751,914,2088,96,1502,1232],p [r0,r22,r17,r1,r3,r85,r31,r8,r74,r5,r6,r42,r12] [1,117,956,1078,3849,1232,1078,5999,751,914,2088,96,1502]]
@[reducible] def c11:List FQ.C:=[p [r0,r22,r1,r25,r118,r4,r31,r27,r5,r115,r119,r28,r20] [1,842,1174,545,1270,1501,39,5,914,452,1270,616,751],p [r0,r22,r1,r25,r118,r4,r27,r5,r115,r119,r20,r128,r129] [5,4288,5870,2764,6467,7544,181,4570,2494,6467,3755,3080,3158],p [r0,r22,r1,r25,r118,r4,r8,r119,r122,r125,r20,r128,r143] [41,33364,48134,20268,54827,59464,8103,54827,26,3009,18755,4154,37474],p [r0,r22,r1,r25,r118,r4,r27,r5,r115,r146,r119,r117,r20] [5,3672,5870,3996,5543,8776,5109,4570,3726,2542,5543,1540,3755],p [r0,r22,r29,r25,r118,r4,r27,r5,r115,r146,r147,r117,r20] [5,3672,327,3996,5543,8776,5109,4570,3726,2542,5870,1213,3755],p [r0,r22,r25,r118,r4,r27,r5,r115,r146,r148,r119,r117,r20] [5,2498,3409,3782,8189,2761,4570,6074,1368,2935,3782,1540,3755],p [r0,r22,r1,r25,r118,r4,r27,r5,r115,r119,r123,r150,r20] [8,4389,9392,4360,10394,12008,40,7312,3772,10394,2581,2425,3427],p [r0,r22,r1,r25,r118,r4,r27,r5,r115,r119,r125,r150,r20] [40,29688,46960,21800,51970,60040,200,36560,8536,51970,2581,4382,19716],p [r0,r22,r1,r25,r118,r4,r27,r5,r115,r146,r119,r150,r20] [15,8552,17610,10756,17553,25096,10399,13710,16106,5162,17553,6160,11265],p [r0,r22,r1,r25,r118,r4,r27,r5,r115,r146,r147,r150,r20] [15,8552,57,10756,17553,25096,10399,13710,16106,5162,17553,6160,11265],p [r0,r22,r25,r118,r4,r27,r5,r115,r146,r148,r119,r150,r20] [3,1006,1799,2454,4667,671,2742,4630,328,1761,2454,1232,2253],p [r0,r22,r1,r25,r118,r4,r26,r5,r119,r122,r9,r20,r128] [1,3947,1174,54,163,1010,6018,914,163,1762,1959,751,982],p [r0,r22,r1,r25,r118,r4,r8,r5,r119,r122,r123,r20,r128] [5,3922,5870,2276,6833,7056,1771,4570,6833,786,2006,1749,898],p [r0,r75,r3,r4,r31,r158,r144,r8,r20,r173,r77,r78] [1,117,981,956,2151,914,109,2175,2696,1174,1583,234],p [r0,r22,r48,r25,r4,r31,r158,r144,r8,r20,r173,r81] [3,602,1232,981,3849,5851,2742,1308,2601,6505,3522,2464],p [r0,r75,r3,r85,r4,r31,r158,r144,r8,r20,r173,r78] [1,117,981,1583,956,2151,914,109,2175,2696,1174,234],p [r0,r22,r48,r25,r4,r158,r144,r161,r20,r175,r50,r51] [5,10755,10938,768,5548,4570,1313,2601,1957,5870,21876,31856],p [r0,r75,r3,r4,r31,r8,r158,r144,r20,r173,r77,r78] [1,117,981,956,2151,2175,914,109,2696,1174,1583,234],p [r0,r22,r48,r25,r4,r31,r8,r158,r144,r20,r173,r81] [3,602,1232,981,3849,5851,2601,2742,1308,6505,3522,2464],p [r0,r75,r3,r85,r4,r31,r158,r9,r144,r20,r173,r78] [1,2292,981,8108,956,4326,914,2175,109,4871,1174,4584],p [r0,r22,r48,r25,r4,r26,r177,r153,r144,r161,r175,r50] [5,10755,10938,768,5548,31856,4570,16323,1313,2601,15010,21876],p [r0,r22,r17,r48,r8,r177,r153,r146,r148,r175,r50,r174] [3,1583,2868,1232,17997,2742,4463,2541,2002,5002,2464,11547],p [r0,r22,r29,r1,r25,r118,r4,r27,r5,r115,r179,r20,r180] [1,226,1579,1174,1816,346,2772,5089,914,1762,1925,751,2542],p [r0,r22,r29,r1,r25,r118,r4,r5,r115,r179,r20,r181,r182] [16,23972,9997,18784,8700,20803,23996,14624,28192,30800,12016,40,20356],p [r237,r22,r238,r239,r101,r240,r241,r242,r243,r244,r197,r245] [6,3,2,3,12,2,2,1,17,12,6,12],p [r0,r22,r1,r25,r118,r4,r115,r179,r205,r191,r20,r273,r274] [268,221606,314632,137176,354862,393384,6200,354862,8549,35985,129298,17768,244952]]
@[reducible] def c12:List FQ.C:=[p [r0,r17,r18,r1,r3,r4,r19,r6,r7,r8,r20,r11,r21,r12] [1,568,3870,1174,4268,388,914,2088,1583,4447,2579,117,3656,7740],p [r0,r22,r23,r24,r25,r26,r4,r19,r27,r6,r28,r21,r29,r30] [1,2151,2579,1174,545,5197,1501,914,5,2088,2348,3656,2348,3002],p [r0,r48,r72,r1,r25,r31,r8,r5,r6,r20,r50,r68,r73,r71] [1,210,436,738,327,2151,867,914,2088,541,420,3247,872,1283],p [r0,r75,r3,r4,r31,r8,r76,r5,r6,r41,r9,r77,r78,r79] [1,314,981,956,2348,1978,1065,914,2088,1174,197,2174,628,2130],p [r0,r48,r25,r4,r31,r19,r27,r6,r41,r10,r77,r21,r80,r81] [1,2776,2893,3849,2151,914,9397,2088,1174,197,8300,3656,7698,5552],p [r0,r75,r3,r85,r4,r31,r8,r76,r5,r6,r41,r9,r78,r79] [1,314,981,2174,956,2348,1978,1065,914,2088,1174,197,628,2130],p [r0,r48,r25,r85,r4,r31,r19,r27,r6,r41,r10,r80,r81,r21] [1,2776,2893,8300,3849,2151,914,9397,2088,1174,197,7698,5552,3656],p [r0,r22,r17,r48,r3,r31,r8,r19,r6,r42,r20,r50,r21,r87] [1,1028,956,911,2348,1668,5999,914,2088,1174,1668,1822,3656,1501],p [r0,r22,r17,r18,r3,r4,r8,r19,r6,r42,r20,r12,r21,r88] [1,117,802,2579,4619,154,5383,914,2088,1174,2579,5158,3656,1232],p [r0,r75,r72,r3,r4,r31,r8,r5,r6,r42,r20,r21,r77,r78] [2,234,1283,1962,1912,4302,4350,1828,4176,1065,1736,2566,3166,468],p [r0,r22,r48,r72,r25,r4,r31,r8,r5,r6,r42,r20,r21,r81] [3,602,1232,2415,981,3849,5851,2601,2742,6264,1107,1021,4830,2464],p [r0,r75,r72,r3,r85,r4,r31,r8,r5,r6,r42,r20,r21,r78] [2,234,1283,1962,3166,1912,4302,4350,1828,4176,1065,1736,2566,468],p [r0,r22,r48,r25,r89,r4,r31,r8,r5,r6,r42,r20,r50,r73] [3,602,1232,981,4830,3849,5851,2601,2742,6264,3522,5851,2464,19320],p [r0,r17,r75,r91,r1,r33,r8,r5,r6,r20,r92,r70,r79,r68] [1,956,117,2042,1174,5044,5999,914,2088,868,234,1195,4084,9700],p [r0,r48,r1,r25,r4,r31,r8,r19,r6,r28,r20,r50,r96,r97] [3,28,3522,379,3247,6453,5009,2742,6264,4778,7709,56,2972,10968],p [r0,r48,r25,r4,r31,r19,r27,r6,r41,r10,r21,r81,r80,r77] [1,2776,2893,3849,2151,914,9397,2088,1174,197,3656,5552,7698,8300],p [r0,r48,r25,r85,r4,r31,r19,r27,r6,r41,r10,r81,r80,r21] [1,2776,2893,8300,3849,2151,914,9397,2088,1174,197,5552,7698,3656],p [r0,r75,r3,r4,r31,r19,r5,r6,r42,r9,r20,r21,r78,r77] [2,4584,1962,1912,8652,1283,545,4176,2348,4350,8652,5132,9168,16216],p [r0,r22,r48,r25,r4,r31,r8,r19,r5,r6,r42,r20,r21,r81] [3,602,1232,981,3849,5851,2601,2415,327,6264,3522,5851,9660,2464],p [r0,r75,r3,r85,r4,r31,r19,r5,r6,r42,r9,r20,r21,r78] [2,4584,1962,16216,1912,8652,1283,545,4176,2348,4350,8652,5132,9168],p [r0,r22,r48,r1,r25,r120,r4,r27,r5,r121,r122,r123,r20,r124] [8,6814,1347,9392,4360,10394,12008,40,7312,10394,1078,2581,2080,2694],p [r0,r22,r48,r1,r25,r120,r4,r27,r5,r121,r122,r125,r124,r47] [40,34070,4154,46960,21800,51970,60040,200,36560,51970,228,2581,8308,15562],p [r0,r22,r48,r1,r25,r120,r4,r27,r5,r121,r122,r124,r126,r127] [7,7898,6018,8218,6396,7159,13088,10359,6398,7159,298,12036,761,5162],p [r0,r22,r142,r1,r25,r120,r4,r27,r5,r121,r122,r125,r20,r66] [40,34070,4154,46960,21800,51970,60040,200,36560,51970,4382,2581,19716,132928],p [r0,r22,r48,r1,r25,r120,r4,r27,r5,r153,r121,r122,r124,r127] [7,7898,6018,8218,6396,7159,13088,10359,6398,761,7159,298,12036,5162],p [r0,r22,r1,r25,r118,r4,r76,r27,r5,r115,r179,r181,r183,r184] [1,579,1174,712,1174,1668,751,673,914,260,1174,417,398,1502],p [r0,r1,r25,r118,r4,r190,r19,r27,r179,r191,r20,r145,r192,r193] [6,7044,10287,12906,2192,3672,5484,28098,12906,3321,12504,13831,29280,28674],p [r0,r22,r29,r208,r1,r25,r118,r4,r27,r5,r179,r191,r20,r97] [36,28472,2191,2424,42264,19620,46773,54036,180,32904,48964,5084,16868,77568],p [r0,r22,r142,r1,r25,r120,r4,r27,r5,r185,r191,r20,r145,r66] [27,21354,1818,31698,14715,36723,38336,135,24678,36723,3813,12651,2191,58176],p [r0,r24,r25,r120,r4,r27,r5,r115,r185,r9,r20,r86,r209,r210] [1,1174,4164,3099,5120,15429,914,4110,3099,948,751,18056,8412,2348],p [r0,r22,r17,r24,r120,r8,r5,r115,r185,r20,r86,r211,r212,r210] [1,3216,956,1174,3099,5999,914,4110,3099,751,2696,1828,5120,2348],p [r0,r139,r1,r25,r4,r76,r5,r178,r10,r211,r215,r68,r92,r216] [4,8352,4696,2175,5999,7700,3656,1707,2989,7710,10311,20803,267264,15400]]
@[reducible] def c13:List FQ.C:=[p [r0,r22,r48,r1,r25,r120,r4,r27,r5,r185,r10,r77,r249,r250] [1,1107,881,1174,935,1044,1891,1565,914,1044,130,149,1762,780],p [r0,r17,r48,r1,r120,r8,r5,r115,r178,r185,r191,r249,r251,r252] [5,4780,3361,5870,12125,29995,4570,722,6150,12125,3272,6722,15010,18949],p [r0,r22,r17,r24,r120,r8,r5,r115,r185,r20,r253,r254,r255,r256] [1,5044,956,3002,2425,5999,914,2762,2425,751,6004,1828,2502,6274],p [r0,r22,r1,r25,r118,r4,r76,r27,r5,r179,r251,r255,r257,r258] [3,1217,3522,2656,3132,5524,2253,4099,2742,3132,211,390,2104,4506],p [r0,r22,r142,r1,r25,r120,r4,r27,r5,r185,r191,r77,r47,r66] [9,7118,606,10566,4905,12241,13509,45,8226,12241,1271,2191,4217,19392],p [r0,r22,r142,r1,r25,r120,r4,r27,r5,r185,r191,r20,r77,r66] [9,7118,606,10566,4905,12241,13509,45,8226,12241,1271,4217,2191,19392],p [r0,r22,r48,r25,r120,r4,r27,r5,r185,r191,r20,r77,r272,r101] [1,847,101,545,1304,1501,5,914,1304,130,390,19,202,1174]]
@[reducible] def c14:List FQ.C:=[p [r0,r22,r139,r1,r25,r120,r4,r140,r5,r8,r121,r125,r20,r141,r92] [5,4024,498,5870,2412,6731,7192,313,4257,1227,6731,440,2621,1252,15936],p [r0,r22,r139,r1,r25,r120,r4,r8,r140,r5,r121,r125,r20,r141,r92] [5,4024,498,5870,2412,6731,7192,1227,313,4257,6731,440,2621,1252,15936],p [r0,r22,r1,r25,r2,r120,r4,r140,r27,r115,r185,r20,r181,r186,r187] [5,4288,5870,2764,12298,6467,7544,4570,181,2494,6467,597,3080,18280,49192],p [r0,r22,r17,r139,r1,r120,r8,r140,r185,r191,r20,r68,r92,r217,r218] [9,1516,8604,35418,10566,9239,53991,13509,9239,8776,16225,50344,1133376,54036,5283],p [r0,r22,r142,r219,r1,r25,r120,r4,r27,r5,r185,r191,r20,r220,r66] [36,28472,2424,2191,42264,19620,46773,54036,180,32904,48964,5084,16868,4382,77568],p [r0,r22,r24,r1,r25,r120,r4,r227,r27,r5,r115,r185,r77,r228,r210] [5,3672,1213,4657,3996,7083,8776,3755,5109,4570,3726,7083,6160,7510,2426],p [r0,r17,r75,r72,r1,r202,r4,r8,r5,r204,r191,r20,r246,r247,r248] [14,3544,22231,1297,15139,26570,9840,44626,12796,26570,5977,20791,2594,21051,44462],p [r0,r22,r139,r72,r1,r25,r202,r4,r8,r5,r204,r191,r267,r47,r92] [5,4024,498,626,5244,2412,6731,7192,1227,4570,6731,880,1252,1995,15936],p [r0,r22,r139,r1,r25,r120,r4,r8,r140,r5,r185,r191,r20,r141,r92] [5,4024,498,5870,2412,6731,7192,1227,313,4257,6731,880,2621,1252,15936]]
@[reducible] def c15:List FQ.C:=[p [r0,r22,r17,r139,r72,r202,r26,r203,r5,r204,r205,r191,r92,r206,r207,r192] [36,42058,34416,141672,42264,962,345352,3589,29315,962,53991,17107,4533504,14356,58630,84528],p [r0,r22,r17,r139,r72,r202,r203,r5,r204,r205,r191,r51,r92,r206,r207,r192] [36,42058,34416,141672,42264,962,3589,29315,962,53991,17107,345352,4533504,14356,58630,84528]]
end _FC733
private theorem _k0:FQ.allOk 1 _FC733.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 3 _FC733.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 4 _FC733.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _FC733.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _FC733.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _FC733.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 9 _FC733.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 10 _FC733.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 11 _FC733.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _FC733.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 12 _FC733.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 12 _FC733.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 13 _FC733.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 13 _FC733.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 14 _FC733.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 15 _FC733.c15=true:=by decide +kernel
end _FQCerts

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem ratio70_cost (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r+i) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n)) :
  9700*c ≤ 3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D+914*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h23 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h24 : 0 ≤ -c ∨ 0 ≤ k+i-3 ∨ 0 ≤ c-2 := by clear * - ck;omega
  have h25 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h26 : 0 ≤ r+i-3*c := by clear * - cr;omega
  have h27 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h28 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h29 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h31 : 0 ≤ g ∧ 0 ≤ -(g) := by clear * - g0;omega
  have h32 : 0 ≤ r+i-w := by clear * - wi;omega
  have h33 : 0 ≤ w ∨ 0 ≤ w+k := by clear * - zero;omega
  have h34 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by clear * - z3 vn iv ii;omega
  have h35 : 0 ≤ -v ∨ 0 ≤ w ∨ 0 ≤ k+w-1 := by clear * - z3 vn iv ii;omega
  have h36 : 0 ≤ D+(k-r+w) ∨ 0 ≤ D-(k-r+w) := by clear * - zl;omega
  by_contra! bad70
  have bad : 0 ≤ -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  rcases lt_or_ge (r) (2) with hh0|hh0
  ·rcases h34 with h34|h34
   ·rcases h33 with h33|h33
    ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh4|hh4
     ·exact FQ.f12 _k10 0 bad h19 h20.2 h23 h25 h30 h31.2 h33 h34 h4 h5 hh0 hh4
     ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh5|hh5
      ·exact FQ.f6 _k4 0 h20.1 h28.2 hh4 hh5
      ·rcases lt_or_ge ((k-r+w)/2) (0) with hh6|hh6
       ·exact FQ.f13 _k12 0 bad h1 h18.2 h19 h23 h25 h29 h31.2 h33 h34 h6 hh0 hh5 hh6
       ·rcases h24 with h24|h24|h24
        ·rcases lt_or_ge (k+i) (1) with hh8|hh8
         ·exact FQ.f13 _k12 1 bad h0 h11 h17 h2 h24 h25 h29 h3 h31.2 h32 hh5 hh6 hh8
         ·exact FQ.f11 _k8 0 bad h0 h1 h11 h19 h24 h26 h30 h31.2 h32 h34 hh8
        ·exact FQ.f11 _k8 1 bad h1 h19 h24 h26 h30 h31.2 h32 h34 h4 h6 hh0
        ·exact FQ.f4 _k2 0 h24 h26 h3 h4 hh0
    ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh4|hh4
     ·exact FQ.f5 _k3 0 h20.2 h33 h5 hh0 hh4
     ·rcases h24 with h24|h24|h24
      ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh6|hh6
       ·exact FQ.f6 _k4 0 h20.1 h28.2 hh4 hh6
       ·rcases lt_or_ge (k+i) (1) with hh7|hh7
        ·rcases h36 with h36|h36
         ·exact FQ.f12 _k10 1 bad h0 h11 h2 h24 h25 h29 h3 h31.2 h32 h36 hh6 hh7
         ·exact FQ.f12 _k10 2 bad h0 h11 h2 h24 h25 h29 h3 h31.2 h36 hh6 hh7
        ·exact FQ.f11 _k8 0 bad h0 h1 h11 h19 h24 h26 h30 h31.2 h32 h34 hh7
      ·exact FQ.f11 _k8 1 bad h1 h19 h24 h26 h30 h31.2 h32 h34 h4 h6 hh0
      ·exact FQ.f4 _k2 0 h24 h26 h3 h4 hh0
   ·exact FQ.f1 _k0 0 h34.1 hh0
  ·rcases lt_or_ge ((r-e)/2) (1) with hh1|hh1
   ·exact FQ.f3 _k1 0 h12.2 h6 hh0 hh1
   ·rcases h33 with h33|h33
    ·rcases h36 with h36|h36
     ·rcases h27 with h27|h27
      ·exact FQ.f12 _k10 3 bad h0 h12.1 h19 h2 h25 h27 h30 h31.2 h36 h4 hh0 hh1
      ·rcases lt_or_ge (c) (1) with hh5|hh5
       ·exact FQ.f12 _k10 4 bad h0 h12.1 h19 h2 h25 h27 h30 h31.2 h36 hh0 hh1 hh5
       ·rcases h24 with h24|h24|h24
        ·exact FQ.f1 _k0 1 h24 hh5
        ·rcases lt_or_ge w (2) with hh8|hh8
         ·exact FQ.f11 _k8 2 bad h0 h1 h23 h24 h26 h27 h30 h31.2 h36 h6 hh8
         ·rcases lt_or_ge (2*k-w+3*i-b-4*v) (4) with hh9|hh9
          ·rcases lt_or_ge ((r-e)/2) (2) with hh10|hh10
           ·rcases lt_or_ge ((k-r+w+e)/4) (1) with hh11|hh11
            ·exact FQ.f9 _k6 0 h1 h12.2 h20.2 h24 h27 h4 hh10 hh11 hh9
            ·rcases lt_or_ge (((k-r+w+e)/2)) (2) with hh12|hh12
             ·exact FQ.f6 _k4 1 h20.1 h28.2 hh11 hh12
             ·exact FQ.f12 _k10 5 bad h0 h1 h19 h25 h26 h27 h29 h31.2 h32 h6 hh12 hh9
           ·exact FQ.f12 _k10 6 bad h0 h1 h12.1 h19 h24 h25 h27 h30 h31.2 h5 hh10 hh9
          ·rcases lt_or_ge (c) (2) with hh10|hh10
           ·rcases lt_or_ge ((k-r+w)/2) (1) with hh11|hh11
            ·exact FQ.f12 _k10 7 bad h18.2 h19 h2 h24 h27 h30 h31.2 h6 hh10 hh11 hh8 hh9
            ·exact FQ.f13 _k12 2 bad h12.1 h17 h19 h2 h26 h27 h30 h31.2 h6 hh1 hh10 hh11 hh9
           ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh12|hh12
            ·exact FQ.f12 _k10 8 bad h2 h23 h25 h26 h27 h28.2 h30 h31.2 h36 h5 hh12 hh8
            ·rcases lt_or_ge (k+i) (5) with hh13|hh13
             ·rcases lt_or_ge ((r-e)/2) (3) with hh15|hh15
              ·rcases lt_or_ge (((k-r+w+e)/2)) (1) with hh16|hh16
               ·exact FQ.f13 _k12 3 bad h12.2 h23 h25 h26 h27 h28.2 h30 h31.2 h36 h4 hh10 hh15 hh16
               ·exact FQ.f12 _k10 9 bad h19 h2 h25 h26 h29 h3 h31.2 h4 h6 hh10 hh13 hh16
              ·exact FQ.f13 _k12 4 bad h12.1 h2 h25 h26 h29 h3 h31.2 h36 h5 hh10 hh12 hh13 hh15
             ·rcases lt_or_ge (c) (3) with hh14|hh14
              ·exact FQ.f11 _k8 3 bad h0 h1 h19 h25 h26 h27 h30 h31.2 h6 hh13 hh14
              ·exact FQ.f11 _k8 4 bad h19 h2 h25 h26 h27 h30 h31.2 h36 h4 h6 hh14
        ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh9|hh9
         ·exact FQ.f12 _k10 10 bad h0 h23 h24 h25 h26 h27 h28.2 h30 h31.2 h36 h5 hh9
         ·rcases lt_or_ge (k+i) (5) with hh10|hh10
          ·rcases lt_or_ge ((r-e)/2) (3) with hh12|hh12
           ·rcases lt_or_ge (((k-r+w+e)/2)) (1) with hh13|hh13
            ·exact FQ.f13 _k12 5 bad h12.2 h23 h24 h25 h26 h27 h28.2 h30 h31.2 h36 h4 hh12 hh13
            ·exact FQ.f12 _k10 11 bad h19 h2 h24 h25 h26 h29 h3 h31.2 h4 h6 hh10 hh13
           ·exact FQ.f13 _k12 6 bad h12.1 h2 h24 h25 h26 h29 h3 h31.2 h36 h5 hh10 hh12 hh9
          ·rcases lt_or_ge (c) (3) with hh11|hh11
           ·exact FQ.f11 _k8 3 bad h0 h1 h19 h25 h26 h27 h30 h31.2 h6 hh10 hh11
           ·exact FQ.f11 _k8 4 bad h19 h2 h25 h26 h27 h30 h31.2 h36 h4 h6 hh11
     ·rcases h27 with h27|h27
      ·exact FQ.f12 _k10 12 bad h0 h12.1 h19 h2 h23 h25 h27 h30 h31.2 h33 hh0 hh1
      ·rcases lt_or_ge (c) (1) with hh5|hh5
       ·exact FQ.f12 _k10 13 bad h0 h12.1 h19 h2 h23 h25 h30 h31.2 h33 hh0 hh1 hh5
       ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh7|hh7
        ·exact FQ.f12 _k10 14 bad h0 h1 h19 h20.2 h23 h27 h30 h31.2 h33 h5 hh5 hh7
        ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh8|hh8
         ·exact FQ.f6 _k4 0 h20.1 h28.2 hh7 hh8
         ·rcases lt_or_ge w (1) with hh9|hh9
          ·exact FQ.f13 _k12 7 bad h0 h1 h12.1 h23 h26 h27 h29 h31.2 h36 h6 hh1 hh8 hh9
          ·rcases lt_or_ge ((k-r+w)/2) (0) with hh10|hh10
           ·exact FQ.f13 _k12 8 bad h0 h1 h18.2 h23 h25 h27 h29 h31.2 h36 h6 hh10 hh8 hh9
           ·rcases lt_or_ge ((k-r+w+e)/4) (1) with hh12|hh12
            ·rcases h24 with h24|h24|h24
             ·exact FQ.f1 _k0 1 h24 hh5
             ·rcases lt_or_ge (c) (2) with hh15|hh15
              ·exact FQ.f12 _k10 15 bad h0 h1 h20.2 h24 h27 h30 h31.2 h36 hh12 hh15 hh9
              ·rcases lt_or_ge ((r-e)/2) (3) with hh16|hh16
               ·exact FQ.f13 _k12 9 bad h12.2 h17 h23 h25 h26 h27 h30 h31.2 h36 h6 hh10 hh15 hh16
               ·exact FQ.f13 _k12 10 bad h0 h12.1 h17 h2 h25 h26 h27 h30 h31.2 h36 h6 hh10 hh16
             ·rcases lt_or_ge ((r-e)/2) (3) with hh15|hh15
              ·exact FQ.f13 _k12 11 bad h12.2 h17 h23 h24 h25 h26 h27 h30 h31.2 h36 h6 hh10 hh15
              ·exact FQ.f13 _k12 10 bad h0 h12.1 h17 h2 h25 h26 h27 h30 h31.2 h36 h6 hh10 hh15
            ·exact FQ.f13 _k12 12 bad h0 h12.1 h2 h20.1 h25 h26 h27 h30 h31.2 h36 h6 hh1 hh12
    ·rcases lt_or_ge (k+i) (1) with hh3|hh3
     ·exact FQ.f12 _k10 16 bad h0 h12.1 h19 h2 h23 h25 h30 h31.2 h33 hh0 hh1 hh3
     ·rcases h36 with h36|h36
      ·rcases lt_or_ge (c) (1) with hh5|hh5
       ·exact FQ.f12 _k10 17 bad h0 h12.1 h19 h2 h25 h30 h31.2 h36 h4 hh0 hh1 hh5
       ·rcases lt_or_ge ((k-r+w+e)/4) (0) with hh7|hh7
        ·exact FQ.f12 _k10 18 bad h0 h2 h20.2 h25 h26 h30 h31.2 h33 h36 h4 hh5 hh7
        ·rcases h24 with h24|h24|h24
         ·exact FQ.f1 _k0 1 h24 hh5
         ·rcases lt_or_ge (c) (2) with hh9|hh9
          ·rcases h27 with h27|h27
           ·exact FQ.f1 _k0 1 h27 hh5
           ·rcases lt_or_ge ((r-e)/2) (2) with hh11|hh11
            ·rcases lt_or_ge w (2) with hh12|hh12
             ·exact FQ.f11 _k8 5 bad h0 h1 h24 h26 h27 h30 h31.2 h36 h6 hh12 hh9
             ·rcases lt_or_ge (k+i) (4) with hh13|hh13
              ·rcases lt_or_ge ((k-r+w)/2) (1) with hh15|hh15
               ·exact FQ.f13 _k12 13 bad h1 h12.2 h18.2 h19 h24 h27 h30 h31.2 h6 hh11 hh12 hh15 hh9
               ·rcases lt_or_ge ((k-r+w+e)/4) (1) with hh16|hh16
                ·exact FQ.f6 _k4 2 h18.1 h20.2 h5 hh15 hh16
                ·rcases lt_or_ge (((k-r+w+e)/2)) (2) with hh17|hh17
                 ·exact FQ.f6 _k4 1 h20.1 h28.2 hh16 hh17
                 ·exact FQ.f13 _k12 14 bad h12.1 h19 h2 h25 h26 h27 h29 h31.2 h32 h6 hh1 hh13 hh17
              ·exact FQ.f11 _k8 6 bad h0 h1 h19 h26 h27 h30 h31.2 h32 h6 hh13 hh9
            ·exact FQ.f12 _k10 19 bad h0 h1 h12.1 h19 h24 h25 h27 h30 h31.2 h5 hh11 hh9
          ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh10|hh10
           ·exact FQ.f6 _k4 3 h20.1 h28.2 hh10 hh7
           ·rcases lt_or_ge ((r-e)/2) (3) with hh14|hh14
            ·rcases lt_or_ge (D) (0) with hh16|hh16
             ·rcases lt_or_ge (((k-r+w+e)/2)) (1) with hh17|hh17
              ·exact FQ.f10 _k7 0 h12.2 h26 h28.2 h3 h36 h4 hh14 hh16 hh17 hh9
              ·rcases lt_or_ge (k+i) (5) with hh18|hh18
               ·exact FQ.f12 _k10 20 bad h19 h2 h25 h26 h29 h3 h31.2 h4 h6 hh17 hh18 hh9
               ·exact FQ.f12 _k10 21 bad h1 h12.2 h19 h25 h26 h30 h31.2 h4 h6 hh14 hh18 hh9
             ·exact FQ.f12 _k10 22 bad h12.2 h23 h25 h26 h30 h31.2 h36 h4 h6 hh14 hh16 hh9
            ·rcases lt_or_ge (k+i) (5) with hh15|hh15
             ·exact FQ.f13 _k12 15 bad h12.1 h2 h25 h26 h29 h3 h31.2 h36 h5 hh10 hh14 hh15 hh9
             ·rcases lt_or_ge (c) (3) with hh16|hh16
              ·rcases h27 with h27|h27
               ·exact FQ.f1 _k0 2 h27 hh9
               ·exact FQ.f12 _k10 23 bad h0 h1 h12.1 h19 h25 h26 h27 h30 h31.2 hh14 hh15 hh16
              ·rcases h27 with h27|h27
               ·exact FQ.f1 _k0 3 h27 hh16
               ·exact FQ.f11 _k8 4 bad h19 h2 h25 h26 h27 h30 h31.2 h36 h4 h6 hh16
         ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh9|hh9
          ·exact FQ.f6 _k4 0 h20.1 h28.2 hh7 hh9
          ·rcases lt_or_ge ((r-e)/2) (3) with hh13|hh13
           ·rcases lt_or_ge (D) (0) with hh15|hh15
            ·rcases lt_or_ge (((k-r+w+e)/2)) (1) with hh16|hh16
             ·exact FQ.f10 _k7 1 h12.2 h24 h26 h28.2 h3 h36 h4 hh13 hh15 hh16
             ·rcases lt_or_ge (k+i) (5) with hh17|hh17
              ·exact FQ.f12 _k10 24 bad h19 h2 h24 h25 h26 h29 h3 h31.2 h4 h6 hh16 hh17
              ·exact FQ.f12 _k10 25 bad h1 h12.2 h19 h24 h25 h26 h30 h31.2 h4 h6 hh13 hh17
            ·exact FQ.f12 _k10 26 bad h12.2 h23 h24 h25 h26 h30 h31.2 h36 h4 h6 hh13 hh15
           ·rcases lt_or_ge (k+i) (5) with hh14|hh14
            ·exact FQ.f13 _k12 16 bad h12.1 h2 h24 h25 h26 h29 h3 h31.2 h36 h5 hh13 hh14 hh9
            ·rcases lt_or_ge (c) (3) with hh15|hh15
             ·rcases h27 with h27|h27
              ·exact FQ.f1 _k0 4 h24 h27
              ·exact FQ.f12 _k10 23 bad h0 h1 h12.1 h19 h25 h26 h27 h30 h31.2 hh13 hh14 hh15
             ·rcases h27 with h27|h27
              ·exact FQ.f1 _k0 3 h27 hh15
              ·exact FQ.f11 _k8 4 bad h19 h2 h25 h26 h27 h30 h31.2 h36 h4 h6 hh15
      ·rcases lt_or_ge (c) (1) with hh5|hh5
       ·rcases h35 with h35|h35|h35
        ·exact FQ.f12 _k10 27 bad h0 h1 h12.1 h19 h30 h31.2 h35 h36 hh0 hh1 hh3 hh5
        ·exact FQ.f12 _k10 28 bad h0 h12.1 h19 h2 h25 h30 h31.2 h35 hh0 hh1 hh3 hh5
        ·exact FQ.f12 _k10 29 bad h0 h12.1 h19 h2 h25 h30 h31.2 h35 h4 hh0 hh1 hh5
       ·rcases h24 with h24|h24|h24
        ·exact FQ.f1 _k0 1 h24 hh5
        ·rcases lt_or_ge (c) (2) with hh8|hh8
         ·rcases h27 with h27|h27
          ·exact FQ.f1 _k0 1 h27 hh5
          ·exact FQ.f11 _k8 7 bad h0 h1 h19 h24 h26 h27 h30 h31.2 h36 h6 hh8
         ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh11|hh11
          ·rcases h27 with h27|h27
           ·exact FQ.f1 _k0 2 h27 hh8
           ·exact FQ.f12 _k10 30 bad h0 h1 h19 h23 h26 h27 h28.2 h30 h31.2 h36 hh11 hh8
          ·rcases lt_or_ge ((r-e)/2) (3) with hh12|hh12
           ·exact FQ.f13 _k12 17 bad h12.2 h23 h25 h26 h29 h30 h31.2 h36 h4 h6 hh11 hh12 hh8
           ·rcases h27 with h27|h27
            ·exact FQ.f1 _k0 2 h27 hh8
            ·exact FQ.f13 _k12 18 bad h0 h12.1 h2 h25 h26 h27 h29 h30 h31.2 h36 h6 hh11 hh12
        ·rcases lt_or_ge (((k-r+w+e)/2)) (0) with hh10|hh10
         ·rcases h27 with h27|h27
          ·exact FQ.f1 _k0 4 h24 h27
          ·exact FQ.f12 _k10 31 bad h0 h1 h19 h23 h24 h26 h27 h28.2 h30 h31.2 h36 hh10
         ·rcases lt_or_ge ((r-e)/2) (3) with hh11|hh11
          ·exact FQ.f13 _k12 19 bad h12.2 h23 h24 h25 h26 h29 h30 h31.2 h36 h4 h6 hh10 hh11
          ·rcases h27 with h27|h27
           ·exact FQ.f1 _k0 4 h24 h27
           ·exact FQ.f13 _k12 18 bad h0 h12.1 h2 h25 h26 h27 h29 h30 h31.2 h36 h6 hh10 hh11
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have large:=mid.large
  have ne : 2*g+3*c≤r+i ∨ a+2*g≤w+r ∨ (u=0 ∧ D-8≤y ∧ (a+2*g-w-r≤D+1 ∨ 2*g+3*c-r-i≤2*D+2)):=by
   by_cases h:2*g+3*c≤r+i
   ·exact .inl h
   right
   by_cases p:a+2*g≤w+r
   ·exact .inl p
   right
   have gp:0<g:=by omega
   obtain ⟨un,np,cv⟩:=strong gp (by omega) (by omega)
   have lo1:=ny un np gp
   clear * - lo1 un cv
   omega
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h22 : 0 ≤ a-4*c := by clear * - ca;omega
  have h23 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h25 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h26 : 0 ≤ r+i-3*c := by clear * - cr;omega
  have h27 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h28 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h29 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h31 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h32 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h34 : 0 ≤ r+i-2*g-3*c ∨ 0 ≤ w+r-a-2*g ∨ 0 ≤ (k-r+w) ∧ 0 ≤ -(k-r+w) := by clear * - ne ord zz;omega
  have h35 : 0 ≤ r+i-2*g-3*c ∨ 0 ≤ w+r-a-2*g ∨ 0 ≤ D+1-a-2*g+w+r ∨ 0 ≤ 2*D+2-2*g+r+i-3*c := by clear * - ne;omega
  have h36 : 0 ≤ r+i-2*g-3*c ∨ 0 ≤ w+r-a-2*g ∨ 0 ≤ y-D+8 := by clear * - ne;omega
  have h38 : 0 ≤ r-g := by clear * - gr;omega
  have h39 : 0 ≤ r+i-w ∨ 0 ≤ r+2*g+2*i-2*w-e ∨ 0 ≤ 8*r+8*g+10*i+4-10*w-4*e := by clear * - large;omega
  have h40 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by clear * - far;omega
  by_contra! bad70
  have bad : 0 ≤ -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  rcases lt_or_ge ((r-e)/2) (16) with hh0|hh0
  ·exact FQ.f4 _k2 1 h12.2 h31 h38 h6 hh0
  ·rcases h32 with h32|h32
   ·rcases h40 with h40|h40
    ·rcases h34 with h34|h34|h34
     ·exact FQ.f11 _k8 8 bad h0 h19 h2 h23 h25 h30 h31 h32 h34 h40 h6
     ·rcases h39 with h39|h39|h39
      ·exact FQ.f12 _k11 0 bad h0 h19 h2 h22 h25 h26 h3 h30 h31 h34 h39 h6
      ·exact FQ.f13 _k12 20 bad h0 h12.1 h19 h2 h22 h25 h3 h30 h34 h38 h39 h6 hh0
      ·rcases lt_or_ge (e) (1) with hh5|hh5
       ·exact FQ.f13 _k12 21 bad h0 h12.1 h19 h2 h22 h25 h3 h30 h34 h38 h39 hh0 hh5
       ·rcases lt_or_ge (k+i) (34) with hh6|hh6
        ·exact FQ.f13 _k12 22 bad h0 h12.1 h19 h2 h22 h25 h3 h30 h34 h38 hh0 hh5 hh6
        ·rcases lt_or_ge (k-r+w) (53) with hh7|hh7
         ·exact FQ.f12 _k11 1 bad h0 h19 h2 h22 h25 h3 h30 h31 h34 h6 hh6 hh7
         ·rcases lt_or_ge (((k-r+w+e)/2)) (27) with hh8|hh8
          ·exact FQ.f5 _k3 1 h28.2 hh5 hh7 hh8
          ·rcases lt_or_ge y (-1) with hh9|hh9
           ·rcases lt_or_ge ((k-r+w+e)/4) (14) with hh10|hh10
            ·exact FQ.f7 _k5 0 h20.2 h29 hh10 hh8 hh9
            ·rcases lt_or_ge (((k-r+w+e)/2)) (28) with hh11|hh11
             ·exact FQ.f6 _k4 4 h20.1 h28.2 hh10 hh11
             ·rcases lt_or_ge ((g/32)) (2) with hh12|hh12
              ·exact FQ.f14 _k14 0 bad h0 h13.2 h19 h2 h22 h25 h29 h30 h32 h34 h39 h6 hh11 hh12
              ·exact FQ.f13 _k12 23 bad h0 h13.1 h19 h2 h22 h25 h3 h30 h34 h38 h39 h6 hh12
           ·exact FQ.f12 _k11 2 bad h0 h19 h2 h22 h25 h32 h34 h38 h39 h6 hh6 hh9
     ·rcases h35 with h35|h35|h35|h35
      ·exact FQ.f11 _k8 9 bad h19 h2 h25 h30 h31 h32 h34.1 h35 h4 h6 h9
      ·exact FQ.f12 _k11 3 bad h0 h19 h2 h22 h25 h3 h30 h31 h34.2 h35 h40 h6
      ·exact FQ.f12 _k11 4 bad h0 h10 h2 h22 h25 h3 h30 h31 h34.2 h35 h40 h6
      ·rcases h36 with h36|h36|h36
       ·exact FQ.f11 _k8 10 bad h2 h25 h30 h31 h32 h34.1 h35 h36 h4 h6 h9
       ·exact FQ.f12 _k11 5 bad h0 h2 h22 h25 h3 h30 h31 h34.2 h35 h36 h40 h6
       ·exact FQ.f11 _k8 11 bad h2 h25 h26 h31 h32 h34.1 h35 h36 h4 h40 h6
    ·rcases lt_or_ge (c) (12) with hh3|hh3
     ·exact FQ.f11 _k8 12 bad h0 h1 h19 h23 h25 h30 h31 h32 h40 h6 hh3
     ·rcases h34 with h34|h34|h34
      ·exact FQ.f11 _k8 13 bad h0 h1 h19 h23 h25 h30 h31 h32 h34 h6 hh3
      ·rcases h39 with h39|h39|h39
       ·exact FQ.f12 _k11 0 bad h0 h19 h2 h22 h25 h26 h3 h30 h31 h34 h39 h6
       ·exact FQ.f12 _k11 6 bad h0 h19 h2 h22 h25 h3 h30 h31 h34 h39 h40 h6
       ·exact FQ.f12 _k11 7 bad h0 h19 h2 h22 h25 h3 h30 h31 h34 h39 h40 h6
      ·rcases h35 with h35|h35|h35|h35
       ·exact FQ.f11 _k8 14 bad h19 h2 h25 h30 h31 h32 h34.1 h35 h4 h6 hh3
       ·exact FQ.f12 _k11 8 bad h0 h19 h2 h22 h25 h3 h30 h31 h34.2 h35 h40 h6
       ·exact FQ.f12 _k11 9 bad h0 h19 h2 h22 h25 h3 h30 h31 h34.2 h35 h40 h6
       ·rcases h36 with h36|h36|h36
        ·exact FQ.f11 _k8 15 bad h2 h25 h30 h31 h32 h34.1 h35 h36 h4 h6 hh3
        ·exact FQ.f12 _k11 10 bad h0 h2 h22 h25 h3 h30 h31 h34.2 h35 h36 h40 h6
        ·exact FQ.f11 _k8 16 bad h2 h25 h26 h31 h32 h34.1 h35 h36 h4 h40 h6
   ·rcases h40 with h40|h40
    ·rcases h34 with h34|h34|h34
     ·exact FQ.f11 _k8 17 bad h0 h19 h2 h23 h25 h30 h31 h34 h4 h40 h6
     ·rcases lt_or_ge (k+i) (34) with hh4|hh4
      ·exact FQ.f13 _k12 24 bad h0 h12.1 h19 h2 h22 h25 h3 h30 h32 h34 h38 hh0 hh4
      ·rcases h27 with h27|h27
       ·exact FQ.f12 _k11 11 bad h0 h19 h2 h22 h25 h27 h30 h34 h38 h4 h6 hh4
       ·rcases h39 with h39|h39|h39
        ·exact FQ.f12 _k11 0 bad h0 h19 h2 h22 h25 h26 h3 h30 h31 h34 h39 h6
        ·exact FQ.f12 _k11 12 bad h0 h19 h2 h22 h25 h27 h30 h34 h38 h39 h6 hh4
        ·rcases lt_or_ge (k-r+w) (53) with hh7|hh7
         ·exact FQ.f12 _k11 1 bad h0 h19 h2 h22 h25 h3 h30 h31 h34 h6 hh4 hh7
         ·rcases lt_or_ge (((k-r+w+e)/2)) (27) with hh8|hh8
          ·exact FQ.f5 _k3 2 h28.2 h32 hh7 hh8
          ·rcases lt_or_ge y (-1) with hh9|hh9
           ·rcases lt_or_ge ((k-r+w+e)/4) (14) with hh10|hh10
            ·exact FQ.f7 _k5 0 h20.2 h29 hh10 hh8 hh9
            ·rcases lt_or_ge (((k-r+w+e)/2)) (28) with hh11|hh11
             ·exact FQ.f6 _k4 4 h20.1 h28.2 hh10 hh11
             ·rcases lt_or_ge ((g/32)) (2) with hh12|hh12
              ·exact FQ.f14 _k14 1 bad h0 h13.2 h19 h2 h22 h25 h27 h29 h30 h34 h39 h6 hh11 hh12
              ·exact FQ.f13 _k12 23 bad h0 h13.1 h19 h2 h22 h25 h3 h30 h34 h38 h39 h6 hh12
           ·exact FQ.f12 _k11 2 bad h0 h19 h2 h22 h25 h27 h34 h38 h39 h6 hh4 hh9
     ·rcases h35 with h35|h35|h35|h35
      ·exact FQ.f11 _k8 18 bad h0 h19 h2 h25 h30 h31 h34.1 h35 h4 h6 h9
      ·exact FQ.f12 _k11 3 bad h0 h19 h2 h22 h25 h3 h30 h31 h34.2 h35 h40 h6
      ·exact FQ.f12 _k11 4 bad h0 h10 h2 h22 h25 h3 h30 h31 h34.2 h35 h40 h6
      ·rcases h36 with h36|h36|h36
       ·exact FQ.f11 _k8 19 bad h0 h2 h25 h30 h31 h34.1 h35 h36 h4 h6 h9
       ·exact FQ.f12 _k11 5 bad h0 h2 h22 h25 h3 h30 h31 h34.2 h35 h36 h40 h6
       ·exact FQ.f11 _k8 20 bad h0 h2 h25 h26 h31 h34.1 h35 h36 h4 h40 h6
    ·rcases lt_or_ge (c) (12) with hh3|hh3
     ·exact FQ.f11 _k8 21 bad h0 h1 h19 h23 h25 h30 h31 h4 h40 h6 hh3
     ·rcases h34 with h34|h34|h34
      ·exact FQ.f11 _k8 22 bad h0 h1 h19 h23 h25 h30 h31 h34 h4 h6 hh3
      ·rcases h39 with h39|h39|h39
       ·exact FQ.f12 _k11 0 bad h0 h19 h2 h22 h25 h26 h3 h30 h31 h34 h39 h6
       ·exact FQ.f12 _k11 6 bad h0 h19 h2 h22 h25 h3 h30 h31 h34 h39 h40 h6
       ·exact FQ.f12 _k11 7 bad h0 h19 h2 h22 h25 h3 h30 h31 h34 h39 h40 h6
      ·rcases h35 with h35|h35|h35|h35
       ·exact FQ.f11 _k8 23 bad h0 h19 h2 h25 h30 h31 h34.1 h35 h4 h6 hh3
       ·exact FQ.f12 _k11 8 bad h0 h19 h2 h22 h25 h3 h30 h31 h34.2 h35 h40 h6
       ·exact FQ.f12 _k11 9 bad h0 h19 h2 h22 h25 h3 h30 h31 h34.2 h35 h40 h6
       ·rcases h36 with h36|h36|h36
        ·exact FQ.f11 _k8 24 bad h0 h2 h25 h30 h31 h34.1 h35 h36 h4 h6 hh3
        ·exact FQ.f12 _k11 10 bad h0 h2 h22 h25 h3 h30 h31 h34.2 h35 h36 h40 h6
        ·exact FQ.f11 _k8 25 bad h0 h2 h25 h26 h31 h34.1 h35 h36 h4 h40 h6
 ·have near:=ny un np (by omega)
  have ch : a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n:=by
   by_cases h:2*g+3*c≤r+i
   ·right;omega
   by_cases p:a+2*g≤w+r
   ·left;omega
   exact (strong (by omega) (by omega) (by omega)).2.2
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e := by clear * - er rn en eu;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h23 : 0 ≤ k+i-2*c := by clear * - ck;omega
  have h24 : 0 ≤ -c ∨ 0 ≤ k+i-3 ∨ 0 ≤ c-2 := by clear * - ck;omega
  have h25 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h26 : 0 ≤ r+i-3*c := by clear * - cr;omega
  have h27 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h33 : 0 ≤ y-D+8 := by clear * - near;omega
  have h34 : 0 ≤ y-g+2*e ∨ 0 ≤ y-2*D+g-2*e := by clear * - near;omega
  have h35 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h36 : 0 ≤ -v ∨ 0 ≤ e-1 := by clear * - ve vn iv ii;omega
  have h37 : 0 ≤ e-i := by clear * - no ge;omega
  have h42 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - kn;omega
  have h44 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - vr vn iv ii;omega
  have h46 : 0 ≤ r+i-g+D := by clear * - lg;omega
  have h47 : 0 ≤ 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
  have h52 : 0 ≤ k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h53 : 0 ≤ 3*k-r+3*i-4*v-b := by clear * - kn so;omega
  have h54 : 0 ≤ k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h61 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ 2*D+2-2*g+r+i-3*c := by clear * - ch ca near;omega
  have h62 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ r+i-3*c-2 ∨ 0 ≤ D-g := by clear * - ch ca near gd;omega
  have h63 : 0 ≤ D+1-2*g+w+r-4*c ∨ 0 ≤ r+i-3*c-6 ∨ 0 ≤ D-g+2 := by clear * - ch ca near gd;omega
  by_contra! bad70
  have bad : 0 ≤ -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  rcases h61 with h61|h61
  ·exact FQ.f11 _k8 26 bad h0 h2 h25 h3 h30 h33 h35 h47 h53 h6 h61
  ·rcases h34 with h34|h34
   ·rcases lt_or_ge (k+i) (1) with hh6|hh6
    ·exact FQ.f11 _k8 27 bad h11 h2 h23 h25 h26 h34 h42.1 h46 h52 hh6
    ·rcases h63 with h63|h63|h63
     ·exact FQ.f11 _k8 28 bad h0 h2 h25 h3 h33 h34 h35 h47 h52 h6 h63
     ·exact FQ.f11 _k8 29 bad h2 h25 h34 h4 h42.1 h53 h54 h6 h61 h63
     ·rcases h44 with h44|h44
      ·rcases lt_or_ge (k+i-2*c) (1) with hh11|hh11
       ·rcases h62 with h62|h62|h62
        ·exact FQ.f11 _k8 28 bad h0 h2 h25 h3 h33 h34 h35 h47 h52 h6 h62
        ·exact FQ.f7 _k5 1 h2 h25 h3 h4 h42.1 h62 hh11
        ·rcases lt_or_ge (c) (1) with hh13|hh13
         ·exact FQ.f3 _k1 1 hh11 hh13 hh6
         ·rcases h24 with h24|h24|h24
          ·exact FQ.f1 _k0 1 h24 hh13
          ·rcases lt_or_ge (c) (2) with hh20|hh20
           ·exact FQ.f3 _k1 2 h24 hh11 hh20
           ·rcases lt_or_ge ((r-e)/2) (3) with hh21|hh21
            ·exact FQ.f12 _k11 13 bad h12.2 h23 h25 h26 h34 h42.1 h44 h6 h62 hh20 hh21
            ·exact FQ.f12 _k11 14 bad h0 h12.1 h2 h25 h26 h34 h42.1 h44 h6 h62 hh21
          ·rcases lt_or_ge ((r-e)/2) (3) with hh20|hh20
           ·exact FQ.f12 _k11 15 bad h12.2 h23 h24 h25 h26 h34 h42.1 h44 h6 h62 hh20
           ·exact FQ.f12 _k11 14 bad h0 h12.1 h2 h25 h26 h34 h42.1 h44 h6 h62 hh20
       ·exact FQ.f11 _k8 30 bad h0 h1 h11 h26 h34 h42.2 h44 h6 h61 hh11
      ·rcases lt_or_ge ((r-e)/2) (1) with hh11|hh11
       ·exact FQ.f3 _k1 3 h12.2 h44 h6 hh11
       ·rcases lt_or_ge (c) (1) with hh12|hh12
        ·exact FQ.f12 _k11 16 bad h0 h12.1 h2 h25 h34 h42.1 h54 h6 h63 hh11 hh12
        ·rcases h62 with h62|h62|h62
         ·exact FQ.f11 _k8 28 bad h0 h2 h25 h3 h33 h34 h35 h47 h52 h6 h62
         ·exact FQ.f11 _k8 31 bad h0 h2 h25 h34 h4 h42.1 h6 h61 h62 hh12
         ·rcases h24 with h24|h24|h24
          ·exact FQ.f1 _k0 1 h24 hh12
          ·rcases h27 with h27|h27
           ·exact FQ.f1 _k0 1 h27 hh12
           ·rcases lt_or_ge (k+i-2*c) (1) with hh17|hh17
            ·rcases lt_or_ge (c) (2) with hh18|hh18
             ·exact FQ.f3 _k1 2 h24 hh17 hh18
             ·rcases lt_or_ge ((r-e)/2) (3) with hh19|hh19
              ·exact FQ.f12 _k11 17 bad h12.2 h23 h25 h26 h27 h34 h42.1 h6 h62 hh18 hh19
              ·exact FQ.f12 _k11 18 bad h0 h12.1 h2 h25 h26 h27 h34 h42.1 h6 h62 hh19
            ·exact FQ.f11 _k9 0 bad h0 h1 h24 h26 h27 h34 h42.2 h6 h62 hh17
          ·rcases lt_or_ge ((r-e)/2) (3) with hh17|hh17
           ·exact FQ.f12 _k11 19 bad h12.2 h23 h24 h25 h26 h34 h4 h42.1 h6 h62 hh17
           ·rcases h27 with h27|h27
            ·exact FQ.f1 _k0 4 h24 h27
            ·exact FQ.f12 _k11 18 bad h0 h12.1 h2 h25 h26 h27 h34 h42.1 h6 h62 hh17
   ·rcases h62 with h62|h62|h62
    ·exact FQ.f11 _k9 1 bad h0 h2 h25 h3 h33 h34 h35 h47 h53 h61 h62
    ·rcases lt_or_ge (k+i-2*c) (1) with hh7|hh7
     ·exact FQ.f7 _k5 1 h2 h25 h3 h4 h42.1 h62 hh7
     ·rcases h36 with h36|h36
      ·rcases h63 with h63|h63|h63
       ·exact FQ.f11 _k9 1 bad h0 h2 h25 h3 h33 h34 h35 h47 h53 h61 h63
       ·exact FQ.f11 _k9 2 bad h2 h25 h34 h36 h37 h42.1 h5 h53 h61 h63
       ·exact FQ.f11 _k9 3 bad h0 h1 h34 h36 h42.2 h46 h5 h61 h63 hh7
      ·rcases h44 with h44|h44
       ·exact FQ.f11 _k9 4 bad h1 h25 h34 h36 h42.2 h44 h47 h61 h9 hh7
       ·rcases h63 with h63|h63|h63
        ·exact FQ.f11 _k9 1 bad h0 h2 h25 h3 h33 h34 h35 h47 h53 h61 h63
        ·exact FQ.f11 _k9 5 bad h2 h25 h34 h36 h4 h42.1 h53 h54 h61 h63
        ·rcases lt_or_ge ((r-e)/2) (1) with hh12|hh12
         ·exact FQ.f3 _k1 3 h12.2 h44 h6 hh12
         ·rcases h27 with h27|h27
          ·exact FQ.f12 _k11 20 bad h0 h12.1 h2 h25 h27 h34 h36 h42.1 h54 h63 hh12
          ·exact FQ.f12 _k11 21 bad h0 h1 h12.1 h27 h34 h36 h42.2 h61 h63 hh12 hh7
    ·exact FQ.f11 _k9 6 bad h2 h23 h25 h26 h34 h42.1 h46 h5 h54 h62
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-32*(g/32) ∧ 0 ≤ -(g-32*(g/32)) := by clear * - gd;omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
  have h16 : 0 ≤ (k-r+w)-k+r-w ∧ 0 ≤ -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h17 : 0 ≤ D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 ≤ (k-r+w)-2*((k-r+w)/2) ∧ 0 ≤ 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 ≤ D+1 := by clear * - lo;omega
  have h20 : 0 ≤ (k-r+w)+e-4*((k-r+w+e)/4) ∧ 0 ≤ 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h22 : 0 ≤ a-4*c := by clear * - ca;omega
  have h25 : 0 ≤ 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h27 : 0 ≤ -c ∨ 0 ≤ -v := by clear * - cv;omega
  have h28 : 0 ≤ (k-r+w)+e-2*((k-r+w+e)/2) ∧ 0 ≤ 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h29 : 0 ≤ y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h30 : 0 ≤ y+2 := by clear * - yl;omega
  have h31 : 0 ≤ g-32 := by clear * - gd ge;omega
  have h33 : 0 ≤ e-i := by clear * - no ge;omega
  have h38 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by clear * - wm;omega
  have h39 : 0 ≤ 2*r+i-4*v-w := by clear * - wv;omega
  have h40 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  by_contra! bad70
  have bad : 0 ≤ -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  rcases lt_or_ge (k+i) (21) with hh0|hh0
  ·exact FQ.f12 _k11 22 bad h0 h10 h19 h2 h22 h25 h3 h30 h31 h38.1 h6 hh0
  ·rcases lt_or_ge w (42) with hh1|hh1
   ·exact FQ.f12 _k11 23 bad h0 h10 h19 h2 h22 h25 h30 h31 h38.1 h6 hh0 hh1
   ·rcases lt_or_ge (((k-r+w+e)/2)) (21) with hh2|hh2
    ·exact FQ.f13 _k12 25 bad h0 h19 h2 h22 h25 h28.2 h3 h30 h31 h38.1 hh0 hh1 hh2
    ·rcases lt_or_ge ((k-r+w+e)/4) (11) with hh3|hh3
     ·exact FQ.f14 _k14 2 bad h0 h19 h2 h20.2 h22 h25 h29 h3 h31 h38.1 h6 hh0 hh2 hh3
     ·rcases lt_or_ge (((k-r+w+e)/2)) (22) with hh4|hh4
      ·exact FQ.f6 _k4 5 h20.1 h28.2 hh3 hh4
      ·rcases lt_or_ge (k+i) (22) with hh5|hh5
       ·exact FQ.f13 _k12 26 bad h19 h2 h22 h25 h28.1 h29 h3 h38.1 h40 h6 h9 hh4 hh5
       ·rcases lt_or_ge y (0) with hh6|hh6
        ·rcases lt_or_ge (k-r+w) (44) with hh7|hh7
         ·exact FQ.f6 _k4 6 h29 h6 hh4 hh6 hh7
         ·rcases lt_or_ge ((k-r+w)/2) (22) with hh8|hh8
          ·exact FQ.f4 _k2 2 h18.2 hh7 hh8
          ·rcases h27 with h27|h27
           ·rcases lt_or_ge ((g/32)) (2) with hh10|hh10
            ·exact FQ.f15 _k15 0 bad h0 h1 h13.2 h17 h22 h27 h29 h30 h38.1 h39 h40 hh10 hh4 hh7 hh8
            ·exact FQ.f13 _k12 27 bad h0 h10 h13.1 h19 h2 h22 h25 h3 h30 h38.1 h40 h6 hh10
           ·rcases lt_or_ge (c) (1) with hh10|hh10
            ·rcases lt_or_ge ((g/32)) (2) with hh11|hh11
             ·exact FQ.f15 _k15 1 bad h0 h1 h13.2 h17 h22 h29 h30 h38.1 h39 h40 hh10 hh11 hh4 hh7 hh8
             ·exact FQ.f13 _k12 28 bad h0 h13.1 h19 h2 h22 h25 h3 h30 h38.1 h40 h6 h9 hh11
            ·rcases lt_or_ge (k+i) (24) with hh11|hh11
             ·exact FQ.f13 _k12 29 bad h17 h2 h22 h25 h3 h30 h31 h38.1 h4 h6 hh10 hh11 hh8
             ·rcases lt_or_ge w (45) with hh12|hh12
              ·exact FQ.f13 _k12 30 bad h0 h1 h17 h22 h27 h30 h31 h38.1 h6 hh10 hh11 hh12 hh8
              ·rcases lt_or_ge (c) (2) with hh13|hh13
               ·rcases lt_or_ge (a/2) (2) with hh14|hh14
                ·exact FQ.f3 _k1 4 h14.2 h22 hh10 hh14
                ·rcases lt_or_ge ((g/32)) (2) with hh15|hh15
                 ·rcases lt_or_ge (((k-r+w+e)/2)) (23) with hh16|hh16
                  ·exact FQ.f13 _k12 31 bad h13.2 h19 h2 h25 h28.2 h30 h33 h5 hh11 hh12 hh13 hh15 hh16
                  ·exact FQ.f14 _k14 3 bad h0 h1 h13.2 h19 h22 h27 h29 h38.1 h40 h6 hh13 hh15 hh16 hh6
                 ·exact FQ.f14 _k14 4 bad h0 h13.1 h14.1 h19 h2 h22 h25 h3 h30 h38.1 h40 h6 hh14 hh15
               ·rcases lt_or_ge ((r-e)/2) (13) with hh14|hh14
                ·exact FQ.f9 _k6 1 h12.2 h22 h3 h31 h38.1 h4 h40 h6 hh13 hh14
                ·rcases lt_or_ge (((k-r+w+e)/2)) (23) with hh15|hh15
                 ·exact FQ.f14 _k14 5 bad h0 h17 h19 h2 h22 h25 h28.2 h3 h30 h31 h38.1 hh13 hh15 hh8
                 ·rcases lt_or_ge ((k-r+w+e)/4) (12) with hh16|hh16
                  ·exact FQ.f7 _k5 2 h20.2 h29 hh15 hh16 hh6
                  ·rcases lt_or_ge (((k-r+w+e)/2)) (24) with hh17|hh17
                   ·exact FQ.f6 _k4 7 h20.1 h28.2 hh16 hh17
                   ·rcases lt_or_ge ((k-r+w)/2) (24) with hh18|hh18
                    ·exact FQ.f7 _k5 3 h18.2 h29 h6 hh17 hh18 hh6
                    ·rcases lt_or_ge (D) (0) with hh19|hh19
                     ·rcases lt_or_ge (k+i) (28) with hh20|hh20
                      ·exact FQ.f12 _k11 24 h17 h2 h22 h25 h3 h33 h38.1 h40 hh13 hh18 hh19 hh20
                      ·rcases lt_or_ge ((r-e)/2) (14) with hh21|hh21
                       ·exact FQ.f14 _k14 6 bad h1 h12.2 h17 h19 h22 h25 h27 h30 h38.1 h40 h6 hh18 hh20 hh21
                       ·rcases lt_or_ge (k+i) (29) with hh22|hh22
                        ·exact FQ.f13 _k13 0 bad h0 h12.1 h19 h2 h22 h25 h3 h30 h38.1 h5 hh13 hh21 hh22
                        ·rcases lt_or_ge (r) (29) with hh23|hh23
                         ·exact FQ.f13 _k13 1 bad h1 h12.1 h19 h22 h27 h30 h31 h33 h38.1 h40 hh21 hh22 hh23
                         ·rcases lt_or_ge w (49) with hh24|hh24
                          ·exact FQ.f13 _k13 2 bad h0 h1 h17 h22 h27 h30 h31 h38.1 h6 hh18 hh19 hh23 hh24
                          ·rcases lt_or_ge (((k-r+w+e)/2)) (25) with hh25|hh25
                           ·exact FQ.f13 _k13 3 bad h0 h19 h2 h22 h25 h28.2 h3 h30 h38.1 hh22 hh23 hh24 hh25
                           ·rcases lt_or_ge ((k-r+w+e)/4) (13) with hh27|hh27
                            ·exact FQ.f7 _k5 4 h20.2 h29 hh25 hh27 hh6
                            ·rcases lt_or_ge (((k-r+w+e)/2)) (26) with hh28|hh28
                             ·exact FQ.f6 _k4 8 h20.1 h28.2 hh27 hh28
                             ·rcases lt_or_ge (k-r+w) (52) with hh29|hh29
                              ·exact FQ.f6 _k4 9 h29 h6 hh28 hh29 hh6
                              ·rcases lt_or_ge ((k-r+w)/2) (26) with hh30|hh30
                               ·exact FQ.f4 _k2 3 h18.2 hh29 hh30
                               ·rcases lt_or_ge (e) (1) with hh31|hh31
                                ·rcases lt_or_ge ((g/32)) (2) with hh32|hh32
                                 ·exact FQ.f14 _k14 7 bad h0 h13.2 h17 h19 h2 h22 h25 h27 h30 h38.1 h40 hh30 hh31 hh32
                                 ·exact FQ.f13 _k13 4 bad h0 h13.1 h19 h2 h22 h25 h3 h30 h38.1 h40 hh13 hh31 hh32
                                ·rcases lt_or_ge (((k-r+w+e)/2)) (27) with hh32|hh32
                                 ·exact FQ.f7 _k5 5 h17 h28.2 hh19 hh30 hh31 hh32
                                 ·rcases lt_or_ge ((k-r+w+e)/4) (14) with hh33|hh33
                                  ·exact FQ.f7 _k5 6 h20.2 h29 hh32 hh33 hh6
                                  ·rcases lt_or_ge (((k-r+w+e)/2)) (28) with hh34|hh34
                                   ·exact FQ.f6 _k4 4 h20.1 h28.2 hh33 hh34
                                   ·rcases lt_or_ge ((g/32)) (2) with hh35|hh35
                                    ·exact FQ.f14 _k14 8 bad h0 h13.2 h19 h2 h22 h25 h27 h29 h30 h38.1 h40 h6 hh34 hh35
                                    ·exact FQ.f13 _k13 5 bad h0 h13.1 h19 h2 h22 h25 h3 h30 h38.1 h40 h6 hh13 hh35
                     ·exact FQ.f13 _k13 6 bad h0 h12.1 h2 h22 h25 h3 h30 h38.1 h40 h6 hh13 hh14 hh19
        ·exact FQ.f12 _k11 25 bad h0 h19 h2 h22 h25 h31 h38.1 h39 h40 h6 hh5 hh6
end ProximityPrize.SubmissionBinaryLower.T60
