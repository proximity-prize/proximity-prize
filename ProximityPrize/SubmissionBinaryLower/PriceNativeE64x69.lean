import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
namespace _FC703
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
abbrev z0:=FQ.E.k 0
abbrev z1:=FQ.E.k 1
def r0:=T (a (a (a (a (a (a (a (a (a (m 163218460 (s v0 v1)) (m 121595179 v1)) (m (-191304931) v2)) (m 54511082 v3)) (m 41244251 (s v4 v5))) (m (-14156382) v6)) (m (-55211897) (s v7 v5))) (m 4626426 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 14678461 v11)) (m 6000 v10)) z0
def r1:=L z0 v11
def r2:=L z0 v6
def r3:=L z0 v0
def r4:=L v1 v0
def r5:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def r6:=L z0 v5
def r7:=L (m 2 v5) v10
def r8:=L z0 (s v8 v9)
def r9:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def r10:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def r11:=L v7 (a v4 v0)
def r12:=T (a (a (a (a (a (a (a (a (a (a (a (m 163218460 (s v0 v1)) (m 121595179 v1)) (m (-191304931) v2)) (m 54511082 v3)) (m 41244251 (s v4 v5))) (m (-14156382) v6)) (m (-55211897) (s v7 v5))) (m 4626426 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 14678461 v11)) (m 2000 v6)) (m 6000 v10)) (m 6000 v12)) z0
def r13:=L z0 v4
def r14:=L (a v6 v5) (a v4 v0)
def r15:=L (k 64) v12
def r16:=L v2 z0
def r17:=L v3 z0
def r18:=L v6 z1
def r19:=L (a z0 z1) v3
def r20:=L z0 v10
def r21:=E v2 z1
def r22:=L z1 v4
def r23:=L (k 4) (s (m 2 v3) v7)
def r24:=L v3 z1
def r25:=L v7 (n z1)
def r26:=L (a z1 z1) v3
def r27:=L v0 z1
def r28:=L (k 4) (s (m 2 v1) v2)
def r29:=L (m 2 (a (s v1 v3) v2)) (m 64 z0)
def r30:=L (a (n z1) z1) v2
def r31:=L (s v3 v0) (m 2 z0)
def r32:=L z0 v1
def r33:=L (a v0 v2) v6
def r34:=L v3 (k 2)
def r35:=L (m 2 (a z0 z1)) (s v4 v6)
def r36:=L (a v0 v1) z1
def r37:=L v2 (a v3 v0)
def r38:=L v4 (k 2)
def r39:=E v1 z1
def r40:=L (m 64 (a z0 z1)) (m 2 (a (s v4 v3) v2))
def r41:=L (a v2 v5) z1
def r42:=L (a (k 2) z1) v3
def r43:=L (s v4 v6) (m 2 z0)
def r44:=L (m 2 (a (s v3 v4) v7)) (m 64 z0)
def r45:=L (m 64 (a z0 z1)) (m 2 (a (s v3 v4) v7))
def r46:=L v4 (k 3)
def r47:=L (a (k 3) z1) v3
def r48:=L (s v4 v6) (m 2 z1)
def r49:=L v4 (k 4)
def r50:=L (a (k 4) z1) v3
def r51:=L (s v4 v6) (m 2 (k 2))
def r52:=L (m 2 (a (k 2) z1)) (s v4 v6)
def r53:=L v3 (k 5)
def r54:=L (a (k 5) z1) v3
def r55:=L z0 v2
def r56:=L z0 v3
def r57:=L (k 64) v4
def r58:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def r59:=E v6 (s (a (m 2 v4) v2) v8)
def r60:=L (m 2 (a (s v5 v8) v6)) (m 64 (k 2))
def r61:=L (s v8 v0) (m 2 (k 25))
def r62:=L v7 z0
def r63:=L z0 v8
def r64:=L (s v12 (k 64)) v11
def r65:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def r66:=E v7 (s (a (m 2 v12) v8) v4)
def r67:=L (a z0 z1) v0
def r68:=L v7 (k 77)
def r69:=L (a v2 v1) z1
def r70:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def r71:=L (m 2 (a (s v4 v6) v5)) (m 64 (k 2))
def r72:=L (s v6 v0) (m 2 (k 25))
def r73:=L (a (k 77) z1) v5
def r74:=L v8 (a z1 (s v8 v9))
def r75:=L (m 2 (a (s v3 v4) v7)) (m 64 (k 2))
def r76:=L (m 2 (a (k 25) z1)) (s v4 v6)
def r77:=L (k 2) v10
def r78:=L v3 (k 38)
def r79:=L v8 z1
def r80:=E v12 (k 64)
def r81:=L (a (k 38) z1) v3
def r82:=L (a v4 z1) v7
def r83:=E v12 (m 2 (k 64))
def r84:=E v11 v12
def r85:=L (a v1 v0) z1
def r86:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def r87:=L (a v6 z1) v5
def r88:=E v5 (s (a (m 2 v7) v2) v6)
def r89:=E v7 (m 3 (k 64))
def r90:=L (m 4 (k 64)) v7
def r91:=L v0 (a z1 (s v0 v1))
def r92:=L (k 2) v0
def r93:=L (s v0 v1) (m 2 z0)
def r94:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def r95:=L (k 64) v5
def r96:=L (a v2 v0) v6
def r97:=E v4 (s (a (m 2 v5) v7) v8)
def r98:=L (m 2 (a (s v3 v8) v4)) (m 64 (k 2))
def r99:=L (m 2 (a (k 25) z1)) (s v8 v6)
def r100:=L (k 2) v7
def r101:=L v8 (k 52)
def r102:=L (m 2 (a z0 z1)) (s v8 v9)
def r103:=L (a (k 52) z1) v4
def r104:=L (s (a (a (s (m 2 v4) v7) z1) v6) v8) (s (a (m 3 v6) v2) (m 2 v0))
def r105:=L v0 z0
def r106:=L v2 (a z1 (s v2 v3))
def r107:=L (a v4 v1) v0
def r108:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v2 v4)) v0)
def r109:=E v7 (s (a (m 2 v6) v2) v5)
def r110:=L (m 64 (a (k 2) z1)) (m 2 (a (s v8 v5) v7))
def r111:=E v6 (k 64)
def r112:=L (k 2) v9
def r113:=L (s v9 (m 2 v10)) (m 4 z0)
def r114:=L (s v2 v3) (m 2 z1)
def r115:=L v11 (k 385)
def r116:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v2) v0)) (m 4 v9)) (m 10 v10)) (m 48 v4)) (k 28)) v11
def r117:=L (a v1 v0) v2
def r118:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def r119:=E v6 (s (a (m 2 v4) v5) v3)
def r120:=L (m 64 (a (k 2) z1)) (m 2 (a (s v7 v3) v6))
def r121:=E v4 (k 64)
def r122:=L v7 (k 53)
def r123:=G (m 2 (s (m 3 v4) (m 2 v12))) (a (m 3 (s v8 v0)) v6)
def r124:=L (m 64 (a (k 2) z1)) (m 2 (a (s v3 v4) v7))
def r125:=L (s v10 (m 2 v5)) (m 4 z0)
def r126:=L (s v8 v9) (m 2 z1)
def r127:=L v3 (k 53)
def r128:=L (a z0 z1) v6
def r129:=L (a (k 53) z1) v3
def r130:=L (s v2 v3) v2
def r131:=L (a v1 v0) v5
def r132:=G (m 2 (s (m 3 v6) (m 2 v4))) (a (m 3 (s v2 v1)) v5)
def r133:=L (m 2 (a z1 z1)) (s v2 v3)
def r134:=L v6 (k 44)
def r135:=L (m 5 v7) (a (a (s (a (m 4 v12) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def r136:=L (m 2 (a z1 z1)) (s v8 v9)
def r137:=L (s v4 v6) (m 2 (k 22))
def r138:=L (a (k 44) z1) v4
def r139:=L (m 5 v3) (a (a (s (a (m 4 v4) (m 4 v5)) (m 2 v2)) (m 5 v1)) (k 2))
def r140:=L (m 64 (a (k 2) z1)) (m 2 (a (s v6 v5) v3))
def r141:=L (m 2 (a (k 22) z1)) (s v5 v2)
def r142:=L v6 (k 53)
def r143:=L (m 2 (a (k 22) z1)) (s v4 v6)
def r144:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v13
def r145:=L v13 (k 367)
def r146:=L (m 4 (a z0 z1)) (s v10 (m 2 v5))
def r147:=L (s v8 v9) v8
def r148:=L (k 64) v1
def r149:=E v2 (s (a (m 2 v1) v0) v3)
def r150:=L (m 64 (a (k 2) z1)) (m 2 (a (s v4 v3) v2))
def r151:=L v4 (k 53)
def r152:=L v2 (k 85)
def r153:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def r154:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v8)
def r155:=L (s v4 v6) (m 2 (k 21))
def r156:=L (a (k 85) z1) v7
def r157:=L (m 2 (a (k 21) z1)) (s v4 v6)
def r158:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def r159:=E v5 (s (a (m 2 v2) v3) v1)
def r160:=L v6 z0
def r161:=L (m 64 (a (k 2) z1)) (m 2 (a (s v7 v1) v5))
def r162:=E v2 (k 64)
def r163:=L (k 2) (s (a (m 3 v0) v6) (m 2 v4))
def r164:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v5)) v3) v0)) (m 15 v0)) (m 42 v4)) (k 31)) (m 15 v3)) (m 20 (s (a (m 3 v0) v6) (m 2 v4)))) (m 2 v8)
def r165:=L (a (k 53) z1) v7
def r166:=L v8 (k 189)
def r167:=G (m 2 (s (m 3 v2) (m 2 v1))) (a (m 3 (s v3 v4)) v0)
def r168:=L v5 z0
def r169:=L (k 2) (s (a (m 3 v0) v5) (m 2 v4))
def r170:=L (s v2 v0) (m 2 (k 21))
def r171:=L v7 (k 85)
def r172:=L (s v1 v0) (m 2 (k 21))
def r173:=L (a (k 85) z1) v5
def r174:=E v1 (s (a (m 2 v2) v3) v4)
def r175:=L (k 2) (s (a (m 3 v6) v5) (m 2 v0))
def r176:=L (s (a (a (s (m 2 v4) v1) z1) v6) v3) (s (a (m 3 v6) v5) (m 2 v0))
def r177:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def r178:=L (k 2) v8
def r179:=L (k 2) v3
def r180:=L v1 z0
def r181:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def r182:=L v3 (k 44)
def r183:=L (m 2 (a (k 21) z1)) (s v3 v2)
def r184:=L v2 (k 44)
def r185:=L v1 (a z1 (s v1 v2))
def r186:=E v3 (s (a (m 2 v4) v1) v5)
def r187:=L (m 64 (a (k 2) z1)) (m 2 (a (s v7 v5) v3))
def r188:=L (k 2) (s (a (m 3 v0) v6) (m 2 v8))
def r189:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v1) v0)) (m 15 v0)) (m 42 v8)) (k 21)) (m 15 v1)) (m 20 (s (a (m 3 v0) v6) (m 2 v8)))) (m 2 v9)
def r190:=L (a (k 44) z1) v5
def r191:=L v9 (k 154)
def r192:=L (s v1 v2) (m 2 z1)
def r193:=L (m 64 (a (k 2) z1)) (m 2 (a (s v6 v4) v1))
def r194:=L (k 2) (s (a (m 3 v0) v5) (m 2 v7))
def r195:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v6) (m 4 v1)) v3) v0)) (m 15 v0)) (m 42 v7)) (k 21)) (m 15 v3)) (m 20 (s (a (m 3 v0) v5) (m 2 v7)))) (m 2 v8)
def r196:=L v8 (k 154)
def r197:=L v3 (k 4)
def r198:=E v2 (s (a (m 2 v1) v3) v4)
def r199:=L (m 5 v2) (a (a (s (a (m 4 v1) (m 4 v4)) (m 2 v0)) (m 5 v5)) (k 2))
def r200:=L (k 2) (s (a (m 3 v0) v6) (m 2 v5))
def r201:=L (s v4 v0) (m 2 (k 22))
def r202:=L (m 2 (a (k 22) z1)) (s v3 v2)
def r203:=L v3 (k 46)
def r204:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v8)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v13)
def r205:=L v13 (k 154)
def r206:=L (a (k 46) z1) v4
def r207:=L (s v8 v9) (m 2 (k 3))
def r208:=L (m 2 (a (k 3) z1)) (s v8 v9)
def r209:=L (m 5 v1) (a (a (s (a (m 4 v2) (m 4 v3)) (m 2 v0)) (m 5 v4)) (k 2))
def r210:=L (m 64 (a (k 2) z1)) (m 2 (a (s v6 v3) v1))
def r211:=L (a (k 44) z1) v3
def r212:=L (k 2) (s (a (m 3 v0) v5) (m 2 v6))
def r213:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v1)) v3) v0)) (m 15 v0)) (m 42 v6)) (k 21)) (m 15 v3)) (m 20 (s (a (m 3 v0) v5) (m 2 v6)))) (m 2 v8)
def r214:=L v8 (k 156)
def r215:=L v4 (k 45)
def r216:=L v7 (k 87)
def r217:=L v3 (k 45)
def r218:=L (a (k 87) z1) v1
def r219:=L (a (k 45) z1) v1
def r220:=L (s v1 v0) (m 2 (k 22))
def r221:=L (k 64) v2
def r222:=L (a v1 v0) v3
def r223:=G (m 2 (s (m 3 v4) (m 2 v2))) (a (m 3 (s v5 v1)) v3)
def r224:=E v6 (s (a (m 2 v2) v5) v4)
def r225:=L (s (a (a (s (m 2 v4) v6) z1) v3) v5) z0
def r226:=L (s v4 v3) (m 2 (k 21))
def r227:=E v2 (s (a (m 2 v3) v0) v4)
def r228:=E v3 (k 64)
def r229:=L (s (a (a (s (m 2 v4) v2) z1) v5) v0) z0
def r230:=L (s v0 v1) (m 2 z1)
def r231:=L (a z0 z1) v5
def r232:=L (m 2 (a (k 21) z1)) (s v4 v5)
def r233:=E v5 (s (a (m 2 v6) v2) v7)
def r234:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v0)) (m 5 v4)) (k 2))
def r235:=L (s (s (a (m 5 (a (a (s (m 8 v8) (m 4 v5)) v2) v0)) (m 35 v0)) (k 25)) (m 21 v4)) v9
def r236:=L v9 (k 386)
def r237:=L (a (k 53) z1) v8
def r238:=L (s (s (a (m 5 (a (a (s (m 8 v8) (m 4 v7)) v2) v0)) (m 35 v0)) (k 25)) (m 21 v4)) v9
def r239:=L v9 (k 413)
def r240:=L (a v3 v1) v0
def r241:=G (m 2 (s (m 3 v4) (m 2 v2))) (a (m 3 (s v5 v3)) v0)
def r242:=L (s (a (a (s (m 2 v4) v6) z1) v0) v5) z0
def r243:=L v6 (k 86)
def r244:=L v4 (k 44)
def r245:=L (a (k 86) z1) v7
def r246:=L (s (a (a (s (m 2 v5) v3) z1) v0) v1) z0
def r247:=L v6 (k 52)
def r248:=L (s (a (m 3 v6) v2) (m 2 v0)) z1
def r249:=L (a (k 52) z1) v3
def r250:=L v7 (k 88)
def r251:=L (a (k 88) z1) v7
def r252:=L (s v4 v6) (m 2 (k 23))
def r253:=L (m 2 (a (k 23) z1)) (s v4 v6)
def r254:=L (s v8 v9) (m 2 (k 4))
def r255:=L (m 2 (a (k 4) z1)) (s v8 v9)
def r256:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def r257:=E v12 (m 3 (k 64))
def r258:=L (m 2 v12) (m 3 v11)
def r259:=L (m 4 (k 64)) v11
def r260:=L (k 64) v0
def r261:=L (a v1 z1) v2
def r262:=E v2 (s (a (m 2 v0) v3) v1)
def r263:=E v3 z1
def r264:=L (k 4) (s (m 2 v4) v2)
def r265:=L (m 2 (a (s v4 v1) v2)) (m 64 z1)
def r266:=E v8 z1
def r267:=L v7 (k 76)
def r268:=L (m 64 (a z1 z1)) (m 2 (a (s v3 v4) v7))
def r269:=E v0 (s (a (m 2 v1) v2) v3)
def r270:=L (k 4) (s (m 2 v4) v0)
def r271:=L (m 2 (a (s v4 v3) v0)) (m 64 (k 2))
def r272:=L (a (k 76) z1) v0
def r273:=E v1 (k 64)
def r274:=L (a v0 z1) v1
def r275:=E v1 (s (a (m 2 v2) v3) v0)
def r276:=L (k 4) (s (m 2 v4) v1)
def r277:=L (m 2 (a (s v4 v0) v1)) (m 64 (k 2))
def r278:=E v2 (m 2 (k 64))
def r279:=E v2 (m 3 (k 64))
def r280:=L (m 4 (k 64)) v2
def r281:=L (a v1 v2) z1
def r282:=L (k 64) v3
def r283:=E v4 (s (a (m 2 v3) v5) v6)
def r284:=L v4 (s (a (m 2 v6) v1) (m 4 v2))
def r285:=E v5 z1
def r286:=L (s v6 v0) (m 2 (k 21))
def r287:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def r288:=E v4 z1
def r289:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def r290:=L (a v0 v1) v2
def r291:=L v3 (s (a (m 2 v4) v0) (m 4 v1))
def r292:=L (s (a (a (s (m 2 v4) v3) z1) v2) v5) z0
def r293:=E v3 (s (a (m 2 v4) v5) v6)
def r294:=L v3 (s (a (m 2 v6) v1) (m 4 v2))
def r295:=E v4 (m 3 (k 64))
def r296:=L (s v6 v0) (m 2 (k 64))
def r297:=L (m 2 (a (k 64) z1)) (s v4 v6)
@[reducible] def c0:List FQ.C:=[p [r92,r105] [1,1],p [r105,r92] [1,1]]
@[reducible] def c1:List FQ.C:=[p [r91,r92,r93] [1,1,1],p [r27,r219,r220] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [r3,r180,r181,r16] [2,1,1,3]]
@[reducible] def c3:List FQ.C:=[p [r27,r28,r29,r30,r31] [2,1,1,3,2],p [r3,r180,r181,r182,r183] [2,1,1,3,3],p [r3,r180,r181,r202,r203] [2,1,1,3,3]]
@[reducible] def c4:List FQ.C:=[p [r36,r37,r38,r39,r40] [2,2,2,(-2),1],p [r36,r37,r46,r39,r40] [2,2,2,(-2),1],p [r36,r37,r49,r39,r40] [2,2,2,(-2),1],p [r3,r148,r149,r150,r151,r152] [2,4,(-2),1,2,4],p [r260,r261,r262,r263,r264,r265] [2,5,(-1),(-1),2,2],p [r269,r21,r270,r271,r272,r273] [2,2,1,1,5,4],p [r274,r275,r263,r276,r277,r278] [5,(-1),(-1),2,2,(-2)],p [r274,r275,r263,r276,r277,r279] [5,(-1),(-1),2,2,(-2)],p [r274,r275,r263,r276,r277,r280] [5,(-1),(-1),2,2,2]]
@[reducible] def c5:List FQ.C:=[p [r27,r148,r167,r168,r169,r170,r19] [19,8,2,3,3,12,6],p [r27,r148,r167,r168,r169,r179,r170] [19,8,2,3,3,6,12],p [r27,r148,r167,r168,r169,r184,r42] [7,8,2,3,3,12,6],p [r27,r209,r168,r162,r169,r217,r218] [11,2,5,8,5,8,10],p [r91,r227,r228,r229,r230,r231,r232] [2,1,2,1,2,4,3],p [r3,r185,r186,r121,r246,r192,r190] [1,2,1,2,1,2,3],p [r27,r32,r287,r288,r285,r289] [2,1,1,(-3),1,1],p [r290,r291,r39,r285,r292] [1,1,(-5),1,1]]
@[reducible] def c6:List FQ.C:=[p [r27,r32,r69,r56,r70,r71,r72,r73] [2,7,3,1,1,1,2,3],p [r3,r85,r130,r57,r131,r132,r133,r134] [3,2,3,4,1,1,3,6],p [r3,r85,r117,r139,r140,r121,r141,r142] [10,4,6,2,5,8,2,10],p [r27,r158,r159,r160,r162,r163,r172,r173] [13,2,6,3,4,3,6,6],p [r3,r174,r168,r162,r175,r176,r24,r157] [8,3,4,6,1,3,6,9],p [r27,r148,r198,r199,r160,r200,r50,r201] [29,12,(-10),2,5,5,10,18],p [r27,r209,r168,r210,r162,r169,r211,r142] [11,2,5,5,8,5,2,10],p [r27,r148,r198,r199,r160,r200,r215,r50] [11,12,(-10),2,5,5,18,10],p [r3,r85,r221,r222,r223,r224,r225,r226] [6,4,2,2,2,3,3,3],p [r3,r32,r221,r240,r241,r242,r243] [1,3,4,3,1,3,3],p [r3,r85,r117,r139,r140,r121,r190,r247] [10,6,4,2,5,8,2,10],p [r27,r281,r282,r283,r284,r21,r285,r286] [3,1,2,(-1),1,(-5),(-1),3],p [r27,r281,r293,r294,r21,r285,r295,r296] [3,1,(-1),1,(-5),(-1),(-2),3]]
@[reducible] def c7:List FQ.C:=[p [r3,r85,r55,r56,r86,r87,r88,r71,r89] [14,6,1,2,2,5,(-1),2,(-2)],p [r3,r85,r55,r56,r86,r87,r88,r71,r90] [14,6,1,2,2,5,(-1),2,2],p [r3,r117,r118,r119,r120,r121,r122,r16] [6,6,2,6,3,4,6,4],p [r27,r158,r159,r160,r161,r162,r163,r122] [7,2,6,3,3,4,3,6]]
@[reducible] def c8:List FQ.C:=[p [r27,r32,r55,r56,r57,r58,r59,r60,r61,r62] [4,4,2,2,6,1,(-3),1,5,4],p [r3,r32,r94,r95,r96,r97,r98,r99,r100,r101] [7,1,1,6,3,(-3),1,3,3,8],p [r27,r158,r159,r160,r162,r163,r164,r165,r166,r17] [164,10,60,78,80,18,3,120,6,60],p [r27,r174,r168,r193,r162,r194,r195,r138,r196,r197] [43,60,21,20,120,1,1,100,2,70],p [r27,r174,r168,r162,r212,r213,r138,r165,r214,r197] [43,20,21,40,1,1,20,40,2,30]]
@[reducible] def c9:List FQ.C:=[p [r27,r185,r186,r160,r187,r121,r188,r189,r190,r191,r192] [43,70,60,21,20,120,1,1,100,2,70],p [r3,r32,r106,r107,r233,r234,r111,r235,r114,r236,r237] [111,289,35,289,80,20,240,9,35,9,360],p [r3,r32,r106,r107,r108,r109,r111,r238,r114,r237,r239] [37,93,15,93,10,60,80,3,15,120,3]]
@[reducible] def c10:List FQ.C:=[p [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11] [2,29356922,53970003,78255482,28735480,54511082,99616576,18517704,9252852,26575790,55706977,205735],p [r3,r32,r106,r107,r108,r109,r110,r111,r112,r113,r114,r115,r116] [59,6,15,6,50,180,60,160,3,15,15,3,3]]
@[reducible] def c11:List FQ.C:=[p [r12,r1,r3,r13,r5,r6,r7,r14,r8,r15,r11,r16,r17] [1,14678461,10605619,13501253,41623281,37386880,9258852,14154382,4626426,6000,13588616,24811807,28735480],p [r12,r1,r18,r3,r4,r5,r6,r7,r8,r15,r11,r16,r19] [1,14678461,14154382,52415636,27655635,13967646,23232498,9258852,4626426,6000,41244251,135434347,26575790],p [r12,r1,r18,r3,r4,r20,r6,r8,r15,r21,r22,r23,r24] [1,14678461,14154382,121595179,41623281,9258852,4714794,4626426,6000,191304931,41244251,55211897,55912712],p [r12,r1,r18,r3,r4,r20,r6,r8,r15,r21,r22,r25,r26] [1,14678461,14154382,121595179,41623281,9258852,4714794,4626426,6000,191304931,41244251,55211897,54511082],p [r12,r1,r3,r32,r5,r20,r6,r8,r15,r33,r34,r21,r35] [1,14678461,24672638,13588616,55211897,9258852,4714794,4626426,6000,27089869,55912712,(-56632526),41244251],p [r12,r1,r18,r3,r4,r6,r7,r41,r8,r15,r42,r43,r44] [2,29356922,56244056,243190358,83246562,429074858,18517704,382609862,9252852,12000,219445958,27935292,55211897],p [r12,r1,r18,r3,r4,r6,r7,r41,r8,r15,r11,r43,r45] [1,14678461,28122028,11872200,41623281,214537429,9258852,191304931,4626426,6000,109722979,13967646,27255541],p [r12,r1,r18,r3,r4,r5,r6,r7,r8,r15,r11,r42,r16] [1,14678461,14154382,52415636,27655635,13967646,23232498,9258852,4626426,6000,41244251,26575790,135434347],p [r12,r1,r18,r3,r4,r20,r6,r8,r15,r42,r21,r23,r44] [2,29356922,28308764,243190358,83246562,18517704,9429588,9252852,12000,135640082,382609862,27935292,41244251],p [r12,r1,r18,r3,r4,r6,r7,r41,r8,r15,r47,r48,r44] [2,29356922,56244056,243190358,83246562,429074858,18517704,382609862,9252852,12000,219445958,27935292,55211897],p [r12,r1,r18,r3,r4,r6,r7,r41,r8,r15,r11,r48,r45] [1,14678461,28122028,11872200,41623281,214537429,9258852,191304931,4626426,6000,109722979,13967646,27255541],p [r12,r1,r18,r3,r4,r5,r6,r7,r8,r15,r11,r47,r16] [1,14678461,14154382,52415636,27655635,13967646,23232498,9258852,4626426,6000,41244251,26575790,135434347],p [r12,r1,r18,r3,r4,r20,r6,r8,r15,r47,r21,r23,r44] [2,29356922,28308764,243190358,83246562,18517704,9429588,9252852,12000,135640082,382609862,27935292,41244251],p [r12,r1,r18,r3,r4,r6,r7,r41,r8,r15,r50,r51,r44] [2,29356922,56244056,243190358,83246562,429074858,18517704,382609862,9252852,12000,219445958,27935292,55211897],p [r12,r1,r18,r3,r4,r6,r7,r41,r8,r15,r11,r51,r45] [1,14678461,28122028,11872200,41623281,214537429,9258852,191304931,4626426,6000,109722979,13967646,27255541],p [r12,r1,r3,r32,r5,r6,r7,r8,r15,r33,r11,r52,r53] [5,73392305,179995716,11310554,219426959,116162490,46294260,23132130,30000,78816819,56632526,149588729,166298508],p [r12,r1,r18,r3,r4,r5,r6,r7,r41,r8,r15,r11,r54] [1,14678461,14154382,52415636,27655635,13967646,158666845,9258852,135434347,4626426,6000,41244251,26575790],p [r12,r63,r32,r6,r7,r8,r64,r15,r33,r65,r66,r16,r67,r68] [1,13988710,12887801,23232498,9258852,4626426,14678461,97172963,13101159,27255541,(-41244251),69181608,67297455,69200607],p [r12,r2,r3,r4,r5,r6,r74,r64,r15,r66,r16,r75,r76,r77] [3,48489025,154592431,19773290,105096553,14144382,13879278,44035383,16294827,13879278,153528581,23329930,90952171,27776556],p [r12,r1,r2,r55,r32,r5,r6,r7,r8,r15,r33,r76,r78] [1,14678461,24672638,31959888,13588616,55211897,23232498,9258852,4626426,6000,2417231,41244251,55912712],p [r12,r1,r3,r4,r6,r7,r8,r66,r16,r75,r76,r79,r80,r81] [2,29356922,243190358,83246562,46464996,18517704,9252852,28122028,382609862,41150883,28308764,28122028,56232056,191323930],p [r12,r55,r63,r32,r5,r6,r7,r8,r65,r82,r66,r75,r83,r84] [1,7447173,3705808,22219127,35533644,23232498,9258852,4626426,14154382,21480909,(-17860190),22432485,(-50404841),(-14678461)],p [r12,r18,r3,r4,r5,r20,r6,r64,r15,r16,r75,r102,r103] [3,42463146,145339579,15146864,109722979,27776556,14144382,44035383,44053383,135022877,27956356,13879278,67820041],p [r12,r18,r3,r55,r32,r5,r20,r6,r74,r64,r15,r66,r75,r104] [1,196058724,58121907,100410758,54043684,95666965,9258852,4714794,4626426,14678461,187335951,(-86325745),68411424,90952171],p [r12,r1,r4,r74,r123,r66,r16,r124,r80,r77,r125,r126,r127,r128] [6,88070766,249739686,41902938,243190358,771474012,1147829586,220101315,570150592,69697494,14144382,14144382,113136138,158264066],p [r12,r1,r2,r3,r4,r74,r123,r66,r16,r80,r77,r125,r126,r129] [3,44035383,5764928,220101315,124869843,20951469,48228074,165635691,573914793,138341086,34848747,7072191,7072191,163533246],p [r12,r1,r3,r4,r135,r16,r124,r80,r77,r125,r136,r137,r138] [5,73392305,59361000,208116405,109722979,956524655,136277705,438861916,58081245,11786985,23132130,148674048,188558797],p [r12,r1,r2,r3,r4,r74,r66,r135,r16,r80,r77,r125,r143,r129] [5,73392305,57410533,355048540,208116405,23132130,23132130,50585471,956524655,248576144,58081245,11786985,27011501,272555410],p [r12,r1,r4,r6,r74,r33,r123,r66,r16,r124,r80,r146,r126,r127] [4,58713844,166493124,92929992,27935292,158264066,214881594,672580074,606955658,225866243,485609772,37035408,9429588,233688158],p [r12,r1,r2,r3,r4,r6,r74,r123,r66,r16,r80,r146,r126,r129] [3,44035383,5764928,220101315,124869843,69697494,20951469,48228074,165635691,573914793,138341086,27776556,7072191,163533246],p [r12,r1,r4,r6,r147,r33,r123,r135,r16,r124,r80,r146,r136,r137] [40,587138440,1664931240,929299920,743759391,268871391,247919797,877783832,7383325849,1090221640,2519216140,370354080,928816431,1168440790],p [r12,r1,r2,r3,r4,r6,r74,r66,r135,r16,r124,r80,r146,r143] [5,73392305,220943779,82493130,208116405,116162490,23132130,23132130,105096553,956524655,136277705,466620472,46294260,81522583]]
@[reducible] def c12:List FQ.C:=[p [r12,r1,r4,r20,r6,r8,r66,r16,r124,r80,r153,r154,r155,r156] [4,58713844,166493124,37035408,18859176,18505704,527987439,522029366,109022164,1055950878,284797081,243190358,144966107,617082962],p [r12,r1,r63,r4,r20,r6,r8,r15,r123,r66,r16,r154,r155,r129] [7,102749227,464682974,291362967,64811964,33003558,32384982,121250048,43008353,25412682,978063920,361070597,666068873,381577574],p [r12,r1,r3,r4,r20,r6,r74,r66,r16,r124,r80,r153,r154,r157] [6,88070766,654094370,249739686,55553112,28288764,27758556,343048215,1110091234,163533246,686060430,277551307,37738352,287000895],p [r12,r1,r18,r3,r63,r4,r20,r6,r8,r15,r66,r16,r129,r171] [1,14678461,14154382,121595179,41244251,41623281,9258852,4714794,4626426,82494502,(-41244251),191304931,54511082,96456148],p [r12,r1,r3,r4,r20,r6,r74,r66,r16,r124,r80,r177,r178,r154] [9,132106149,598473695,374609529,83329668,42433146,41637834,371071875,1473802921,245299869,742089750,368493478,287000895,616434936],p [r12,r1,r3,r4,r20,r6,r147,r66,r135,r16,r124,r80,r177,r208] [27,396318447,768029525,1123828587,249989004,127299438,119654247,(-119654247),616434936,5448800323,735899607,2226269250,283567186,244567749],p [r12,r1,r18,r3,r4,r20,r6,r74,r66,r16,r124,r80,r138,r126] [1,14678461,14154382,121595179,41623281,9258852,4714794,109722979,109722979,191304931,27255541,219439958,205478312,105096553],p [r12,r1,r18,r3,r4,r20,r6,r15,r16,r138,r136,r129,r216] [1,14678461,14154382,121595179,41623281,9258852,4714794,6000,191304931,41244251,4626426,54511082,55211897],p [r12,r1,r3,r4,r20,r6,r74,r66,r135,r16,r124,r80,r128,r143] [5,73392305,82493130,208116405,46294260,23573970,23132130,23132130,105096553,956524655,136277705,466620472,220943779,81522583],p [r12,r1,r4,r20,r6,r74,r33,r123,r66,r16,r80,r129,r244,r245] [2,29356922,83246562,18517704,9429588,9252852,79132033,107440797,331575243,303477829,233375298,109022164,230581037,221151449],p [r12,r1,r4,r20,r6,r74,r66,r135,r16,r80,r248,r137,r138,r249] [5,73392305,208116405,46294260,23573970,23132130,23132130,50585471,779000385,248576144,177524270,562971842,589983343,272555410],p [r12,r1,r2,r3,r4,r20,r6,r74,r66,r16,r80,r143,r129,r250] [1,14678461,31716295,121595179,41623281,9258852,4714794,4626426,4626426,191304931,9246852,45870677,54511082,50585471],p [r12,r1,r4,r20,r6,r74,r66,r135,r16,r80,r248,r129,r251,r252] [19,278890759,790842339,175918188,89581086,87902094,87902094,428218127,3550184806,1888562696,84608883,1035710558,1179966686,841329645],p [r12,r1,r2,r3,r4,r20,r6,r74,r66,r16,r124,r80,r253,r254] [1,14678461,191323930,121595179,41623281,9258852,4714794,109722979,109722979,191304931,27255541,219439958,205478312,105096553],p [r12,r1,r2,r3,r4,r20,r6,r135,r16,r124,r80,r129,r255] [2,29356922,27561820,103513898,83246562,18517704,9429588,27935292,382609862,14626333,111729168,79769498,9252852],p [r12,r3,r4,r5,r6,r7,r8,r123,r65,r66,r256,r16,r83,r84] [2,68990587,19470585,45246187,46464996,18517704,9252852,19043869,9264895,47866712,8046000,132381534,(-9810974),(-29356922)],p [r12,r3,r4,r5,r6,r7,r8,r123,r65,r66,r256,r16,r257,r258] [6,206971761,58411755,135738561,139394988,55553112,27758556,57131607,27794685,143600136,24138000,397144602,(-76000),29356922],p [r12,r3,r4,r5,r6,r7,r8,r64,r123,r65,r66,r256,r16,r259] [2,68990587,19470585,45246187,46464996,18517704,9252852,19545948,19043869,9264895,47866712,8046000,132381534,9810974],p [r12,r18,r3,r4,r20,r6,r8,r64,r15,r66,r21,r266,r267,r268] [1,14154382,121595179,41623281,9258852,4714794,4626426,14678461,206195127,(-95755333),191304931,(-95755333),205478312,27255541],p [r12,r1,r3,r4,r20,r6,r8,r33,r66,r21,r266,r124,r80,r157] [1,14678461,312919109,41623281,9258852,4714794,4626426,191323930,109722979,(-18999),109722979,27255541,219439958,205478312],p [r12,r18,r3,r4,r5,r20,r6,r8,r66,r256,r21,r266,r83,r84] [1,14154382,44017228,14367740,27255541,9258852,4714794,4626426,4889487,23066869,(-9984709),4889487,(-4905487),(-14678461)],p [r12,r3,r4,r5,r20,r6,r8,r33,r66,r21,r266,r257,r258,r297] [3,366390966,43103220,81766623,27776556,14144382,13879278,165138675,83869068,81709626,83869068,138363214,14678461,207601821],p [r12,r18,r3,r4,r5,r20,r6,r8,r64,r66,r256,r21,r266,r259] [1,14154382,44017228,14367740,27255541,9258852,4714794,4626426,9772974,4889487,23066869,(-9984709),4889487,4905487]]
@[reducible] def c13:List FQ.C:=[p [r12,r1,r4,r6,r74,r33,r123,r66,r16,r124,r80,r144,r126,r145,r127] [2,29356922,83246562,55723848,37114776,224958952,230120586,750623664,157650910,273805675,580752984,4629426,27861924,4629426,253412146],p [r12,r1,r2,r3,r4,r6,r74,r123,r66,r16,r80,r144,r126,r145,r129] [3,44035383,63632753,483978597,124869843,83585772,55672164,71375204,304518471,573914793,323518126,6944139,41792886,6944139,441298806],p [r12,r1,r18,r4,r20,r6,r74,r66,r16,r124,r80,r204,r205,r206,r207] [2,29356922,4892115924,83246562,18517704,9429588,8731108488,7515156698,2814513442,2486414662,15030301396,121595179,243190358,12570474524,8721855636]]
end _FC703
private theorem _k0:FQ.allOk 1 _FC703.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FC703.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _FC703.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _FC703.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _FC703.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _FC703.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _FC703.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _FC703.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _FC703.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 10 _FC703.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 12 _FC703.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 13 _FC703.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 13 _FC703.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 14 _FC703.c13=true:=by decide +kernel
private theorem _P{a b:Int}(h:b<a→False):a≤b:=Int.not_lt.mp h
end _FQCerts

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem SpanE64new69:EvenRules53 64 ⟨163218460,121595179,-191304931,54511082,41244251,-14156382,-55211897,4626426,14678461,2000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  exact _P fun z=>FQ.f12 _k10 0 z h.q.hc h.q.he.1 h.q.hi h.bi h.so un ut yn ezr erz hz.hw
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>FQ.f13 _k11 0 z h.q.hc h.q.hi h.q.hr h.so un ut ue yn hg hw d1x0 d2x0
    ·exact _P fun z=>FQ.f13 _k11 1 z h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d1x0 d2x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact _P fun z=>FQ.f13 _k11 2 z h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn hg d1x0 d1x2 d1x3 d4x0
      ·exact _P fun z=>FQ.f13 _k11 3 z h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn hg d1x0 d1x2 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f4 _k3 0 h.q.he.2 d1x3 d2x0 d3x0 d4x0)
      ·exact _P fun z=>FQ.f13 _k11 4 z h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 un yn hg ie d0x0 d1x0 d4x0
    ·exact False.elim (FQ.f5 _k4 0 h.q.hv.2 hw d0x0 d1x0 d2x0)
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact _P fun z=>FQ.f13 _k11 5 z h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact _P fun z=>FQ.f13 _k11 6 z h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact _P fun z=>FQ.f13 _k11 7 z h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact _P fun z=>FQ.f13 _k11 8 z h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn hg d0x0 d3x0 d3x3 d4x0
      ·exact False.elim (FQ.f5 _k4 1 h.q.hv.2 hw d2x0 d3x0 d4x0)
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact _P fun z=>FQ.f13 _k11 9 z h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d2x0 d3x0 d4x0
      ·exact _P fun z=>FQ.f13 _k11 10 z h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact _P fun z=>FQ.f13 _k11 11 z h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d2x0 d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact _P fun z=>FQ.f13 _k11 12 z h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn hg d2x0 d5x0 d5x3 d6x0
        ·exact False.elim (FQ.f5 _k4 2 h.q.hv.2 hw d4x0 d5x0 d6x0)
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact _P fun z=>FQ.f13 _k11 13 z h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d4x0 d5x0 d6x0
        ·exact _P fun z=>FQ.f13 _k11 14 z h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d5x0 d6x0
       ·rcases step53 k (5) with d6x0|d6x0
        ·exact _P fun z=>FQ.f13 _k11 15 z h.q.hc h.q.hi h.b0 h.so un ut yn hg ie hw d5x0 d6x0
        ·exact _P fun z=>FQ.f13 _k11 16 z h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv yn hg hw d6x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·exact False.elim (FQ.f9 _k8 0 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq d1x0 d2x0 d3x0)
     ·rcases step53 w (77) with d4x0|d4x0
      ·exact _P fun z=>FQ.f13 _k11 17 z h.q.ha h.b0 un ut yn cm hg ie la high.eq d0x0 d3x0 d4x0
      ·exact False.elim (FQ.f7 _k6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so d1x0 d2x0 d4x0)
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact _P fun z=>FQ.f13 _k11 18 z h.q.he.1 h.q.hi h.bi h.so un ay cm hg high.eq d0x0 d1x0 d2x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases step53 k (38) with d5x0|d5x0
       ·exact _P fun z=>FQ.f13 _k11 19 z h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so un ut yn hg ie d2x0 d5x0
       ·exact _P fun z=>FQ.f13 _k11 20 z h.q.hc h.q.hi h.bi un ut yn high.eq d0x0 d1x0 d2x0 d3x0 d4x0 d5x0
      ·exact _P fun z=>FQ.f13 _k11 21 z h.q.hv.1 h.q.ha h.b0 h.so un ut yn la hw high.eq d1x0 d4x0 d4x1
      ·exact False.elim (FQ.f8 _k7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d4x0)
      ·exact False.elim (FQ.f8 _k7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d4x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f2 _k1 0 ay d3x1 d4x0)
      ·rcases step53 r (52) with d5x0|d5x0
       ·exact False.elim (FQ.f9 _k8 1 h.q.hv.1 h.b0 h.so hg ie high.eq d1x0 d2x0 d3x1 d5x0)
       ·exact _P fun z=>FQ.f13 _k11 22 z h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un cm hg d0x0 d1x0 d4x0 d5x0
     ·exact _P fun z=>FQ.f13 _k11 23 z h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay cm hg high.eq d1x0 d3x2
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 p (385) with d6x0|d6x0
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·exact False.elim (FQ.f1 _k0 0 d3x0 d7x0)
         ·exact False.elim (FQ.f12 _k10 1 h.q.he.1 h.q.hv.1 ay ie lm high.eq d1x0 d2x0 d3x0 d4x0 d5x0 d6x0 d7x1)
        ·rcases step53 k (53) with d7x0|d7x0
         ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
          ·exact False.elim (FQ.f1 _k0 0 d3x0 d8x0)
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact False.elim (FQ.f8 _k7 2 h.q.hv.1 ie lm high.eq d1x0 d2x0 d7x0 d9x0)
           ·exact _P fun z=>FQ.f13 _k11 24 z h.q.hc h.bi ay lm high.eq d0x0 d1x0 d2x0 d3x0 d4x0 d5x0 d7x0 d9x0
         ·exact _P fun z=>FQ.f13 _k11 25 z h.q.hc h.q.he.1 h.q.hi h.bi ay lm high.eq d0x0 d2x0 d3x0 d4x0 d5x0 d7x0
       ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·exact False.elim (FQ.f1 _k0 0 d3x0 d7x0)
         ·rcases step53 r (44) with d8x0|d8x0
          ·exact False.elim (FQ.f7 _k6 1 h.q.hv.1 h.q.hv.2 ya hg ie lm d5x0 d8x0)
          ·exact _P fun z=>FQ.f13 _k11 26 z h.q.hc h.q.hi h.bi high.w5 d0x0 d1x0 d2x0 d3x0 d4x0 d5x0 d6x0 d8x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact False.elim (FQ.f7 _k6 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d6x0 d7x0)
         ·exact _P fun z=>FQ.f13 _k11 27 z h.q.hc h.q.he.1 h.q.hi h.bi ay high.eq high.w5 d0x0 d2x0 d3x0 d4x0 d6x0 d7x0
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact False.elim (FQ.f1 _k0 0 d3x0 d5x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases step53 p (367) with d7x0|d7x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact _P fun z=>FQ.f14 _k13 0 z h.q.hc h.bi un ay ie lm high.eq d0x0 d1x0 d2x0 d5x1 d6x0 d7x0 d8x0
          ·exact _P fun z=>FQ.f14 _k13 1 z h.q.hc h.q.he.1 h.q.hi h.bi un ay lm high.eq d0x0 d2x0 d5x1 d6x0 d7x0 d8x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact _P fun z=>FQ.f13 _k11 28 z h.q.hc h.bi un ay ie lm high.eq d0x0 d1x0 d2x0 d4x0 d6x0 d8x0
          ·exact _P fun z=>FQ.f13 _k11 29 z h.q.hc h.q.he.1 h.q.hi h.bi un ay lm high.eq d0x0 d2x0 d4x0 d6x0 d8x0
        ·rcases splitGap53 h.q.hp (by decide) (22) with d7x0|d7x0
         ·exact _P fun z=>FQ.f13 _k11 30 z h.q.hc h.bi un ya ie lm high.w5 d0x0 d1x0 d2x0 d4x0 d6x0 d7x0
         ·exact _P fun z=>FQ.f13 _k11 31 z h.q.hc h.q.he.1 h.q.hi h.bi un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d7x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·rcases step53 k (53) with d5x0|d5x0
       ·rcases step53 w (85) with d6x0|d6x0
        ·exact False.elim (FQ.f5 _k4 3 h.q.ha hg high.eq d1x0 d5x0 d6x0)
        ·exact _P fun z=>FQ.f13 _k12 0 z h.q.hc h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d4x0 d6x0
       ·exact _P fun z=>FQ.f13 _k12 1 z h.q.hc h.q.ha h.bi h.pay.pole.1 un yn hg lm high.eq d0x0 d3x2 d4x0 d5x0
      ·exact _P fun z=>FQ.f13 _k12 2 z h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d4x0
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact False.elim (FQ.f1 _k0 1 d3x0 d4x0)
      ·rcases step53 k (53) with d5x0|d5x0
       ·exact False.elim (FQ.f8 _k7 3 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d3x1 d5x0)
       ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
        ·rcases step53 p (189) with d7x0|d7x0
         ·rcases step53 a (0) with d8x0|d8x0
          ·exact False.elim (FQ.f9 _k8 2 h.q.he.2 lm high.eq d0x0 d2x0 d3x1 d3x3 d5x0 d7x0 d8x0)
          ·exact False.elim (FQ.f6 _k5 0 h.q.he.2 hg lm d0x0 d3x1 d6x0 d8x0)
         ·rcases step53 w (85) with d8x0|d8x0
          ·exact _P fun z=>FQ.f13 _k12 3 z h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.pay.pole.1 un yn hg high.eq d0x0 d5x0 d8x0
          ·exact False.elim (FQ.f7 _k6 3 h.q.he.2 lm high.eq d0x0 d2x0 d3x1 d6x0 d8x0)
        ·exact False.elim (FQ.f7 _k6 4 h.q.hi high.eq d0x0 d2x0 d3x1 d3x2 d4x0 d6x0)
      ·exact _P fun z=>FQ.f13 _k12 4 z h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases step53 a (2) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·exact False.elim (FQ.f2 _k1 0 ay d4x1 d7x0)
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·exact False.elim (FQ.f6 _k5 1 h.q.he.2 hg lm d0x0 d3x1 d4x1 d8x0)
          ·exact False.elim (FQ.f4 _k3 1 h.q.hi d0x0 d3x1 d5x0 d8x0)
        ·exact False.elim (FQ.f6 _k5 2 h.q.he.2 hg lm d0x0 d3x1 d5x0 d6x0)
       ·rcases step53 p (154) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact False.elim (FQ.f10 _k9 0 h.q.he.2 ay high.eq d0x0 d1x0 d2x0 d3x1 d4x3 d5x0 d6x0 d7x0)
         ·rcases step53 a (4) with d8x0|d8x0
          ·exact False.elim (FQ.f9 _k8 3 h.q.he.2 high.eq d0x0 d1x0 d2x0 d3x1 d4x3 d5x0 d6x0 d8x0)
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·exact False.elim (FQ.f7 _k6 5 h.q.he.2 hg high.eq high.w5 d0x0 d3x1 d8x0 d9x0)
           ·rcases step53 r (46) with d10x0|d10x0
            ·exact False.elim (FQ.f4 _k3 2 h.q.hi d0x0 d3x1 d9x0 d10x0)
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d11x0|d11x0
             ·exact _P fun z=>FQ.f14 _k13 2 z h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d4x3 d6x0 d10x0 d11x0
             ·exact _P fun z=>FQ.f13 _k12 5 z h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d11x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact _P fun z=>FQ.f13 _k12 6 z h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact False.elim (FQ.f3 _k2 0 h.q.hi d0x0 d3x1 d8x0)
          ·rcases step53 k (53) with d9x0|d9x0
           ·exact False.elim (FQ.f7 _k6 6 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d5x0 d9x0)
           ·rcases step53 r (45) with d10x0|d10x0
            ·rcases step53 p (156) with d11x0|d11x0
             ·rcases step53 a (4) with d12x0|d12x0
              ·exact False.elim (FQ.f9 _k8 4 h.q.he.2 high.eq d0x0 d2x0 d3x1 d4x3 d5x0 d9x0 d11x0 d12x0)
              ·exact False.elim (FQ.f7 _k6 7 h.q.he.2 hg high.eq high.w5 d0x0 d3x1 d10x0 d12x0)
             ·rcases step53 w (87) with d12x0|d12x0
              ·exact _P fun z=>FQ.f13 _k12 7 z h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d5x0 d7x0 d9x0 d12x0
              ·exact False.elim (FQ.f6 _k5 3 h.q.he.2 high.w5 d0x0 d2x0 d3x1 d10x0 d12x0)
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·exact False.elim (FQ.f2 _k1 1 h.q.he.2 d10x0 d11x0)
             ·exact _P fun z=>FQ.f13 _k12 8 z h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d8x0 d11x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 p (386) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact False.elim (FQ.f8 _k7 2 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d7x0)
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·exact False.elim (FQ.f7 _k6 8 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d8x0)
          ·exact False.elim (FQ.f6 _k5 4 ay high.eq d2x0 d3x1 d4x0 d7x0 d8x0)
        ·exact False.elim (FQ.f10 _k9 1 h.q.he.1 h.q.hv.1 ay ie high.eq high.w5 d2x0 d3x3 d4x0 d5x0 d6x0)
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact False.elim (FQ.f8 _k7 2 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d7x0)
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·exact False.elim (FQ.f7 _k6 8 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d8x0)
          ·exact False.elim (FQ.f6 _k5 4 ay high.eq d2x0 d3x1 d4x0 d7x0 d8x0)
        ·rcases step53 p (413) with d7x0|d7x0
         ·exact False.elim (FQ.f10 _k9 2 h.q.he.1 h.q.hv.1 ay ie lm high.eq d2x0 d3x3 d4x0 d6x0 d7x0)
         ·rcases step53 r (44) with d8x0|d8x0
          ·rcases step53 w (86) with d9x0|d9x0
           ·exact False.elim (FQ.f7 _k6 9 h.q.he.1 h.q.hv.1 hg ie lm d3x1 d9x0)
           ·exact _P fun z=>FQ.f13 _k12 9 z h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d2x0 d6x0 d8x0 d9x0
          ·exact False.elim (FQ.f6 _k5 5 h.q.he.1 ay high.eq d2x0 d3x1 d4x0 d8x0)
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·rcases step53 r (44) with d6x0|d6x0
        ·exact False.elim (FQ.f7 _k6 1 h.q.hv.1 h.q.hv.2 ya hg ie lm d4x0 d6x0)
        ·rcases step53 k (52) with d7x0|d7x0
         ·exact False.elim (FQ.f7 _k6 10 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d6x0 d7x0)
         ·exact _P fun z=>FQ.f13 _k12 10 z h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d2x0 d3x2 d5x0 d6x0 d7x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·exact False.elim (FQ.f7 _k6 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d5x0 d6x0)
        ·rcases step53 w (88) with d7x0|d7x0
         ·exact _P fun z=>FQ.f13 _k12 11 z h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d2x0 d5x0 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (23) with d8x0|d8x0
          ·exact _P fun z=>FQ.f13 _k12 12 z h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d2x0 d3x2 d6x0 d7x0 d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d9x0|d9x0
           ·exact _P fun z=>FQ.f13 _k12 13 z h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d8x0 d9x0
           ·exact _P fun z=>FQ.f13 _k12 14 z h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d6x0 d9x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 p (386) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact False.elim (FQ.f8 _k7 2 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d7x0)
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·exact False.elim (FQ.f7 _k6 8 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d8x0)
          ·exact False.elim (FQ.f6 _k5 4 ay high.eq d2x0 d3x1 d4x0 d7x0 d8x0)
        ·exact False.elim (FQ.f10 _k9 1 h.q.he.1 h.q.hv.1 ay ie high.eq high.w5 d2x0 d3x3 d4x0 d5x0 d6x0)
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact False.elim (FQ.f8 _k7 2 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d7x0)
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·exact False.elim (FQ.f7 _k6 8 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d8x0)
          ·exact False.elim (FQ.f6 _k5 4 ay high.eq d2x0 d3x1 d4x0 d7x0 d8x0)
        ·rcases step53 p (413) with d7x0|d7x0
         ·exact False.elim (FQ.f10 _k9 2 h.q.he.1 h.q.hv.1 ay ie lm high.eq d2x0 d3x3 d4x0 d6x0 d7x0)
         ·rcases step53 r (44) with d8x0|d8x0
          ·rcases step53 w (86) with d9x0|d9x0
           ·exact False.elim (FQ.f7 _k6 9 h.q.he.1 h.q.hv.1 hg ie lm d3x1 d9x0)
           ·exact _P fun z=>FQ.f13 _k12 9 z h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d2x0 d6x0 d8x0 d9x0
          ·exact False.elim (FQ.f6 _k5 5 h.q.he.1 ay high.eq d2x0 d3x1 d4x0 d8x0)
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·rcases step53 r (44) with d6x0|d6x0
        ·exact False.elim (FQ.f7 _k6 1 h.q.hv.1 h.q.hv.2 ya hg ie lm d4x0 d6x0)
        ·rcases step53 k (52) with d7x0|d7x0
         ·exact False.elim (FQ.f7 _k6 10 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d6x0 d7x0)
         ·exact _P fun z=>FQ.f13 _k12 10 z h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d2x0 d3x2 d5x0 d6x0 d7x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·exact False.elim (FQ.f7 _k6 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d5x0 d6x0)
        ·rcases step53 w (88) with d7x0|d7x0
         ·exact _P fun z=>FQ.f13 _k12 11 z h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d2x0 d5x0 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (23) with d8x0|d8x0
          ·exact _P fun z=>FQ.f13 _k12 12 z h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d2x0 d3x2 d6x0 d7x0 d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d9x0|d9x0
           ·exact _P fun z=>FQ.f13 _k12 13 z h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d8x0 d9x0
           ·exact _P fun z=>FQ.f13 _k12 14 z h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d6x0 d9x0
    ·exact _P fun z=>FQ.f13 _k12 15 z h.q.hi h.bi h.so un ut yn lm la high.eq high.w2 d0x0 d2x0 d2x1
    ·exact _P fun z=>FQ.f13 _k12 16 z h.q.hi h.bi h.so un ut yn lm la high.eq high.w2 d0x0 d2x0 d2x1
    ·exact _P fun z=>FQ.f13 _k12 17 z h.q.hi h.bi h.so un ut yn cm lm la high.eq high.w2 d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 w (76) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (1) with d3x0|d3x0
     ·exact False.elim (FQ.f5 _k4 4 hg hw high.eq d0x1 d0x3 d3x0)
     ·exact _P fun z=>FQ.f13 _k12 18 z h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn cm hg high.eq d0x0 d0x1 d2x0 d3x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact False.elim (FQ.f5 _k4 5 high.eq d0x1 d0x3 d1x0 d2x0 d3x0)
     ·exact False.elim (FQ.f5 _k4 6 hw high.eq d0x1 d0x3 d1x0 d3x0)
     ·exact False.elim (FQ.f5 _k4 7 hw high.eq d0x1 d0x3 d1x0 d3x0)
     ·exact False.elim (FQ.f5 _k4 8 hw high.eq d0x1 d0x3 d1x0 d3x0)
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact False.elim (FQ.f1 _k0 1 d0x4 d3x0)
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·exact False.elim (FQ.f7 _k6 11 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d0x1 d4x0)
      ·exact _P fun z=>FQ.f13 _k12 19 z h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ie high.eq d0x0 d0x1 d1x0 d2x0 d4x0
     ·exact False.elim (FQ.f6 _k5 6 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d3x2)
     ·exact False.elim (FQ.f6 _k5 7 ie high.w2 d0x0 d0x1 d3x1)
     ·exact False.elim (FQ.f6 _k5 7 ie high.w2 d0x0 d0x1 d3x1)
    ·exact _P fun z=>FQ.f13 _k12 20 z h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un yn high.eq high.w2 d0x0 d0x1 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
     ·exact False.elim (FQ.f7 _k6 12 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d2x0 d3x0)
     ·exact _P fun z=>FQ.f13 _k12 21 z h.q.hi h.bi h.so h.pay.pole.1 un yn ie high.eq d0x0 d0x1 d2x0 d2x1 d3x0
    ·exact _P fun z=>FQ.f13 _k12 22 z h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un yn cm high.eq high.w2 d0x0 d0x1 d2x1

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
