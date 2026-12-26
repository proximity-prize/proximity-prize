import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
namespace _FC818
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
abbrev z0:=FQ.E.k 0
abbrev z1:=FQ.E.k 1
def r0:=L z0 (s (n z1) (a (a (a (a (a (a (a (m 26 v0) (m 26 v1)) (m 5 v2)) (m (-5) v3)) (m (-26) v4)) (m 47 v5)) (m (-79) v6)) (m 26 v7)))
def r1:=L z0 v5
def r2:=L z0 (a v4 (m 8 v7))
def r3:=L z0 (s v4 (k 128))
def r4:=L z0 v8
def r5:=L z0 (s v1 v4)
def r6:=L z0 (s (a v3 v1) (m 2 v4))
def r7:=L z0 (s (s z1 v5) v6)
def r8:=L z0 v2
def r9:=L z0 (s (a (s (s (m 2 v0) v3) (m 4 v6)) (m 3 v5)) v8)
def r10:=L z0 (s (a v1 v5) (m 2 v4))
def r11:=L z0 (a v0 v5)
def r12:=L z0 (a (s (a v1 v5) v4) v7)
def r13:=L z0 (s v1 (m 3 v6))
def r14:=L z0 (s v7 v4)
def r15:=L z0 (s (s (s (a (m 3 v0) (m 3 v5)) v1) (m 4 v6)) v8)
def r16:=L z0 (s (s (a (a v7 v1) (m 2 v5)) v4) v2)
def r17:=L z0 (s v1 (k 15))
def r18:=L z0 v9
def r19:=L z0 (a (s (s v3 (m 2 v4)) v8) v1)
def r20:=L z0 (s (s (a (m 2 v1) v5) (m 4 v6)) v3)
def r21:=L z0 (a v4 (m 24 v7))
def r22:=L z0 (s (a (s (s (m 2 v0) v3) (m 4 v6)) (m 3 v5)) v9)
def r23:=L z0 (s v0 (k 128))
def r24:=L z0 (s (m (-8) v1) v0)
def r25:=L z0 (a v0 (m 24 v1))
def r26:=L z0 (s (m (-8) v0) v1)
def r27:=L z0 (s (a (m 8 v0) v1) z1)
def r28:=L z0 (a v0 (m 8 v1))
def r29:=L z0 (s (s (m (-8) v1) v0) z1)
def r30:=L z0 v0
def r31:=L z0 (n (s (s v1 v2) (m 2 v3)))
def r32:=L z0 (a (s (s v6 (m 2 v4)) v0) v1)
def r33:=L z0 (s (m 9 v4) (m 8 (a (s v7 v1) v6)))
def r34:=L z0 (s (s z1 v9) v8)
def r35:=L z0 (s z1 v2)
def r36:=L z0 (s (a (s (s (m 2 v7) v6) (m 4 v8)) (m 3 v9)) v5)
def r37:=T v3 (k 43)
def r38:=L z0 (n (s (s v1 v2) (m 2 v8)))
def r39:=L z0 (n (a (s (s v3 (m 2 v4)) v9) v1))
def r40:=L z0 (s (m 8 (a (s v0 v1) v3)) (m 11 v4))
def r41:=L z0 v6
def r42:=L z0 (s (s (a (s (s (m 3 v1) (m 2 v4)) v9) (m 2 v5)) (m 3 v6)) z1)
def r43:=T v8 (k 43)
def r44:=L z0 (s (m 9 v4) (m 8 (a (s v0 v1) v3)))
def r45:=L z0 (n (a (s (s v3 (m 2 v4)) v8) v1))
def r46:=L z0 (s (s (a (s (s (m 3 v1) (m 2 v4)) v8) (m 2 v5)) (m 3 v6)) z1)
def r47:=T v1 (k 87)
def r48:=T v5 z1
def r49:=L z0 (s (s v1 v2) (m 2 v8))
def r50:=L z0 (a v7 (k 16))
def r51:=L z0 (s (a (a (s (a (m 4 v4) (m 4 v1)) (m 2 v2)) (m 5 v5)) (k 2)) (m 5 v3))
def r52:=L z0 (n v6)
def r53:=L z0 (s (m (-8) v7) v4)
def r54:=L (k 43) v8
def r55:=L z1 v5
def r56:=L (k 87) v1
def r57:=L z0 (s z1 v9)
def r58:=L z0 (s (s v0 (m 3 v1)) z1)
def r59:=L z0 (s (m 3 v1) v0)
def r60:=L z0 (a (m 16 v7) v4)
def r61:=T (a (a (s (a (s (s (s (a (m 26 v0) (m 26 v1)) (m 52 v2)) (m 5 v3)) (m 26 v4)) (m 47 v5)) (m 79 v6)) (m 26 v7)) (m 57 v2)) z0
def r62:=L z0 (a (s (a (s (s (a (a (m 26 v0) (m 26 v1)) (m 5 v2)) (m 5 v3)) (m 26 v4)) (m 47 v5)) (m 79 v6)) (m 26 v7))
def r63:=L z0 (s (n z1) (a (a (a (a (a (a (a (m 57 v0) (m 57 v1)) (m (-15) v2)) (m (-11) v3)) (m (-57) v4)) (m 129 v5)) (m (-138) v6)) (m 57 v7)))
def r64:=L z0 (s (a v0 v5) (m 3 v6))
def r65:=L z0 (a (s v7 v4) v1)
def r66:=L z0 (n v5)
def r67:=L z0 (s v1 (k 3))
def r68:=T v0 (k 92)
def r69:=T v9 (k 2)
def r70:=L z0 (a (s (s v1 (m 2 v0)) v2) v3)
def r71:=L z0 (s (m 8 (a (s v4 v3) v1)) (m 11 v0))
def r72:=T v4 (k 92)
def r73:=L (k 2) v2
def r74:=T v1 (k 172)
def r75:=L z0 (s (a (a (s (a (m 4 v0) (m 4 v1)) (m 2 v2)) (m 5 v3)) (k 2)) (m 5 v4))
def r76:=L z0 (s (m 8 (a (s v5 v1) v4)) (m 11 v0))
def r77:=T v5 (k 91)
def r78:=L (k 172) v4
def r79:=T v3 z1
def r80:=L (k 91) v0
def r81:=L (k 172) v3
def r82:=L z0 (s z1 v0)
def r83:=L (k 2) v0
def r84:=L (k 92) v0
def r85:=T (a (a (s (a (s (s (s (a (m 57 v0) (m 57 v1)) (m 114 v2)) (m 11 v3)) (m 57 v4)) (m 129 v5)) (m 138 v6)) (m 57 v7)) (m 99 v2)) z0
def r86:=L z0 (a (s (a (s (s (s (a (m 57 v0) (m 57 v1)) (m 15 v2)) (m 11 v3)) (m 57 v4)) (m 129 v5)) (m 138 v6)) (m 57 v7))
def r87:=L z0 (s (n z1) (a (a (a (a (a (a (a (m 11 v0) (m 11 v1)) (m (-19) v2)) (m (-2) v3)) (m (-11) v4)) (m 25 v5)) (m (-30) v6)) (m 11 v7)))
def r88:=L z0 (n (a (s v0 v1) v3))
def r89:=L z0 (n v2)
def r90:=L z0 (s v1 z1)
def r91:=L z0 (s (s (s (a (m 3 v3) (m 3 v4)) v1) (m 4 v2)) v0)
def r92:=T v4 z1
def r93:=L z0 (s z1 v1)
def r94:=L z1 v0
def r95:=L z0 (s v0 (k 2))
def r96:=L z0 (s (n z1) (a (a (a (a (a (a (a (m 11 v0) (m 11 v1)) (m (-22) v2)) (m (-2) v3)) (m (-11) v4)) (m 23 v5)) (m (-28) v6)) (m 11 v7)))
def r97:=T v6 z1
def r98:=L z0 (n (s (a (s v0 v1) v3) (m 16 v9)))
def r99:=T v9 (k 12)
def r100:=L z0 (s (a (s v0 v1) v3) (m 16 v8))
def r101:=L (k 12) v8
def r102:=L z1 v6
def r103:=L z0 (s (n z1) (a (a (a (a (a (a (a (m 16 v0) (m 16 v1)) (m 6 v2)) (m (-3) v3)) (m (-16) v4)) (m 32 v5)) (m (-45) v6)) (m 16 v7)))
def r104:=L z0 (s v4 (k 512))
def r105:=L z0 (s v0 (k 512))
def r106:=T (a (a (s (a (s (s (s (a (m 16 v0) (m 16 v1)) (m 32 v2)) (m 3 v3)) (m 16 v4)) (m 32 v5)) (m 45 v6)) (m 16 v7)) (m 38 v2)) z0
def r107:=L z0 (a (s (a (s (s (a (a (m 16 v0) (m 16 v1)) (m 6 v2)) (m 3 v3)) (m 16 v4)) (m 32 v5)) (m 45 v6)) (m 16 v7))
def r108:=L z0 (s (n z1) (a (a (a (a (a (a (a (m 461 v0) (m 461 v1)) (m (-263) v2)) (m (-87) v3)) (m (-461) v4)) (m 1185 v5)) (m (-1207) v6)) (m 461 v7)))
def r109:=T v1 (k 342)
def r110:=L z0 (n (s (s v0 v1) (m 2 v2)))
def r111:=L (k 342) v0
def r112:=T v2 (k 171)
def r113:=L z0 (a v7 (k 64))
def r114:=L (k 171) v8
def r115:=L (k 2) v9
def r116:=T v1 (k 343)
def r117:=L (k 343) v1
def r118:=T (a (a (s (a (s (s (s (a (m 461 v0) (m 461 v1)) (m 922 v2)) (m 87 v3)) (m 461 v4)) (m 1185 v5)) (m 1207 v6)) (m 461 v7)) (m 659 v2)) z0
def r119:=L z0 (a (s (a (s (s (s (a (m 461 v0) (m 461 v1)) (m 263 v2)) (m 87 v3)) (m 461 v4)) (m 1185 v5)) (m 1207 v6)) (m 461 v7))
def r120:=L z0 (s (n z1) (a (a (a (a (a (a (a (m 21 v0) (m 21 v1)) (m 6 v2)) (m (-4) v3)) (m (-21) v4)) (m 28 v5)) (m (-58) v6)) (m 21 v7)))
def r121:=L z0 (s v4 (k 256))
def r122:=L z0 v1
def r123:=L z0 (s v1 (k 256))
def r124:=L z0 (s (s (a (s (s (m 3 v3) (m 2 v1)) v0) (m 2 v4)) (m 3 v2)) z1)
def r125:=L z0 (s (s z1 v4) v2)
def r126:=T v3 (k 171)
def r127:=L z0 (s v0 (k 256))
def r128:=T v8 (k 86)
def r129:=L (k 171) v1
def r130:=T v3 (k 343)
def r131:=L z0 (a v3 (k 32))
def r132:=L z0 (s (a (a (s (a (m 4 v4) (m 4 v0)) (m 2 v1)) (m 5 v5)) (k 2)) (m 5 v6))
def r133:=L z0 (s (m (-8) v3) v4)
def r134:=L z0 v7
def r135:=L z0 (s (s z1 v5) v7)
def r136:=T v2 (k 86)
def r137:=L (k 343) v6
def r138:=L z0 (s (a z1 (m 2 v9)) v10)
def r139:=L z0 (a v7 (k 32))
def r140:=L z0 (n (a (s (s v3 (m 2 v4)) v10) v1))
def r141:=L z0 (s (s (a (s (s (m 3 v1) (m 2 v4)) v10) (m 2 v5)) (m 3 v6)) z1)
def r142:=L (k 86) v8
def r143:=T v9 z1
def r144:=L z0 (s (s v0 v1) (m 2 v2))
def r145:=L z0 (s v3 (k 256))
def r146:=L z0 (s (a (a (s (a (m 4 v3) (m 4 v0)) (m 2 v1)) (m 5 v4)) (k 2)) (m 5 v5))
def r147:=L z0 (s (m 8 (a (s v6 v0) v5)) (m 11 v3))
def r148:=L (k 86) v2
def r149:=T v6 (k 182)
def r150:=L z0 (s v8 (m 2 v9))
def r151:=L z1 v9
def r152:=L (k 182) v0
def r153:=L z0 (s v2 z1)
def r154:=L z0 (s v0 (m 2 v1))
def r155:=L (k 2) v1
def r156:=T (a (a (s (a (s (s (s (a (m 21 v0) (m 21 v1)) (m 42 v2)) (m 4 v3)) (m 21 v4)) (m 28 v5)) (m 58 v6)) (m 21 v7)) (m 48 v2)) z0
def r157:=L z0 (a (s (a (s (s (a (a (m 21 v0) (m 21 v1)) (m 6 v2)) (m 4 v3)) (m 21 v4)) (m 28 v5)) (m 58 v6)) (m 21 v7))
def r158:=L z0 (s (n z1) (a (a (a (a (a (a (a (m 83 v0) (m 83 v1)) (m 67 v2)) (m (-16) v3)) (m (-83) v4)) (m 99 v5)) (m (-202) v6)) (m 83 v7)))
def r159:=T v3 (k 86)
def r160:=L z0 (s v3 (m 2 v4))
def r161:=L z0 (s v5 (k 256))
def r162:=L z0 (a (s (s v6 (m 2 v5)) v3) v0)
def r163:=L z0 (s (a (a (s (a (m 4 v5) (m 4 v0)) (m 2 v1)) (m 5 v7)) (k 2)) (m 5 v6))
def r164:=L z0 (s (s z1 v7) v8)
def r165:=L z1 v4
def r166:=L z0 (s (s z1 v4) v7)
def r167:=T v6 (k 181)
def r168:=L z0 (n (s (a (s v0 v1) v3) (m 32 v9)))
def r169:=L (k 181) v0
def r170:=L z0 (s v8 z1)
def r171:=L z0 (s (a (s v0 v1) v3) (m 32 v8))
def r172:=T (a (a (s (a (s (s (s (a (m 83 v0) (m 83 v1)) (m 166 v2)) (m 16 v3)) (m 83 v4)) (m 99 v5)) (m 202 v6)) (m 83 v7)) (m 233 v2)) z0
def r173:=L z0 (a (s (a (s (s (a (a (m 83 v0) (m 83 v1)) (m 67 v2)) (m 16 v3)) (m 83 v4)) (m 99 v5)) (m 202 v6)) (m 83 v7))
def r174:=L z0 (s (n z1) (a (a (a (a (a (a (a (a (m 53 v0) (m 53 v1)) (m 36 v2)) (m (-10) v3)) (m (-53) v4)) (m 63 v5)) (m 0 v6)) (m (-212) v7)) (m 53 v8)))
def r175:=L z0 (a v4 (m 8 v8))
def r176:=L z0 (s (a (s (s (m 2 v0) v3) (m 4 v7)) (m 3 v5)) v6)
def r177:=E v7 z0
def r178:=L (a (s (m 4 v7) (m 3 v5)) v6) (s (m 2 v0) v3)
def r179:=L z0 (a (s (s v3 (m 2 v4)) v9) v1)
def r180:=L z0 (a v4 (m 24 v8))
def r181:=L z0 (n (s (s v1 v2) (m 2 v10)))
def r182:=L z0 (s (s (a (m 2 v1) v5) (m 4 v7)) v3)
def r183:=L z0 (s (s (a (s (s (m 3 v1) (m 2 v4)) v9) (m 2 v5)) (m 3 v7)) z1)
def r184:=T v10 (k 171)
def r185:=L z0 (s v3 (k 512))
def r186:=L (k 171) v2
def r187:=T v6 (k 362)
def r188:=L z0 (n (a (s (s v1 (m 2 v0)) v2) v3))
def r189:=L z0 (s (a (a (s (a (m 4 v0) (m 4 v3)) (m 2 v4)) (m 5 v5)) (k 2)) (m 5 v1))
def r190:=L z0 (s (m 8 (a (s v6 v3) v1)) (m 11 v0))
def r191:=L z0 (s (s (a (s (s (m 3 v3) (m 2 v0)) v2) (m 2 v5)) (m 3 v7)) z1)
def r192:=L z0 v4
def r193:=T v6 (k 363)
def r194:=L z0 (a v8 (k 64))
def r195:=L z0 (s (m (-8) v8) v4)
def r196:=L (k 363) v0
def r197:=L z0 (s (s v1 v2) (m 2 v9))
def r198:=L z0 (n (s (a (s v0 v1) v3) (m 64 v10)))
def r199:=T v10 (k 12)
def r200:=L (k 171) v9
def r201:=L (k 362) v0
def r202:=L z0 (s (a (s v0 v1) v3) (m 64 v9))
def r203:=L (k 12) v9
def r204:=L z0 (a (m 16 v8) v4)
def r205:=T (a (a (s (a (a (s (s (s (a (m 53 v0) (m 53 v1)) (m 106 v2)) (m 10 v3)) (m 53 v4)) (m 63 v5)) (m 0 v6)) (m 212 v7)) (m 53 v8)) (m 142 v2)) z0
def r206:=L z0 (a (s (a (a (s (s (a (a (m 53 v0) (m 53 v1)) (m 36 v2)) (m 10 v3)) (m 53 v4)) (m 63 v5)) (m 0 v6)) (m 212 v7)) (m 53 v8))
def r207:=L z0 (s (n z1) (a (a (a (a (a (a (a (a (m 26 v0) (m 26 v1)) (m 108 v2)) (m (-5) v3)) (m (-26) v4)) (m 31 v5)) (m 0 v6)) (m (-104) v7)) (m 26 v8)))
def r208:=L z0 (s (n z1) (a (a (a (a (a (a (a (a (a (m 26 v0) (m 26 v1)) (m 108 v2)) (m (-5) v3)) (m (-26) v4)) (m 31 v5)) (m 0 v6)) (m (-104) v7)) (m 26 v8)) v9))
def r209:=L z0 v10
def r210:=L z0 (a (s (s v3 (m 2 v4)) v10) v1)
def r211:=L (a (a (s (s (s (m 8 v0) (m 4 v3)) (k 34)) (m 31 v5)) v10) v2) v9
def r212:=L z0 (n (s (s v1 v2) (m 2 v11)))
def r213:=L z0 (s (s (a (s (s (m 3 v1) (m 2 v4)) v10) (m 2 v5)) (m 3 v7)) z1)
def r214:=T v11 (k 171)
def r215:=L z0 (a (m 8 v8) v4)
def r216:=L z0 (s (s v1 v2) (m 2 v11))
def r217:=L z0 (n (s (a (s v0 v1) v3) (m 64 v12)))
def r218:=T v12 (k 12)
def r219:=L (k 171) v11
def r220:=L z0 (s (a (s v0 v1) v3) (m 64 v11))
def r221:=L (k 12) v11
def r222:=T (a (a (s (a (a (s (s (s (a (m 26 v0) (m 26 v1)) (m 52 v2)) (m 5 v3)) (m 26 v4)) (m 31 v5)) (m 0 v6)) (m 104 v7)) (m 26 v8)) v9) z0
def r223:=L z0 (a (s (a (a (s (s (s (a (m 26 v0) (m 26 v1)) (m 52 v2)) (m 5 v3)) (m 26 v4)) (m 31 v5)) (m 0 v6)) (m 104 v7)) (m 26 v8))
def r224:=T (a (a (a (s (a (a (s (s (s (a (m 26 v0) (m 26 v1)) (m 52 v2)) (m 5 v3)) (m 26 v4)) (m 31 v5)) (m 0 v6)) (m 104 v7)) (m 26 v8)) (m 160 v2)) v9) z0
def r225:=L z0 (a (s (a (a (s (s (a (a (m 26 v0) (m 26 v1)) (m 108 v2)) (m 5 v3)) (m 26 v4)) (m 31 v5)) (m 0 v6)) (m 104 v7)) (m 26 v8))
def r226:=L z0 (a (a (s (a (a (s (s (a (a (m 26 v0) (m 26 v1)) (m 108 v2)) (m 5 v3)) (m 26 v4)) (m 31 v5)) (m 0 v6)) (m 104 v7)) (m 26 v8)) v9)
@[reducible] def c0:List FQ.C:=[p [r82,r83] [1,1],p [r95,r82] [1,1]]
@[reducible] def c1:List FQ.C:=[p [r23,r24,r25] [2,3,1],p [r26,r27] [1,1],p [r28,r29] [1,1],p [r58,r59] [1,1],p [r105,r24,r25] [2,3,1],p [r127,r24,r25] [2,3,1],p [r154,r82,r155] [1,1,2]]
@[reducible] def c2:List FQ.C:=[p [r110,r93,r111,r112] [1,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [r23,r70,r71,r72,r73,r74] [27,8,1,8,8,16],p [r30,r90,r8,r91,r92,r79] [1,1,4,1,3,3],p [r30,r123,r8,r124,r125,r126] [1,2,5,1,2,3]]
@[reducible] def c4:List FQ.C:=[p [r23,r75,r76,r8,r77,r78,r79] [3,2,1,4,8,2,10]]
@[reducible] def c5:List FQ.C:=[p [r144,r145,r146,r147,r122,r148,r149,r92] [8,23,8,5,24,16,40,40]]
@[reducible] def c6:List FQ.C:=[p [r0,r1,r50,r51,r52,r53,r40,r8,r56] [20,320,2928,124,1580,301,65,348,544],p [r61,r62] [1,1],p [r85,r86] [1,1],p [r87,r1,r88,r52,r16,r93,r35,r94] [1,3,2,30,11,2,8,13],p [r96,r1,r88,r52,r16,r93,r35,r94] [1,1,2,28,11,2,11,13],p [r106,r107] [1,1],p [r108,r1,r113,r51,r52,r53,r40,r35,r117] [40,25480,103408,4384,48280,10621,2305,1752,19344],p [r118,r119] [1,1],p [r110,r131,r132,r133,r134,r135,r93,r136,r137] [4,32,1,4,5,5,2,8,5],p [r156,r157] [1,1],p [r144,r145,r146,r147,r134,r166,r122,r148,r167] [8,23,8,5,40,40,24,16,40],p [r172,r173] [1,1],p [r144,r185,r146,r147,r134,r166,r122,r186,r187] [8,23,8,5,40,40,24,16,40],p [r105,r188,r189,r190,r134,r191,r192,r48,r193] [17,4,4,3,12,4,8,28,24]]
@[reducible] def c7:List FQ.C:=[p [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9] [4,140,13,19,52,72,32,108,20,52],p [r0,r1,r2,r3,r4,r10,r7,r8,r11,r9] [4,196,13,91,20,104,236,20,64,20],p [r0,r4,r12,r13,r14,r15,r8,r11,r9] [7,64,112,99,70,29,35,25,35],p [r0,r1,r4,r16,r17,r15,r7,r8,r9] [3,5,31,78,16,16,113,93,15],p [r0,r2,r3,r45,r40,r41,r46,r8,r47,r48] [4,13,26,124,13,56,124,20,40,60],p [r0,r49,r50,r51,r52,r53,r40,r8,r54,r55] [20,544,2928,124,1580,301,65,892,1088,320],p [r63,r1,r2,r3,r4,r5,r6,r7,r35,r9] [8,540,57,83,228,316,140,192,120,228],p [r63,r1,r2,r3,r4,r10,r7,r35,r11,r9] [8,784,57,399,88,456,752,120,280,88],p [r63,r4,r12,r16,r64,r65,r11,r9] [3,33,93,45,94,33,11,33],p [r63,r4,r12,r16,r64,r66,r11,r9] [3,33,126,45,94,33,11,33],p [r63,r4,r12,r16,r64,r67,r15,r7,r9] [5,77,210,75,109,22,22,55,55],p [r63,r1,r50,r45,r51,r52,r53,r46,r80,r81] [2,129,1506,27,15,195,174,27,114,80],p [r63,r49,r50,r20,r51,r53,r40,r8,r54,r55] [40,728,4016,1380,268,217,285,664,1456,2440],p [r63,r1,r50,r45,r53,r40,r46,r35,r84] [8,296,1024,368,71,35,368,120,176],p [r87,r1,r2,r3,r5,r4,r6,r7,r35,r9] [8,132,11,17,60,44,28,64,152,44],p [r87,r1,r2,r3,r4,r10,r7,r35,r11,r9] [8,184,11,77,16,88,176,152,56,16],p [r87,r1,r88,r4,r64,r89,r90,r14,r9] [5,60,1,9,38,95,54,55,9],p [r87,r1,r88,r4,r64,r67,r14,r35,r9] [5,60,1,9,38,54,55,95,9],p [r87,r4,r90,r14,r15,r7,r35,r9,r55] [3,13,40,33,7,38,57,6,74],p [r87,r4,r16,r13,r89,r14,r15,r11,r9] [1,3,6,6,13,5,1,4,2],p [r87,r1,r4,r16,r17,r15,r7,r35,r9] [3,8,13,33,7,7,38,24,6],p [r87,r1,r2,r3,r45,r20,r51,r40,r46,r35] [24,80,33,2,208,24,16,33,208,424],p [r96,r1,r2,r3,r5,r4,r6,r7,r35,r9] [8,100,11,17,60,44,28,48,176,44],p [r96,r1,r2,r3,r4,r10,r7,r35,r11,r9] [8,152,11,77,16,88,160,176,56,16],p [r96,r1,r4,r64,r89,r90,r14,r15,r9] [5,50,11,32,110,56,55,1,10],p [r96,r1,r4,r64,r67,r14,r15,r35,r9] [5,50,11,32,56,55,1,110,10],p [r96,r4,r90,r14,r15,r7,r35,r9,r55] [3,13,40,33,7,32,66,6,62],p [r96,r4,r16,r13,r89,r14,r15,r11,r9] [7,16,35,44,119,42,2,43,14],p [r96,r4,r12,r16,r17,r15,r7,r35,r9] [3,13,4,29,7,7,32,37,6],p [r96,r49,r2,r20,r51,r40,r7,r54,r97,r68] [56,704,77,64,264,159,96,1408,1216,656],p [r96,r1,r2,r3,r45,r51,r40,r46,r35,r102] [24,8,33,2,232,16,33,232,496,24],p [r103,r1,r2,r104,r4,r5,r6,r7,r8,r9] [1,21,2,3,8,11,5,13,6,8]]
@[reducible] def c8:List FQ.C:=[p [r103,r1,r2,r104,r4,r10,r7,r8,r11,r9] [1,30,2,14,3,16,33,6,10,3],p [r103,r4,r12,r13,r64,r14,r15,r8,r9] [1,6,13,6,1,3,3,6,3],p [r103,r1,r4,r12,r17,r15,r7,r8,r9] [3,50,19,48,10,10,59,18,9],p [r103,r1,r2,r45,r20,r51,r40,r46,r8] [1,2,2,11,3,1,2,11,8],p [r108,r1,r2,r104,r4,r5,r6,r7,r35,r9] [8,6228,461,687,1844,2540,1148,2280,2104,1844],p [r108,r1,r2,r104,r4,r10,r7,r35,r11,r9] [8,8280,461,3227,696,3688,6872,2104,2296,696],p [r108,r4,r12,r16,r13,r64,r14,r11,r9] [3,261,333,789,261,598,261,263,261],p [r108,r1,r4,r16,r17,r15,r7,r8,r9] [3,574,548,1383,287,287,1429,594,261],p [r108,r4,r2,r104,r45,r40,r41,r46,r35,r109] [8,356,461,1634,4384,461,4564,4740,2104,2460],p [r120,r1,r2,r121,r4,r5,r6,r7,r8,r9] [8,100,21,31,84,116,52,128,48,84],p [r120,r1,r2,r121,r4,r10,r7,r8,r11,r9] [8,192,21,147,32,168,336,48,104,32],p [r120,r4,r12,r13,r14,r15,r8,r122,r9] [9,75,27,74,162,39,54,127,36],p [r120,r1,r4,r12,r17,r15,r7,r8,r9] [3,20,25,63,13,13,74,18,12],p [r120,r38,r2,r121,r40,r7,r129,r128,r55,r130] [8,48,21,42,21,464,384,96,688,200],p [r158,r1,r2,r121,r4,r5,r6,r7,r8,r9] [8,84,83,121,332,460,204,288,536,332],p [r158,r1,r2,r121,r4,r10,r7,r8,r11,r9] [8,440,83,581,128,664,1104,536,408,128],p [r158,r4,r13,r14,r15,r8,r122,r9] [3,99,70,249,51,201,230,48],p [r158,r4,r12,r41,r17,r15,r7,r8,r9] [1,33,83,13,17,17,83,67,16],p [r110,r160,r161,r162,r163,r4,r164,r93,r136,r165] [9,5,6,5,1,5,5,7,18,10],p [r158,r1,r49,r139,r153,r51,r52,r53,r142,r152] [5,415,351,4247,718,16,1010,479,702,415],p [r158,r1,r139,r153,r19,r170,r53,r44,r7,r152] [16,4816,10504,1072,536,536,1147,99,3232,2120],p [r158,r171,r139,r20,r51,r53,r41,r8,r101] [3,249,2753,217,16,313,262,233,7968],p [r174,r1,r175,r104,r41,r5,r6,r135,r8,r176] [8,716,53,79,212,292,132,848,288,212],p [r174,r1,r175,r104,r41,r10,r135,r8,r11,r176] [8,952,53,371,80,424,1376,288,264,80],p [r205,r206] [1,1],p [r207,r1,r175,r104,r41,r5,r6,r135,r8,r176] [4,176,13,19,52,72,32,208,432,52],p [r207,r1,r175,r104,r41,r10,r135,r8,r11,r176] [4,232,13,91,20,104,336,432,64,20]]
@[reducible] def c9:List FQ.C:=[p [r0,r1,r4,r3,r18,r19,r20,r21,r7,r8,r22] [12,60,168,11,156,168,72,13,36,60,156],p [r30,r31,r3,r1,r32,r33,r4,r34,r35,r36,r37] [12,20,15,4,12,1,28,12,20,4,40],p [r0,r38,r2,r3,r39,r20,r40,r41,r42,r35,r43] [4,40,13,26,64,60,13,116,64,20,80],p [r0,r1,r4,r2,r3,r18,r19,r44,r7,r8,r22] [20,196,376,65,5,332,376,18,252,100,332],p [r0,r49,r50,r39,r20,r57,r53,r40,r42,r8,r54] [20,148,816,552,68,116,37,65,436,248,296],p [r0,r1,r4,r3,r18,r19,r20,r60,r7,r8,r22] [8,40,112,3,104,112,48,13,24,40,104],p [r63,r1,r4,r3,r18,r19,r20,r51,r21,r35,r22] [72,1840,2552,141,2052,2552,432,172,171,736,2052],p [r63,r1,r4,r2,r3,r18,r19,r44,r41,r35,r22] [40,792,1648,285,20,1456,1648,79,304,600,1456],p [r63,r38,r2,r3,r39,r20,r40,r41,r42,r35,r43] [8,176,57,114,488,56,57,584,488,296,352],p [r63,r49,r2,r50,r39,r40,r41,r42,r68,r54,r69] [32,480,195,264,2600,281,1776,2064,424,960,536],p [r63,r1,r4,r3,r18,r19,r20,r51,r60,r35,r22] [144,3680,5104,111,4104,5104,864,344,513,1472,4104],p [r87,r1,r4,r3,r19,r18,r20,r21,r46,r35,r22] [24,96,144,13,96,132,12,11,48,456,132],p [r87,r1,r4,r3,r19,r18,r21,r46,r7,r35,r22] [24,96,144,13,84,132,11,60,12,456,132],p [r87,r1,r4,r3,r19,r18,r60,r46,r7,r35,r22] [16,64,96,5,56,88,11,40,8,304,88],p [r87,r1,r4,r2,r3,r19,r18,r44,r7,r35,r22] [8,48,64,11,2,64,56,3,16,152,56],p [r87,r1,r4,r3,r19,r18,r20,r51,r21,r35,r22] [24,136,152,13,152,132,48,4,11,448,132],p [r96,r1,r4,r3,r19,r18,r51,r21,r46,r35,r22] [24,40,152,13,104,132,4,11,48,520,132],p [r96,r1,r4,r3,r19,r18,r60,r41,r46,r35,r22] [16,24,96,5,56,88,11,24,40,352,88],p [r96,r1,r4,r2,r3,r19,r18,r44,r35,r22] [8,16,64,11,2,64,56,3,176,56],p [r96,r38,r2,r3,r39,r20,r40,r41,r42,r35,r43] [8,32,11,22,80,24,11,112,80,208,64],p [r96,r1,r49,r98,r2,r40,r35,r54,r97,r84,r99] [8,184,72,88,11,9,104,144,224,104,1408],p [r96,r1,r100,r2,r39,r51,r40,r41,r42,r35,r101] [264,88,16,363,2552,176,361,264,2552,5456,256],p [r96,r1,r4,r3,r19,r18,r20,r51,r21,r35,r22] [24,80,160,13,160,132,36,8,11,512,132],p [r103,r1,r4,r104,r18,r19,r20,r51,r21,r8,r22] [36,146,322,24,288,322,117,5,24,226,288],p [r103,r1,r4,r2,r104,r18,r19,r44,r7,r8,r22] [20,112,232,40,5,204,232,11,84,120,204],p [r103,r1,r4,r104,r18,r19,r20,r51,r60,r8,r22] [36,146,322,12,288,322,117,5,36,226,288],p [r108,r1,r4,r104,r18,r19,r20,r51,r21,r35,r22] [72,26252,19612,1329,16596,19612,5130,830,1383,17276,16596],p [r108,r1,r4,r2,r104,r18,r19,r44,r7,r35,r22] [8,2672,2672,461,52,2352,2672,127,248,2104,2352],p [r108,r1,r49,r113,r39,r53,r40,r42,r114,r69] [24,9128,6312,33808,13152,2843,1383,9656,12624,3496],p [r108,r49,r2,r104,r39,r40,r41,r42,r114,r115,r116] [8,2104,461,1634,4384,461,4564,4740,4208,356,4564],p [r108,r1,r4,r104,r18,r19,r20,r51,r60,r35,r22] [144,52504,39224,1275,33192,39224,10260,1660,4149,34552,33192],p [r120,r4,r121,r18,r19,r20,r51,r21,r7,r8,r22] [24,328,19,252,328,32,28,21,256,200,252]]
@[reducible] def c10:List FQ.C:=[p [r120,r4,r2,r121,r18,r19,r44,r41,r7,r8,r22] [40,608,105,10,536,608,29,312,488,240,536],p [r120,r38,r2,r121,r39,r51,r40,r41,r42,r128,r48] [8,52,21,34,190,2,21,106,190,104,166],p [r120,r1,r150,r139,r52,r45,r53,r46,r8,r151,r152] [3,34,13,359,99,12,37,25,18,26,63],p [r120,r150,r2,r139,r19,r51,r52,r40,r7,r8,r115] [72,880,183,48,880,536,3512,189,664,1504,1760],p [r120,r4,r121,r18,r19,r20,r51,r60,r7,r8,r22] [48,656,17,504,656,64,56,63,512,400,504],p [r158,r4,r121,r18,r19,r51,r21,r41,r7,r8,r22] [72,4136,207,2988,4136,460,249,1544,4136,5744,2988],p [r30,r31,r121,r1,r32,r33,r4,r34,r35,r36,r159] [12,20,15,4,12,1,28,12,20,4,40],p [r158,r38,r2,r121,r39,r40,r41,r42,r129,r128,r48] [8,536,83,166,792,83,760,792,280,1072,792],p [r158,r4,r2,r121,r18,r19,r44,r41,r7,r8,r22] [8,480,83,6,424,480,23,560,480,536,424],p [r158,r49,r168,r139,r53,r7,r8,r99,r142,r55,r169] [1,67,16,747,83,202,134,512,134,301,99],p [r158,r1,r49,r168,r139,r52,r53,r8,r99,r142,r152] [1,99,67,16,747,202,83,134,512,134,99],p [r158,r49,r139,r153,r39,r20,r57,r53,r40,r42,r142] [40,3376,18192,6056,3104,856,1552,1859,415,1552,6752],p [r158,r4,r121,r18,r19,r20,r60,r41,r7,r8,r22] [48,2144,55,1992,2144,920,249,4096,2144,3216,1992],p [r174,r177,r178,r41,r18,r104,r179,r51,r180,r135,r8] [72,4984,1908,1908,2648,153,2648,292,159,2648,3176],p [r174,r177,r178,r41,r18,r175,r104,r179,r44,r135,r8] [40,1536,1352,1352,1536,265,30,1536,73,1536,1440],p [r174,r177,r194,r39,r195,r40,r183,r8,r48,r196] [8,664,912,344,61,33,344,288,184,160],p [r174,r177,r197,r194,r153,r51,r195,r40,r200] [40,8480,2224,11888,4672,504,1221,265,4448],p [r174,r177,r202,r194,r182,r51,r195,r8,r203] [3,80,159,1751,139,10,199,128,10176],p [r174,r177,r178,r41,r18,r104,r179,r51,r204,r135,r8] [144,9968,3816,3816,5296,147,5296,584,477,5296,6352],p [r222,r223,r18] [1,1,1],p [r224,r225,r18] [1,1,1],p [r224,r226] [1,1]]
@[reducible] def c11:List FQ.C:=[p [r120,r49,r138,r139,r140,r20,r53,r40,r141,r8,r142,r143] [40,616,312,3312,744,256,309,105,432,856,1232,624],p [r120,r49,r138,r139,r140,r53,r40,r7,r8,r142,r69,r55] [8,536,200,2864,200,337,21,464,584,1072,400,688],p [r120,r49,r138,r139,r153,r140,r20,r53,r40,r141,r142,r69] [40,616,312,3312,856,744,256,309,105,432,1232,624],p [r158,r38,r138,r139,r140,r53,r40,r7,r129,r128,r55,r143] [8,536,792,11344,792,1335,83,1616,2656,1072,2408,1584],p [r174,r177,r18,r181,r175,r104,r182,r40,r183,r135,r184] [24,(-1600),128,864,159,574,1512,159,128,256,1728],p [r174,r177,r197,r198,r194,r195,r8,r199,r200,r201,r55] [1,212,43,10,477,53,79,640,86,63,63],p [r208,r18,r209,r210,r51,r104,r135,r177,r178,r41,r180,r8] [12,12,216,216,24,11,216,408,156,156,13,1344],p [r208,r18,r209,r210,r104,r135,r177,r178,r41,r175,r44,r8] [20,20,376,376,5,376,376,332,332,65,18,2160],p [r208,r211,r140,r51,r177,r215,r40,r213,r8,r48,r196] [68,68,1618,258,2422,221,287,1550,7928,4390,16],p [r208,r18,r209,r210,r51,r104,r135,r177,r178,r41,r204,r8] [8,8,144,144,16,3,144,272,104,104,13,896]]
@[reducible] def c12:List FQ.C:=[p [r208,r211,r209,r104,r135,r177,r212,r175,r182,r40,r213,r214] [12,12,344,874,1180,(-2992),1308,39,516,51,332,2616],p [r208,r211,r209,r51,r135,r177,r216,r153,r182,r215,r40,r219] [8,8,8,35,344,(-188),2,944,169,26,34,4],p [r208,r211,r140,r51,r135,r177,r220,r194,r182,r195,r8,r221] [6,6,6,23,252,(-176),204,2236,137,260,700,13056]]
@[reducible] def c13:List FQ.C:=[p [r208,r211,r140,r177,r216,r217,r194,r195,r8,r218,r219,r201] [1,1,1,104,19,8,250,28,128,512,38,42]]
end _FC818
private theorem _k0:FQ.allOk 1 _FC818.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FC818.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _FC818.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _FC818.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _FC818.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _FC818.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _FC818.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _FC818.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _FC818.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 10 _FC818.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 10 _FC818.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 11 _FC818.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 12 _FC818.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 13 _FC818.c13=true:=by decide +kernel
private theorem _P{a b:Int}(h:b<a→False):a≤b:=Int.not_lt.mp h
end _FQCerts



section
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long69arc0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-16≤d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0≤26*k+26*r-52*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long69arc1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-16≤d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0≤26*k+26*r+5*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-128 := by omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((26)*k+(26)*r+(5)*e+(-5)*w+(-26)*g+(47)*i+(-79)*v+(26)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·exact FQ.f9 _k7 0 bad h0 h16 h18 h2 h20 h21 h4 h5 h9
 ·exact FQ.f9 _k7 1 bad h0 h16 h18 h2 h21 h4 h5 h8 h9
private theorem long69arc2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-16≤d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0≤26*k+26*r+5*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 ≤ r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 ≤ d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 ≤ r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 ≤ d-g ∨ 0 ≤ r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((26)*k+(26)*r+(5)*e+(-5)*w+(-26)*g+(47)*i+(-79)*v+(26)*d) := by clear * - bad65;omega
 rcases h34 with h34|h34
 ·exact FQ.f9 _k7 2 bad h2 h22 h24 h34 h36 h5 h8 h9
 ·exact FQ.f9 _k7 3 bad h0 h2 h23 h34 h36 h4 h5 h9
private theorem long69arc3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-16≤d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0≤26*k+26*r+5*e-5*w-26*g+47*i-79*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+16 := by omega
 have h18 : 0 ≤ g-128 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 ≤ -1-((26)*k+(26)*r+(5)*e+(-5)*w+(-26)*g+(47)*i+(-79)*v+(26)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·exact FQ.f10 _k9 0 bad h0 h10 h18 h2 h20.1 h21 h25 h4 h5 h9
 ·rcases h31 with h31|h31
  ·rcases lt_or_ge ((r-e)/2) (43) with hh3|hh3
   ·rcases h26 with h26|h26|h26|h26|h26
    ·exact FQ.f2 _k1 0 h18 h25.2.1 h26
    ·exact FQ.f2 _k1 1 h25.2.1 h26
    ·exact FQ.f2 _k1 2 h16 h26
    ·exact FQ.f10 _k9 1 h10 h11.2 h18 h2 h20.1 h26 h3 h4 h6 h9 hh3
    ·exact FQ.f10 _k9 2 bad h11.2 h16 h18 h20.2 h21 h26 h3 h31 h6 hh3
   ·rcases h26 with h26|h26|h26|h26|h26
    ·exact FQ.f2 _k1 0 h18 h25.2.1 h26
    ·exact FQ.f2 _k1 1 h25.2.1 h26
    ·exact FQ.f2 _k1 2 h16 h26
    ·exact FQ.f10 _k9 3 bad h0 h10 h16 h18 h2 h20.1 h26 h4 h5 h9
    ·rcases h23 with h23|h23
     ·rcases lt_or_ge r (87) with hh6|hh6
      ·rcases lt_or_ge i (1) with hh7|hh7
       ·exact FQ.f9 _k7 4 bad h16 h18 h20.2 h26 h3 h31 h5 hh6 hh7
       ·exact FQ.f9 _k7 5 bad h11.1 h17 h22 h23 h25.2.1 h26 h5 hh3 hh7
      ·exact FQ.f8 _k6 0 bad h0 h17 h22 h23 h25.2.1 h26 h5 hh6
     ·exact FQ.f10 _k9 4 bad h11.1 h17 h20.2 h21 h23.2 h25.2.1 h26 h31 h5 hh3
  ·exact FQ.f2 _k1 3 h25.2.2 h31
 ·exact FQ.f10 _k9 5 bad h0 h10 h18 h2 h20.1 h21 h25.1 h4 h5 h9
theorem frllarc69 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=4) :
  0≤26*k+26*r-52*e-5*w-26*g+47*i-79*v+26*((2:ℤ)^l*D)+57*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-16≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long69arc0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long69arc1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k6 1 z pay
 ·have pay:=long69arc2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k6 1 z pay
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=long69arc3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 exact _P fun z=>FQ.f8 _k6 1 z pay
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long71arc0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-16≤d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0≤57*k+57*r-114*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long71arc1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-16≤d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0≤57*k+57*r-15*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-128 := by omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((57)*k+(57)*r+(-15)*e+(-11)*w+(-57)*g+(129)*i+(-138)*v+(57)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·exact FQ.f9 _k7 6 bad h0 h16 h18 h2 h20 h21 h4 h6 h9
 ·exact FQ.f9 _k7 7 bad h0 h16 h18 h2 h21 h4 h6 h8 h9
private theorem long71arc2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-16≤d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0≤57*k+57*r-15*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 ≤ r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 ≤ d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25 : 0 ≤ k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h33 : 0 ≤ d-g+r ∨ 0 ≤ -i ∨ 0 ≤ r-3 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((57)*k+(57)*r+(-15)*e+(-11)*w+(-57)*g+(129)*i+(-138)*v+(57)*d) := by clear * - bad65;omega
 rcases h33 with h33|h33|h33
 ·exact FQ.f9 _k7 8 bad h2 h22 h23 h25 h33 h8 h9
 ·exact FQ.f9 _k7 9 bad h2 h22 h23 h25 h33 h8 h9
 ·exact FQ.f9 _k7 10 bad h2 h22 h23 h25 h33 h36 h4 h9
private theorem long71arc3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-16≤d) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0≤57*k+57*r-15*e-11*w-57*g+129*i-138*v+57*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+16 := by omega
 have h18 : 0 ≤ g-128 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 ≤ -1-((57)*k+(57)*r+(-15)*e+(-11)*w+(-57)*g+(129)*i+(-138)*v+(57)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·exact FQ.f10 _k9 6 bad h0 h10 h18 h2 h20.1 h21 h22 h25 h6 h9
 ·rcases h31 with h31|h31
  ·rcases h26 with h26|h26|h26|h26|h26
   ·exact FQ.f2 _k1 0 h18 h25.2.1 h26
   ·exact FQ.f2 _k1 1 h25.2.1 h26
   ·exact FQ.f2 _k1 2 h16 h26
   ·exact FQ.f10 _k9 7 bad h0 h10 h16 h18 h2 h20.1 h26 h3 h6 h9
   ·rcases lt_or_ge k (92) with hh3|hh3
    ·rcases lt_or_ge ((r-e)/2) (43) with hh5|hh5
     ·exact FQ.f10 _k9 8 bad h11.2 h16 h18 h20.2 h21 h26 h3 h31 h6 hh5
     ·rcases lt_or_ge a (2) with hh6|hh6
      ·exact FQ.f10 _k9 9 bad h11.1 h16 h17 h20.2 h26 h3 h31 hh3 hh5 hh6
      ·rcases lt_or_ge w (172) with hh7|hh7
       ·exact FQ.f5 _k3 0 h18 h20.1 h26 hh3 hh6 hh7
       ·rcases h23 with h23|h23
        ·rcases lt_or_ge i (1) with hh9|hh9
         ·rcases lt_or_ge k (91) with hh10|hh10
          ·exact FQ.f6 _k4 0 h18 h22 h26 h5 hh10 hh7 hh9
          ·exact FQ.f9 _k7 11 bad h0 h17 h20.2 h22 h23 h25.2.1 h31 hh10 hh7
         ·exact FQ.f9 _k7 12 bad h11.1 h17 h21 h22 h25.2.1 h26 h5 hh5 hh9
        ·exact FQ.f1 _k0 0 h23.2 hh6
    ·exact FQ.f9 _k7 13 bad h0 h17 h20.2 h25.2.1 h26 h31 h6 hh3
  ·exact FQ.f2 _k1 3 h25.2.2 h31
 ·exact FQ.f10 _k9 10 bad h0 h10 h18 h2 h20.1 h21 h22 h25.1 h6 h9
theorem frllarc71 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=4) :
  0≤57*k+57*r-114*e-11*w-57*g+129*i-138*v+57*((2:ℤ)^l*D)+99*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-16≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long71arc0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long71arc1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k6 2 z pay
 ·have pay:=long71arc2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k6 2 z pay
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=long71arc3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 exact _P fun z=>FQ.f8 _k6 2 z pay
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long69broad0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0≤11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·have ep:e≤k+w:=by
    have nonneg:=zero h
    by_cases h0:k+w=0 <;> omega
   rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long69broad1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0≤11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ g-128 := by omega
 have h19 : 0 ≤ r-g := by omega
 have h20 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((11)*k+(11)*r+(-19)*e+(-2)*w+(-11)*g+(25)*i+(-30)*v+(11)*d) := by clear * - bad65;omega
 rcases h20 with h20|h20
 ·exact FQ.f9 _k7 14 bad h0 h16 h17 h19 h2 h20 h4 h6 h9
 ·exact FQ.f9 _k7 15 bad h0 h16 h17 h2 h20 h4 h6 h8 h9
private theorem long69broad2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0≤11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h20 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h22 : 0 ≤ d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 ≤ r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 ≤ k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h27 : 0 ≤ -e ∨ 0 ≤ r-3 ∨ 0 ≤ 1-r := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h29 : 0 ≤ r-1 ∨ 0 ≤ -e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h33 : 0 ≤ d-g ∨ 0 ≤ r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h35 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((11)*k+(11)*r+(-19)*e+(-2)*w+(-11)*g+(25)*i+(-30)*v+(11)*d) := by clear * - bad65;omega
 rcases h33 with h33|h33
 ·rcases h29 with h29|h29
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·rcases h27 with h27|h27|h27
    ·exact FQ.f9 _k7 16 bad h0 h19.2 h2 h24 h27 h29 h33 h9
    ·exact FQ.f9 _k7 17 bad h0 h19.2 h2 h24 h27 h33 h6 h9
    ·rcases h20 with h20|h20
     ·rcases lt_or_ge k (1) with hh5|hh5
      ·exact FQ.f5 _k3 1 h2 h29 h3 h35 hh2 hh5
      ·exact FQ.f8 _k6 3 bad h0 h19.2 h20 h22 h27 h6 hh5
     ·exact FQ.f1 _k0 1 h20 h27
   ·exact FQ.f9 _k7 18 bad h2 h29 h33 h35 h4 h6 h9 hh2
  ·exact FQ.f9 _k7 19 bad h2 h22 h23 h29 h33 h35 h8 h9
 ·exact FQ.f9 _k7 20 bad h0 h2 h22 h33 h35 h4 h6 h9
private theorem long69broad3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0≤11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ g-128 := by omega
 have h19 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h20 : 0 ≤ 2*r+i-4*v-w := by omega
 have h21 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h24 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h30 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 ≤ -1-((11)*k+(11)*r+(-19)*e+(-2)*w+(-11)*g+(25)*i+(-30)*v+(11)*d) := by clear * - bad65;omega
 rcases h30 with h30|h30
 ·rcases h25 with h25|h25|h25|h25|h25
  ·exact FQ.f10 _k9 11 bad h0 h10 h17 h19.1 h2 h20 h25 h30 h6 h9
  ·rcases h24 with h24|h24|h24
   ·exact FQ.f10 _k9 12 bad h0 h10 h17 h19.1 h2 h24 h30 h4 h6 h9
   ·exact FQ.f2 _k1 1 h24.2.1 h25
   ·exact FQ.f10 _k9 13 bad h0 h10 h17 h19.1 h2 h24.1 h30 h4 h6 h9
  ·exact FQ.f2 _k1 2 h16 h25
  ·exact FQ.f10 _k9 14 bad h0 h10 h16 h17 h19.1 h2 h25 h4 h6 h9
  ·exact FQ.f9 _k7 21 bad h0 h16 h17 h19.2 h20 h21 h25 h30 h6
 ·rcases h24 with h24|h24|h24
  ·exact FQ.f10 _k9 15 bad h0 h10 h17 h19.1 h2 h20 h21 h24 h6 h9
  ·exact FQ.f2 _k1 3 h24.2.2 h30
  ·exact FQ.f2 _k1 3 h24.2.2 h30
theorem frllbroad69 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:4≤l) :
  0≤11*k+11*r-19*e-2*w-11*g+25*i-30*v+11*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact long69broad0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact long69broad1 st an dv16 te par dp ge ve gr far fd wf wc gp pd pt
 ·exact long69broad2 st an dv16 te par dp ge ve kn vr lg gp pd pt
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact long69broad3 st an dv16 te par dp ge ve wm wv va wp bl gp pd pt
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long71broad0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0≤11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·have ep:e≤k+w:=by
    have nonneg:=zero h
    by_cases h0:k+w=0 <;> omega
   rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long71broad1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0≤11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ g-128 := by omega
 have h19 : 0 ≤ r-g := by omega
 have h20 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((11)*k+(11)*r+(-22)*e+(-2)*w+(-11)*g+(23)*i+(-28)*v+(11)*d) := by clear * - bad65;omega
 rcases h20 with h20|h20
 ·exact FQ.f9 _k7 22 bad h0 h16 h17 h19 h2 h20 h4 h6 h9
 ·exact FQ.f9 _k7 23 bad h0 h16 h17 h2 h20 h4 h6 h8 h9
private theorem long71broad2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0≤11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h19 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h20 : 0 ≤ -v ∨ 0 ≤ r-2 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h21 : 0 ≤ r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h22 : 0 ≤ d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 ≤ r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 ≤ k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h27 : 0 ≤ -e ∨ 0 ≤ r-3 ∨ 0 ≤ 1-r := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h29 : 0 ≤ r-1 ∨ 0 ≤ -e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h33 : 0 ≤ d-g ∨ 0 ≤ r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h35 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((11)*k+(11)*r+(-22)*e+(-2)*w+(-11)*g+(23)*i+(-28)*v+(11)*d) := by clear * - bad65;omega
 rcases h33 with h33|h33
 ·rcases h29 with h29|h29
  ·rcases lt_or_ge i (1) with hh2|hh2
   ·rcases h27 with h27|h27|h27
    ·exact FQ.f9 _k7 24 bad h0 h2 h24 h27 h29 h33 h35 h9
    ·exact FQ.f9 _k7 25 bad h0 h2 h24 h27 h33 h35 h6 h9
    ·rcases lt_or_ge k (1) with hh4|hh4
     ·exact FQ.f5 _k3 1 h2 h29 h3 h35 hh2 hh4
     ·rcases h20 with h20|h20
      ·exact FQ.f8 _k6 4 bad h0 h19.2 h20 h22 h27 h6 hh4
      ·exact FQ.f1 _k0 1 h20 h27
   ·exact FQ.f9 _k7 26 bad h2 h29 h33 h35 h4 h6 h9 hh2
  ·exact FQ.f9 _k7 27 bad h2 h22 h23 h29 h33 h35 h8 h9
 ·exact FQ.f9 _k7 28 bad h2 h21 h22 h33 h35 h4 h6 h9
private theorem long71broad3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) :
  0≤11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h15 : 0 ≤ k-r+w-16*((k-r+w)/16) ∧ 0 ≤ -(k-r+w-16*((k-r+w)/16)) := by clear * - pt;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ g-128 := by omega
 have h19 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h20 : 0 ≤ 2*r+i-4*v-w := by omega
 have h21 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h24 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h30 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 ≤ -1-((11)*k+(11)*r+(-22)*e+(-2)*w+(-11)*g+(23)*i+(-28)*v+(11)*d) := by clear * - bad65;omega
 rcases h30 with h30|h30
 ·rcases h25 with h25|h25|h25|h25|h25
  ·exact FQ.f10 _k9 16 bad h0 h10 h17 h19.1 h2 h21 h25 h30 h6 h9
  ·rcases h24 with h24|h24|h24
   ·exact FQ.f10 _k9 16 bad h0 h10 h17 h19.1 h2 h21 h24 h30 h6 h9
   ·exact FQ.f2 _k1 1 h24.2.1 h25
   ·exact FQ.f10 _k9 17 bad h0 h10 h17 h19.1 h2 h24.1 h3 h30 h6 h9
  ·exact FQ.f2 _k1 2 h16 h25
  ·exact FQ.f10 _k9 18 bad h0 h10 h16 h17 h19.1 h2 h25 h6 h9
  ·rcases lt_or_ge ((r-e)/2) (43) with hh2|hh2
   ·exact FQ.f10 _k9 19 bad h11.2 h16 h17 h19.2 h20 h25 h3 h30 h6 hh2
   ·rcases lt_or_ge v (1) with hh3|hh3
    ·rcases lt_or_ge k (92) with hh4|hh4
     ·exact FQ.f9 _k7 29 bad h11.1 h16 h20 h21 h25 h4 hh2 hh3 hh4
     ·rcases lt_or_ge ((k-r+w)/16) (12) with hh5|hh5
      ·exact FQ.f10 _k9 20 bad h0 h11.1 h15.2 h16 h25 h6 hh2 hh3 hh4 hh5
      ·exact FQ.f10 _k9 21 bad h0 h15.1 h16 h19.2 h21 h25 h3 h30 h6 hh5
    ·exact FQ.f9 _k7 30 bad h0 h16 h17 h19.2 h21 h25 h30 h6 hh3
 ·rcases h24 with h24|h24|h24
  ·exact FQ.f10 _k9 22 bad h0 h10 h17 h19.1 h2 h20 h21 h24 h6 h9
  ·exact FQ.f2 _k1 3 h24.2.2 h30
  ·exact FQ.f2 _k1 3 h24.2.2 h30
theorem frllbroad71 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:4≤l) :
  0≤11*k+11*r-22*e-2*w-11*g+23*i-28*v+11*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact long71broad0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact long71broad1 st an dv16 te par dp ge ve gr far fd wf wc gp pd pt
 ·exact long71broad2 st an dv16 te par dp ge ve kn vr lg gp pd pt
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 exact long71broad3 st an dv16 te par dp ge ve wm wv va wp bl gp pd pt
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long69deep0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤16*k+16*r-32*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long69deep1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤16*k+16*r+6*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(6)*e+(-3)*w+(-16)*g+(32)*i+(-45)*v+(16)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·exact FQ.f9 _k7 31 bad h0 h16 h18 h2 h20 h21 h4 h5 h9
 ·exact FQ.f9 _k8 0 bad h0 h16 h18 h2 h21 h4 h5 h8 h9
private theorem long69deep2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤16*k+16*r+6*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 ≤ r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 ≤ r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25 : 0 ≤ k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 ≤ d-g ∨ 0 ≤ r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(6)*e+(-3)*w+(-16)*g+(32)*i+(-45)*v+(16)*d) := by clear * - bad65;omega
 rcases h34 with h34|h34
 ·exact FQ.f9 _k8 1 bad h2 h22 h24 h25 h34 h36 h5 h9
 ·exact FQ.f9 _k8 2 bad h0 h2 h22 h34 h36 h4 h5 h9
private theorem long69deep3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤16*k+16*r+6*e-3*w-16*g+32*i-45*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 ≤ -1-((16)*k+(16)*r+(6)*e+(-3)*w+(-16)*g+(32)*i+(-45)*v+(16)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·exact FQ.f10 _k9 23 bad h0 h10 h18 h2 h20.1 h21 h22 h25 h5 h9
 ·rcases h31 with h31|h31
  ·rcases h26 with h26|h26|h26|h26|h26
   ·exact FQ.f2 _k1 4 h18 h25.2.1 h26
   ·exact FQ.f2 _k1 1 h25.2.1 h26
   ·exact FQ.f2 _k1 2 h16 h26
   ·exact FQ.f10 _k9 24 bad h0 h10 h16 h18 h2 h20.1 h26 h4 h5 h9
   ·exact FQ.f9 _k8 3 bad h0 h16 h20.2 h21 h22 h26 h31 h5
  ·exact FQ.f2 _k1 3 h25.2.2 h31
 ·exact FQ.f10 _k9 25 bad h0 h10 h18 h2 h20.1 h21 h22 h25.1 h5 h9
theorem frlldeep69 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=6) :
  0≤16*k+16*r-32*e-3*w-16*g+32*i-45*v+16*((2:ℤ)^l*D)+38*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-64≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long69deep0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long69deep1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k6 5 z pay
 ·have pay:=long69deep2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k6 5 z pay
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=long69deep3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 exact _P fun z=>FQ.f8 _k6 5 z pay
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long71deep0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤461*k+461*r-922*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long71deep1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤461*k+461*r-263*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((461)*k+(461)*r+(-263)*e+(-87)*w+(-461)*g+(1185)*i+(-1207)*v+(461)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·exact FQ.f9 _k8 4 bad h0 h16 h18 h2 h20 h21 h4 h6 h9
 ·exact FQ.f9 _k8 5 bad h0 h16 h18 h2 h21 h4 h6 h8 h9
private theorem long71deep2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤461*k+461*r-263*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 ≤ r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23 : 0 ≤ d+r+2*i-g-e := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 ≤ r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25 : 0 ≤ k+i-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 ≤ d-g ∨ 0 ≤ r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((461)*k+(461)*r+(-263)*e+(-87)*w+(-461)*g+(1185)*i+(-1207)*v+(461)*d) := by clear * - bad65;omega
 rcases h34 with h34|h34
 ·exact FQ.f9 _k8 6 bad h2 h22 h23 h24 h25 h34 h8 h9
 ·exact FQ.f9 _k8 7 bad h0 h2 h23 h34 h36 h4 h5 h9
private theorem long71deep3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤461*k+461*r-263*e-87*w-461*g+1185*i-1207*v+461*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+64 := by clear * - db;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 ≤ -1-((461)*k+(461)*r+(-263)*e+(-87)*w+(-461)*g+(1185)*i+(-1207)*v+(461)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·exact FQ.f10 _k9 26 bad h0 h10 h18 h2 h20.1 h21 h22 h25 h6 h9
 ·rcases h31 with h31|h31
  ·rcases h26 with h26|h26|h26|h26|h26
   ·exact FQ.f2 _k1 4 h18 h25.2.1 h26
   ·exact FQ.f2 _k1 1 h25.2.1 h26
   ·exact FQ.f2 _k1 2 h16 h26
   ·exact FQ.f10 _k9 27 bad h0 h10 h16 h18 h2 h20.1 h26 h4 h6 h9
   ·rcases lt_or_ge r (342) with hh3|hh3
    ·exact FQ.f9 _k8 8 bad h10 h16 h18 h20.2 h26 h3 h31 h6 hh3
    ·rcases lt_or_ge ((r-e)/2) (171) with hh4|hh4
     ·exact FQ.f3 _k2 0 h11.2 h6 hh3 hh4
     ·rcases lt_or_ge a (2) with hh5|hh5
      ·exact FQ.f10 _k9 28 bad h0 h11.1 h17 h20.2 h25.2.1 h26 h31 hh4 hh5
      ·rcases lt_or_ge r (343) with hh6|hh6
       ·exact FQ.f10 _k9 29 bad h11.1 h16 h18 h20.2 h26 h3 h31 hh4 hh5 hh6
       ·rcases h23 with h23|h23
        ·exact FQ.f8 _k6 6 bad h0 h17 h22 h23 h25.2.1 h26 h6 hh6
        ·exact FQ.f1 _k0 0 h23.2 hh5
  ·exact FQ.f2 _k1 3 h25.2.2 h31
 ·exact FQ.f10 _k9 30 bad h0 h10 h18 h2 h20.1 h21 h22 h25.1 h6 h9
theorem frlldeep71 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=6) :
  0≤461*k+461*r-922*e-87*w-461*g+1185*i-1207*v+461*((2:ℤ)^l*D)+659*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-64≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long71deep0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long71deep1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k6 7 z pay
 ·have pay:=long71deep2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k6 7 z pay
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=long71deep3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 exact _P fun z=>FQ.f8 _k6 7 z pay
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long69low0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-32≤d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0≤21*k+21*r-42*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long69low1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-32≤d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0≤21*k+21*r+6*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-256 := by clear * - gp ge;omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((21)*k+(21)*r+(6)*e+(-4)*w+(-21)*g+(28)*i+(-58)*v+(21)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·exact FQ.f9 _k8 9 bad h0 h16 h18 h2 h20 h21 h4 h5 h9
 ·exact FQ.f9 _k8 10 bad h0 h16 h18 h2 h21 h4 h5 h8 h9
private theorem long69low2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-32≤d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0≤21*k+21*r+6*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 ≤ r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 ≤ r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 ≤ d-g ∨ 0 ≤ r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((21)*k+(21)*r+(6)*e+(-4)*w+(-21)*g+(28)*i+(-58)*v+(21)*d) := by clear * - bad65;omega
 rcases h34 with h34|h34
 ·exact FQ.f9 _k8 11 bad h2 h22 h24 h34 h36 h5 h7 h9
 ·exact FQ.f9 _k8 12 bad h0 h2 h22 h34 h36 h4 h5 h9
private theorem long69low3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-32≤d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0≤21*k+21*r+6*e-4*w-21*g+28*i-58*v+21*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h12 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+32 := by clear * - db;omega
 have h18 : 0 ≤ g-256 := by clear * - gp ge;omega
 have h19 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 ≤ -1-((21)*k+(21)*r+(6)*e+(-4)*w+(-21)*g+(28)*i+(-58)*v+(21)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·exact FQ.f10 _k9 31 bad h10 h18 h2 h20.1 h21 h22 h25 h4 h5 h9
 ·rcases h31 with h31|h31
  ·rcases lt_or_ge r (171) with hh3|hh3
   ·exact FQ.f5 _k3 2 h10 h18 h3 h31 h4 hh3
   ·rcases h26 with h26|h26|h26|h26|h26
    ·exact FQ.f2 _k1 5 h18 h25.2.1 h26
    ·exact FQ.f2 _k1 1 h25.2.1 h26
    ·exact FQ.f2 _k1 2 h16 h26
    ·exact FQ.f10 _k10 0 bad h10 h16 h18 h2 h20.1 h26 h3 h4 h5 h9
    ·rcases lt_or_ge ((r-e)/2) (86) with hh5|hh5
     ·rcases lt_or_ge i (1) with hh6|hh6
      ·exact FQ.f10 _k10 1 bad h11.2 h16 h18 h20.2 h22 h26 h3 h31 hh5 hh6
      ·rcases lt_or_ge w (343) with hh7|hh7
       ·exact FQ.f9 _k8 13 bad h11.2 h16 h18 h26 h4 hh3 hh5 hh6 hh7
       ·exact FQ.f8 _k6 8 h11.2 h17 h22 h25.2.1 h3 h4 h6 hh5 hh7
     ·rcases lt_or_ge (a/2) (2) with hh6|hh6
      ·rcases lt_or_ge (a/2) (1) with hh7|hh7
       ·exact FQ.f11 _k11 0 bad h11.1 h12.2 h17 h20.2 h21 h25.2.1 h26 h31 h5 hh5 hh7
       ·rcases lt_or_ge k (182) with hh8|hh8
        ·rcases lt_or_ge i (1) with hh9|hh9
         ·exact FQ.f7 _k5 0 h11.1 h18 h22 h26 h5 hh5 hh8 hh9
         ·exact FQ.f11 _k11 1 bad h11.1 h12.2 h17 h20.2 h25.2.1 h26 h4 h5 hh5 hh6 hh9
        ·rcases h19 with h19|h19
         ·exact FQ.f10 _k10 2 bad h0 h12.1 h17 h19 h20.2 h25.2.1 h31 h5 hh7 hh8
         ·exact FQ.f11 _k11 2 bad h11.1 h12.2 h17 h19 h20.2 h21 h25.2.1 h26 h31 hh5 hh6
      ·rcases h23 with h23|h23
       ·exact FQ.f10 _k10 3 bad h12.1 h16 h17 h20.1 h22 h23 h26 h4 h5 hh6
       ·exact FQ.f2 _k1 6 h12.1 h23.2 hh6
  ·exact FQ.f2 _k1 3 h25.2.2 h31
 ·exact FQ.f10 _k10 4 bad h10 h18 h2 h20.1 h21 h22 h25.1 h4 h5 h9
theorem frlllow69 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=5) :
  0≤21*k+21*r-42*e-4*w-21*g+28*i-58*v+21*((2:ℤ)^l*D)+48*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:256∣g:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:256∣z:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:32∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:32∣k-r+w:=by
  have hu:32∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-32≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long69low0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long69low1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k6 9 z pay
 ·have pay:=long69low2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k6 9 z pay
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=long69low3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 exact _P fun z=>FQ.f8 _k6 9 z pay
end ProximityPrize.SubmissionBinaryLower.T60

set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long71low0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-32≤d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0≤83*k+83*r-166*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long71low1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-32≤d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0≤83*k+83*r+67*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-256 := by clear * - gp ge;omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((83)*k+(83)*r+(67)*e+(-16)*w+(-83)*g+(99)*i+(-202)*v+(83)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·exact FQ.f9 _k8 14 bad h0 h16 h18 h2 h20 h21 h4 h5 h9
 ·exact FQ.f9 _k8 15 bad h0 h16 h18 h2 h21 h4 h5 h8 h9
private theorem long71low2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-32≤d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0≤83*k+83*r+67*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h7 : 0 ≤ r := by clear * - rn;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h22 : 0 ≤ r+i-g+d := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24 : 0 ≤ r-3*v := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34 : 0 ≤ d-g ∨ 0 ≤ r-15 := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36 : 0 ≤ 3*k+3*i-r-4*v-b := by clear * - ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad : 0 ≤ -1-((83)*k+(83)*r+(67)*e+(-16)*w+(-83)*g+(99)*i+(-202)*v+(83)*d) := by clear * - bad65;omega
 rcases h34 with h34|h34
 ·exact FQ.f9 _k8 16 bad h2 h24 h34 h36 h5 h7 h9
 ·exact FQ.f9 _k8 17 bad h2 h22 h3 h34 h36 h4 h5 h9
private theorem long71low3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-32≤d) (gp:256∣g) (pd:32∣d) (pt:32∣k-r+w) :
  0≤83*k+83*r+67*e-16*w-83*g+99*i-202*v+83*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h6 : 0 ≤ 1-e := by clear * - eu;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h12 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by clear * - an;omega
 have h15 : 0 ≤ k-r+w-32*((k-r+w)/32) ∧ 0 ≤ -(k-r+w-32*((k-r+w)/32)) := by clear * - pt;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+32 := by clear * - db;omega
 have h18 : 0 ≤ g-256 := by clear * - gp ge;omega
 have h19 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h23 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_contra! bad65
 have bad : 0 ≤ -1-((83)*k+(83)*r+(67)*e+(-16)*w+(-83)*g+(99)*i+(-202)*v+(83)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·exact FQ.f10 _k10 5 bad h10 h18 h2 h20.1 h22 h25 h3 h4 h5 h9
 ·rcases h31 with h31|h31
  ·rcases lt_or_ge r (171) with hh3|hh3
   ·exact FQ.f5 _k3 2 h10 h18 h3 h31 h4 hh3
   ·rcases lt_or_ge ((k-r+w)/32) (12) with hh4|hh4
    ·rcases lt_or_ge ((r-e)/2) (86) with hh5|hh5
     ·rcases h26 with h26|h26|h26|h26|h26
      ·exact FQ.f2 _k1 5 h18 h25.2.1 h26
      ·exact FQ.f2 _k1 1 h25.2.1 h26
      ·exact FQ.f2 _k1 2 h16 h26
      ·exact FQ.f10 _k10 6 h10 h11.2 h18 h2 h20.1 h26 h3 h4 h6 h9 hh5
      ·rcases lt_or_ge i (1) with hh7|hh7
       ·exact FQ.f10 _k10 7 bad h11.2 h16 h18 h20.2 h26 h3 h31 hh3 hh5 hh7
       ·rcases lt_or_ge (a/2) (1) with hh8|hh8
        ·exact FQ.f11 _k11 3 bad h11.2 h12.2 h17 h20.2 h25.2.1 h26 h4 hh3 hh5 hh7 hh8
        ·exact FQ.f9 _k8 18 h11.2 h12.1 h18 h20.1 h22 h3 h4 h6 hh5 hh8
     ·rcases lt_or_ge k (182) with hh6|hh6
      ·rcases h26 with h26|h26|h26|h26|h26
       ·exact FQ.f2 _k1 5 h18 h25.2.1 h26
       ·exact FQ.f2 _k1 1 h25.2.1 h26
       ·exact FQ.f2 _k1 2 h16 h26
       ·exact FQ.f10 _k10 8 bad h10 h16 h18 h2 h20.1 h26 h3 h4 h5 h9
       ·rcases lt_or_ge i (1) with hh8|hh8
        ·exact FQ.f7 _k5 0 h11.1 h18 h22 h26 h5 hh5 hh6 hh8
        ·rcases lt_or_ge k (181) with hh9|hh9
         ·exact FQ.f8 _k6 10 h11.1 h18 h22 h26 h3 h4 h5 hh5 hh9
         ·exact FQ.f10 _k10 9 bad h11.1 h15.2 h17 h25.2.1 h4 h5 hh4 hh5 hh8 hh9
      ·rcases h19 with h19|h19
       ·exact FQ.f10 _k10 10 bad h0 h11.1 h15.2 h17 h19 h25.2.1 h5 hh4 hh5 hh6
       ·rcases h23 with h23|h23
        ·exact FQ.f9 _k8 19 bad h0 h11.1 h17 h19 h22 h23 h25.2.1 hh5 hh6
        ·rcases h26 with h26|h26|h26|h26|h26
         ·exact FQ.f2 _k1 5 h18 h25.2.1 h26
         ·exact FQ.f2 _k1 1 h25.2.1 h26
         ·exact FQ.f2 _k1 2 h16 h26
         ·exact FQ.f9 _k8 20 bad h0 h17 h19 h20.1 h23.1 h25.2.1 h26 h4 hh6
         ·exact FQ.f10 _k10 11 bad h11.1 h17 h19 h20.2 h21 h23.2 h25.2.1 h26 h31 hh5
    ·exact FQ.f9 _k8 21 bad h15.1 h17 h21 h22 h25.2.1 h3 h5 hh4
  ·exact FQ.f2 _k1 3 h25.2.2 h31
 ·exact FQ.f10 _k10 12 bad h10 h18 h2 h20.1 h21 h25.1 h3 h4 h5 h9
theorem frlllow71 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=5) :
  0≤83*k+83*r-166*e-16*w-83*g+99*i-202*v+83*((2:ℤ)^l*D)+233*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:256∣g:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:256∣z:=dvd_trans (show (2:ℤ)^8∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:32∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:32∣k-r+w:=by
  have hu:32∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-32≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long71low0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long71low1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k6 11 z pay
 ·have pay:=long71low2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f8 _k6 11 z pay
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=long71low3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 exact _P fun z=>FQ.f8 _k6 11 z pay
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option linter.all false

set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 4000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem long68narrow0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r-106*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long68narrow1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((53)*k+(53)*r+(36)*e+(-10)*w+(-53)*g+(63)*i+(0)*b+(-212)*v+(53)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·exact FQ.f9 _k8 22 bad h0 h16 h18 h2 h20 h21 h4 h5 h9
 ·exact FQ.f9 _k8 23 bad h0 h16 h18 h2 h21 h4 h5 h8 h9
private theorem long68narrow2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have dd:d+r+2*i-g-e≥0:=by omega
 clear * - ii vn iv en eu er rn k0 so bn kn lg dd gp pd ve vr
 by_cases tv:v=1
 ·by_cases kr:k≤3
  ·have lim:r≤5:=by omega
   have dg:g≤d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  have par:1≤d+r-g:=by clear * - lg ii iv tv er ve gp pd;omega
  omega
 by_cases ti:i=1
 ·by_cases kr:k≤0
  ·have lim:r≤3:=by omega
   have dg:g≤d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  omega
 omega
private theorem long68narrow3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤53*k+53*r+36*e-10*w-53*g+63*i+0*b-212*v+53*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h15 : 0 ≤ k-r+w-64*((k-r+w)/64) ∧ 0 ≤ -(k-r+w-64*((k-r+w)/64)) := by clear * - pt;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+64 := by clear * - db;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h19 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_cases tv:v=1
 ·have a1:=va tv
  have e1:=ve tv
  clear * - tv a1 e1 gp pt ge wm wv so db ii iv bn pd bl
  by_cases g2:g≤512
  ·have g1:g=512:=by omega
   have div:k-r+w≤576 ∨ 704≤k-r+w ∨ 0≤d:=by clear * - bl g1 db pd;omega
   clear bl
   rcases div with h|h|h <;>omega
  omega
 have nv:v=0:=by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((53)*k+(53)*r+(36)*e+(-10)*w+(-53)*g+(63)*i+(0)*b+(-212)*v+(53)*d) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·exact FQ.f10 _k10 13 bad nv so bn h10 h18 h20.1 h22 h25 h4 h5
 ·rcases h31 with h31|h31
  ·rcases lt_or_ge ((k-r+w)/64) (12) with hh2|hh2
   ·rcases h26 with h26|h26|h26|h26|h26
    ·exact FQ.f2 _k1 4 h18 h25.2.1 h26
    ·exact FQ.f2 _k1 1 h25.2.1 h26
    ·exact FQ.f2 _k1 2 h16 h26
    ·exact FQ.f10 _k10 14 bad nv so bn h10 h16 h18 h20.1 h26 h4 h5
    ·rcases lt_or_ge ((r-e)/2) (171) with hh5|hh5
     ·exact FQ.f11 _k11 4 bad nv h10 h11.2 h16 h18 h21 h26 h31 h4 hh5
     ·rcases h19 with h19|h19
      ·rcases lt_or_ge k (362) with hh7|hh7
       ·exact FQ.f8 _k6 12 h11.1 h18 h22 h26 h3 h4 h5 hh5 hh7
       ·rcases lt_or_ge i (1) with hh8|hh8
        ·rcases lt_or_ge k (363) with hh9|hh9
         ·exact FQ.f8 _k6 13 h18 h20.2 h22 h26 h3 h31 h5 hh8 hh9
         ·exact FQ.f10 _k10 15 bad nv h17 h20.2 h25.2.1 h26 h31 h5 hh8 hh9
        ·exact FQ.f11 _k11 5 bad nv h11.1 h15.2 h17 h25.2.1 h5 hh2 hh5 hh7 hh8
      ·exact FQ.f10 _k10 16 bad nv h11.1 h17 h19 h22 h25.2.1 h26 hh5
   ·exact FQ.f10 _k10 17 bad nv h15.1 h17 h21 h22 h25.2.1 h5 hh2
  ·exact FQ.f2 _k1 3 h25.2.2 h31
 ·exact FQ.f10 _k10 18 bad nv so bn h10 h18 h20.1 h22 h25.1 h4 h5
theorem frllnarrow68 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=6) :
  0≤53*k+53*r-106*e-10*w-53*g+63*i+0*b-212*v+53*((2:ℤ)^l*D)+142*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-64≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  exact long68narrow0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long68narrow1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f9 _k8 24 z pay
 ·have pay:=long68narrow2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f9 _k8 24 z pay
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=long68narrow3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by omega : 0<g)]
 exact _P fun z=>FQ.f9 _k8 24 z pay
private theorem long71reserve0 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (g0:g=0) (wi:w≤r+i) (zero:w<0 → -w≤k) (z3:v=1 → 2≤r∧w≤0∧(w<0 → 1-w≤k)) (zl : -(k-r+w)≤d∨k-r+w≤d) (node:(i=1 ∨ v=1) → e=0) (sharp:r=1 → w=1 → k≤1) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤26*k+26*r-52*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low: i=0 → r=1 → w≤0:=by
  intro i0 r0
  clear * - i0 r0 wi sharp te so bn vn
  omega
 clear * - ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0 ∧ v=0 ∨ e=0:=by omega
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1 <;> omega
  ·omega
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0 <;> omega
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e≤k:=by by_cases z:k=0 <;> omega
    omega
   ·by_cases n:k<0
    ·have pw:1≤w:=by omega
     omega
    ·omega
private theorem long71reserve1 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (gr:g≤r) (far:2*g≤w+r∨2*g-i≤r) (fd:5*g≤4*r∨2*g≤w+r) (wf:w≤r+i∨w=2*g+a-r) (wc:w≤2*r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤26*k+26*r+108*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0 : 0 ≤ i := by clear * - ii;omega
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h8 : 0 ≤ k+i := by clear * - k0;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h20 : 0 ≤ r-g := by omega
 have h21 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((26)*k+(26)*r+(108)*e+(-5)*w+(-26)*g+(31)*i+(0)*b+(-104)*v+(26)*d) := by clear * - bad65;omega
 rcases h21 with h21|h21
 ·exact FQ.f9 _k8 25 bad h0 h16 h18 h2 h20 h21 h4 h5 h9
 ·exact FQ.f9 _k8 26 bad h0 h16 h18 h2 h21 h4 h5 h8 h9
private theorem long71reserve2 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1 → e=1) (kn:k=r-w) (vr:v=1 → 2≤r) (lg:g-d≤r+i) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) :
  0≤26*k+26*r+108*e-5*w-26*g+31*i+0*b-104*v+26*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have dd:d+r+2*i-g-e≥0:=by omega
 clear * - ii vn iv en eu er rn k0 so bn kn lg dd gp pd ve vr
 by_cases tv:v=1
 ·by_cases kr:k≤3
  ·have lim:r≤5:=by omega
   have dg:g≤d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  have par:1≤d+r-g:=by clear * - lg ii iv tv er ve gp pd;omega
  omega
 by_cases ti:i=1
 ·by_cases kr:k≤0
  ·have lim:r≤3:=by omega
   have dg:g≤d:=by clear * - lg ii iv vn lim gp pd;omega
   omega
  omega
 omega
private theorem long71reserve3 (st:Site i b v k r e w) (an:0≤a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g∧(k-r+w)%4=0∧(0<g → -g≤8*d))
  (ge:4≤g) (ve:v=1→e=1) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (va:v=1→a=1) (wp:5*w≤4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g → (8*d = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*d = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (d = -2∧g≤40∧(k-r+w)%4=2)) (db:-64≤d) (gp:512∣g) (pd:64∣d) (pt:64∣k-r+w) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i+a+e≤cash) :
  0≤26*k+26*r+108*e-5*w-26*g+31*i+0*b-104*v+26*d+cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2 : 0 ≤ b := by clear * - bn;omega
 have h3 : 0 ≤ v := by clear * - vn;omega
 have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
 have h5 : 0 ≤ e := by clear * - en;omega
 have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
 have h10 : 0 ≤ a := by clear * - an;omega
 have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
 have h15 : 0 ≤ k-r+w-64*((k-r+w)/64) ∧ 0 ≤ -(k-r+w-64*((k-r+w)/64)) := by clear * - pt;omega
 have h16 : 0 ≤ g+8*d := by clear * - dp ge;omega
 have h17 : 0 ≤ d+64 := by clear * - db;omega
 have h18 : 0 ≤ g-512 := by clear * - gp ge;omega
 have h19 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
 have h20 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
 have h21 : 0 ≤ 2*r+i-4*v-w := by omega
 have h22 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
 have h25 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g ∧ 0 ≤ -8*d-g ∧ 0 ≤ g-3*(g/3)-1 ∨ 0 ≤ 16*d+g ∧ 0 ≤ -16*d-g ∧ 0 ≤ g-3*(g/3)-1 := by clear * - bl pd;omega
 have h26 : 0 ≤ g+24*d ∨ 0 ≤ 8*d+g-1 ∨ 0 ≤ -8*d-g-1 ∨ 0 ≤ 9*g-8*(k-r+w) ∨ 0 ≤ 8*(k-r+w)-11*g := by clear * - bl pd;omega
 have h31 : 0 ≤ 3*r-2*g-a+2*i-3*v-1 ∨ 0 ≤ 3*(g/3)-g := by
  by_cases cap : 0 ≤ 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0∧v=0∧w=2*r:=by clear * - cap wm wv ii vn;omega
  have small:a+e≤1:=by clear * - wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear * - wm ie;omega
  have eq:a=e:=by clear * - er par small an en;omega
  have ze:a=0∧e=0:=by clear * - eq small an en;omega
  right
  clear * - ze wm ie
  omega
 by_cases tv:v=1
 ·have a1:=va tv
  have e1:=ve tv
  clear * - pos floor tv a1 e1 gp pt ge wm wv so db ii iv bn pd bl
  by_cases g2:g≤512
  ·have g1:g=512:=by omega
   have div:k-r+w≤576 ∨ 704≤k-r+w ∨ 0≤d:=by clear * - bl g1 db pd;omega
   clear bl
   rcases div with h|h|h <;>omega
  omega
 have nv:v=0:=by omega
 by_contra! bad65
 have bad : 0 ≤ -1-((26)*k+(26)*r+(108)*e+(-5)*w+(-26)*g+(31)*i+(0)*b+(-104)*v+(26)*d+cash) := by clear * - bad65;omega
 rcases h25 with h25|h25|h25
 ·exact FQ.f11 _k11 6 bad pos h10 h20.1 h22 h18 h4 nv so bn h25 h5
 ·rcases h31 with h31|h31
  ·rcases lt_or_ge ((k-r+w)/64) (12) with hh2|hh2
   ·rcases h26 with h26|h26|h26|h26|h26
    ·exact FQ.f2 _k1 4 h18 h25.2.1 h26
    ·exact FQ.f2 _k1 1 h25.2.1 h26
    ·exact FQ.f2 _k1 2 h16 h26
    ·exact FQ.f11 _k11 7 bad pos h10 h20.1 h18 h4 nv so bn h16 h26 h5
    ·rcases lt_or_ge ((r-e)/2) (171) with hh5|hh5
     ·exact FQ.f12 _k12 0 bad floor h10 h18 h4 nv h11.2 h16 h21 h26 h31 hh5
     ·rcases h19 with h19|h19
      ·rcases lt_or_ge k (362) with hh7|hh7
       ·exact FQ.f8 _k6 12 h11.1 h18 h22 h26 h3 h4 h5 hh5 hh7
       ·rcases lt_or_ge i (1) with hh8|hh8
        ·rcases lt_or_ge k (363) with hh9|hh9
         ·exact FQ.f8 _k6 13 h18 h20.2 h22 h26 h3 h31 h5 hh8 hh9
         ·exact FQ.f11 _k11 8 bad floor h20.2 h22 nv h25.1 h26 h31 h5 hh8 hh9
        ·exact FQ.f13 _k13 0 bad floor h20.2 nv h11.1 h15.2 h17 h25.2.1 h5 hh2 hh5 hh7
      ·exact FQ.f12 _k12 1 bad floor h10 h22 h4 nv h11.1 h19 h21 h25.1 h26 hh5
   ·exact FQ.f12 _k12 2 bad floor h20.2 h22 h4 nv h15.1 h17 h21 h25.2.1 h5 hh2
  ·exact FQ.f2 _k1 3 h25.2.2 h31
 ·exact FQ.f11 _k11 9 bad pos h10 h20.1 h22 h18 h4 nv so bn h25.1 h5
theorem frllreserve71 (node:g=0 → (i=1 ∨ v=1) → e=0) (sharp:g=0 → r=1 → w=1 → k≤1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4≤j) (hl:1≤l) (lj:l+3≤j) (h:2≤l) (mid:l=6) {cash:ℤ} (pos:0≤cash) (floor:8*k-4*w-34-31*i+a+e≤cash) :
  0≤26*k+26*r-52*e-5*w-26*g+31*i+0*b-104*v+26*((2:ℤ)^l*D)+160*(if 0<g then e else 0)+cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by omega
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 have de:=depth_of_log j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm: (2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  omega
 have gp:512∣g:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) gd
 have zp:512∣z:=dvd_trans (show (2:ℤ)^9∣2^j from pow_dvd_pow _ (by omega)) zd
 have pd:64∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
 have pt:64∣k-r+w:=by
  have hu:64∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)) _
  rw[ord] at hu
  omega
 have db:-64≤(2:ℤ)^l*D:=by rw[mid]; norm_num;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g),mul_zero,add_zero]
  have pay:=long71reserve0 st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
  exact _P fun z=>FQ.f10 _k10 19 z pay pos
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=long71reserve1 st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f10 _k10 20 z pay pos
 ·have pay:=long71reserve2 st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by omega : 0<g)]
  exact _P fun z=>FQ.f10 _k10 20 z pay pos
 have bl:24*((2:ℤ)^l*D) < -g → (8*((2:ℤ)^l*D) = -g∧g%3≠0∧(8*(k-r+w)≤9*g∨11*g≤8*(k-r+w))) ∨
   (16*((2:ℤ)^l*D) = -g∧g%3≠0∧(16*(k-r+w)≤21*g∨23*g≤16*(k-r+w))) ∨
   (((2:ℤ)^l*D) = -2∧g≤40∧(k-r+w)%4=2):=by
  intro bad
  have hb:=bad_log_of_powers j l g (2^l) u D (by omega) (.inl lj) rfl gd (by omega) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by omega,h2⟩)
 have pay:=long71reserve3 st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt pos floor
 rw[if_pos (by omega : 0<g)]
 exact _P fun z=>FQ.f10 _k10 21 z pay
end ProximityPrize.SubmissionBinaryLower.T60
end
