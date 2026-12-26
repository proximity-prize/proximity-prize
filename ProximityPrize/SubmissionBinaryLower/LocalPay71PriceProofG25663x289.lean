import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
namespace _FC570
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
abbrev v18:=FQ.E.v 18
abbrev v19:=FQ.E.v 19
abbrev z0:=FQ.E.k 0
abbrev z1:=FQ.E.k 1
def r0:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v0 v1)) (m 5065773702 v1)) (m (-29999997000) v2)) (m (-56999867) v3)) (m 17589901218 (s v4 v5))) (m (-17532885351) v6)) (m (-57007867) (s v7 v5))) (m 2651908758 v8)) (m 1394903185 v9)) (m 2038113812 v10)) (m 1660168856 v11)) (m 542416359 v12)) (m 1613552303 v13)) (m 276694793 v14)) z0
def r1:=L z0 v8
def r2:=L z0 v0
def r3:=L v1 v0
def r4:=L z0 v11
def r5:=L z0 v9
def r6:=L z0 v10
def r7:=L (s v15 v16) (a (m 2 v4) (m 2 v0))
def r8:=L z0 v5
def r9:=L (a v6 v5) (a v4 v0)
def r10:=L z0 (s v15 v16)
def r11:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def r12:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def r13:=E (a (s v3 v4) v7) z0
def r14:=L z0 v12
def r15:=L z0 v13
def r16:=L z0 v14
def r17:=L (k 256) v11
def r18:=L (m (-6) (k 256)) v14
def r19:=E (a (s v0 v1) v2) z0
def r20:=E (m 4 (a (s v0 v1) v2)) (k 256)
def r21:=L (m 2 (k 256)) (m 4 (a (s v0 v1) v2))
def r22:=E (m 4 (a (s v0 v1) v2)) (n (k 256))
def r23:=L (m 4 (a (s v0 v1) v2)) (m (-2) (k 256))
def r24:=L z0 v1
def r25:=L (a v2 v1) z1
def r26:=L z0 v3
def r27:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def r28:=L (s (m 2 v5) (m 2 v2)) v6
def r29:=L v5 (a v7 v2)
def r30:=E (m 4 (a (s v4 v7) v5)) (k 256)
def r31:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def r32:=L (k 2) v0
def r33:=L v0 z0
def r34:=L (n (k 256)) v12
def r35:=L (m (-2) (k 256)) v13
def r36:=L z0 v6
def r37:=L z0 v2
def r38:=L (a v0 v2) z1
def r39:=L z0 v4
def r40:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v15) v6) v9
def r41:=L (a v2 (m 3 v5)) v15
def r42:=E (m 4 (a (s v3 v4) v7)) (k 256)
def r43:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def r44:=L (m (-4) (k 256)) v14
def r45:=L v5 z1
def r46:=L (s (m 2 v7) (m 2 v0)) v15
def r47:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def r48:=L v15 (a (a (m 2 v4) v0) z1)
def r49:=L (m 2 v5) v10
def r50:=L (a (a v6 v0) v2) z1
def r51:=L v10 z0
def r52:=L v3 (s v15 (m 2 v7))
def r53:=L (a (s v0 (m 2 v1)) z1) v2
def r54:=L v2 (s v0 (m 2 v1))
def r55:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def r56:=L v15 z1
def r57:=L v3 (a (a (m 2 v4) v2) z1)
def r58:=L v5 (a v4 v2)
def r59:=E (m 4 (a (s v6 v4) v5)) (k 256)
def r60:=L z0 (a (a (a (a (s (s (m 2 v7) (m 5 (a (a (s (m 8 v6) (m 4 v5)) v3) v0))) (m 15 (s z1 v0))) (m 42 v2)) (k 21)) (m 15 v3)) (m 20 (s (a (m 3 (s z1 v0)) v1) (m 2 v2))))
def r61:=L v7 (k 351)
def r62:=L (s v4 v0) (m 2 (k 21))
def r63:=L (m 2 (a (k 21) z1)) (s v4 v6)
def r64:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def r65:=L (s v4 v6) (m 2 (k 21))
def r66:=L (a (k 351) z1) v9
def r67:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def r68:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def r69:=L (a v4 (m 2 v7)) (m 2 v15)
def r70:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def r71:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def r72:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def r73:=L v6 v4
def r74:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def r75:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def r76:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def r77:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def r78:=E (m 4 (a (s v4 v7) v5)) (m 2 (k 256))
def r79:=E (m 4 (a (s v0 v1) v2)) (m 2 (k 256))
def r80:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 256))
def r81:=L (m 3 (k 256)) (m 4 (a (s v4 v7) v5))
def r82:=L (m 3 (k 256)) (m 4 (a (s v0 v1) v2))
def r83:=L z0 v15
def r84:=L (m 3 (k 256)) (m 4 (a (s v3 v4) v7))
def r85:=L (m 4 (a (s v0 v1) v2)) (n (k 256))
def r86:=L v6 z1
def r87:=L (a v2 v5) z1
def r88:=L v5 (a v3 v0)
def r89:=L z0 (a (a v3 v7) v0)
def r90:=L (m 4 (a (s v3 v4) v7)) (n (k 256))
def r91:=L (n (k 256)) v13
def r92:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 256))
def r93:=L (a (m (-6) (k 256)) (m 0 (m 4 (a (s v3 v4) v7)))) v14
def r94:=L (k 256) v0
def r95:=L (m (-2) (k 256)) v1
def r96:=L (s v0 (k 256)) v2
def r97:=L (a (m (-6) (k 256)) (m 0 (m 4 (a (s v3 v4) v5)))) v6
def r98:=L (n (k 256)) v7
def r99:=L (s (m 2 v0) v8) v4
def r100:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v8 v9)) (m 5065773702 v9)) (m (-29999997000) v10)) (m (-56999867) v3)) (m 17589901218 (s v4 v11))) (m (-17532885351) v12)) (m (-57007867) (s v5 v11))) (m 2651908758 v2)) (m 30000005000 v12)) (m 1394903185 v13)) (m 2038113812 v14)) (m (-11160738234) v0)) (m 1660168856 v15)) (m 542416359 v7)) (m 1613552303 v1)) (m 276694793 v6)) z0
def r101:=L v9 v8
def r102:=L (a v10 v11) z1
def r103:=L (a v8 v10) v12
def r104:=L (m 4 (a (s v3 v4) v5)) z0
def r105:=L (a (s (m 4 v10) (m 3 v8)) v9) (s (m 2 v3) v5)
def r106:=L (a v8 v10) z1
def r107:=L (m 2 v11) v14
def r108:=L (m (-6) (k 256)) v3
def r109:=L (n (k 256)) v4
def r110:=L (s (m 2 v0) v5) v6
def r111:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v5 v7)) (m 5065773702 v7)) (m (-29999997000) v8)) (m (-56999867) v9)) (m 17589901218 (s v6 v10))) (m (-17532885351) v11)) (m (-57007867) (s v12 v10))) (m 2651908758 v2)) (m 30000005000 v11)) (m 1394903185 v13)) (m 2038113812 v14)) (m (-11160738234) v0)) (m 1660168856 v15)) (m 542416359 v4)) (m 1613552303 v1)) (m 276694793 v3)) z0
def r112:=L v7 v5
def r113:=L (a v5 v8) v11
def r114:=L (m 4 (a (s v9 v6) v12)) z0
def r115:=L (a (s (m 4 v8) (m 3 v5)) v7) (s (m 2 v9) v12)
def r116:=L (a v5 v8) z1
def r117:=L (m 2 v10) v14
def r118:=L (m 4 (a (s v0 v1) v2)) z0
def r119:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v0 v1)) (m 5065773702 v1)) (m (-29999997000) v2)) (m (-56999867) v3)) (m 17589901218 (s v4 v5))) (m (-17532885351) v6)) (m (-57007867) (s v7 v5))) (m 2651908758 v8)) (m 30000005000 v6)) (m 1394903185 v9)) (m 2038113812 v10)) (m (-11160738234) v11)) (m 1660168856 v12)) (m 542416359 v13)) (m 1613552303 v14)) (m 276694793 v15)) z0
def r120:=L (m (-2) (k 256)) v14
def r121:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def r122:=L (a v2 (m 3 v5)) v16
def r123:=L (s v11 (k 256)) v8
def r124:=L (a v0 v2) v6
def r125:=L (m 4 (a (s v3 v4) v7)) z0
def r126:=L (a (m 2 v11) v16) (a v7 v4)
def r127:=L (a (m (-6) (k 256)) (m 0 (m 4 (a (s v3 v4) v7)))) v15
def r128:=L (m (-6) (k 256)) v15
def r129:=L (s v0 (k 256)) v1
def r130:=L (m (-6) (k 256)) v2
def r131:=L (n (k 256)) v3
def r132:=L (s (m 2 v0) v4) v5
def r133:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v4 v6)) (m 5065773702 v6)) (m (-29999997000) v7)) (m (-56999867) v8)) (m 17589901218 (s v5 v9))) (m (-17532885351) v10)) (m (-57007867) (s v11 v9))) (m 2651908758 v1)) (m 30000005000 v10)) (m 1394903185 v12)) (m 2038113812 v13)) (m (-11160738234) v0)) (m 1660168856 v14)) (m 542416359 v3)) (m 1613552303 v15)) (m 276694793 v2)) z0
def r134:=L (a v7 v9) z1
def r135:=L (a v4 v7) v10
def r136:=E (m 4 (a (s v8 v5) v11)) (k 256)
def r137:=L (a (s (m 4 v7) (m 3 v4)) v6) (s (m 2 v8) v11)
def r138:=L (a v4 v7) z1
def r139:=L (m 2 v9) v13
def r140:=L (m 2 (k 256)) v0
def r141:=E v0 (k 256)
def r142:=L (s (m 2 v11) v0) v4
def r143:=L (m 2 (k 256)) v11
def r144:=E v8 v11
def r145:=E v11 (m 3 (k 256))
def r146:=L (m 2 v11) (m 3 v8)
def r147:=L (m 4 (k 256)) v0
def r148:=L (m 4 (k 256)) v1
def r149:=L (m (-2) (k 256)) v2
def r150:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v5 v7)) (m 5065773702 v7)) (m (-29999997000) v8)) (m (-56999867) v9)) (m 17589901218 (s v6 v10))) (m (-17532885351) v11)) (m (-57007867) (s v12 v10))) (m 2651908758 v1)) (m 30000005000 v11)) (m 1394903185 v13)) (m 2038113812 v14)) (m (-11160738234) v0)) (m 1660168856 v15)) (m 542416359 v4)) (m 1613552303 v2)) (m 276694793 v3)) z0
def r151:=E (m 4 (a (s v9 v6) v12)) (k 256)
def r152:=L (m 4 (k 256)) v11
def r153:=L (m 4 (k 256)) v8
def r154:=L (m 4 (a (s v0 v1) v2)) (k 256)
def r155:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def r156:=L v11 v4
def r157:=L (a (k 256) v6) v4
def r158:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v16) v6) v9
def r159:=L v7 v4
def r160:=L (m 5 (k 256)) (m 4 (a (s v0 v1) v2))
def r161:=L (m 5 (k 256)) (m 4 (a (s v3 v4) v7))
def r162:=L (m 7 (k 256)) (m 4 (a (s v0 v1) v2))
def r163:=L (m 7 (k 256)) (m 4 (a (s v3 v4) v7))
def r164:=L v1 (k 256)
def r165:=L (n (k 256)) v2
def r166:=L (m (-2) (k 256)) v3
def r167:=L (a v4 (m 3 v5)) v6
def r168:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v7 v8)) (m 5065773702 v8)) (m (-29999997000) v4)) (m (-56999867) v9)) (m 17589901218 (s v10 v5))) (m (-17532885351) v11)) (m (-57007867) (s v12 v5))) (m 2651908758 v13)) (m 30000005000 v11)) (m 1394903185 v14)) (m 2038113812 v15)) (m (-11160738234) v0)) (m 1660168856 v16)) (m 542416359 v17)) (m 1613552303 v2)) (m 276694793 v3)) z0
def r169:=L v8 v7
def r170:=L (m 4 (s (s (a v6 (m 2 v0)) v12) v10)) v1
def r171:=L (m 3 v12) (s (a (m 2 v10) (m 3 v7)) (m 4 v4))
def r172:=L (a v7 v4) v11
def r173:=L z0 v16
def r174:=L z0 v17
def r175:=E v9 (s v10 v12)
def r176:=L (m 2 (k 256)) v2
def r177:=L (a v3 (m 3 v4)) v5
def r178:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v6 v7)) (m 5065773702 v7)) (m (-29999997000) v3)) (m (-56999867) v8)) (m 17589901218 (s v9 v4))) (m (-17532885351) v10)) (m (-57007867) (s v11 v4))) (m 2651908758 v12)) (m 30000005000 v10)) (m 1394903185 v13)) (m 2038113812 v14)) (m (-11160738234) v0)) (m 1660168856 v15)) (m 542416359 v2)) (m 1613552303 v16)) (m 276694793 v17)) z0
def r179:=L v7 v6
def r180:=L (m 4 (s (s (a v5 (m 2 v0)) v11) v9)) v1
def r181:=L (m 3 v11) (s (a (m 2 v9) (m 3 v6)) (m 4 v3))
def r182:=L (a v6 v3) v10
def r183:=L (m 0 (k 256)) v17
def r184:=E v8 (s v9 v11)
def r185:=L (k 256) v2
def r186:=L (m 2 (k 256)) v3
def r187:=L (m 3 (k 256)) v4
def r188:=L (a v5 (m 3 v6)) v7
def r189:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v8 v9)) (m 5065773702 v9)) (m (-29999997000) v5)) (m (-56999867) v10)) (m 17589901218 (s v11 v6))) (m (-17532885351) v12)) (m (-57007867) (s v13 v6))) (m 2651908758 v14)) (m 30000005000 v12)) (m 1394903185 v15)) (m 2038113812 v16)) (m (-11160738234) v0)) (m 1660168856 v17)) (m 542416359 v3)) (m 1613552303 v2)) (m 276694793 v4)) z0
def r190:=L (m 4 (s (s (a v7 (m 2 v0)) v13) v11)) v1
def r191:=L (m 3 v13) (s (a (m 2 v11) (m 3 v8)) (m 4 v5))
def r192:=L (a v8 v5) v12
def r193:=E v10 (s v11 v13)
def r194:=E v3 (s v4 v7)
def r195:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def r196:=L v17 (k 256)
def r197:=L (m 4 (s (s (a v16 (m 2 v11)) v7) v4)) v17
def r198:=L (m 4 (k 256)) v13
def r199:=L (m 3 (k 256)) v14
def r200:=L (m 15 (k 256)) v15
def r201:=L (n (k 256)) v14
def r202:=L v16 (k 256)
def r203:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def r204:=L (m (-2) (k 256)) v15
def r205:=L (m 2 (k 256)) v13
def r206:=L (m 0 (k 256)) v15
def r207:=L (k 256) v14
def r208:=L (m 3 (k 256)) v15
def r209:=L (m 4 v0) v1
def r210:=L v1 (m 2 (k 256))
def r211:=L v1 (m 3 (k 256))
def r212:=L (m 3 (k 256)) v1
def r213:=L (m 15 (k 256)) v2
def r214:=L v3 (k 256)
def r215:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v7 v8)) (m 5065773702 v8)) (m (-29999997000) v4)) (m (-56999867) v9)) (m 17589901218 (s v10 v5))) (m (-17532885351) v11)) (m (-57007867) (s v12 v5))) (m 2651908758 v13)) (m 30000005000 v11)) (m 1394903185 v14)) (m 2038113812 v15)) (m (-11160738234) v0)) (m 1660168856 v16)) (m 542416359 v17)) (m 1613552303 v1)) (m 276694793 v2)) z0
def r216:=L (m 4 (s (s (a v6 (m 2 v0)) v12) v10)) v3
def r217:=L (m 4 v0) v17
def r218:=L (m 4 v11) v13
def r219:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v7 v8)) (m 5065773702 v8)) (m (-29999997000) v4)) (m (-56999867) v9)) (m 17589901218 (s v10 v5))) (m (-17532885351) v11)) (m (-57007867) (s v12 v5))) (m 2651908758 v13)) (m 30000005000 v11)) (m 1394903185 v14)) (m 2038113812 v15)) (m (-11160738234) v0)) (m 1660168856 v16)) (m 542416359 v2)) (m 1613552303 v17)) (m 276694793 v3)) z0
def r220:=L v17 (m 2 (k 256))
def r221:=L v16 (m 2 (k 256))
def r222:=L (m 3 (k 256)) v2
def r223:=L (m 15 (k 256)) v3
def r224:=L (m (-2) (k 256)) v4
def r225:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v7 v8)) (m 5065773702 v8)) (m (-29999997000) v4)) (m (-56999867) v9)) (m 17589901218 (s v10 v5))) (m (-17532885351) v11)) (m (-57007867) (s v12 v5))) (m 2651908758 v13)) (m 30000005000 v11)) (m 1394903185 v14)) (m 2038113812 v15)) (m (-11160738234) v0)) (m 1660168856 v16)) (m 542416359 v3)) (m 1613552303 v2)) (m 276694793 v17)) z0
def r226:=L v17 (m 3 (k 256))
def r227:=E v11 (k 256)
def r228:=L v17 (s (m 4 v11) (k 256))
def r229:=L v16 (m 3 (k 256))
def r230:=L v16 (s (m 4 v11) (k 256))
def r231:=L (m 15 (k 256)) v1
def r232:=L (s v2 (m 2 (k 256))) v3
def r233:=L (s v2 (k 256)) v4
def r234:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v5 v6)) (m 5065773702 v6)) (m (-29999997000) v7)) (m (-56999867) v8)) (m 17589901218 (s v9 v10))) (m (-17532885351) v11)) (m (-57007867) (s v12 v10))) (m 2651908758 v13)) (m 30000005000 v11)) (m 1394903185 v14)) (m 2038113812 v15)) (m (-11160738234) v0)) (m 1660168856 v16)) (m 542416359 v4)) (m 1613552303 v3)) (m 276694793 v1)) z0
def r235:=L (a v7 (m 3 v10)) v17
def r236:=L v6 v5
def r237:=L (m 4 (s (s (a v17 (m 2 v0)) v12) v9)) v2
def r238:=L (m 3 v12) (s (a (m 2 v9) (m 3 v5)) (m 4 v7))
def r239:=L (m 2 v7) v9
def r240:=L (a v5 v7) v11
def r241:=E v8 (s v9 v12)
def r242:=L v2 (k 256)
def r243:=L (m 4 (k 256)) v3
def r244:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v8 v9)) (m 5065773702 v9)) (m (-29999997000) v5)) (m (-56999867) v10)) (m 17589901218 (s v11 v6))) (m (-17532885351) v12)) (m (-57007867) (s v13 v6))) (m 2651908758 v14)) (m 30000005000 v12)) (m 1394903185 v15)) (m 2038113812 v16)) (m (-11160738234) v0)) (m 1660168856 v17)) (m 542416359 v3)) (m 1613552303 v1)) (m 276694793 v4)) z0
def r245:=L (m 4 (s (s (a v7 (m 2 v0)) v13) v11)) v2
def r246:=L (m 2 v5) (a v4 v0)
def r247:=L (m 2 v2) v4
def r248:=L (s v17 (k 256)) v13
def r249:=L (s v17 (m 2 (k 256))) v14
def r250:=L (a (m (-4) (k 256)) (m 2 v17)) v15
def r251:=L (s v16 (k 256)) v13
def r252:=L (s v16 (m 2 (k 256))) v14
def r253:=L (a (m (-4) (k 256)) (m 2 v16)) v15
def r254:=L (m 4 v11) v16
def r255:=L (s v1 (m 2 (k 256))) v2
def r256:=L (a (m (-4) (k 256)) (m 2 v1)) v3
def r257:=L (s v4 (k 256)) v0
def r258:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v5 v6)) (m 5065773702 v6)) (m (-29999997000) v7)) (m (-56999867) v8)) (m 17589901218 (s v9 v10))) (m (-17532885351) v11)) (m (-57007867) (s v12 v10))) (m 2651908758 v0)) (m 30000005000 v11)) (m 1394903185 v13)) (m 2038113812 v14)) (m (-11160738234) v4)) (m 1660168856 v15)) (m 542416359 v16)) (m 1613552303 v2)) (m 276694793 v3)) z0
def r259:=L (m 2 v10) (a v9 v5)
def r260:=L (m 4 v4) v1
def r261:=L (m 4 v4) v16
def r262:=L (a v1 v0) z1
def r263:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def r264:=L (k 256) v6
def r265:=L (a v7 z1) v5
def r266:=E v5 (s (a (m 2 v6) v2) v7)
def r267:=E (m 4 (a (s v4 v7) v5)) (m 0 (k 256))
def r268:=E (m 4 (a (s v4 v7) v5)) (m 1 (k 256))
def r269:=E (m 4 (a (s v0 v1) v2)) (m 0 (k 256))
def r270:=E (m 4 (a (s v0 v1) v2)) (m 1 (k 256))
def r271:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def r272:=L (a v4 z1) v7
def r273:=E v7 (s (a (m 2 v11) v16) v4)
def r274:=E (m 4 (a (s v0 v1) v2)) (m 3 (k 256))
def r275:=E (m 4 (a (s v0 v1) v2)) (m 4 (k 256))
def r276:=E (m 4 (a (s v0 v1) v2)) (m 5 (k 256))
def r277:=E (m 4 (a (s v0 v1) v2)) (m 6 (k 256))
def r278:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 256))
def r279:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 256))
def r280:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 256))
def r281:=L (s v4 v6) (m 2 (k 89))
def r282:=L (m 2 (a (k 89) z1)) (s v4 v6)
def r283:=L v5 z0
def r284:=L (k 2) v10
def r285:=L (k 3) v16
def r286:=L v0 z1
def r287:=L (k 256) v4
def r288:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def r289:=L (s v5 v0) (m 2 (k 84))
def r290:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 256))
def r291:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def r292:=L (s v10 (m 2 v5)) (m 4 (k 87))
def r293:=L v7 (k 341)
def r294:=L (a v2 v0) v3
def r295:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v1 v2)) v3)
def r296:=E v6 (s (a (m 2 v5) v1) v4)
def r297:=L (a (k 341) z1) v6
def r298:=L v3 z0
def r299:=L (s v4 v3) (m 2 (k 85))
def r300:=G (m 2 (s (m 3 v4) (m 2 v11))) (a (m 3 (s v16 v0)) v6)
def r301:=L (m 2 (a (k 85) z1)) (s v4 v6)
def r302:=L (a (k 341) z1) v1
def r303:=L (s v1 (m 2 v0)) (m 4 (k 85))
def r304:=L (a (k 341) z1) v7
def r305:=L v6 z0
def r306:=L (m 4 (a (k 85) z1)) (s v10 (m 2 v5))
def r307:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def r308:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def r309:=L (a z0 z1) v6
def r310:=L (m 4 (a (k 87) z1)) (s v10 (m 2 v5))
def r311:=L (a v1 v0) v2
def r312:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def r313:=E v6 (s (a (m 2 v4) v5) v3)
def r314:=E v4 (k 256)
def r315:=L (m 2 (a (k 84) z1)) (s v3 v2)
def r316:=L (a z0 z1) v16
def r317:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v5)
def r318:=E v6 (s (a (m 2 v2) v3) v1)
def r319:=E v2 (k 256)
def r320:=E (m 4 (a (s v7 v1) v6)) (m 6 (k 256))
def r321:=L (s (a (a (s (m 5 (a (a (s (m 8 v7) (m 4 v6)) v3) v5)) (m 4 v8)) (m 10 v0)) (m 48 v4)) (k 28)) v9
def r322:=L (m 2 (a (k 84) z1)) (s v1 v5)
def r323:=L (s v8 (m 2 v0)) (m 4 (k 88))
def r324:=L (a z0 z1) v5
def r325:=L v9 (k 283)
def r326:=L v3 z1
def r327:=L v0 (a z1 (s v0 v1))
def r328:=L (a z1 z1) v0
def r329:=L (s v0 v1) (m 2 z0)
def r330:=E (m 4 (a (s v7 v3) v6)) (m 6 (k 256))
def r331:=L v7 (k 212)
def r332:=L v2 z0
def r333:=L (a z1 z1) v16
def r334:=L (a (k 212) z1) v3
def r335:=L (s v10 (m 2 v5)) (m 4 (k 88))
def r336:=L (m 4 (a (k 87) z1)) (s v1 (m 2 v0))
def r337:=L v1 z0
def r338:=L (a (a (s (s (s (m 8 v1) (m 4 v2)) (k 34)) (m 31 v3)) v4) v5) v6
def r339:=L z0 v7
def r340:=L (a v3 v0) v5
def r341:=E v2 (s (a (m 2 v8) v4) v9)
def r342:=E v8 (k 256)
def r343:=E (m 4 (a (s v1 v9) v2)) (m 6 (k 256))
def r344:=L (s (a (a (s (m 5 (a (a (s (m 8 v1) (m 4 v2)) v4) v5)) (m 4 v10)) (m 10 v7)) (m 48 v3)) (k 28)) v6
def r345:=L (a (k 212) z1) v1
def r346:=L v6 (k 277)
def r347:=L v10 (k 356)
def r348:=L v4 z1
def r349:=L (m 4 (a (k 88) z1)) (s v10 (m 2 v5))
def r350:=L (a (k 356) z1) v1
def r351:=L (s v1 (m 2 v0)) (m 4 (k 89))
def r352:=L (m 2 (a (k 84) z1)) (s v4 v6)
def r353:=L (m 4 (a (k 89) z1)) (s v10 (m 2 v5))
def r354:=L (a (k 277) z1) v9
def r355:=L (a z0 z1) v1
def r356:=L (m 4 (a (k 88) z1)) (s v1 (m 2 v0))
def r357:=L (k 256) v3
def r358:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def r359:=L (k 3) v5
def r360:=L (s v4 v0) (m 2 (k 85))
def r361:=L (m 5 v6) (a (a (s (a (m 4 v4) (m 4 v3)) (m 2 v2)) (m 5 v1)) (k 2))
def r362:=L (s (a (a (s (m 5 (a (a (s (m 8 v7) (m 4 v6)) v5) v2)) (m 4 v8)) (m 10 v9)) (m 48 v1)) (k 28)) v10
def r363:=L z1 v9
def r364:=L (s v8 (m 2 v9)) (m 4 (k 85))
def r365:=L v10 (k 305)
def r366:=L v7 (k 213)
def r367:=L z1 v5
def r368:=L (s v10 (m 2 v5)) (m 4 (k 85))
def r369:=L v9 (k 305)
def r370:=L (a (k 213) z1) v3
def r371:=L v3 (k 213)
def r372:=L (m 2 (a (k 85) z1)) (s v3 v2)
def r373:=L v5 (k 3)
def r374:=L (a (k 3) z1) v0
def r375:=L (s v0 v1) (m 2 z1)
def r376:=L (k 256) v1
def r377:=G (m 2 (s (m 3 v4) (m 2 v1))) (a (m 3 (s v5 v2)) v3)
def r378:=L (m 2 (a (k 85) z1)) (s v4 v3)
def r379:=L (a (k 3) z1) v5
def r380:=L v4 (k 172)
def r381:=L (a (k 172) z1) v4
def r382:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v16)
def r383:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v16))) (m 2 v9)
def r384:=L v9 (k 798)
def r385:=L v16 z0
def r386:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def r387:=L (a (k 798) z1) v9
def r388:=E v2 z1
def r389:=E v16 z1
def r390:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def r391:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def r392:=L v16 z1
def r393:=L (k 2) v16
def r394:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v16))) (m 2 v9)
def r395:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def r396:=L v3 (k 220)
def r397:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def r398:=L (a z0 z1) v2
def r399:=L v1 v2
def r400:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def r401:=L (s v4 v6) (m 2 (k 104))
def r402:=L (a (k 220) z1) v3
def r403:=L v9 (k 324)
def r404:=L v16 (k 68)
def r405:=L (a (k 324) z1) v9
def r406:=L (a (k 68) z1) v16
def r407:=L (m 2 (a (k 104) z1)) (s v4 v6)
def r408:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def r409:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def r410:=E v4 z1
def r411:=E v5 z1
def r412:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) z0
def r413:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def r414:=L (m 8 (k 256)) (m 4 (a (s v0 v1) v2))
def r415:=L (m 8 (k 256)) (m 4 (a (s v3 v4) v7))
def r416:=E v11 (m 2 (k 256))
def r417:=L (m (-4) (k 256)) v15
def r418:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v0 v1)) (m 30000003000 v1)) (m (-29766848874) v2)) (m 9071073438 v3)) (m 18263654589 (s v4 v5))) (m (-27334712027) v6)) (m (-385746893) (s v7 v5))) (m 3728324814 v8)) (m 818312003 v9)) (m 1624133669 v10)) (m 30000000100 v11)) (m 1293133774 v12)) (m 1683118477 v13)) (m 32145581 v14)) (m 373305664 v15)) z0
def r419:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def r420:=L (k 512) v0
def r421:=L (m (-6) (k 512)) v1
def r422:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v2 v3)) (m 30000003000 v3)) (m (-29766848874) v4)) (m 9071073438 v5)) (m 18263654589 (s v6 v7))) (m (-27334712027) v8)) (m (-385746893) (s v9 v7))) (m 3728324814 v10)) (m 818312003 v11)) (m 1624133669 v12)) (m 30000000100 v0)) (m 1293133774 v13)) (m 1683118477 v14)) (m 32145581 v15)) (m 373305664 v1)) z0
def r423:=L (a v8 (m 2 v4)) (a (s v6 v9) v2)
def r424:=L (a v8 v7) (a v6 v2)
def r425:=L (a (a v8 (m 2 v4)) (m 2 v7)) v6
def r426:=E (a (s v5 v6) v9) z0
def r427:=L (s (s (m 2 v9) v6) (m 6 v2)) (m 4 v5)
def r428:=E (m 4 (a (s v0 v1) v2)) (k 512)
def r429:=L (m 2 (k 512)) (m 4 (a (s v0 v1) v2))
def r430:=E (m 4 (a (s v0 v1) v2)) (n (k 512))
def r431:=L (m 4 (a (s v0 v1) v2)) (m (-2) (k 512))
def r432:=E (m 4 (a (s v4 v7) v5)) (k 512)
def r433:=L (n (k 512)) v12
def r434:=L (m (-2) (k 512)) v13
def r435:=L (s (m 2 v7) (m 2 v0)) v16
def r436:=E (m 4 (a (s v3 v4) v7)) (k 512)
def r437:=L (m (-4) (k 512)) v14
def r438:=L (m (-4) (k 512)) v15
def r439:=L (k 512) v11
def r440:=L (m (-6) (k 512)) v15
def r441:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def r442:=L v16 (a (a (m 2 v4) v0) z1)
def r443:=L v3 (s v16 (m 2 v7))
def r444:=L v7 (a v4 v0)
def r445:=L (a v4 (m 2 v7)) (m 2 v16)
def r446:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def r447:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def r448:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (a v16 (m 3 (s z1 v6))) v6) (m 4 v7))))
def r449:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 (s z1 v6))) v6) z1)))
def r450:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v16))) (m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def r451:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v16))) (m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def r452:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)) (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def r453:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def r454:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def r455:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 (s z1 v6))) v6) z1)))
def r456:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v16))) (m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def r457:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v16))) (m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def r458:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def r459:=L v16 (m 2 v4)
def r460:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)) (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def r461:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)) (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def r462:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)) (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def r463:=E (m 4 (a (s v4 v7) v5)) (m 2 (k 512))
def r464:=E (m 4 (a (s v0 v1) v2)) (m 2 (k 512))
def r465:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 512))
def r466:=L (m (-8) (k 512)) v14
def r467:=L (m 3 (k 512)) (m 4 (a (s v4 v7) v5))
def r468:=L (m 3 (k 512)) (m 4 (a (s v0 v1) v2))
def r469:=L (m 3 (k 512)) (m 4 (a (s v3 v4) v7))
def r470:=L (m (-12) (k 512)) v14
def r471:=L (m 4 (a (s v0 v1) v2)) (n (k 512))
def r472:=L (a (a v1 v2) v0) z1
def r473:=L z0 (a (a v3 v4) v2)
def r474:=L (m 4 (a (s v3 v5) v4)) (n (k 512))
def r475:=L (s v5 v1) (m 2 (k 63))
def r476:=L (n v0) v3
def r477:=L (m 4 (a (s v3 v4) v7)) (n (k 512))
def r478:=L (m 3 (m 4 (a (s v3 v4) v7))) v14
def r479:=L (n (k 512)) v13
def r480:=L (m 2 (a (k 63) z1)) (s v4 v6)
def r481:=L v4 (k 128)
def r482:=L v16 (a z1 (s v16 v17))
def r483:=E (m 4 (a (s v3 v4) v7)) (n (k 512))
def r484:=L (s v16 v17) (m 2 z0)
def r485:=L (a (k 128) z1) v4
def r486:=L v7 z0
def r487:=L (a z0 z1) v7
def r488:=L (a (s v16 (m 2 v7)) z1) v3
def r489:=L (k 4) (s (m 2 v3) v7)
def r490:=E v6 z0
def r491:=L v7 (n z1)
def r492:=L (m 2 v2) (a v3 v0)
def r493:=L v2 (a v3 v7)
def r494:=L (s v0 (m 2 v1)) (m 4 z0)
def r495:=L (m 4 (a z0 z1)) (s v10 (m 2 v5))
def r496:=L v10 (k 10)
def r497:=L (a (k 10) z1) v1
def r498:=L (s v1 (m 2 v0)) (m 4 (k 2))
def r499:=L (m 4 (a (k 2) z1)) (s v10 (m 2 v5))
def r500:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 512))
def r501:=L (a (m (-6) (k 512)) (m 0 (m 4 (a (s v3 v4) v7)))) v15
def r502:=L (s v0 (k 512)) v1
def r503:=L (m (-2) (k 512)) v2
def r504:=L (a (m (-6) (k 512)) (m 0 (m 4 (a (s v3 v4) v5)))) v6
def r505:=L (n (k 512)) v7
def r506:=L (a (m (-12) (k 512)) (m 3 (m 4 (a (s v3 v4) v5)))) v8
def r507:=L (s (m 2 v0) v9) v4
def r508:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v9 v10)) (m 30000003000 v10)) (m (-29766848874) v11)) (m 9071073438 v3)) (m 18263654589 (s v4 v12))) (m (-27334712027) v13)) (m (-385746893) (s v5 v12))) (m 3728324814 v1)) (m 5000 v13)) (m 818312003 v14)) (m 1624133669 v15)) (m (-16110779707) v0)) (m 30000000100 v16)) (m 1293133774 v7)) (m 1683118477 v2)) (m 32145581 v8)) (m 373305664 v6)) z0
def r509:=L v13 z1
def r510:=L (a v9 v11) z1
def r511:=L (a v11 v12) z1
def r512:=L (n v9) v3
def r513:=L (m 2 v12) v15
def r514:=L (a (a (s (s (s (m 8 v3) (m 4 v5)) (k 34)) (m 31 v9)) v17) v13) v14
def r515:=L (a v11 (m 3 v12)) v17
def r516:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v0 v1)) (m 30000003000 v1)) (m (-29766848874) v2)) (m 9071073438 v3)) (m 18263654589 (s v4 v5))) (m (-27334712027) v6)) (m (-385746893) (s v7 v5))) (m 3728324814 v8)) (m 5000 v6)) (m 818312003 v9)) (m 1624133669 v10)) (m (-16110779707) v11)) (m 30000000100 v12)) (m 1293133774 v13)) (m 1683118477 v14)) (m 32145581 v15)) (m 373305664 v16)) z0
def r517:=L (m (-2) (k 512)) v14
def r518:=L (s v11 (k 512)) v8
def r519:=L (a (m (-12) (k 512)) (m 3 (m 4 (a (s v3 v4) v7)))) v15
def r520:=L z0 (m 4 (a (s v3 v4) v7))
def r521:=L (m (-6) (k 512)) v16
def r522:=L (a v2 (m 3 v5)) v17
def r523:=L (a (m 2 v11) v17) (a v7 v4)
def r524:=L (a (m (-6) (k 512)) (m 0 (m 4 (a (s v3 v4) v7)))) v16
def r525:=L (m (-12) (k 512)) v15
def r526:=L (m 2 (k 512)) v0
def r527:=E v0 (k 512)
def r528:=L (m 2 (k 512)) v11
def r529:=E v11 (m 3 (k 512))
def r530:=L (m 4 (k 512)) v11
def r531:=L (m 4 (k 512)) v8
def r532:=L (m 4 (a (s v0 v1) v2)) (k 512)
def r533:=L (a (k 512) v6) v4
def r534:=L (m 2 (k 512)) (m 4 (a (s v3 v4) v7))
def r535:=L (s (m 3 (m 4 (a (s v3 v4) v7))) (m 15 (k 512))) v15
def r536:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v17) v6) v9
def r537:=L (m 5 (k 512)) (m 4 (a (s v0 v1) v2))
def r538:=L (m 5 (k 512)) (m 4 (a (s v3 v4) v7))
def r539:=L (m 7 (k 512)) (m 4 (a (s v0 v1) v2))
def r540:=L (m 7 (k 512)) (m 4 (a (s v3 v4) v7))
def r541:=L (n (k 512)) v14
def r542:=L (m (-5) (k 512)) v15
def r543:=L (m 4 (s (s (a v17 (m 2 v11)) v7) v4)) v18
def r544:=L v18 (k 512)
def r545:=L (m (-2) (k 512)) v16
def r546:=L (m 2 (k 512)) v13
def r547:=L (m 0 (k 512)) v16
def r548:=L (k 512) v14
def r549:=L (m 3 (k 512)) v16
def r550:=L (m 4 (k 512)) v13
def r551:=L (m 3 (k 512)) v14
def r552:=L (m 15 (k 512)) v16
def r553:=L v17 (k 512)
def r554:=L (s (m 4 v11) (m 2 (a v4 v0))) v17
def r555:=L v1 (k 512)
def r556:=L v1 (m 2 (k 512))
def r557:=L v1 (m 3 (k 512))
def r558:=L (m 2 (k 512)) v15
def r559:=L v18 (m 2 (k 512))
def r560:=L v17 (m 2 (k 512))
def r561:=L (m 9 (k 512)) v15
def r562:=L v18 (m 3 (k 512))
def r563:=E v11 (k 512)
def r564:=L v18 (s (m 4 v11) (k 512))
def r565:=L v17 (m 3 (k 512))
def r566:=L v17 (s (m 4 v11) (k 512))
def r567:=L (s v4 v6) (m 2 (k 127))
def r568:=L (m 2 (a (k 127) z1)) (s v4 v6)
def r569:=L (s v18 (k 512)) v13
def r570:=L (s v18 (m 2 (k 512))) v14
def r571:=L (s v17 v18) (a (m 2 v4) (m 2 v0))
def r572:=L z0 (s v17 v18)
def r573:=L (k 2) v1
def r574:=L (s v1 v0) (m 2 z0)
def r575:=L (m 2 (a z0 z1)) (s v4 v6)
def r576:=L (a (m (-4) (k 512)) (m 2 v18)) v16
def r577:=L (a (m (-3) (k 512)) (m 3 v19)) v15
def r578:=L (m 4 (s (s (a v17 (m 2 v11)) v7) v4)) v19
def r579:=L (s v19 (m 2 (k 512))) v14
def r580:=L (s (m 4 v11) (m 2 (a v4 v0))) v19
def r581:=L (s v19 (k 512)) v13
def r582:=L (s (m 4 v11) (m 2 (a v4 v0))) v18
def r583:=L (s v17 (k 512)) v13
def r584:=L (s v17 (m 2 (k 512))) v14
def r585:=L (a (m (-4) (k 512)) (m 2 v17)) v16
def r586:=L (a (m (-3) (k 512)) (m 3 v18)) v15
def r587:=L (a (m (-4) (k 512)) (m 2 v19)) v16
def r588:=L (m 4 v11) v19
def r589:=L (m 4 v11) v17
def r590:=L (a (m (-4) (k 512)) (m 2 (v 20))) v16
def r591:=L (m 4 v11) (v 20)
def r592:=L (a (m (-3) (k 512)) (m 3 v17)) v15
def r593:=L (m 4 v11) v18
def r594:=L (k 512) v6
def r595:=E (m 4 (a (s v4 v7) v5)) (m 0 (k 512))
def r596:=E (m 4 (a (s v4 v7) v5)) (m 1 (k 512))
def r597:=E (m 4 (a (s v0 v1) v2)) (m 0 (k 512))
def r598:=E (m 4 (a (s v0 v1) v2)) (m 1 (k 512))
def r599:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v17) v0)
def r600:=E v7 (s (a (m 2 v11) v17) v4)
def r601:=L (m (-9) (k 512)) v15
def r602:=E (m 4 (a (s v0 v1) v2)) (m 3 (k 512))
def r603:=E (m 4 (a (s v0 v1) v2)) (m 4 (k 512))
def r604:=E (m 4 (a (s v0 v1) v2)) (m 5 (k 512))
def r605:=E (m 4 (a (s v0 v1) v2)) (m 6 (k 512))
def r606:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 512))
def r607:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 512))
def r608:=L (m (-3) (k 512)) v15
def r609:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def r610:=L (k 512) v7
def r611:=E v6 (s (a (m 2 v7) v3) v8)
def r612:=E (m 4 (a (s v5 v8) v6)) (m 5 (k 512))
def r613:=L (s v8 v0) (m 2 (k 178))
def r614:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def r615:=L (a v3 v0) v7
def r616:=E v5 (s (a (m 2 v6) v1) v8)
def r617:=E (m 4 (a (s v4 v8) v5)) (m 5 (k 512))
def r618:=L v8 (k 358)
def r619:=L (m 2 (a (k 178) z1)) (s v8 v7)
def r620:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 512))
def r621:=L (m 0 (k 512)) v15
def r622:=L (a (k 358) z1) v4
def r623:=L (k 512) v1
def r624:=E v2 (s (a (m 2 v1) v3) v4)
def r625:=E (m 4 (a (s v5 v4) v2)) (m 5 (k 512))
def r626:=E v3 z1
def r627:=L (k 4) (s (m 2 v5) v2)
def r628:=L (s v4 v0) (m 2 (k 179))
def r629:=E v17 z1
def r630:=L (m 2 (a (k 179) z1)) (s v4 v6)
def r631:=L (k 3) v17
def r632:=G (m 2 (s (m 3 v4) (m 2 v11))) (a (m 3 (s v17 v0)) v6)
def r633:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 512))
def r634:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v17) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def r635:=L z0 (s (a (s (m 2 v4) v7) v6) v17)
def r636:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v17) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v17))) (m 2 v9)
def r637:=L v9 (k 1653)
def r638:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v17)
def r639:=L (a (k 1653) z1) v9
def r640:=L v3 (k 426)
def r641:=L (a (k 426) z1) v3
def r642:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v17) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def r643:=L (s (a (a (s (m 2 v4) v7) z1) v6) v17) z0
def r644:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v17) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def r645:=L (m (-8) (k 512)) v15
def r646:=L (m 8 (k 512)) (m 4 (a (s v0 v1) v2))
def r647:=L (m 8 (k 512)) (m 4 (a (s v3 v4) v7))
def r648:=E v11 (m 2 (k 512))
def r649:=L (m (-4) (k 512)) v16
@[reducible] def c0:List FQ.C:=[p [r32,r33] [1,1],p [r33,r32] [1,1],p [r140,r141] [1,1],p [r526,r527] [1,1]]
@[reducible] def c1:List FQ.C:=[p [r94,r209,r164] [4,1,1],p [r94,r209,r210] [4,1,1],p [r94,r209,r211] [4,1,1],p [r33,r302,r303] [2,1,1],p [r327,r328,r329] [1,1,1],p [r2,r336,r337] [2,1,1],p [r33,r350,r351] [2,1,1],p [r2,r356,r337] [2,1,1],p [r327,r374,r375] [1,1,1],p [r32,r337,r494] [1,2,1],p [r286,r497,r498] [2,1,1],p [r420,r209,r555] [4,1,1],p [r420,r209,r556] [4,1,1],p [r420,r209,r557] [4,1,1],p [r286,r573,r574] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [r19,r20] [4,(-1)],p [r19,r21] [4,1],p [r19,r22] [(-4),1],p [r19,r23] [(-4),1],p [r20,r19] [(-1),4],p [r20,r21] [1,1],p [r20,r22] [(-1),1],p [r20,r23] [(-1),1],p [r53,r54] [1,1],p [r79,r19] [(-1),4],p [r79,r20] [(-1),1],p [r79,r22] [(-1),1],p [r79,r23] [(-1),1],p [r82,r19] [1,4],p [r82,r20] [1,1],p [r82,r22] [1,1],p [r82,r23] [1,1],p [r85,r19] [1,(-4)],p [r85,r20] [1,(-1)],p [r85,r21] [1,1],p [r118,r79] [1,(-1)],p [r118,r82] [1,1],p [r20,r118] [(-1),1],p [r20,r79] [1,(-1)],p [r20,r82] [1,1],p [r21,r154] [1,1],p [r21,r118] [1,1],p [r79,r82] [1,1],p [r82,r118] [1,1],p [r82,r154] [1,1],p [r82,r79] [1,1],p [r160,r118] [1,1]]
@[reducible] def c3:List FQ.C:=[p [r160,r154] [1,1],p [r160,r79] [1,1],p [r162,r118] [1,1],p [r162,r154] [1,1],p [r162,r79] [1,1],p [r79,r269] [(-1),1],p [r79,r270] [(-1),1],p [r79,r274] [1,(-1)],p [r79,r275] [1,(-1)],p [r79,r276] [1,(-1)],p [r79,r277] [1,(-1)],p [r79,r162] [1,1],p [r274,r269] [(-1),1],p [r274,r270] [(-1),1],p [r274,r79] [(-1),1],p [r274,r275] [1,(-1)],p [r274,r276] [1,(-1)],p [r274,r277] [1,(-1)],p [r274,r162] [1,1],p [r275,r269] [(-1),1],p [r275,r270] [(-1),1],p [r275,r79] [(-1),1],p [r275,r274] [(-1),1],p [r275,r276] [1,(-1)],p [r275,r277] [1,(-1)],p [r275,r162] [1,1],p [r276,r269] [(-1),1],p [r276,r270] [(-1),1],p [r276,r79] [(-1),1],p [r276,r274] [(-1),1],p [r276,r275] [(-1),1],p [r276,r277] [1,(-1)]]
@[reducible] def c4:List FQ.C:=[p [r276,r162] [1,1],p [r277,r269] [(-1),1],p [r277,r270] [(-1),1],p [r277,r79] [(-1),1],p [r277,r274] [(-1),1],p [r277,r275] [(-1),1],p [r277,r276] [(-1),1],p [r277,r162] [1,1],p [r286,r397,r337,r398] [3,1,1,2],p [r162,r269] [1,1],p [r162,r270] [1,1],p [r162,r274] [1,1],p [r162,r275] [1,1],p [r162,r276] [1,1],p [r162,r277] [1,1],p [r414,r269] [1,1],p [r414,r270] [1,1],p [r414,r79] [1,1],p [r414,r274] [1,1],p [r414,r275] [1,1],p [r414,r276] [1,1],p [r414,r277] [1,1],p [r19,r428] [4,(-1)],p [r19,r429] [4,1],p [r19,r430] [(-4),1],p [r19,r431] [(-4),1],p [r428,r19] [(-1),4],p [r428,r429] [1,1],p [r428,r430] [(-1),1],p [r428,r431] [(-1),1],p [r464,r19] [(-1),4],p [r464,r428] [(-1),1]]
@[reducible] def c5:List FQ.C:=[p [r464,r430] [(-1),1],p [r464,r431] [(-1),1],p [r468,r19] [1,4],p [r468,r428] [1,1],p [r468,r430] [1,1],p [r468,r431] [1,1],p [r471,r19] [1,(-4)],p [r471,r428] [1,(-1)],p [r471,r429] [1,1],p [r118,r464] [1,(-1)],p [r118,r468] [1,1],p [r428,r118] [(-1),1],p [r428,r464] [1,(-1)],p [r428,r468] [1,1],p [r429,r532] [1,1],p [r429,r118] [1,1],p [r464,r468] [1,1],p [r468,r118] [1,1],p [r468,r532] [1,1],p [r468,r464] [1,1],p [r537,r118] [1,1],p [r537,r532] [1,1],p [r537,r464] [1,1],p [r539,r118] [1,1],p [r539,r532] [1,1],p [r539,r464] [1,1],p [r464,r597] [(-1),1],p [r464,r598] [(-1),1],p [r464,r602] [1,(-1)],p [r464,r603] [1,(-1)],p [r464,r604] [1,(-1)],p [r464,r605] [1,(-1)]]
@[reducible] def c6:List FQ.C:=[p [r464,r539] [1,1],p [r602,r597] [(-1),1],p [r602,r598] [(-1),1],p [r602,r464] [(-1),1],p [r602,r603] [1,(-1)],p [r602,r604] [1,(-1)],p [r602,r605] [1,(-1)],p [r602,r539] [1,1],p [r603,r597] [(-1),1],p [r603,r598] [(-1),1],p [r603,r464] [(-1),1],p [r603,r602] [(-1),1],p [r603,r604] [1,(-1)],p [r603,r605] [1,(-1)],p [r603,r539] [1,1],p [r604,r597] [(-1),1],p [r604,r598] [(-1),1],p [r604,r464] [(-1),1],p [r604,r602] [(-1),1],p [r604,r603] [(-1),1],p [r604,r605] [1,(-1)],p [r604,r539] [1,1],p [r605,r597] [(-1),1],p [r605,r598] [(-1),1],p [r605,r464] [(-1),1],p [r605,r602] [(-1),1],p [r605,r603] [(-1),1],p [r605,r604] [(-1),1],p [r605,r539] [1,1],p [r539,r597] [1,1],p [r539,r598] [1,1],p [r539,r602] [1,1]]
@[reducible] def c7:List FQ.C:=[p [r539,r603] [1,1],p [r539,r604] [1,1],p [r539,r605] [1,1],p [r646,r597] [1,1],p [r646,r598] [1,1],p [r646,r464] [1,1],p [r646,r602] [1,1],p [r646,r603] [1,1],p [r646,r604] [1,1],p [r646,r605] [1,1]]
@[reducible] def c8:List FQ.C:=[p [r286,r399,r400,r298,r355] [3,2,1,1,2]]
@[reducible] def c9:List FQ.C:=[p [r286,r24,r25,r26,r287,r288,r289] [5,3,3,3,4,1,6],p [r286,r24,r25,r357,r358,r359,r360] [5,3,3,4,1,3,6],p [r2,r376,r294,r377,r378,r379,r380] [3,4,3,1,2,3,8],p [r286,r24,r408,r409,r410,r411] [2,1,1,1,(-3),1],p [r2,r472,r473,r474,r475] [4,4,4,1,4],p [r286,r623,r624,r625,r626,r627,r628] [10,12,(-6),1,(-6),2,10]]
@[reducible] def c10:List FQ.C:=[p [r2,r24,r294,r295,r296,r297,r298,r299] [3,1,3,1,2,2,6,4],p [r2,r311,r312,r313,r314,r315,r283,r297] [3,3,1,8,12,2,5,8]]
@[reducible] def c11:List FQ.C:=[p [r2,r24,r25,r26,r27,r28,r29,r30,r31] [1,51,43,2,2,1,4,(-1),1],p [r2,r24,r25,r57,r58,r59,r60,r61,r62] [10,52,72,10,60,(-10),1,2,40],p [r2,r24,r25,r26,r27,r28,r29,r78,r31] [1,51,43,2,2,1,4,(-1),1],p [r2,r24,r25,r26,r27,r28,r29,r81,r31] [1,51,43,2,2,1,4,1,1],p [r2,r262,r37,r26,r263,r264,r265,r266,r267] [14,6,1,2,2,2,5,(-1),1],p [r2,r262,r37,r26,r263,r264,r265,r266,r268] [14,6,1,2,2,2,5,(-1),1],p [r2,r262,r311,r312,r313,r314,r330,r331] [12,8,4,4,12,8,(-3),12],p [r2,r311,r312,r313,r314,r330,r372,r373,r366] [3,3,1,4,4,(-1),2,1,4],p [r2,r24,r25,r26,r27,r28,r29,r432,r31] [1,51,43,2,2,1,4,(-1),1],p [r2,r24,r25,r26,r27,r28,r29,r463,r31] [1,51,43,2,2,1,4,(-1),1],p [r2,r24,r25,r26,r27,r28,r29,r467,r31] [1,51,43,2,2,1,4,1,1],p [r2,r262,r37,r26,r263,r594,r265,r266,r595] [14,6,1,2,2,2,5,(-1),1],p [r2,r262,r37,r26,r263,r594,r265,r266,r596] [14,6,1,2,2,2,5,(-1),1]]
@[reducible] def c12:List FQ.C:=[p [r286,r24,r25,r26,r39,r609,r610,r611,r612,r613] [10,14,6,6,2,2,12,(-6),1,10],p [r2,r24,r37,r614,r594,r615,r616,r617,r618,r619] [14,6,2,2,12,6,(-6),1,16,6]]
@[reducible] def c13:List FQ.C:=[p [r2,r317,r318,r319,r320,r321,r322,r323,r324,r325,r326] [2,16,60,56,(-10),1,4,4,25,1,7]]
@[reducible] def c14:List FQ.C:=[p [r2,r338,r339,r340,r341,r342,r343,r344,r345,r346,r347,r348] [406,106,600,406,812,1624,203,60,4060,166,240,406],p [r2,r311,r312,r313,r361,r314,r330,r362,r363,r364,r365,r366] [292,292,92,316,80,584,(-139),8,16,32,8,236]]
@[reducible] def c15:List FQ.C:=[p [r0,r1,r34,r86,r2,r3,r4,r5,r49,r87,r88,r50,r89,r90,r91,r44] [2,5303817516,1084832718,1979092156,8152423248,49868458596,3320337712,2789806370,4076227624,26913315454,16000,33086678546,35065786702,8794950609,3227104606,553389586],p [r0,r1,r34,r35,r86,r2,r3,r5,r49,r87,r88,r50,r89,r90,r17,r18] [2,5303817516,1084832718,3227104606,1979092156,8152423248,49868458596,2789806370,4076227624,26913315454,16000,33086678546,35065786702,8794950609,3320337712,553389586],p [r0,r1,r34,r35,r86,r2,r3,r4,r5,r49,r87,r88,r50,r89,r92,r93] [2,5303817516,1084832718,3227104606,1979092156,8152423248,49868458596,3320337712,2789806370,4076227624,26913315454,16000,33086678546,35065786702,8794950609,553389586]]
@[reducible] def c16:List FQ.C:=[p [r0,r1,r34,r35,r36,r37,r38,r39,r3,r4,r40,r41,r11,r12,r42,r43,r44] [4,10607635032,2169665436,6454209212,112662490100,388334763860,156478756840,10926185792,99736917192,6640675424,3541498928,13732067988,4277115660,164784847856,(-27407136109),2038113812,1106779172],p [r0,r1,r34,r35,r36,r37,r38,r39,r3,r40,r41,r11,r12,r42,r43,r17,r18] [4,10607635032,2169665436,6454209212,112662490100,388334763860,156478756840,10926185792,99736917192,3541498928,13732067988,4277115660,164784847856,(-27407136109),2038113812,6640675424,1106779172],p [r0,r1,r34,r35,r36,r37,r38,r3,r4,r45,r11,r12,r46,r42,r47,r43,r44] [12,31822905096,6508996308,19362627636,292853051260,1104369228096,554432244792,299210751576,19922026272,63238629828,43006338012,411962135640,83694191100,(-96387404039),3541498928,6114341436,3320337516],p [r0,r1,r34,r35,r36,r37,r38,r3,r45,r11,r12,r46,r42,r47,r43,r17,r18] [12,31822905096,6508996308,19362627636,292853051260,1104369228096,554432244792,299210751576,63238629828,43006338012,411962135640,83694191100,(-96387404039),3541498928,6114341436,19922026272,3320337516],p [r0,r1,r34,r35,r37,r38,r3,r4,r48,r49,r50,r11,r42,r47,r51,r52,r44] [12,31822905096,6508996308,19362627636,435210081720,569707147196,299210751576,19922026272,251082669300,62191022094,139490222500,43006338012,(-139319342899),5579612740,37733656350,334776860400,3320337516],p [r0,r1,r34,r35,r37,r38,r3,r48,r49,r50,r11,r42,r47,r51,r52,r17,r18] [12,31822905096,6508996308,19362627636,435210081720,569707147196,299210751576,251082669300,62191022094,139490222500,43006338012,(-139319342899),5579612740,37733656350,334776860400,19922026272,3320337516],p [r0,r1,r34,r35,r36,r37,r38,r39,r3,r4,r49,r12,r42,r51,r55,r44,r56] [4,10607635032,2169665436,6454209212,111205904646,311685645132,152704932132,14335446004,99736917192,6640675424,35065786702,167388414200,(-27841063833),26913331454,2789806370,1106779172,27898063700],p [r0,r1,r34,r35,r36,r37,r3,r4,r40,r49,r50,r12,r46,r42,r51,r44,r63] [4,10607635032,2169665436,6454209212,269876863672,211252615812,99736917192,6640675424,5579612740,35065786702,219660285012,55796159400,5579612740,(-11102225613),26913331454,1106779172,58972347924],p [r0,r1,r34,r35,r36,r37,r3,r4,r48,r49,r50,r12,r42,r51,r44,r64,r65] [4,10607635032,2169665436,6454209212,375889505732,339583708832,99736917192,6640675424,27898063700,35065786702,180602995832,167388414200,(-27841063833),26913331454,1106779172,2789806370,41460681396],p [r0,r1,r34,r35,r36,r38,r3,r4,r40,r49,r12,r46,r42,r51,r44,r66,r63] [4,10607635032,2169665436,6454209212,20037633544,75471991680,99736917192,6640675424,2226396616,35065786702,22263998160,2226396616,(-4395793365),26913331454,1106779172,3353216124,65678780172],p [r0,r1,r34,r35,r36,r37,r38,r39,r3,r4,r48,r49,r42,r51,r44,r67,r68] [4,10607635032,2169665436,6454209212,13562649696,32704928132,152704916132,42233525704,99736917192,6640675424,55796143400,35065786702,(-27841063833),26913331454,1106779172,1394903985,1394902385],p [r0,r1,r34,r35,r36,r37,r38,r3,r4,r49,r12,r46,r42,r51,r69,r44,r70] [4,10607635032,2169665436,6454209212,98029701104,172968154940,235626294924,99736917192,6640675424,35065786702,28670924008,55023299092,(-27841063833),26913331454,14335446004,1106779172,2789806370],p [r0,r1,r34,r35,r36,r37,r38,r39,r3,r4,r48,r49,r12,r42,r51,r44,r71] [12,31822905096,6508996308,19362627636,235974490988,516585979896,541808987496,43006338012,299210751576,19922026272,55796127400,105197360106,167388478200,(-83523191499),80739994362,3320337516,1394903185],p [r0,r1,r34,r35,r36,r37,r38,r39,r3,r4,r48,r49,r12,r42,r51,r44,r72] [24,63645810192,13017992616,38725255272,583541236776,1256356469392,1083617974992,86012676024,598421503152,39844052544,55796127400,210394720212,446369211200,(-167046382998),161479988724,6640675032,1394903185],p [r0,r1,r34,r35,r36,r37,r38,r3,r40,r49,r12,r42,r47,r51,r55,r17,r18] [60,159114525480,32544981540,96813138180,994352497005,4754690190080,3127515892980,1496053757880,16953272120,525986800530,1888915992060,(-313964254005),10558377426,403699971810,17532893351,99610131360,16601687580],p [r0,r1,r34,r35,r37,r38,r3,r4,r48,r73,r49,r50,r42,r47,r51,r74,r44] [36,95468715288,19526988924,58087882908,378038496288,1402242652888,897632254728,59766078816,418471147500,463795874436,315592080318,55795735400,(-222671526797),5579609540,242219983086,16738843020,9961012548],p [r0,r1,r34,r35,r37,r38,r3,r48,r73,r49,r50,r42,r47,r51,r74,r17,r18] [36,95468715288,19526988924,58087882908,378038496288,1402242652888,897632254728,418471147500,463795874436,315592080318,55795735400,(-222671526797),5579609540,242219983086,16738843020,59766078816,9961012548],p [r0,r1,r34,r35,r37,r38,r3,r4,r49,r50,r12,r46,r42,r51,r69,r75,r44] [4,10607635032,2169665436,6454209212,172968154940,208114709378,99736917192,6640675424,35065786702,27511585546,28670924008,55023299092,(-27841063833),26913331454,14335446004,2789806370,1106779172],p [r0,r1,r34,r35,r37,r38,r3,r49,r50,r12,r46,r42,r51,r69,r75,r17,r18] [4,10607635032,2169665436,6454209212,172968154940,208114709378,99736917192,35065786702,27511585546,28670924008,55023299092,(-27841063833),26913331454,14335446004,2789806370,6640675424,1106779172],p [r0,r1,r34,r35,r37,r38,r3,r4,r48,r49,r50,r11,r42,r47,r51,r76,r44] [12,31822905096,6508996308,19362627636,334777023600,474853703416,299210751576,19922026272,217604983260,62191022094,133910608160,43006338012,(-66784356479),3347767004,37733656350,3347768604,3320337516],p [r0,r1,r34,r35,r37,r38,r3,r48,r49,r50,r11,r42,r47,r51,r76,r17,r18] [12,31822905096,6508996308,19362627636,334777023600,474853703416,299210751576,217604983260,62191022094,133910608160,43006338012,(-66784356479),3347767004,37733656350,3347768604,19922026272,3320337516],p [r0,r1,r34,r35,r37,r38,r3,r4,r48,r49,r50,r11,r42,r47,r51,r77,r44] [4,10607635032,2169665436,6454209212,117171955540,164329150007,99736917192,6640675424,83694223100,20730340698,44171901525,14335446004,(-23191387883),929935190,12577885450,1394903585,1106779172],p [r0,r1,r34,r35,r37,r38,r3,r48,r49,r50,r11,r42,r47,r51,r77,r17,r18] [4,10607635032,2169665436,6454209212,117171955540,164329150007,99736917192,83694223100,20730340698,44171901525,14335446004,(-23191387883),929935190,12577885450,1394903585,6640675424,1106779172],p [r0,r1,r34,r35,r36,r37,r38,r39,r3,r4,r40,r41,r11,r12,r80,r43,r18] [4,10607635032,2169665436,6454209212,112662490100,388334763860,156478756840,10926185792,99736917192,6640675424,3541498928,13732067988,4277115660,164784847856,(-27407136109),2038113812,1106779172],p [r0,r1,r34,r35,r36,r37,r38,r3,r4,r45,r11,r12,r46,r80,r47,r43,r18] [12,31822905096,6508996308,19362627636,292853051260,1104369228096,554432244792,299210751576,19922026272,63238629828,43006338012,411962135640,83694191100,(-96387404039),3541498928,6114341436,3320337516],p [r0,r1,r34,r35,r37,r38,r3,r4,r48,r49,r50,r11,r80,r47,r51,r52,r18] [12,31822905096,6508996308,19362627636,435210081720,569707147196,299210751576,19922026272,251082669300,62191022094,139490222500,43006338012,(-139319342899),5579612740,37733656350,334776860400,3320337516],p [r0,r1,r34,r35,r36,r37,r38,r3,r4,r40,r49,r12,r80,r47,r51,r55,r18] [60,159114525480,32544981540,96813138180,994352497005,4754690190080,3127515892980,1496053757880,99610131360,16953272120,525986800530,1888915992060,(-313964254005),10558377426,403699971810,17532893351,16601687580],p [r0,r1,r34,r35,r37,r38,r3,r4,r48,r73,r49,r50,r80,r47,r51,r74,r18] [36,95468715288,19526988924,58087882908,378038496288,1402242652888,897632254728,59766078816,418471147500,463795874436,315592080318,55795735400,(-222671526797),5579609540,242219983086,16738843020,9961012548],p [r0,r1,r34,r35,r37,r38,r3,r4,r49,r50,r12,r46,r80,r51,r69,r75,r18] [4,10607635032,2169665436,6454209212,172968154940,208114709378,99736917192,6640675424,35065786702,27511585546,28670924008,55023299092,(-27841063833),26913331454,14335446004,2789806370,1106779172],p [r0,r1,r34,r35,r37,r38,r3,r4,r48,r49,r50,r11,r80,r47,r51,r76,r18] [12,31822905096,6508996308,19362627636,334777023600,474853703416,299210751576,19922026272,217604983260,62191022094,133910608160,43006338012,(-66784356479),3347767004,37733656350,3347768604,3320337516],p [r0,r1,r34,r35,r37,r38,r3,r4,r48,r49,r50,r11,r80,r47,r51,r77,r18] [4,10607635032,2169665436,6454209212,117171955540,164329150007,99736917192,6640675424,83694223100,20730340698,44171901525,14335446004,(-23191387883),929935190,12577885450,1394903585,1106779172],p [r0,r1,r34,r35,r36,r37,r38,r83,r3,r4,r40,r41,r11,r12,r84,r43,r18] [12,31822905096,6508996308,19362627636,370766027676,1208709034748,469436270520,21852371584,299210751576,19922026272,10624496784,19343832380,45609904356,494354543568,82221408327,6114341436,3320337516]]
@[reducible] def c17:List FQ.C:=[p [r0,r1,r34,r35,r36,r37,r38,r3,r4,r45,r11,r12,r46,r84,r47,r43,r18] [12,31822905096,6508996308,19362627636,292853051260,1104369228096,554432244792,299210751576,19922026272,63238629828,43006338012,411962135640,83694191100,96387404039,3541498928,6114341436,3320337516],p [r0,r1,r34,r35,r37,r38,r3,r4,r48,r49,r50,r11,r84,r47,r51,r52,r18] [12,31822905096,6508996308,19362627636,435210081720,569707147196,299210751576,19922026272,251082669300,62191022094,139490222500,43006338012,139319342899,5579612740,37733656350,334776860400,3320337516],p [r0,r1,r34,r35,r36,r37,r38,r3,r4,r40,r49,r12,r84,r47,r51,r55,r18] [60,159114525480,32544981540,96813138180,994352497005,4754690190080,3127515892980,1496053757880,99610131360,16953272120,525986800530,1888915992060,313964254005,10558377426,403699971810,17532893351,16601687580],p [r0,r1,r34,r35,r37,r38,r3,r4,r48,r73,r49,r50,r84,r47,r51,r74,r18] [36,95468715288,19526988924,58087882908,378038496288,1402242652888,897632254728,59766078816,418471147500,463795874436,315592080318,55795735400,222671526797,5579609540,242219983086,16738843020,9961012548],p [r0,r1,r34,r35,r37,r38,r3,r4,r49,r50,r12,r46,r84,r51,r69,r75,r18] [4,10607635032,2169665436,6454209212,172968154940,208114709378,99736917192,6640675424,35065786702,27511585546,28670924008,55023299092,27841063833,26913331454,14335446004,2789806370,1106779172],p [r0,r1,r34,r35,r37,r38,r3,r4,r48,r49,r50,r11,r84,r47,r51,r76,r18] [12,31822905096,6508996308,19362627636,334777023600,474853703416,299210751576,19922026272,217604983260,62191022094,133910608160,43006338012,66784356479,3347767004,37733656350,3347768604,3320337516],p [r0,r1,r34,r35,r37,r38,r3,r4,r48,r49,r50,r11,r84,r47,r51,r77,r18] [4,10607635032,2169665436,6454209212,117171955540,164329150007,99736917192,6640675424,83694223100,20730340698,44171901525,14335446004,23191387883,929935190,12577885450,1394903585,1106779172],p [r94,r95,r96,r97,r98,r99,r100,r101,r102,r103,r16,r83,r15,r104,r105,r106,r107] [318683550712,19362627636,31822905096,3320337516,6508996308,210394752212,12,299210719576,210394304212,149605435788,24457157744,19922026272,16738838220,171015601,32000,96000,208000],p [r94,r95,r96,r108,r109,r110,r111,r112,r106,r113,r16,r83,r15,r114,r115,r116,r117] [318683550712,19362627636,31822905096,3320337516,6508996308,210394752212,12,299210719576,210394304212,149605435788,24457157744,19922026272,16738838220,171015601,32000,96000,208000],p [r94,r129,r130,r131,r132,r133,r73,r134,r135,r136,r15,r16,r83,r14,r137,r138,r139] [318683550712,31822905096,3320337516,6508996308,210394752212,12,299210719576,210394304212,149605435788,171015601,24457157744,19922026272,19362627636,16738838220,32000,96000,208000],p [r119,r91,r120,r38,r3,r121,r14,r5,r6,r49,r87,r124,r42,r142,r143,r144,r128] [12,6508996308,19362627636,96000,299210719576,32000,19922026272,16738838220,24457157744,208000,210394304212,149605435788,171015601,210394752212,318683550712,(-31822905096),3320337516],p [r119,r91,r120,r38,r3,r121,r14,r5,r6,r49,r87,r124,r42,r142,r145,r146,r128] [12,6508996308,19362627636,96000,299210719576,32000,19922026272,16738838220,24457157744,208000,210394304212,149605435788,171015601,210394752212,(-308075915680),10607635032,3320337516],p [r147,r148,r149,r108,r109,r110,r150,r112,r106,r113,r151,r16,r83,r15,r117,r115,r116] [286860645616,31822905096,19362627636,3320337516,6508996308,210394752212,12,299210719576,210394304212,149605435788,171015601,24457157744,19922026272,16738838220,208000,32000,96000],p [r119,r120,r2,r3,r14,r5,r49,r87,r123,r17,r124,r155,r156,r157,r80,r15,r128] [4,6454209212,86436363900,99736909192,6640675424,5579612740,8152455248,53826662908,10607635032,19791457004,66173293092,8000,53826774908,16304806496,57003867,2169665436,1106779172],p [r119,r1,r36,r2,r3,r14,r5,r49,r246,r124,r194,r195,r247,r227,r198,r199,r200] [6,15911452548,24457557744,40369757181,149605375788,9961013136,8369419110,12228682872,40369997181,50345160150,341999202,16000,64827378925,66964429404,3254498154,9681313818,1660168758],p [r119,r1,r91,r36,r2,r3,r121,r14,r5,r6,r124,r227,r280,r16,r204,r282,r283] [12,31822905096,6508996308,352000,420789056424,299210719576,32000,19922026272,16738838220,24457365744,359999836000,133928858808,171015601,19362627636,3320337516,210394752212,210394720212],p [r418,r1,r2,r419,r4,r5,r6,r8,r9,r11,r12,r13,r14,r15,r16,r83] [1,3728324814,8091895079,3200,30000000100,818312003,1624133669,5426626506,12451287590,5426623306,9456801131,(-9071060638),1293133774,1683118477,32145581,373305664],p [r420,r421,r422,r423,r424,r425,r426,r37,r339,r6,r16,r14,r15,r4,r83,r427] [30000000100,373305664,1,9456801131,12451287590,5426623306,(-9071060638),8091895079,5426626506,3728324814,1683118477,1624133669,1293133774,818312003,32145581,3200],p [r418,r1,r433,r476,r4,r5,r49,r477,r478,r479,r438,r51,r480,r339,r332,r481] [2,7456649628,2586267548,60000006000,60000000200,1636624006,17877907696,10271591295,64291162,3366236954,746611328,14629640358,54669424054,41086365338,59533697748,59999974000],p [r418,r1,r433,r36,r2,r4,r5,r49,r478,r483,r479,r438,r51,r480,r332,r486] [2,7456649628,2586267548,32000,60000006000,60000000200,1636624006,17877907696,64291162,(-4728410205),3366236954,746611328,14629640358,54669456054,59533697748,18913640662],p [r418,r1,r433,r86,r37,r24,r121,r4,r5,r49,r50,r477,r478,r479,r438,r51,r487] [4,14913299256,5172535096,65330491946,143618784882,54669456054,54669456054,120000000400,3273248012,35755815392,44008356162,17877907617,128582324,6732473908,1493222656,29259280716,126181086838],p [r418,r1,r433,r2,r4,r5,r6,r477,r478,r479,r438,r339,r388,r489,r283,r490] [4,14913299256,5172535096,120000012000,120000000400,3273248012,6496534676,17877907617,128582324,6732473908,1493222656,126181086838,119067395496,54669456054,71511630784,109338848108],p [r418,r1,r433,r2,r4,r5,r49,r89,r478,r483,r479,r438,r51,r480,r491,r332] [2,7456649628,2586267548,59999974000,60000000200,1636624006,17877907696,32000,64291162,(-4728402205),3366236954,746611328,14629640358,54669424054,18913640662,59533697748],p [r418,r1,r433,r2,r4,r5,r6,r492,r477,r478,r479,r438,r493,r388,r283,r490] [4,14913299256,5172535096,82172730676,120000000400,3273248012,6496534676,37827281324,17877907617,128582324,6732473908,1493222656,71511630784,(-28098797936),71511630784,109338848108],p [r418,r1,r433,r86,r2,r24,r121,r4,r5,r478,r483,r479,r438,r332,r283,r480,r495] [3,11184974442,3879401322,18913592662,61629548007,9456820331,9456820331,90000000300,2454936009,96436743,(-2364205142),5049355431,1119916992,51473265298,43888921074,63090543419,4872401007],p [r418,r1,r433,r86,r2,r4,r5,r45,r88,r478,r483,r479,r438,r332,r480,r499] [4,14913299256,5172535096,37827217324,82172730676,120000000400,3273248012,20691280108,37827281324,128582324,(-79),6732473908,1493222656,119067395496,71511630784,6496534676],p [r418,r1,r433,r434,r2,r5,r45,r49,r87,r88,r50,r89,r477,r478,r439,r440] [4,14913299256,5172535096,6732473908,119999948000,3273248012,10962732720,6496534676,9728547388,37827281324,109338848108,71511630784,17877907617,128582324,120000000400,1493222656],p [r418,r1,r433,r434,r2,r4,r5,r45,r49,r87,r88,r50,r89,r478,r500,r501] [4,14913299256,5172535096,6732473908,119999948000,120000000400,3273248012,10962732720,6496534676,9728547388,37827281324,109338848108,71511630784,128582324,17877907617,1493222656]]
@[reducible] def c18:List FQ.C:=[p [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16] [1,2651908758,2532862851,24934229298,1660168856,1394903185,2038113812,8000,14999974500,2532886851,8000,14999990500,8000,56999867,542416359,1613552303,276694793],p [r0,r1,r2,r3,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r17,r18] [1,2651908758,2532862851,24934229298,1394903185,2038113812,8000,14999974500,2532886851,8000,14999990500,8000,56999867,542416359,1613552303,1660168856,276694793],p [r119,r91,r120,r36,r2,r3,r121,r14,r5,r6,r8,r122,r123,r17,r124,r125,r126,r127] [20,10848327180,32271046060,140263754808,70130837404,428552948556,70131637404,33203377120,27898063700,40762276240,280526389616,210394752212,53038175160,250612914904,109078638172,35350818037,210394752212,5533895860],p [r119,r91,r120,r36,r2,r3,r121,r14,r5,r6,r8,r122,r123,r17,r124,r125,r126,r128] [20,10848327180,32271046060,140263754808,70130837404,428552948556,70131637404,33203377120,27898063700,40762276240,280526389616,210394752212,53038175160,250612914904,109078638172,35350818037,210394752212,5533895860],p [r119,r91,r36,r2,r3,r121,r14,r5,r6,r8,r122,r123,r17,r124,r42,r126,r16,r128] [20,10848327180,140263754808,70130837404,428552948556,70131637404,33203377120,27898063700,40762276240,280526389616,210394752212,53038175160,250612914904,109078638172,35350818037,210394752212,32271046060,5533895860],p [r119,r91,r120,r36,r2,r3,r121,r14,r5,r6,r8,r122,r124,r42,r126,r143,r144,r128] [20,10848327180,32271046060,140263754808,70130837404,428552948556,70131637404,33203377120,27898063700,40762276240,280526389616,210394752212,109078638172,35350818037,210394752212,250612914904,(-53038175160),5533895860],p [r119,r91,r120,r36,r2,r3,r121,r14,r5,r6,r8,r122,r124,r42,r126,r145,r146,r128] [20,10848327180,32271046060,140263754808,70130837404,428552948556,70131637404,33203377120,27898063700,40762276240,280526389616,210394752212,109078638172,35350818037,210394752212,(-232933523184),17679391720,5533895860],p [r119,r91,r120,r36,r2,r3,r121,r14,r5,r6,r8,r122,r124,r42,r126,r152,r153,r128] [20,10848327180,32271046060,140263754808,70130837404,428552948556,70131637404,33203377120,27898063700,40762276240,280526389616,210394752212,109078638172,35350818037,210394752212,197574739744,53038175160,5533895860],p [r119,r91,r120,r37,r38,r3,r14,r158,r45,r49,r122,r123,r124,r156,r157,r159,r84,r128] [4,2169665436,6454209212,38284524872,83479004256,99736917192,6640675424,5579612740,37087824688,8152455248,5579612740,10607635032,69225895876,34035317904,13777804540,66955384880,11102225613,1106779172],p [r119,r91,r120,r37,r38,r3,r14,r158,r45,r49,r122,r123,r124,r156,r157,r159,r161,r128] [4,2169665436,6454209212,38284524872,83479004256,99736917192,6640675424,5579612740,37087824688,8152455248,5579612740,10607635032,69225895876,34035317904,13777804540,66955384880,11102225613,1106779172],p [r119,r91,r120,r37,r38,r3,r14,r158,r45,r49,r122,r123,r124,r156,r157,r159,r163,r128] [4,2169665436,6454209212,38284524872,83479004256,99736917192,6640675424,5579612740,37087824688,8152455248,5579612740,10607635032,69225895876,34035317904,13777804540,66955384880,11102225613,1106779172],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r15,r201,r202,r203,r204] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,143430322808,74802717894,341999202,16000,3254498154,9681313818,52598688053,52598688053,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r202,r203,r205,r16,r206] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,143430322808,74802717894,341999202,16000,52598688053,52598688053,3254498154,9681313818,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r202,r203,r205,r207,r208] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,143430322808,74802717894,341999202,16000,52598688053,52598688053,3254498154,9681313818,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r202,r203,r198,r199,r200] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,143430322808,74802717894,341999202,16000,52598688053,52598688053,3254498154,9681313818,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r15,r201,r203,r202,r204] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,143430322808,74802717894,341999202,16000,3254498154,9681313818,52598688053,52598688053,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r202,r218,r203,r199,r200] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,156448315424,74802717894,341999202,16000,52598688053,3254498154,52598688053,9681313818,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r221,r205,r16,r203,r206] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,143430322808,74802717894,341999202,16000,52598688053,3254498154,9681313818,52598688053,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r221,r205,r203,r207,r208] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,143430322808,74802717894,341999202,16000,52598688053,3254498154,52598688053,9681313818,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r221,r203,r198,r199,r200] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,143430322808,74802717894,341999202,16000,52598688053,52598688053,3254498154,9681313818,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r205,r16,r203,r202,r204] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,143430322808,74802717894,341999202,16000,3254498154,9681313818,52598688053,52598688053,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r205,r16,r203,r221,r206] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,143430322808,74802717894,341999202,16000,3254498154,9681313818,52598688053,52598688053,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r221,r218,r203,r199,r200] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,156448315424,74802717894,341999202,16000,52598688053,3254498154,52598688053,9681313818,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r229,r203,r218,r199,r200] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,156448315424,74802717894,341999202,16000,52598688053,52598688053,3254498154,9681313818,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r205,r207,r203,r202,r204] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,143430322808,74802717894,341999202,16000,3254498154,9681313818,52598688053,52598688053,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r205,r207,r203,r221,r206] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,143430322808,74802717894,341999202,16000,3254498154,9681313818,52598688053,52598688053,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r124,r194,r195,r227,r205,r207,r203,r230,r208] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,74802717894,341999202,16000,66964429404,3254498154,9681313818,52598688053,52598688053,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r124,r194,r195,r227,r203,r230,r198,r199,r200] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,74802717894,341999202,16000,66964429404,52598688053,52598688053,3254498154,9681313818,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r229,r218,r203,r199,r200] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,156448315424,74802717894,341999202,16000,52598688053,3254498154,52598688053,9681313818,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r198,r199,r203,r202,r204] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,143430322808,74802717894,341999202,16000,3254498154,9681313818,52598688053,52598688053,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r198,r199,r203,r221,r206] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,143430322808,74802717894,341999202,16000,3254498154,9681313818,52598688053,52598688053,1660168758],p [r119,r1,r2,r38,r3,r14,r5,r49,r87,r17,r124,r194,r195,r198,r199,r203,r229,r208] [6,15911452548,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,143430322808,74802717894,341999202,16000,3254498154,9681313818,52598688053,52598688053,1660168758]]
@[reducible] def c19:List FQ.C:=[p [r119,r2,r38,r3,r14,r5,r49,r87,r123,r124,r194,r195,r251,r252,r143,r253,r203,r230] [6,24457141744,24457205744,149605375788,9961013136,8369419110,12228682872,80739994362,15911452548,74802717894,341999202,16000,3254498154,9681313818,13971621096,1660168758,52598688053,36342538565],p [r119,r36,r2,r3,r14,r5,r49,r246,r124,r194,r195,r247,r252,r143,r253,r218,r254,r144] [6,24457557744,40369757181,149605375788,9961013136,8369419110,12228682872,40369997181,50345160150,341999202,16000,64827378925,9681313818,13971621096,1660168758,3254498154,13001651334,(-15911452548)],p [r119,r36,r2,r3,r14,r5,r49,r246,r124,r194,r195,r247,r252,r253,r218,r254,r145,r146] [6,24457557744,40369757181,149605375788,9961013136,8369419110,12228682872,40369997181,50345160150,341999202,16000,64827378925,9681313818,1660168758,3254498154,13001651334,(-8667803580),5303817516],p [r147,r255,r256,r257,r258,r236,r259,r239,r240,r8,r260,r261,r16,r83,r15,r241,r238,r6] [13971621096,9681313818,1660168758,1939831452,6,149605375788,52598776053,52598600053,74802717894,52598536053,13001651334,3254498154,12228682872,9961013136,8369419110,341999202,16000,192000],p [r119,r1,r120,r37,r121,r14,r5,r6,r49,r122,r17,r124,r271,r272,r273,r80,r15,r128] [12,31822905096,19362627636,659211039576,40526229616,19922026272,16738838220,10444022274,14013343470,60789344424,246334352000,278947696768,129342260980,319473770384,(-190131605404),85105244899,6508996308,3320337516],p [r119,r1,r91,r120,r36,r2,r3,r121,r14,r5,r6,r8,r122,r17,r124,r273,r278,r206] [20,53038175160,10848327180,32271046060,140263754808,70130837404,428552948556,70131637404,33203377120,27898063700,40762276240,280526389616,210394752212,197574739744,109078638172,(-210394752212),35350818037,5533895860],p [r119,r1,r36,r2,r3,r121,r14,r5,r6,r8,r122,r17,r124,r273,r279,r15,r201,r208] [20,53038175160,140263754808,70130837404,428552948556,70131637404,33203377120,27898063700,40762276240,280526389616,210394752212,197574739744,109078638172,(-210394752212),35350818037,10848327180,32271046060,5533895860],p [r119,r1,r91,r37,r3,r14,r5,r6,r8,r122,r17,r124,r271,r273,r280,r16,r204,r281] [12,31822905096,6508996308,140263498808,158947540768,19922026272,16738838220,24457365744,210394624212,140263114808,286860581616,79473926384,70131605404,(-210394720212),35236802303,19362627636,3320337516,140263114808],p [r119,r1,r91,r36,r3,r121,r14,r5,r45,r87,r17,r124,r273,r280,r16,r204,r284,r285] [20,53038175160,10848327180,210394592212,428552948556,70131637404,33203377120,27898063700,70132277404,280525589616,197574739744,38947800768,(-210394752212),35350818037,32271046060,5533895860,40762276240,210394752212],p [r119,r1,r120,r2,r173,r3,r14,r8,r122,r17,r124,r273,r290,r15,r291,r128,r292,r293] [4,10607635032,6454209212,365851048624,278980733000,99736917192,6640675424,84032899684,42233445704,541989277072,77766542296,(-293316115004),(-55739127533),2169665436,5579612740,1106779172,14165995712,628092911404],p [r119,r1,r120,r36,r37,r3,r14,r158,r124,r300,r273,r227,r290,r15,r291,r128,r283,r301] [12,31822905096,19362627636,41616665348,68240102556,299210751576,19922026272,10624496784,428240066556,151052779868,494354543568,518426826472,(-82221408327),6508996308,6114341436,3320337516,149251305852,128002312284],p [r119,r1,r120,r37,r3,r14,r158,r124,r300,r273,r227,r290,r15,r128,r283,r304,r305,r306] [12,31822905096,19362627636,459159096588,299210751576,19922026272,16738838220,819159060588,120348120064,377783198412,408102775376,(-33306676839),6508996308,3320337516,161479988724,176917043772,532466666516,24457365744],p [r119,r1,r120,r38,r3,r14,r300,r273,r307,r308,r227,r290,r15,r291,r128,r283,r292,r309] [12,31822905096,19362627636,56382679116,299210751576,19922026272,226747320278,763936151934,75904321221,32897983209,886403814400,(-167217382599),6508996308,16738838220,3320337516,128002312284,42497987136,525842913584],p [r119,r1,r120,r173,r3,r14,r158,r8,r122,r17,r124,r273,r290,r15,r291,r128,r310,r293] [332,880433707656,535699364596,8521358894040,8278164126936,551176060192,365851048624,10633241160012,4968780187928,21570642885040,4991218816072,(-12638003989364),(-1699539196247),180082231188,97256808796,91862671276,287626550400,22863627756612],p [r119,r1,r120,r37,r3,r14,r158,r124,r300,r273,r227,r290,r15,r128,r283,r310,r316,r305] [12,31822905096,19362627636,370700574702,299210751576,19922026272,16738838220,730700538702,90861946102,200866154640,172213383680,(-33306676839),6508996308,3320337516,161479988724,24457365744,88458521886,473494318592],p [r119,r1,r120,r3,r14,r158,r273,r227,r290,r15,r291,r128,r283,r310,r309,r332,r333,r334] [632,1676006335056,1019765055496,15758432916336,1049226716992,576169012656,(-1333958270964),4385670021960,2445714824703,342807138888,305409800264,174871109176,7893793138936,66448728128,9982437632144,18959998104000,3437176284940,26572579494676],p [r119,r1,r120,r3,r14,r300,r273,r227,r290,r15,r291,r128,r283,r316,r335,r309,r332,r334] [8,21215270064,12908418424,199473834384,13281350848,192056337552,617629694052,556319943768,(-98497280379),4339330872,11159225480,2213558344,85334874856,14335446004,28331991424,347589422144,239999976000,51923898748],p [r119,r1,r120,r3,r14,r158,r124,r273,r227,r290,r15,r291,r128,r283,r349,r334,r332,r333] [664,1760867415312,1071398729192,16556328253872,1102352120384,731702097248,9982437632144,(-2412380222116),2585969743144,2316828546659,360164462376,194513617592,183725342552,8546198807544,575253100800,22863627756612,9937560375856,4116650407324],p [r119,r1,r120,r37,r38,r3,r14,r158,r124,r227,r290,r15,r128,r352,r283,r316,r334,r353] [4,10607635032,6454209212,32704912132,49443686352,99736917192,6640675424,5579612740,103261213780,44642952936,5636620607,2169665436,1106779172,47813122444,53826662908,5579612740,66955384880,8152455248],p [r119,r1,r120,r37,r3,r14,r158,r124,r300,r273,r227,r290,r15,r128,r283,r316,r349,r305] [12,31822905096,19362627636,370700574702,299210751576,19922026272,16738838220,730700538702,90861946102,200866154640,172213383680,(-33306676839),6508996308,3320337516,161479988724,88458521886,24457365744,473494318592],p [r119,r1,r120,r14,r158,r227,r290,r15,r291,r128,r352,r283,r316,r349,r334,r332,r309,r337] [316,838003167528,509882527748,524613358496,387821423520,3526793281944,657164959713,171403569444,52967982940,87435554588,2929748946036,4146370403852,652661338220,432172032832,7831938586640,9479999052000,7522020093340,7879216458168],p [r119,r1,r120,r3,r14,r227,r290,r15,r291,r128,r352,r283,r316,r334,r332,r354,r309,r355] [4,10607635032,6454209212,217829474976,6640675424,44642952936,10247576927,2169665436,2038113812,1106779172,29369297164,49750435284,10190569060,122286860720,119999988000,3541498928,89428344820,118092557784],p [r119,r1,r120,r36,r2,r3,r14,r87,r273,r227,r290,r15,r291,r128,r367,r368,r369,r370] [40,106076350320,64542092120,849342652980,3568946471472,997369171920,66406754240,1199999880000,350657867020,1147745263400,263563478935,21696654360,70131573404,11067791720,801996397728,199001741136,14335446004,3857236857220],p [r119,r1,r120,r37,r3,r14,r45,r124,r273,r308,r227,r290,r15,r291,r128,r301,r368,r371] [8,21215270064,12908418424,1084763484484,199473834384,13281350848,85334874856,1324763460484,55796127400,380186494628,1721624139184,(-433272007001),4339330872,11159225480,2213558344,408857386636,28331991424,1287175007740],p [r119,r1,r120,r36,r2,r3,r14,r87,r273,r227,r290,r15,r291,r128,r367,r285,r368,r370] [8,21215270064,12908418424,155533084592,576169012656,199473834384,13281350848,239999976000,41460681396,172207268664,45544972785,4339330872,11159225480,2213558344,154665101144,14335446004,28331991424,628092911404],p [r119,r1,r120,r36,r2,r3,r14,r158,r87,r273,r227,r290,r15,r291,r128,r367,r285,r370] [8,21215270064,12908418424,127201093168,16612182032,199473834384,13281350848,7082997856,239999976000,(-15203301452),58879302968,31378977073,4339330872,4076227624,2213558344,140499105432,42667437428,344772997164],p [r119,r1,r120,r37,r3,r14,r158,r45,r124,r273,r308,r227,r290,r15,r291,r128,r381,r335] [1132,3001960714056,1826541206996,3160436034976,28225547565336,1879311144992,908619045020,13892122882164,37120432638976,4260675847020,9373488674644,58649262073504,(-8505220731679),614015318388,670411360400,313218505676,20699372253936,374500606416],p [r119,r1,r120,r37,r38,r3,r14,r158,r45,r124,r273,r308,r227,r290,r15,r128,r381,r349] [4,10607635032,6454209212,94080684272,134082272080,99736917192,6640675424,5579612740,53826662908,79998400192,5579612740,12275154428,104902796128,(-11102225613),2169665436,1106779172,71247502352,8152455248],p [r119,r1,r120,r37,r38,r3,r14,r49,r124,r273,r227,r290,r15,r51,r382,r383,r128,r384] [20,53038175160,32271046060,5400133104108,2594868887948,498684585960,33203377120,175328933510,2353290235100,1753289815100,3729794394880,(-701030894705),10848327180,134566657270,1051973921060,70131589404,5533895860,112365115108],p [r119,r1,r120,r37,r3,r14,r49,r124,r300,r273,r227,r290,r15,r51,r383,r128,r352,r385] [8,21215270064,12908418424,54830268015,199473834384,13281350848,70131573404,294830244015,33670899517,223184573600,400971455004,(-55682127666),4339330872,53826662908,5579612740,2213558344,161422387306,66375747649],p [r119,r1,r120,r3,r14,r49,r124,r273,r227,r290,r15,r51,r386,r383,r128,r332,r316,r305] [12,31822905096,19362627636,299210751576,19922026272,105197360106,290726318196,153052968196,440034795200,(-83523191499),6508996308,80739994362,181723892204,8369419110,3320337516,69273645804,112365115108,322844774612],p [r119,r1,r120,r3,r14,r49,r273,r227,r290,r15,r51,r382,r128,r352,r387,r332,r316,r309] [4,10607635032,6454209212,99736917192,6640675424,35065786702,(-10131515404),24379922128,56999867,2169665436,26913331454,10131547404,1106779172,39736995192,5579612740,109868440596,20263062808,109868568596]]
@[reducible] def c20:List FQ.C:=[p [r119,r1,r120,r38,r3,r14,r6,r124,r273,r307,r227,r290,r15,r383,r128,r388,r389,r283] [12,31822905096,19362627636,322844774612,299210751576,19922026272,24457365744,149605435788,153052968196,181723892204,440034795200,(-83523191499),6508996308,8369419110,3320337516,(-839345815216),69358777096,210394720212],p [r119,r1,r120,r86,r3,r14,r49,r300,r273,r227,r290,r15,r51,r390,r391,r128,r332,r392] [12,31822905096,19362627636,730042139513,299210751576,19922026272,105197360106,174556137202,502165242600,440034795200,(-83523191499),6508996308,80739994362,239808982701,8369419110,3320337516,767197328901,62191022094],p [r119,r1,r120,r86,r3,r14,r49,r273,r227,r290,r15,r51,r390,r128,r332,r393,r382,r394] [12,31822905096,19362627636,468207933710,299210751576,19922026272,105197360106,153052968196,440034795200,(-83523191499),6508996308,80739994362,327087051302,3320337516,505363123098,112365115108,181723892204,8369419110],p [r119,r1,r120,r14,r49,r273,r308,r227,r290,r15,r51,r390,r128,r332,r395,r396,r337,r33] [4,10607635032,6454209212,6640675424,35065786702,(-27898063700),41460681396,154689551120,(-30845296103),2169665436,26913331454,7065862196,1106779172,182861977596,2789806370,12016929080,99736917192,78751283328],p [r119,r1,r120,r86,r3,r14,r49,r17,r273,r290,r15,r51,r128,r332,r395,r401,r402,r403] [4,10607635032,6454209212,690523740320,99736917192,6640675424,35065786702,157987995144,(-101315474040),76043613397,2169665436,26913331454,1106779172,322630936080,10131547404,335130322756,709208350280,14683482068],p [r119,r1,r120,r86,r2,r3,r14,r49,r273,r227,r290,r15,r51,r128,r332,r395,r402,r404] [8,21215270064,12908418424,123447552408,29366964136,199473834384,13281350848,70131573404,(-14335446004),60615013864,31595940935,4339330872,53826662908,2213558344,351592230800,5579612740,349112274404,41460681396],p [r119,r1,r120,r3,r14,r49,r17,r273,r308,r290,r15,r51,r128,r332,r401,r402,r405,r406] [10,26519087580,16135523030,249342292980,16601688560,87664466755,178261200256,(-165197386106),10131547404,28777431939,5424163590,67283328635,2766947930,299999970000,144934291298,114539729086,13949031850,165197386106],p [r119,r1,r120,r86,r14,r158,r49,r273,r308,r227,r290,r15,r51,r390,r128,r332,r407,r337] [4,10607635032,6454209212,20269730076,6640675424,5579612740,35065786702,5579612740,12275154428,104902796128,(-11102225613),2169665436,26913331454,57171877540,1106779172,177171865540,71247502352,99736917192],p [r119,r1,r120,r37,r38,r3,r14,r49,r124,r300,r273,r227,r290,r15,r51,r412,r413,r128] [12,31822905096,19362627636,937375228320,99660265012,299210751576,19922026272,105197360106,1197714927308,335549624708,1047336727212,886403814400,(-167217382599),6508996308,80739994362,43006338012,16738838220,3320337516],p [r119,r1,r120,r86,r37,r3,r14,r49,r124,r300,r273,r227,r290,r15,r51,r412,r413,r128] [12,31822905096,19362627636,99660265012,937375228320,299210751576,19922026272,105197360106,1297375192320,335549624708,1047336727212,886403814400,(-167217382599),6508996308,80739994362,43006338012,16738838220,3320337516],p [r119,r1,r91,r120,r37,r38,r3,r14,r158,r122,r124,r300,r273,r307,r227,r163,r291,r128] [4,10607635032,2169665436,6454209212,93915579996,43017694788,99736917192,6640675424,3541498928,16583478428,116312472492,52711925908,155284367284,9500480572,144363983872,27407136109,2038113812,1106779172],p [r119,r1,r91,r120,r37,r38,r3,r14,r49,r124,r273,r307,r227,r163,r51,r382,r383,r128] [12,31822905096,6508996308,19362627636,700628261024,253485997516,299210751576,19922026272,105197360106,288322989980,153052968196,112365115108,440034795200,83523191499,80739994362,69358777096,8369419110,3320337516],p [r119,r1,r91,r120,r86,r3,r14,r158,r49,r124,r273,r308,r227,r163,r51,r390,r391,r128] [396,1050155868168,214796878164,638966711988,16414431268072,9873954802008,657426866976,18025393620,3471512883498,17478323975296,(-2653755944580),3780150373044,14232741943680,2702189138607,2664419813946,254762486896,267178133820,109571138028],p [r119,r1,r91,r120,r37,r38,r3,r14,r49,r124,r300,r273,r227,r163,r51,r412,r413,r128] [12,31822905096,6508996308,19362627636,937375228320,99660265012,299210751576,19922026272,105197360106,1197714927308,335549624708,1047336727212,886403814400,167217382599,80739994362,43006338012,16738838220,3320337516],p [r119,r1,r91,r120,r86,r37,r3,r14,r49,r124,r300,r273,r227,r163,r51,r412,r413,r128] [12,31822905096,6508996308,19362627636,99660265012,937375228320,299210751576,19922026272,105197360106,1297375192320,335549624708,1047336727212,886403814400,167217382599,80739994362,43006338012,16738838220,3320337516],p [r119,r1,r91,r120,r37,r38,r3,r14,r158,r122,r124,r300,r273,r307,r227,r415,r291,r128] [4,10607635032,2169665436,6454209212,93915579996,43017694788,99736917192,6640675424,3541498928,16583478428,116312472492,52711925908,155284367284,9500480572,144363983872,27407136109,2038113812,1106779172],p [r119,r1,r91,r120,r37,r38,r3,r14,r49,r124,r273,r307,r227,r415,r51,r382,r383,r128] [12,31822905096,6508996308,19362627636,700628261024,253485997516,299210751576,19922026272,105197360106,288322989980,153052968196,112365115108,440034795200,83523191499,80739994362,69358777096,8369419110,3320337516],p [r119,r1,r91,r120,r86,r3,r14,r158,r49,r124,r273,r308,r227,r415,r51,r390,r391,r128] [396,1050155868168,214796878164,638966711988,16414431268072,9873954802008,657426866976,18025393620,3471512883498,17478323975296,(-2653755944580),3780150373044,14232741943680,2702189138607,2664419813946,254762486896,267178133820,109571138028],p [r119,r1,r91,r120,r37,r38,r3,r14,r49,r124,r300,r273,r227,r415,r51,r412,r413,r128] [12,31822905096,6508996308,19362627636,937375228320,99660265012,299210751576,19922026272,105197360106,1197714927308,335549624708,1047336727212,886403814400,167217382599,80739994362,43006338012,16738838220,3320337516],p [r119,r1,r91,r120,r86,r37,r3,r14,r49,r124,r300,r273,r227,r415,r51,r412,r413,r128] [12,31822905096,6508996308,19362627636,99660265012,937375228320,299210751576,19922026272,105197360106,1297375192320,335549624708,1047336727212,886403814400,167217382599,80739994362,43006338012,16738838220,3320337516],p [r119,r91,r120,r2,r3,r14,r5,r6,r158,r8,r122,r124,r300,r273,r307,r416,r144,r417] [72,39053977848,116175765816,822768540738,1795264509456,119532157632,99920030517,146744194464,512998803,420106114020,560824811764,1040404171684,142258558153,(-133536138502),139692700138,(-223470787344),(-190937430576),19922025096],p [r119,r91,r120,r2,r3,r14,r5,r6,r158,r8,r122,r124,r300,r273,r307,r145,r146,r417] [72,39053977848,116175765816,822768540738,1795264509456,119532157632,99920030517,146744194464,512998803,420106114020,560824811764,1040404171684,142258558153,(-133536138502),139692700138,(-159824977152),63645810192,19922025096],p [r119,r91,r120,r2,r3,r14,r5,r6,r158,r8,r122,r124,r300,r273,r307,r152,r153,r417] [72,39053977848,116175765816,822768540738,1795264509456,119532157632,99920030517,146744194464,512998803,420106114020,560824811764,1040404171684,142258558153,(-133536138502),139692700138,32533356768,190937430576,19922025096],p [r418,r1,r433,r434,r36,r37,r38,r39,r4,r158,r11,r12,r435,r436,r437,r291,r438] [4,14913299256,5172535096,6732473908,63591189831,215481905107,8228790101,24336918361,120000000400,1649114343,27635147047,135525108204,9769782688,(-28610638814),128582324,1624133669,1493222656],p [r418,r1,r433,r434,r36,r37,r38,r39,r158,r11,r12,r435,r436,r437,r291,r439,r440] [4,14913299256,5172535096,6732473908,63591189831,215481905107,8228790101,24336918361,1649114343,27635147047,135525108204,9769782688,(-28610638814),128582324,1624133669,120000000400,1493222656],p [r418,r1,r433,r434,r36,r37,r38,r39,r4,r11,r12,r435,r436,r437,r441,r291,r438] [4,14913299256,5172535096,6732473908,64690599393,228674819851,21421704845,11144003617,120000000400,27635147047,135525108204,16366240060,(-30809457938),128582324,549704781,1624133669,1493222656],p [r418,r1,r433,r434,r36,r37,r38,r39,r11,r12,r435,r436,r437,r441,r291,r439,r440] [4,14913299256,5172535096,6732473908,64690599393,228674819851,21421704845,11144003617,27635147047,135525108204,16366240060,(-30809457938),128582324,549704781,1624133669,120000000400,1493222656],p [r418,r1,r433,r434,r37,r38,r4,r442,r6,r8,r50,r11,r436,r437,r441,r443,r438] [12,44739897768,15517605288,20197421724,80662751124,9877181356,360000001200,260778004512,19489604028,18140011632,195312852272,116337451992,(-137414881607),385746972,3273248012,309876724692,4479667968],p [r418,r1,r433,r434,r37,r38,r442,r6,r8,r50,r11,r436,r437,r441,r443,r439,r440] [12,44739897768,15517605288,20197421724,80662751124,9877181356,260778004512,19489604028,18140011632,195312852272,116337451992,(-137414881607),385746972,3273248012,309876724692,360000001200,4479667968],p [r418,r1,r433,r434,r37,r4,r6,r8,r11,r12,r444,r436,r437,r445,r446,r438,r392] [2,7456649628,2586267548,3366236954,25255790270,60000000200,3248267338,31970271816,33863043604,16714820435,41648561559,(-12718656749),64291162,4824489424,818312003,746611328,17832098878],p [r418,r1,r433,r434,r36,r37,r39,r4,r442,r49,r50,r12,r436,r437,r51,r438,r447] [2,7456649628,2586267548,3366236954,72090635816,77956882754,3023335272,60000000200,8183120030,17877907696,17832098878,68012360842,(-12718656749),64291162,14629640358,746611328,818312003],p [r418,r1,r433,r434,r36,r39,r4,r442,r6,r8,r50,r11,r12,r436,r437,r438,r448] [2,7456649628,2586267548,3366236954,379714319,9269296529,60000000200,24549360090,3248267338,17217222334,1465858818,26486518863,2547400602,(-12718656749),64291162,746611328,818312003]]
@[reducible] def c21:List FQ.C:=[p [r418,r1,r433,r434,r36,r37,r38,r39,r4,r49,r12,r436,r437,r51,r445,r438,r449] [2,7456649628,2586267548,3366236954,29709176848,45224402634,17832098878,7114895287,60000000200,17877907696,43463000752,(-12718656749),64291162,14629640358,12274680045,746611328,818312003],p [r418,r1,r433,r434,r36,r37,r39,r4,r442,r49,r50,r12,r436,r437,r51,r438,r450] [12,44739897768,15517605288,20197421724,154317733876,173148975444,116337451992,360000001200,32732480120,107267446176,106992593268,211679284332,(-76311940494),385746972,87777842148,4479667968,818312003],p [r418,r1,r433,r434,r36,r37,r39,r4,r442,r49,r50,r12,r436,r437,r51,r438,r451] [24,89479795536,31035210576,40394843448,374100427992,477227871368,232674903984,720000002400,32732480120,214534892352,213985186536,488823528904,(-152623880988),771493944,175555684296,8959335936,818312003],p [r418,r1,r433,r434,r36,r37,r39,r442,r49,r50,r12,r436,r437,r51,r446,r439,r440] [2,7456649628,2586267548,3366236954,35266595681,77956882754,3023335272,8183120030,17877907696,17832098878,68012360842,(-12718656749),64291162,14629640358,818312003,60000000200,746611328],p [r418,r1,r433,r434,r36,r39,r4,r49,r12,r444,r436,r437,r51,r452,r438,r392,r453] [10,37283248140,12931337740,16831184770,54643995420,193437665140,300000001000,89389538480,177688620960,65883394770,(-63593283745),321455810,73148201790,1206122356,3733056640,65038047270,2885437659],p [r418,r1,r433,r434,r39,r4,r49,r11,r12,r436,r437,r51,r452,r438,r305,r392,r454] [10,37283248140,12931337740,16831184770,230466683320,300000001000,68709803480,20679735000,128154509370,(-63593283745),321455810,52468466790,1206122356,3733056640,31919134350,65038047270,2885437659],p [r418,r1,r433,r434,r39,r4,r49,r11,r12,r436,r437,r51,r452,r438,r305,r392,r455] [20,74566496280,25862675480,33662369540,403224613460,600000002000,137419606960,41359470000,256309018740,(-127186567490),642911620,104936933580,5297682371,7466113280,78265456995,72367341360,2885437659],p [r418,r1,r433,r434,r39,r4,r49,r11,r12,r436,r437,r51,r452,r438,r305,r392,r456] [10,37283248140,12931337740,16831184770,217149278740,300000001000,59831533760,29558004720,119276239650,(-63593283745),321455810,43590197070,1428079099,3733056640,28589783205,60598912410,443913486],p [r418,r1,r433,r434,r39,r4,r49,r11,r12,r436,r437,r51,r452,r438,r305,r392,r457] [140,521965473960,181038728360,235636586780,3111116060120,4200000014000,961937248720,289516290000,1794163131180,(-890305972430),4500381340,734558535060,22656588302,52262792960,475722257490,795115155420,2885437659],p [r418,r1,r433,r434,r36,r38,r39,r4,r442,r49,r12,r444,r436,r437,r51,r438,r447] [2,7456649628,2586267548,3366236954,15280095561,17832098878,3023335272,60000000200,8183120030,17877907696,29033919465,38978441377,(-12718656749),64291162,14629640358,746611328,818312003],p [r418,r1,r433,r434,r36,r37,r38,r39,r4,r442,r49,r12,r436,r437,r51,r438,r458] [2,7456649628,2586267548,3366236954,5159816758,28858162574,17832098878,19389575332,60000000200,8183120030,17877907696,35279880722,(-12718656749),64291162,14629640358,746611328,818312003],p [r418,r1,r433,r434,r36,r37,r38,r39,r4,r49,r12,r436,r437,r51,r452,r438,r449] [4,14913299256,5172535096,6732473908,6228073501,41350085088,19297957696,55145390724,120000000400,35755815392,70559761444,(-25437313498),128582324,29259280716,818312003,1493222656,818312003],p [r418,r1,r433,r434,r36,r37,r38,r39,r4,r442,r49,r12,r436,r437,r51,r438,r450] [12,44739897768,15517605288,20197421724,47325140608,173148975444,106992593268,116337451992,360000001200,32732480120,107267446176,211679284332,(-76311940494),385746972,87777842148,4479667968,818312003],p [r418,r1,r433,r434,r36,r37,r38,r39,r4,r442,r49,r12,r436,r437,r51,r438,r451] [24,89479795536,31035210576,40394843448,160115241456,477227871368,213985186536,232674903984,720000002400,32732480120,214534892352,488823528904,(-152623880988),771493944,175555684296,8959335936,818312003],p [r418,r1,r433,r434,r86,r2,r37,r4,r6,r8,r11,r12,r436,r437,r452,r438,r459] [2,7456649628,2586267548,3366236954,12274648045,23083501272,17072734240,60000000200,3248267338,35755815392,35755815392,2547400602,(-12718656749),64291162,818312003,746611328,24549360090],p [r418,r1,r433,r434,r86,r37,r442,r6,r8,r50,r11,r12,r436,r437,r452,r439,r440] [2,7456649628,2586267548,3366236954,10808789227,18538593058,24549360090,3248267338,35755815392,1465858818,35755815392,2547400602,(-12718656749),64291162,818312003,60000000200,746611328],p [r418,r1,r433,r434,r37,r38,r39,r4,r49,r50,r12,r436,r437,r51,r445,r460,r438] [2,7456649628,2586267548,3366236954,45224402634,10717235591,7114895287,60000000200,17877907696,7114863287,43463000752,(-12718656749),64291162,14629640358,12274680045,818312003,746611328],p [r418,r1,r433,r434,r37,r38,r39,r49,r50,r12,r436,r437,r51,r445,r460,r439,r440] [2,7456649628,2586267548,3366236954,45224402634,10717235591,7114895287,17877907696,7114863287,43463000752,(-12718656749),64291162,14629640358,12274680045,818312003,60000000200,746611328],p [r418,r1,r433,r434,r36,r39,r4,r6,r8,r11,r444,r436,r437,r461,r438,r453,r392] [10,37283248140,12931337740,16831184770,87812360210,9718432400,300000001000,16241336690,188659388520,183719232740,267694462850,(-63593283745),321455810,603061178,3733056640,3488498837,83129882610],p [r418,r1,r433,r434,r36,r37,r4,r442,r49,r50,r11,r12,r436,r437,r51,r438,r447] [2,7456649628,2586267548,3366236954,75113971088,84003553298,60000000200,8183120030,14854572424,17832098878,3023335272,68012360842,(-12718656749),64291162,11606305086,746611328,818312003],p [r418,r1,r433,r434,r36,r37,r4,r442,r6,r8,r50,r11,r12,r436,r437,r438,r458] [2,7456649628,2586267548,3366236954,42381490968,67637313238,60000000200,8183120030,3248267338,3023335272,17832098878,19389575332,35279880722,(-12718656749),64291162,746611328,818312003],p [r418,r1,r433,r434,r36,r37,r4,r6,r8,r50,r11,r12,r436,r437,r461,r438,r449] [22,82023145908,28448943028,37028606494,576668521053,850391006008,660000002200,35730940718,33256687992,171603727568,213285328652,453543648182,(-139905224239),707202782,2454936009,8212724608,6546496024],p [r418,r1,r433,r434,r36,r37,r4,r442,r6,r8,r50,r11,r12,r436,r437,r438,r451] [24,89479795536,31035210576,40394843448,606775331976,942577679336,720000002400,32732480120,38979208056,36280023264,213985186536,232674903984,488823528904,(-152623880988),771493944,8959335936,818312003],p [r418,r1,r433,r434,r37,r39,r4,r6,r8,r11,r444,r436,r437,r461,r438,r454,r392] [10,37283248140,12931337740,16831184770,33685209800,97530792610,300000001000,16241336690,152574621580,165676849270,128154509370,(-63593283745),321455810,603061178,3733056640,3488498837,83129882610],p [r418,r1,r433,r434,r36,r37,r38,r4,r442,r6,r8,r11,r12,r436,r437,r438,r458] [2,7456649628,2586267548,3366236954,24549392090,67637313238,17832098878,60000000200,8183120030,3248267338,3023335272,19389575332,35279880722,(-12718656749),64291162,746611328,818312003],p [r418,r1,r433,r434,r36,r37,r38,r4,r6,r8,r11,r12,r436,r437,r461,r438,r449] [22,82023145908,28448943028,37028606494,405064793485,850391006008,171603727568,660000002200,35730940718,33256687992,213285328652,453543648182,(-139905224239),707202782,2454936009,8212724608,6546496024],p [r418,r1,r433,r434,r36,r37,r38,r4,r442,r6,r8,r11,r12,r436,r437,r438,r450] [12,44739897768,15517605288,20197421724,163662592600,405823879428,106992593268,360000001200,32732480120,19489604028,18140011632,116337451992,211679284332,(-76311940494),385746972,4479667968,818312003],p [r418,r1,r433,r434,r36,r37,r38,r4,r442,r6,r8,r11,r12,r436,r437,r438,r451] [24,89479795536,31035210576,40394843448,392790145440,942577679336,213985186536,720000002400,32732480120,38979208056,36280023264,232674903984,488823528904,(-152623880988),771493944,8959335936,818312003],p [r418,r1,r433,r434,r36,r37,r38,r4,r6,r8,r11,r12,r436,r437,r461,r438,r455] [22,82023145908,28448943028,37028606494,405064793485,850391006008,171603727568,660000002200,35730940718,33256687992,213285328652,453543648182,(-139905224239),707202782,2454936009,8212724608,6546496024],p [r418,r1,r433,r434,r39,r4,r73,r49,r11,r12,r436,r437,r51,r461,r438,r456,r392] [250,932081203500,323283443500,420779619250,5485150101835,7500000025000,229197686465,1438665180040,796073281960,2924782827290,(-1589832093625),8036395250,1032631762790,18565028287,93326416000,13953995348,2043362076880],p [r418,r1,r433,r434,r39,r4,r73,r49,r11,r12,r436,r437,r51,r461,r438,r457,r392] [130,484682225820,168107390620,218805402010,2916466431555,3900000013000,166626381145,893227445240,268836555000,1666008621810,(-826712688685),4178925530,682090068270,11328294151,48529736320,3488498837,1045803485560],p [r418,r1,r433,r434,r86,r2,r442,r6,r8,r50,r11,r436,r437,r441,r461,r439,r440] [300,1118497444200,387940132200,504935543100,1640523942245,307506657090,5744758301070,487240100700,453500290800,3113182062600,2908436299800,(-1756873114760),9643674300,30185079518,77469181173,9000000030000,111991699200]]
@[reducible] def c22:List FQ.C:=[p [r418,r1,r433,r434,r36,r39,r4,r6,r8,r11,r444,r436,r437,r462,r438,r453,r392] [30,111849744420,38794013220,50493554310,230268715840,83430803220,900000003000,48724010070,553916942000,545127086440,778960941430,(-190779851235),964367430,2412244712,11199169920,9862435333,267481483170],p [r418,r1,r433,r434,r36,r37,r4,r6,r8,r50,r11,r12,r436,r437,r462,r438,r449] [20,74566496280,25862675480,33662369540,558836390175,840035532980,600000002000,32482673380,30233352720,178320988780,193895753320,434630007520,(-127186567490),642911620,2454936009,7466113280,5728184021],p [r418,r1,r433,r434,r37,r39,r4,r6,r8,r11,r444,r436,r437,r462,r438,r454,r392] [30,111849744420,38794013220,50493554310,131208688300,313699519060,900000003000,48724010070,487876923640,512107077260,384463528110,(-190779851235),964367430,2412244712,11199169920,9862435333,267481483170],p [r418,r1,r433,r434,r36,r37,r38,r4,r6,r8,r11,r12,r436,r437,r462,r438,r449] [20,74566496280,25862675480,33662369540,380515401395,840035532980,178320988780,600000002000,32482673380,30233352720,193895753320,434630007520,(-127186567490),642911620,2454936009,7466113280,5728184021],p [r418,r1,r433,r434,r36,r37,r38,r4,r6,r8,r11,r12,r436,r437,r462,r438,r455] [20,74566496280,25862675480,33662369540,380515401395,840035532980,178320988780,600000002000,32482673380,30233352720,193895753320,434630007520,(-127186567490),642911620,2454936009,7466113280,5728184021],p [r418,r1,r433,r434,r37,r39,r4,r49,r11,r12,r436,r437,r51,r462,r438,r456,r392] [190,708381714660,245695417060,319792510630,600864868130,4339512337635,5700000019000,807805125395,890596105725,2237686971370,(-1208272391155),6107660390,499219728285,18565028287,70928076160,9862435333,1694049393410],p [r418,r1,r433,r434,r37,r39,r4,r49,r11,r12,r436,r437,r51,r462,r438,r457,r392] [400,1491329925600,517253509600,673247390800,1617950039560,9374590197820,12000000040000,1939417119420,1636164419780,5126180374800,(-2543731349800),12858232400,1289763651820,45313176604,149322265600,9862435333,3566419775600],p [r418,r1,r433,r434,r36,r37,r38,r39,r4,r49,r12,r436,r437,r51,r462,r438,r449] [20,74566496280,25862675480,33662369540,186619648075,452244026340,178320988780,193895753320,600000002000,178779076960,434630007520,(-127186567490),642911620,146296403580,2454936009,7466113280,5728184021],p [r418,r1,r433,r434,r86,r37,r442,r6,r8,r50,r11,r436,r437,r441,r462,r439,r440] [240,894797955360,310352105760,403948434480,1222724694385,63871399020,5215560090240,389792080560,362800232640,2554417049100,2326749039840,(-1457144612590),7714939440,13818839458,77469181173,7200000024000,89593359360],p [r418,r1,r433,r434,r36,r37,r38,r39,r4,r158,r11,r12,r435,r465,r466,r291,r440] [4,14913299256,5172535096,6732473908,63591189831,215481905107,8228790101,24336918361,120000000400,1649114343,27635147047,135525108204,9769782688,(-28610638814),128582324,1624133669,1493222656],p [r418,r1,r433,r434,r36,r37,r38,r39,r4,r11,r12,r435,r465,r466,r441,r291,r440] [4,14913299256,5172535096,6732473908,64690599393,228674819851,21421704845,11144003617,120000000400,27635147047,135525108204,16366240060,(-30809457938),128582324,549704781,1624133669,1493222656],p [r418,r1,r433,r434,r37,r38,r4,r442,r6,r8,r50,r11,r465,r466,r441,r443,r440] [12,44739897768,15517605288,20197421724,80662751124,9877181356,360000001200,260778004512,19489604028,18140011632,195312852272,116337451992,(-137414881607),385746972,3273248012,309876724692,4479667968],p [r418,r1,r433,r434,r36,r37,r39,r4,r442,r49,r50,r12,r465,r466,r51,r446,r440] [2,7456649628,2586267548,3366236954,35266595681,77956882754,3023335272,60000000200,8183120030,17877907696,17832098878,68012360842,(-12718656749),64291162,14629640358,818312003,746611328],p [r418,r1,r433,r434,r86,r37,r4,r442,r6,r8,r50,r11,r12,r465,r466,r452,r440] [2,7456649628,2586267548,3366236954,10808789227,18538593058,60000000200,24549360090,3248267338,35755815392,1465858818,35755815392,2547400602,(-12718656749),64291162,818312003,746611328],p [r418,r1,r433,r434,r37,r38,r39,r4,r49,r50,r12,r465,r466,r51,r445,r460,r440] [2,7456649628,2586267548,3366236954,45224402634,10717235591,7114895287,60000000200,17877907696,7114863287,43463000752,(-12718656749),64291162,14629640358,12274680045,818312003,746611328],p [r418,r1,r433,r434,r86,r2,r4,r442,r6,r8,r50,r11,r465,r466,r441,r461,r440] [300,1118497444200,387940132200,504935543100,1640523942245,307506657090,9000000030000,5744758301070,487240100700,453500290800,3113182062600,2908436299800,(-1756873114760),9643674300,30185079518,77469181173,111991699200],p [r418,r1,r433,r434,r86,r37,r4,r442,r6,r8,r50,r11,r465,r466,r441,r462,r440] [240,894797955360,310352105760,403948434480,1222724694385,63871399020,7200000024000,5215560090240,389792080560,362800232640,2554417049100,2326749039840,(-1457144612590),7714939440,13818839458,77469181173,89593359360],p [r418,r1,r433,r434,r36,r37,r38,r39,r4,r158,r11,r12,r435,r469,r470,r291,r440] [4,14913299256,5172535096,6732473908,63591189831,215481905107,8228790101,24336918361,120000000400,1649114343,27635147047,135525108204,9769782688,28610638814,128582324,1624133669,1493222656],p [r418,r1,r433,r434,r36,r37,r38,r39,r4,r11,r12,r435,r469,r470,r441,r291,r440] [4,14913299256,5172535096,6732473908,64690599393,228674819851,21421704845,11144003617,120000000400,27635147047,135525108204,16366240060,30809457938,128582324,549704781,1624133669,1493222656],p [r418,r1,r433,r434,r37,r38,r4,r442,r6,r8,r50,r11,r469,r470,r441,r443,r440] [12,44739897768,15517605288,20197421724,80662751124,9877181356,360000001200,260778004512,19489604028,18140011632,195312852272,116337451992,137414881607,385746972,3273248012,309876724692,4479667968],p [r418,r1,r433,r434,r36,r37,r39,r4,r442,r49,r50,r12,r469,r470,r51,r446,r440] [2,7456649628,2586267548,3366236954,35266595681,77956882754,3023335272,60000000200,8183120030,17877907696,17832098878,68012360842,12718656749,64291162,14629640358,818312003,746611328],p [r418,r1,r433,r434,r86,r37,r4,r442,r6,r8,r50,r11,r12,r469,r470,r452,r440] [2,7456649628,2586267548,3366236954,10808789227,18538593058,60000000200,24549360090,3248267338,35755815392,1465858818,35755815392,2547400602,12718656749,64291162,818312003,746611328],p [r418,r1,r433,r434,r37,r38,r39,r4,r49,r50,r12,r469,r470,r51,r445,r460,r440] [2,7456649628,2586267548,3366236954,45224402634,10717235591,7114895287,60000000200,17877907696,7114863287,43463000752,12718656749,64291162,14629640358,12274680045,818312003,746611328],p [r418,r1,r433,r434,r86,r2,r4,r442,r6,r8,r50,r11,r469,r470,r441,r461,r440] [300,1118497444200,387940132200,504935543100,1640523942245,307506657090,9000000030000,5744758301070,487240100700,453500290800,3113182062600,2908436299800,1756873114760,9643674300,30185079518,77469181173,111991699200],p [r418,r1,r433,r434,r86,r37,r4,r442,r6,r8,r50,r11,r469,r470,r441,r462,r440] [240,894797955360,310352105760,403948434480,1222724694385,63871399020,7200000024000,5215560090240,389792080560,362800232640,2554417049100,2326749039840,1457144612590,7714939440,13818839458,77469181173,89593359360],p [r418,r1,r433,r86,r37,r24,r121,r4,r158,r49,r50,r477,r478,r479,r438,r51,r488,r445] [4,14913299256,5172535096,50761914268,34680302940,24611003152,24611003152,120000000400,3273248012,35755815392,55303685828,40271942095,128582324,6732473908,1493222656,29259280716,175879027812,89576137912],p [r418,r1,r433,r86,r24,r121,r4,r49,r50,r477,r478,r479,r438,r51,r332,r488,r445,r452] [4,14913299256,5172535096,98224010442,18064507128,18064507128,120000000400,35755815392,2931717636,40271942095,128582324,6732473908,1493222656,29259280716,43877649348,228250996004,89576137912,1636624006],p [r418,r1,r433,r86,r24,r121,r4,r49,r50,r477,r478,r479,r438,r51,r332,r488,r445,r461] [6,22369948884,7758802644,122786655573,35279880722,35279880722,180000000600,53633723088,28946936544,74728373195,192873486,10098710862,2239833984,43888921074,8534633812,383292094156,93448606718,2454936009],p [r418,r1,r433,r2,r37,r24,r121,r4,r49,r50,r477,r478,r479,r438,r51,r488,r445,r462] [12,44739897768,15517605288,196474590966,293969003762,86926001504,86926001504,360000001200,107267446176,303467184234,153548306405,385746972,20197421724,4479667968,87777842148,750217948252,203263453496,4909872018],p [r418,r1,r433,r86,r2,r4,r88,r477,r478,r479,r438,r332,r291,r367,r285,r480,r496] [4,14913299256,5172535096,86925937504,42893754532,120000000400,234222162044,16366239981,128582324,6732473908,1493222656,119067395496,3273248012,195443011380,16366240060,6046670544,6596457372],p [r516,r479,r517,r86,r2,r38,r24,r121,r14,r5,r49,r87,r518,r439,r519,r142,r520,r521] [3,3879401322,5049355431,82004121081,6123348812,7584344224,9456820331,9456820331,90000000300,2454936009,4872401007,43888921074,11184974442,89033722159,96436743,63090543419,2364205142,1119916992],p [r516,r479,r86,r24,r121,r14,r5,r6,r49,r87,r518,r439,r124,r436,r525,r142,r16,r521] [3,3879401322,83465116493,9456820331,9456820331,90000000300,2454936009,3061674406,1810726601,50012269886,11184974442,89033722159,1460995412,(-2074894913),96436743,63090543419,5049355431,1119916992]]
@[reducible] def c23:List FQ.C:=[p [r516,r479,r517,r86,r38,r24,r121,r14,r5,r6,r49,r87,r436,r525,r142,r528,r144,r521] [3,3879401322,5049355431,82004121081,1460995412,9456820331,9456820331,90000000300,2454936009,3061674406,1810726601,50012269886,(-2074894913),96436743,63090543419,89033722159,(-11184974442),1119916992],p [r516,r479,r517,r86,r38,r24,r121,r14,r5,r6,r49,r87,r436,r525,r142,r529,r146,r521] [3,3879401322,5049355431,82004121081,1460995412,9456820331,9456820331,90000000300,2454936009,3061674406,1810726601,50012269886,(-2074894913),96436743,63090543419,(-85305397345),3728324814,1119916992],p [r516,r479,r517,r86,r24,r121,r14,r5,r6,r49,r87,r124,r436,r525,r142,r530,r531,r521] [3,3879401322,5049355431,83465116493,9456820331,9456820331,90000000300,2454936009,3061674406,1810726601,50012269886,1460995412,(-2074894913),96436743,63090543419,77848747717,11184974442,1119916992],p [r516,r517,r86,r2,r38,r24,r121,r14,r5,r49,r87,r518,r156,r533,r534,r535,r15,r521] [3,5049355431,56060942341,69213892231,7584344224,9456820331,9456820331,90000000300,2454936009,4872401007,43888921074,11184974442,37147364679,25943178740,2364205142,96436743,3879401322,1119916992],p [r516,r1,r86,r2,r24,r121,r14,r5,r6,r49,r87,r194,r563,r546,r548,r561,r549,r568] [3,11184974442,18913577662,61629548007,9456820331,9456820331,90000000300,2454936009,3792172112,1080228895,51473265298,(-8299579652),48332339121,3879401322,5049355431,96436743,1119916992,63090543419],p [r516,r1,r86,r37,r24,r121,r14,r5,r6,r73,r195,r563,r550,r551,r561,r552,r487,r283] [1,3728324814,19999981000,10233155126,4535536719,4535536719,30000000100,818312003,1624133669,7334726027,5464464281,16110779707,1293133774,1683118477,32145581,373305664,20543182669,17877907696],p [r516,r1,r86,r2,r14,r5,r88,r246,r194,r563,r550,r551,r561,r552,r332,r367,r284] [1,3728324814,27334707027,2665274973,30000000100,818312003,9456820331,17877907696,385746893,16110779707,1293133774,1683118477,32145581,373305664,29766848874,27334728027,1624133669],p [r516,r1,r86,r2,r24,r121,r14,r5,r6,r194,r563,r550,r551,r561,r552,r388,r283,r575] [3,11184974442,18913577662,61629548007,9456820331,9456820331,90000000300,2454936009,4872401007,(-8299579652),48332339121,3879401322,5049355431,96436743,1119916992,51473265298,53633723088,63090543419],p [r516,r1,r479,r86,r2,r24,r121,r14,r5,r6,r563,r620,r16,r621,r545,r622,r283,r332] [3,11184974442,3879401322,82004121081,61629548007,9456820331,9456820331,90000000300,2454936009,4872401007,48332339121,(-2074894913),5049355431,96436743,1119916992,63090543419,53633723088,51473265298]]
@[reducible] def c24:List FQ.C:=[p [r94,r164,r165,r166,r167,r168,r169,r170,r171,r8,r4,r172,r15,r83,r173,r16,r174,r175,r39] [197574739744,52598688053,32271046060,5533895860,210394752212,20,498684585960,52598688053,70131637404,280526389616,140262954808,109079438172,53038175160,40762276240,33203377120,27898063700,10848327180,1139997340,800000],p [r94,r164,r176,r177,r178,r179,r180,r181,r39,r6,r182,r14,r16,r83,r173,r15,r183,r184,r26] [197574739744,52598688053,10848327180,210394752212,20,498684585960,52598688053,70131637404,280526389616,140262954808,109079438172,53038175160,40762276240,33203377120,32271046060,27898063700,5533895860,1139997340,800000],p [r94,r164,r185,r186,r187,r188,r189,r101,r190,r191,r36,r14,r192,r16,r173,r174,r83,r193,r8] [197574739744,52598688053,32271046060,10848327180,5533895860,210394752212,20,498684585960,52598688053,70131637404,280526389616,140262954808,109079438172,53038175160,40762276240,33203377120,27898063700,1139997340,800000],p [r119,r1,r36,r173,r3,r14,r5,r6,r8,r122,r17,r124,r194,r195,r196,r197,r198,r199,r200] [20,53038175160,140262954808,800000,498684585960,33203377120,27898063700,40762276240,280523989616,210393952212,197574739744,109079438172,1139997340,70131637404,52598688053,52598688053,10848327180,32271046060,5533895860],p [r119,r1,r36,r173,r3,r14,r5,r6,r8,r122,r17,r124,r194,r195,r196,r197,r205,r16,r206] [20,53038175160,140262954808,800000,498684585960,33203377120,27898063700,40762276240,280523989616,210393952212,197574739744,109079438172,1139997340,70131637404,52598688053,52598688053,10848327180,32271046060,5533895860],p [r119,r1,r36,r173,r3,r14,r5,r6,r8,r122,r17,r124,r194,r195,r196,r197,r205,r207,r208] [20,53038175160,140262954808,800000,498684585960,33203377120,27898063700,40762276240,280523989616,210393952212,197574739744,109079438172,1139997340,70131637404,52598688053,52598688053,10848327180,32271046060,5533895860],p [r94,r212,r213,r214,r167,r215,r169,r216,r171,r8,r4,r172,r15,r217,r83,r173,r16,r175,r39] [240968048464,32271046060,5533895860,52598688053,210394752212,20,498684585960,52598688053,70131637404,280526389616,140262954808,109079438172,53038175160,10848327180,40762276240,33203377120,27898063700,1139997340,800000],p [r94,r164,r176,r166,r167,r219,r169,r170,r171,r8,r4,r172,r15,r83,r173,r174,r16,r175,r39] [197574739744,52598688053,10848327180,5533895860,210394752212,20,498684585960,52598688053,70131637404,280526389616,140262954808,109079438172,53038175160,40762276240,33203377120,32271046060,27898063700,1139997340,800000],p [r94,r210,r176,r177,r178,r179,r180,r181,r39,r6,r182,r14,r16,r83,r173,r15,r183,r184,r26] [197574739744,52598688053,10848327180,210394752212,20,498684585960,52598688053,70131637404,280526389616,140262954808,109079438172,53038175160,40762276240,33203377120,32271046060,27898063700,5533895860,1139997340,800000],p [r94,r210,r185,r186,r187,r188,r189,r101,r190,r191,r36,r14,r192,r16,r173,r174,r83,r193,r8] [197574739744,52598688053,32271046060,10848327180,5533895860,210394752212,20,498684585960,52598688053,70131637404,280526389616,140262954808,109079438172,53038175160,40762276240,33203377120,27898063700,1139997340,800000],p [r119,r1,r36,r173,r3,r14,r5,r6,r8,r122,r17,r124,r194,r195,r220,r197,r198,r199,r200] [20,53038175160,140262954808,800000,498684585960,33203377120,27898063700,40762276240,280523989616,210393952212,197574739744,109079438172,1139997340,70131637404,52598688053,52598688053,10848327180,32271046060,5533895860],p [r119,r1,r36,r173,r3,r14,r5,r6,r8,r122,r17,r124,r194,r195,r205,r16,r197,r196,r204] [20,53038175160,140262954808,800000,498684585960,33203377120,27898063700,40762276240,280523989616,210393952212,197574739744,109079438172,1139997340,70131637404,10848327180,32271046060,52598688053,52598688053,5533895860],p [r119,r1,r36,r173,r3,r14,r5,r6,r8,r122,r17,r124,r194,r195,r220,r205,r197,r207,r208] [20,53038175160,140262954808,800000,498684585960,33203377120,27898063700,40762276240,280523989616,210393952212,197574739744,109079438172,1139997340,70131637404,52598688053,10848327180,52598688053,32271046060,5533895860],p [r94,r210,r222,r223,r167,r168,r169,r170,r171,r8,r4,r172,r15,r217,r83,r173,r16,r175,r39] [240968048464,52598688053,32271046060,5533895860,210394752212,20,498684585960,52598688053,70131637404,280526389616,140262954808,109079438172,53038175160,10848327180,40762276240,33203377120,27898063700,1139997340,800000],p [r94,r164,r185,r186,r224,r188,r189,r101,r190,r191,r36,r14,r192,r16,r173,r174,r83,r193,r8] [197574739744,52598688053,32271046060,10848327180,5533895860,210394752212,20,498684585960,52598688053,70131637404,280526389616,140262954808,109079438172,53038175160,40762276240,33203377120,27898063700,1139997340,800000],p [r94,r210,r185,r186,r167,r225,r169,r170,r171,r8,r4,r172,r15,r83,r173,r16,r183,r175,r39] [197574739744,52598688053,32271046060,10848327180,210394752212,20,498684585960,52598688053,70131637404,280526389616,140262954808,109079438172,53038175160,40762276240,33203377120,27898063700,5533895860,1139997340,800000],p [r94,r211,r185,r186,r187,r188,r189,r101,r190,r191,r36,r14,r192,r16,r173,r174,r83,r193,r8] [197574739744,52598688053,32271046060,10848327180,5533895860,210394752212,20,498684585960,52598688053,70131637404,280526389616,140262954808,109079438172,53038175160,40762276240,33203377120,27898063700,1139997340,800000],p [r119,r1,r36,r173,r3,r14,r5,r6,r8,r122,r17,r124,r194,r195,r226,r197,r198,r199,r200] [20,53038175160,140262954808,800000,498684585960,33203377120,27898063700,40762276240,280523989616,210393952212,197574739744,109079438172,1139997340,70131637404,52598688053,52598688053,10848327180,32271046060,5533895860],p [r119,r1,r36,r173,r3,r14,r5,r6,r8,r122,r17,r124,r194,r195,r205,r207,r197,r196,r204] [20,53038175160,140262954808,800000,498684585960,33203377120,27898063700,40762276240,280523989616,210393952212,197574739744,109079438172,1139997340,70131637404,10848327180,32271046060,52598688053,52598688053,5533895860],p [r119,r1,r36,r173,r3,r14,r5,r6,r8,r122,r17,r124,r194,r195,r205,r207,r197,r220,r206] [20,53038175160,140262954808,800000,498684585960,33203377120,27898063700,40762276240,280523989616,210393952212,197574739744,109079438172,1139997340,70131637404,10848327180,32271046060,52598688053,52598688053,5533895860],p [r119,r1,r36,r173,r3,r14,r5,r6,r8,r122,r124,r194,r195,r227,r205,r207,r197,r228,r208] [20,53038175160,140262954808,800000,498684585960,33203377120,27898063700,40762276240,280523989616,210393952212,109079438172,1139997340,70131637404,12820012468,10848327180,32271046060,52598688053,52598688053,5533895860],p [r119,r1,r36,r173,r3,r14,r5,r6,r8,r122,r124,r194,r195,r227,r197,r228,r198,r199,r200] [20,53038175160,140262954808,800000,498684585960,33203377120,27898063700,40762276240,280523989616,210393952212,109079438172,1139997340,70131637404,12820012468,52598688053,52598688053,10848327180,32271046060,5533895860],p [r119,r1,r36,r173,r3,r14,r5,r6,r8,r122,r17,r124,r194,r195,r226,r205,r207,r197,r208] [20,53038175160,140262954808,800000,498684585960,33203377120,27898063700,40762276240,280523989616,210393952212,197574739744,109079438172,1139997340,70131637404,52598688053,10848327180,32271046060,52598688053,5533895860],p [r94,r211,r222,r223,r167,r168,r169,r170,r171,r8,r4,r172,r15,r217,r83,r173,r16,r175,r39] [240968048464,52598688053,32271046060,5533895860,210394752212,20,498684585960,52598688053,70131637404,280526389616,140262954808,109079438172,53038175160,10848327180,40762276240,33203377120,27898063700,1139997340,800000],p [r119,r1,r36,r173,r3,r14,r5,r6,r8,r122,r17,r124,r194,r195,r198,r199,r197,r196,r204] [20,53038175160,140262954808,800000,498684585960,33203377120,27898063700,40762276240,280523989616,210393952212,197574739744,109079438172,1139997340,70131637404,10848327180,32271046060,52598688053,52598688053,5533895860],p [r119,r1,r36,r173,r3,r14,r5,r6,r8,r122,r17,r124,r194,r195,r198,r199,r197,r220,r206] [20,53038175160,140262954808,800000,498684585960,33203377120,27898063700,40762276240,280523989616,210393952212,197574739744,109079438172,1139997340,70131637404,10848327180,32271046060,52598688053,52598688053,5533895860],p [r119,r1,r36,r173,r3,r14,r5,r6,r8,r122,r17,r124,r194,r195,r198,r199,r197,r226,r208] [20,53038175160,140262954808,800000,498684585960,33203377120,27898063700,40762276240,280523989616,210393952212,197574739744,109079438172,1139997340,70131637404,10848327180,32271046060,52598688053,52598688053,5533895860],p [r94,r231,r232,r233,r234,r235,r236,r237,r238,r4,r6,r239,r240,r15,r83,r173,r16,r241,r5] [18261033186,830084379,4840656909,1627249077,3,25871623944,74802687894,6467905986,8623882648,26727032109,25016191779,9479254813,10674326838,7955726274,6114341436,4980506568,4184709555,170999601,60000],p [r94,r212,r242,r243,r224,r188,r244,r101,r245,r191,r36,r14,r192,r16,r173,r174,r83,r193,r8] [197574739744,32271046060,52598688053,10848327180,5533895860,210394752212,20,498684585960,52598688053,70131637404,280526389616,140262954808,109079438172,53038175160,40762276240,33203377120,27898063700,1139997340,800000],p [r94,r210,r222,r243,r167,r225,r169,r170,r171,r8,r4,r172,r15,r83,r173,r16,r183,r175,r39] [197574739744,52598688053,32271046060,10848327180,210394752212,20,498684585960,52598688053,70131637404,280526389616,140262954808,109079438172,53038175160,40762276240,33203377120,27898063700,5533895860,1139997340,800000],p [r94,r211,r222,r243,r187,r188,r189,r101,r190,r191,r36,r14,r192,r16,r173,r174,r83,r193,r8] [197574739744,52598688053,32271046060,10848327180,5533895860,210394752212,20,498684585960,52598688053,70131637404,280526389616,140262954808,109079438172,53038175160,40762276240,33203377120,27898063700,1139997340,800000],p [r119,r36,r173,r3,r14,r5,r6,r8,r122,r123,r124,r194,r195,r201,r248,r249,r143,r250,r197] [20,140262954808,800000,498684585960,33203377120,27898063700,40762276240,280523989616,210393952212,53038175160,109079438172,1139997340,70131637404,1588476907,10848327180,30682569153,250612914904,5533895860,52598688053]]
@[reducible] def c25:List FQ.C:=[p [r418,r1,r433,r2,r4,r5,r49,r482,r50,r478,r483,r479,r438,r51,r332,r443,r484,r485] [4,14913299256,5172535096,229338860108,120000000400,3273248012,35755815392,37827281324,109338848108,128582324,(-18913640741),6732473908,1493222656,29259280716,9728547388,37827281324,37827281324,147166193432],p [r420,r502,r503,r504,r505,r506,r507,r508,r173,r509,r5,r510,r511,r512,r513,r16,r514,r515] [93493441364,14913299256,6732473908,1493222656,5172535096,128582324,71511630468,4,120000000400,109338828029,71209931033,60548834222,58518561195,37827282272,6496534676,3273247933,79,79],p [r516,r479,r517,r86,r2,r37,r24,r121,r14,r5,r6,r8,r522,r518,r439,r125,r519,r523,r524] [10,12931337740,16831184770,273347070270,79250739852,122844984962,73583096716,73583096716,300000001000,8183120030,16241336690,199764183554,126181086838,37283248140,128537624746,13149497333,321455810,126181086838,3733056640],p [r516,r479,r517,r86,r2,r37,r24,r121,r14,r5,r6,r8,r522,r518,r439,r125,r519,r523,r521] [10,12931337740,16831184770,273347070270,79250739852,122844984962,73583096716,73583096716,300000001000,8183120030,16241336690,199764183554,126181086838,37283248140,128537624746,13149497333,321455810,126181086838,3733056640],p [r516,r479,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r518,r439,r436,r525,r523,r16,r521] [30,38794013220,820041210810,237752219556,168770771332,199764183554,220749290148,220749290148,900000003000,24549360090,48724010070,178779076960,111849744420,385612874238,42341594289,964367430,378543260514,50493554310,11199169920],p [r516,r479,r517,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r436,r525,r523,r528,r144,r521] [30,38794013220,50493554310,820041210810,237752219556,168770771332,199764183554,220749290148,220749290148,900000003000,24549360090,48724010070,178779076960,42341594289,964367430,378543260514,385612874238,(-111849744420),11199169920],p [r516,r479,r517,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r436,r525,r523,r529,r146,r521] [30,38794013220,50493554310,820041210810,237752219556,168770771332,199764183554,220749290148,220749290148,900000003000,24549360090,48724010070,178779076960,42341594289,964367430,378543260514,(-348329626098),37283248140,11199169920],p [r516,r479,r517,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r436,r525,r523,r530,r531,r521] [30,38794013220,50493554310,820041210810,237752219556,168770771332,199764183554,220749290148,220749290148,900000003000,24549360090,48724010070,178779076960,42341594289,964367430,378543260514,273763129818,111849744420,11199169920],p [r516,r479,r517,r86,r2,r38,r14,r536,r49,r87,r522,r518,r156,r533,r159,r535,r469,r521] [2,2586267548,3366236954,48588380466,42812326858,33547665044,60000000200,1636624006,3248267338,24349408698,1636624006,7456649628,24764909786,4444409582,38553128734,64291162,8001658217,746611328],p [r516,r479,r517,r86,r2,r38,r14,r536,r49,r87,r522,r518,r156,r533,r159,r538,r438,r521] [2,2586267548,3366236954,48588380466,42812326858,33547665044,60000000200,1636624006,3248267338,24349408698,1636624006,7456649628,24764909786,4444409582,38553128734,7808784731,64291162,746611328],p [r516,r479,r517,r86,r2,r38,r14,r536,r49,r87,r522,r518,r156,r533,r159,r540,r525,r521] [2,2586267548,3366236954,48588380466,42812326858,33547665044,60000000200,1636624006,3248267338,24349408698,1636624006,7456649628,24764909786,4444409582,38553128734,7808784731,64291162,746611328],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r15,r541,r553,r542,r554,r545] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,(-16599159304),7758802644,10098710862,63090543419,192873486,63090543419,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r553,r542,r554,r546,r16,r547] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,(-16599159304),63090543419,192873486,63090543419,7758802644,10098710862,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r553,r542,r554,r546,r548,r549] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,(-16599159304),63090543419,192873486,63090543419,7758802644,10098710862,2239833984],p [r516,r1,r86,r24,r121,r14,r5,r6,r49,r87,r439,r124,r194,r553,r542,r554,r550,r551,r552] [6,22369948884,166930232986,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,2921990824,(-16599159304),63090543419,192873486,63090543419,7758802644,10098710862,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r15,r541,r542,r554,r553,r545] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,(-16599159304),7758802644,10098710862,192873486,63090543419,63090543419,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r553,r542,r554,r550,r551,r552] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,(-16599159304),63090543419,192873486,63090543419,7758802644,10098710862,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r553,r542,r218,r554,r551,r552] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,186732706010,(-16599159304),63090543419,192873486,7758802644,63090543419,10098710862,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r560,r546,r16,r558,r554,r547] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,(-16599159304),63090543419,7758802644,10098710862,192873486,63090543419,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r560,r546,r558,r554,r548,r549] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,(-16599159304),63090543419,7758802644,192873486,63090543419,10098710862,2239833984],p [r516,r1,r86,r24,r121,r14,r5,r6,r49,r87,r439,r124,r194,r560,r558,r554,r550,r551,r552] [6,22369948884,166930232986,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,2921990824,(-16599159304),63090543419,192873486,63090543419,7758802644,10098710862,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r546,r16,r558,r554,r553,r545] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,(-16599159304),7758802644,10098710862,192873486,63090543419,63090543419,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r546,r16,r558,r554,r560,r547] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,(-16599159304),7758802644,10098710862,192873486,63090543419,63090543419,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r560,r558,r554,r550,r551,r552] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,(-16599159304),63090543419,192873486,63090543419,7758802644,10098710862,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r560,r558,r218,r554,r551,r552] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,186732706010,(-16599159304),63090543419,192873486,7758802644,63090543419,10098710862,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r565,r561,r554,r218,r551,r552] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,186732706010,(-16599159304),63090543419,192873486,63090543419,7758802644,10098710862,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r546,r548,r561,r554,r553,r545] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,(-16599159304),7758802644,10098710862,192873486,63090543419,63090543419,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r546,r548,r561,r554,r560,r547] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,(-16599159304),7758802644,10098710862,192873486,63090543419,63090543419,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r49,r87,r194,r563,r546,r548,r561,r554,r566,r549,r567] [6,22369948884,176254939786,15168688448,18913640662,18913640662,180000000600,4909872018,9744802014,87777842148,(-16599159304),96664678242,7758802644,10098710862,192873486,69213892231,69213892231,2239833984,12246697624],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r194,r563,r561,r554,r566,r550,r551,r552] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,(-16599159304),96664678242,192873486,63090543419,63090543419,7758802644,10098710862,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r565,r561,r218,r554,r551,r552] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,186732706010,(-16599159304),63090543419,192873486,7758802644,63090543419,10098710862,2239833984],p [r516,r1,r86,r24,r121,r14,r5,r6,r49,r87,r439,r124,r194,r550,r551,r561,r554,r553,r545] [6,22369948884,166930232986,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,2921990824,(-16599159304),7758802644,10098710862,192873486,63090543419,63090543419,2239833984]]
@[reducible] def c26:List FQ.C:=[p [r516,r1,r86,r24,r121,r14,r5,r6,r49,r87,r439,r124,r194,r550,r551,r561,r554,r560,r547] [6,22369948884,166930232986,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,2921990824,(-16599159304),7758802644,10098710862,192873486,63090543419,63090543419,2239833984],p [r516,r1,r86,r24,r121,r14,r5,r6,r49,r87,r439,r124,r194,r550,r551,r561,r554,r565,r549] [6,22369948884,166930232986,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,2921990824,(-16599159304),7758802644,10098710862,192873486,63090543419,63090543419,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r550,r551,r561,r554,r553,r545] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,(-16599159304),7758802644,10098710862,192873486,63090543419,63090543419,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r550,r551,r561,r554,r560,r547] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,(-16599159304),7758802644,10098710862,192873486,63090543419,63090543419,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r49,r87,r439,r194,r550,r551,r561,r554,r565,r549] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,155697495434,(-16599159304),7758802644,10098710862,192873486,63090543419,63090543419,2239833984],p [r516,r1,r86,r38,r24,r121,r14,r5,r45,r49,r194,r563,r550,r551,r561,r554,r552,r332,r566] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,87777842148,9744802014,(-16599159304),96664678242,7758802644,10098710862,192873486,63090543419,2239833984,100024539772,63090543419],p [r516,r1,r86,r38,r24,r121,r14,r5,r6,r194,r563,r550,r551,r561,r554,r552,r388,r283,r566] [6,22369948884,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,9744802014,(-16599159304),96664678242,7758802644,10098710862,192873486,63090543419,2239833984,100024539772,107267446176,63090543419],p [r516,r1,r517,r86,r37,r24,r14,r5,r6,r49,r522,r439,r599,r272,r600,r465,r15,r601,r521] [2,7456649628,3366236954,39669412554,10844215198,30000003000,60000000200,1636624006,937220061,2311047277,10377906946,18534257478,15000001500,708455392,(-25377908446),2964464031,2586267548,64291162,746611328],p [r516,r1,r479,r517,r86,r2,r37,r24,r14,r5,r6,r49,r522,r439,r599,r600,r606,r440,r547] [10,37283248140,12931337740,16831184770,199763973554,5667643136,49261888246,147166193432,300000001000,8183120030,5748783393,10492553297,52597990122,91254376606,73583096716,(-126181086838),14113864763,321455810,3733056640],p [r516,r1,r86,r2,r37,r24,r14,r5,r6,r49,r522,r439,r599,r600,r607,r15,r541,r608,r549] [10,37283248140,199763973554,5667643136,49261888246,147166193432,300000001000,8183120030,5748783393,10492553297,52597990122,91254376606,73583096716,(-126181086838),14113864763,12931337740,16831184770,321455810,3733056640],p [r516,r1,r479,r2,r14,r6,r536,r124,r600,r563,r620,r16,r621,r545,r283,r388,r629,r630] [2,7456649628,2586267548,62547448602,60000000200,3248267338,1636624006,53282786788,38553128734,109327816882,(-7808784731),3366236954,64291162,746611328,35755815392,6250910960,36916504728,106315576836],p [r516,r1,r479,r86,r2,r24,r121,r14,r5,r45,r87,r439,r600,r620,r16,r621,r545,r284,r631] [10,37283248140,12931337740,273347070270,79250739852,73583096716,73583096716,300000001000,8183120030,175442975084,3336101876,91254376606,(-126181086838),14113864763,16831184770,321455810,3733056640,16241336690,126181086838],p [r516,r1,r517,r86,r38,r14,r536,r87,r522,r632,r600,r307,r563,r633,r15,r438,r634,r521] [36,134219693304,60592265172,473602764685,128681234360,1080000003600,14842029087,69782143917,142550167643,422518644095,1212933808834,182648253386,1315781110740,(-257495749326),46552815864,1157240916,14617203021,13439003904],p [r516,r1,r517,r86,r37,r38,r14,r49,r600,r563,r633,r15,r438,r51,r635,r636,r521,r637] [10,37283248140,16831184770,998820707770,1301262181626,1598930670366,300000001000,89389538480,1177599994730,2516307786530,(-474804040825),12931337740,321455810,73148201790,725473637500,45212635723,3733056640,82242151416],p [r516,r1,r517,r174,r14,r49,r632,r600,r563,r633,r15,r438,r51,r638,r521,r639,r332,r640] [32,119306394048,53859791264,494062995460,960000003200,286046523136,42644735568,49904155892,444774320136,(-113398299991),41380280768,1028658592,234074245728,416032944648,11945781248,26185984096,536506219320,163318849948],p [r516,r1,r517,r86,r174,r14,r49,r600,r563,r633,r15,r438,r51,r638,r636,r521,r332,r641] [16,59653197024,26929895632,232308097440,128820105076,480000001600,143023261568,39168462660,336109400632,(-33880029967),20690140384,514329296,117037122864,102523607496,6546496024,5972890624,373745974488,271476896100],p [r516,r1,r517,r86,r38,r14,r6,r600,r307,r563,r633,r15,r438,r636,r521,r388,r629,r283] [2,7456649628,3366236954,54669414054,9807623738,60000000200,3248267338,16207595170,35438525612,64636749754,(-12718656749),2586267548,64291162,818312003,746611328,(-92028028438),8024475140,35755815392],p [r516,r1,r517,r86,r174,r14,r49,r632,r600,r563,r633,r15,r438,r51,r390,r642,r521,r332] [2,7456649628,3366236954,90515161109,1511667636,60000000200,17877907696,25902382836,68012360842,64636749754,(-12718656749),2586267548,64291162,14629640358,9671883257,818312003,746611328,85571821065],p [r516,r1,r517,r37,r38,r14,r49,r124,r632,r600,r563,r633,r15,r438,r51,r643,r644,r521] [6,22369948884,10098710862,187627536102,127966153136,180000000600,53633723088,238262476210,147707111656,409501969062,324840169742,(-62705330337),7758802644,192873486,43888921074,58168725996,4909872018,2239833984],p [r516,r1,r479,r517,r86,r38,r14,r536,r87,r522,r632,r600,r307,r563,r540,r645,r634,r521] [36,134219693304,46552815864,60592265172,473602764685,128681234360,1080000003600,14842029087,69782143917,142550167643,422518644095,1212933808834,182648253386,1315781110740,257495749326,1157240916,14617203021,13439003904],p [r516,r1,r479,r517,r86,r37,r38,r14,r49,r600,r307,r563,r540,r645,r51,r638,r636,r521] [2,7456649628,2586267548,3366236954,38620463774,75979078158,17832098878,60000000200,17877907696,16207595170,27414050472,64636749754,12718656749,64291162,14629640358,8024475140,818312003,746611328],p [r516,r1,r479,r517,r86,r14,r49,r124,r632,r600,r307,r308,r563,r540,r645,r51,r642,r521] [4,14913299256,5172535096,6732473908,161686555704,120000000400,35755815392,35664197756,2806932558,(-7945442386),29033919465,22987248921,129273499508,25437313498,128582324,29259280716,1636624006,1493222656],p [r516,r1,r479,r517,r37,r38,r14,r49,r124,r632,r600,r563,r540,r645,r51,r643,r644,r521] [6,22369948884,7758802644,10098710862,187627536102,127966153136,180000000600,53633723088,238262476210,147707111656,409501969062,324840169742,62705330337,192873486,43888921074,58168725996,4909872018,2239833984],p [r516,r1,r479,r517,r86,r37,r14,r49,r124,r632,r600,r563,r540,r645,r51,r643,r644,r521] [6,22369948884,7758802644,10098710862,127966153136,187627536102,180000000600,53633723088,366228629346,147707111656,409501969062,324840169742,62705330337,192873486,43888921074,58168725996,4909872018,2239833984],p [r516,r1,r479,r517,r86,r38,r14,r536,r87,r522,r632,r600,r307,r563,r525,r647,r634,r521] [36,134219693304,46552815864,60592265172,473602764685,128681234360,1080000003600,14842029087,69782143917,142550167643,422518644095,1212933808834,182648253386,1315781110740,1157240916,257495749326,14617203021,13439003904],p [r516,r1,r479,r517,r86,r37,r38,r14,r49,r600,r307,r563,r525,r647,r51,r638,r636,r521] [2,7456649628,2586267548,3366236954,38620463774,75979078158,17832098878,60000000200,17877907696,16207595170,27414050472,64636749754,64291162,12718656749,14629640358,8024475140,818312003,746611328],p [r516,r1,r479,r517,r86,r14,r49,r124,r632,r600,r307,r308,r563,r525,r647,r51,r642,r521] [4,14913299256,5172535096,6732473908,161686555704,120000000400,35755815392,35664197756,2806932558,(-7945442386),29033919465,22987248921,129273499508,128582324,25437313498,29259280716,1636624006,1493222656],p [r516,r1,r479,r517,r37,r38,r14,r49,r124,r632,r600,r563,r525,r647,r51,r643,r644,r521] [6,22369948884,7758802644,10098710862,187627536102,127966153136,180000000600,53633723088,238262476210,147707111656,409501969062,324840169742,192873486,62705330337,43888921074,58168725996,4909872018,2239833984],p [r516,r1,r479,r517,r86,r37,r14,r49,r124,r632,r600,r563,r525,r647,r51,r643,r644,r521] [6,22369948884,7758802644,10098710862,127966153136,187627536102,180000000600,53633723088,366228629346,147707111656,409501969062,324840169742,192873486,62705330337,43888921074,58168725996,4909872018,2239833984],p [r516,r479,r517,r86,r2,r24,r14,r5,r6,r8,r522,r632,r599,r600,r307,r648,r144,r608,r649] [21,27155809254,35345488017,444244599326,115679948121,190492542198,630000002100,17184552063,34106807049,266975574,125234345730,34537977142,95246271099,(-116866685403),29721099057,(-111853726621),(-78294821094),675057201,7839418944],p [r516,r479,r517,r86,r2,r24,r14,r5,r6,r8,r522,r632,r599,r600,r307,r529,r146,r608,r649] [21,27155809254,35345488017,444244599326,115679948121,190492542198,630000002100,17184552063,34106807049,266975574,125234345730,34537977142,95246271099,(-116866685403),29721099057,(-85755452923),26098273698,675057201,7839418944],p [r516,r479,r517,r86,r2,r24,r14,r5,r6,r8,r522,r632,r599,r600,r307,r530,r531,r608,r649] [21,27155809254,35345488017,444244599326,115679948121,190492542198,630000002100,17184552063,34106807049,266975574,125234345730,34537977142,95246271099,(-116866685403),29721099057,33558905527,78294821094,675057201,7839418944]]
@[reducible] def c27:List FQ.C:=[p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r15,r541,r542,r543,r544,r545] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,77588026440,100987108620,1928734860,189271630257,189271630257,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r544,r542,r543,r546,r16,r547] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,189271630257,1928734860,189271630257,77588026440,100987108620,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r544,r542,r543,r546,r548,r549] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,189271630257,1928734860,189271630257,77588026440,100987108620,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r195,r544,r542,r543,r550,r551,r552] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,272132203140,272132203140,1800000006000,49098720180,97448020140,357558153920,547526259636,169366377156,189271630257,1928734860,189271630257,77588026440,100987108620,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r544,r542,r543,r550,r551,r552] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,189271630257,1928734860,189271630257,77588026440,100987108620,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r544,r542,r218,r543,r551,r552] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,857878365396,338732754312,189271630257,1928734860,77588026440,189271630257,100987108620,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r546,r16,r558,r543,r544,r545] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,77588026440,100987108620,1928734860,189271630257,189271630257,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r546,r16,r558,r543,r559,r547] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,77588026440,100987108620,1928734860,189271630257,189271630257,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r559,r546,r558,r543,r548,r549] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,189271630257,77588026440,1928734860,189271630257,100987108620,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r195,r559,r558,r543,r550,r551,r552] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,272132203140,272132203140,1800000006000,49098720180,97448020140,357558153920,547526259636,169366377156,189271630257,1928734860,189271630257,77588026440,100987108620,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r559,r558,r543,r550,r551,r552] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,189271630257,1928734860,189271630257,77588026440,100987108620,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r559,r558,r218,r543,r551,r552] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,857878365396,338732754312,189271630257,1928734860,77588026440,189271630257,100987108620,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r546,r548,r561,r543,r544,r545] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,77588026440,100987108620,1928734860,189271630257,189271630257,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r546,r548,r561,r543,r559,r547] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,77588026440,100987108620,1928734860,189271630257,189271630257,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r546,r548,r561,r543,r562,r549] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,77588026440,100987108620,1928734860,189271630257,189271630257,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r195,r562,r561,r543,r550,r551,r552] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,272132203140,272132203140,1800000006000,49098720180,97448020140,357558153920,547526259636,169366377156,189271630257,1928734860,189271630257,77588026440,100987108620,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r194,r563,r546,r548,r561,r543,r564,r549] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,338732754312,209560261392,77588026440,100987108620,1928734860,189271630257,189271630257,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r194,r563,r561,r543,r564,r550,r551,r552] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,338732754312,209560261392,1928734860,189271630257,189271630257,77588026440,100987108620,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r562,r546,r548,r561,r543,r549] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,189271630257,77588026440,100987108620,1928734860,189271630257,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r562,r561,r543,r550,r551,r552] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,189271630257,1928734860,189271630257,77588026440,100987108620,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r562,r561,r218,r543,r551,r552] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,857878365396,338732754312,189271630257,1928734860,77588026440,189271630257,100987108620,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r195,r550,r551,r561,r543,r544,r545] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,272132203140,272132203140,1800000006000,49098720180,97448020140,357558153920,547526259636,169366377156,77588026440,100987108620,1928734860,189271630257,189271630257,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r195,r550,r551,r561,r543,r559,r547] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,272132203140,272132203140,1800000006000,49098720180,97448020140,357558153920,547526259636,169366377156,77588026440,100987108620,1928734860,189271630257,189271630257,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r195,r550,r551,r561,r543,r562,r549] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,272132203140,272132203140,1800000006000,49098720180,97448020140,357558153920,547526259636,169366377156,77588026440,100987108620,1928734860,189271630257,189271630257,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r9,r439,r195,r569,r570,r561,r543,r552] [9,33554923326,235315868046,67047067788,38508536843,57076856347,40819830471,40819830471,270000000900,7364808027,14617203021,50068224689,10696495197,69293144709,23265657534,11638203966,15148066293,289310229,26786270259,3359750976],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r550,r551,r561,r543,r544,r545] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,77588026440,100987108620,1928734860,189271630257,189271630257,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r550,r551,r561,r543,r559,r547] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,77588026440,100987108620,1928734860,189271630257,189271630257,22398339840],p [r516,r1,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r439,r194,r550,r551,r561,r543,r562,r549] [60,223699488840,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,547526259636,338732754312,77588026440,100987108620,1928734860,189271630257,189271630257,22398339840],p [r516,r1,r2,r14,r5,r6,r571,r8,r9,r572,r194,r563,r550,r551,r561,r552,r332,r486] [1,3728324814,2665274973,30000000100,818312003,1624133669,10500,9456799331,27334707027,10500,(-9071073438),16110779707,1293133774,1683118477,32145581,373305664,29766848874,9456820331],p [r516,r86,r38,r24,r121,r14,r5,r6,r49,r87,r518,r194,r583,r584,r528,r585,r586,r554,r566,r582] [6,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,6123348812,3621453202,100024539772,22369948884,(-16599159304),7758802644,10098710862,17368478370,2239833984,192873486,62511922961,40174741487,578620458],p [r516,r86,r2,r24,r121,r14,r5,r49,r87,r9,r194,r247,r584,r528,r585,r586,r218,r589,r582,r144] [3,42857620515,21904426983,9456820331,9456820331,90000000300,2454936009,4872401007,4742420508,39146500566,(-8299579652),23365422395,5049355431,8684239185,1119916992,96436743,3879401322,7289189415,289310229,(-11184974442)],p [r516,r86,r38,r24,r121,r14,r5,r45,r49,r194,r584,r585,r586,r218,r589,r582,r529,r146,r332,r564] [6,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,87777842148,9744802014,(-16599159304),10098710862,2239833984,192873486,7758802644,14578378830,63090543419,(-9911828742),7456649628,100024539772,62511922961]]
@[reducible] def c28:List FQ.C:=[p [r516,r86,r37,r24,r121,r14,r5,r6,r73,r195,r584,r576,r592,r593,r529,r146,r218,r589,r487,r283] [1,19999981000,10233155126,4535536719,4535536719,30000000100,818312003,1624133669,7334726027,5464464281,1683118477,373305664,32145581,746611328,(-1651971457),1242774938,1293133774,1779555220,20543182669,17877907696],p [r516,r86,r2,r14,r5,r88,r246,r194,r584,r576,r592,r593,r529,r146,r332,r218,r589,r367,r284] [1,27334707027,2665274973,30000000100,818312003,9456820331,17877907696,385746893,1683118477,373305664,32145581,746611328,(-1651971457),1242774938,29766848874,1293133774,1779555220,27334728027,1624133669],p [r516,r86,r38,r24,r121,r14,r5,r6,r194,r584,r585,r586,r218,r589,r582,r529,r146,r388,r283,r564] [6,164008242162,2921990824,18913640662,18913640662,180000000600,4909872018,9744802014,(-16599159304),10098710862,2239833984,192873486,7758802644,14578378830,63090543419,(-9911828742),7456649628,100024539772,107267446176,62511922961],p [r516,r86,r2,r24,r121,r14,r5,r6,r194,r584,r576,r592,r593,r529,r146,r388,r283,r218,r589,r575] [3,18913577662,61629548007,9456820331,9456820331,90000000300,2454936009,4872401007,(-8299579652),5049355431,1119916992,96436743,2239833984,(-4955914371),3728324814,51473265298,53633723088,3879401322,5338665660,63090543419],p [r516,r86,r2,r24,r121,r14,r5,r49,r87,r9,r518,r194,r247,r584,r585,r586,r218,r589,r582,r531] [3,42857620515,21904426983,9456820331,9456820331,90000000300,2454936009,4872401007,4742420508,39146500566,2500735257,(-8299579652),23365422395,5049355431,1119916992,96436743,3879401322,7289189415,289310229,8684239185]]
@[reducible] def c29:List FQ.C:=[p [r516,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r518,r194,r541,r569,r570,r528,r576,r577,r543,r578] [60,1640082421620,475504439112,337541542664,399528367108,441498580296,441498580296,1800000006000,49098720180,97448020140,357558153920,223699488840,338732754312,39886389063,77588026440,61100719557,771225748476,22398339840,1928734860,183485425677,5786204580],p [r516,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r518,r194,r569,r570,r579,r528,r576,r577,r543,r580] [42,1148057695134,300943996128,172460857364,231806190100,293094450582,293094450582,1260000004200,34369104126,68213614098,250290707744,156589642188,205203816768,54311618508,34854930177,35836045857,603676246434,15678837888,1350114402,120524224461,39886389063],p [r516,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r518,r195,r570,r581,r579,r528,r576,r577,r582,r578] [42,1148057695134,300943996128,172460857364,231806190100,190492542198,190492542198,1260000004200,34369104126,68213614098,250290707744,156589642188,102601908384,8528713287,54311618508,62162262747,603676246434,15678837888,1350114402,39886389063,120524224461],p [r516,r86,r2,r37,r174,r24,r121,r14,r5,r6,r522,r9,r518,r195,r569,r570,r528,r587,r586,r588,r543] [9,241102072626,69361549620,45066235367,58619844235,40819830471,40819830471,270000000900,7364808027,14617203021,51996959549,4910290617,33554923326,24422898450,11638203966,15148066293,136669521339,3359750976,289310229,6719501952,27654200946]]
@[reducible] def c30:List FQ.C:=[p [r516,r2,r14,r5,r6,r571,r8,r9,r572,r194,r579,r590,r577,r591,r529,r146,r332,r218,r588,r486] [1,2665274973,30000000100,818312003,1624133669,10500,9456799331,27334707027,10500,(-9071073438),1683118477,373305664,32145581,746611328,(-1651971457),1242774938,29766848874,1293133774,1779555220,9456820331]]
end _FC570
private theorem _k0:FQ.allOk 1 _FC570.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FC570.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _FC570.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 3 _FC570.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 3 _FC570.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 3 _FC570.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 3 _FC570.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 3 _FC570.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 4 _FC570.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 6 _FC570.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 7 _FC570.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 8 _FC570.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 9 _FC570.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 10 _FC570.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 11 _FC570.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 15 _FC570.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _FC570.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _FC570.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 17 _FC570.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 17 _FC570.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 17 _FC570.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 17 _FC570.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 17 _FC570.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 17 _FC570.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 18 _FC570.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 18 _FC570.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 18 _FC570.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 19 _FC570.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 19 _FC570.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 20 _FC570.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 21 _FC570.c30=true:=by decide +kernel
private theorem _P{a b:Int}(h:b<a→False):a≤b:=Int.not_lt.mp h
end _FQCerts



section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x289:MixRules62 .aux 256 ⟨30000003000,5065773702,-29999997000,-56999867,17589901218,-17532885351,-57007867,0,2651908758,30000005000,1394903185,2038113812,-11160738234,1660168856,542416359,1613552303,0⟩ 276694793:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact _P fun z=>FQ.f17 _k18 0 z h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 h.oddLimit un ue yn ezr erz z0x0 z0x1 z0x2 d0x3
   ·exact _P fun z=>FQ.f17 _k18 1 z h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 h.oddLimit un ue yn ezr erz z0x0 z0x1 z0x2 d0x3 d0x4
   ·exact False.elim (FQ.f3 _k2 0 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k2 0 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k2 1 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k2 2 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k2 2 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k2 3 z0x0 d0x0)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 _k11 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 _k0 0 d0x0 d1x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 4 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k16 0 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 d1x1 d2x1
     ·exact _P fun z=>FQ.f16 _k16 1 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.pay.floor av ezr erz z0x0 d1x1 d2x1 d2x2
     ·exact False.elim (FQ.f3 _k2 5 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 6 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 6 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 7 z0x0 d2x0)
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 _k0 0 d1x0 d2x0)
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k2 4 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 4 z0x0 d3x0)
      ·exact _P fun z=>FQ.f16 _k16 2 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz um ezr erz az z0x0 d0x0 d2x1 d3x1
      ·exact _P fun z=>FQ.f16 _k16 3 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi um ezr erz az z0x0 d0x0 d2x1 d3x1 d3x2
      ·exact False.elim (FQ.f3 _k2 5 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 6 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 6 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 7 z0x0 d3x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 4 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k16 4 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut ez ezr z0x0 d0x0 d1x0 d1x1 d2x1
     ·exact _P fun z=>FQ.f16 _k16 5 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.limit ut ez ezr z0x0 d0x0 d1x0 d1x1 d2x1 d2x2
     ·exact False.elim (FQ.f3 _k2 5 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 6 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 6 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 7 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 4 z0x0 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 _k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 8 d1x1 d3x0)
      ·exact _P fun z=>FQ.f16 _k16 6 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases step53 p (351) with d4x0|d4x0
       ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
        ·exact False.elim (FQ.f8 _k11 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.limit hz.hw z0x0 d3x0 d4x0 d5x0)
        ·exact _P fun z=>FQ.f16 _k16 7 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor ut ez erz az z0x0 d1x0 d2x1 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
        ·exact _P fun z=>FQ.f16 _k16 8 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d3x0 d5x0
        ·exact _P fun z=>FQ.f16 _k16 9 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.pay.floor ut erz az z0x0 d1x0 d2x1 d4x0 d5x0
      ·exact _P fun z=>FQ.f16 _k16 10 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut z0x0 d1x0 d2x1 d3x0 d3x1
      ·exact _P fun z=>FQ.f16 _k16 11 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz ut erz az z0x0 d1x0 d1x2 d2x1 d3x0
      ·exact _P fun z=>FQ.f16 _k16 12 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
      ·exact _P fun z=>FQ.f16 _k16 13 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
     ·exact _P fun z=>FQ.f16 _k16 14 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.pay.floor ut erz z0x0 d0x0 d1x0 d1x3 d2x1 d2x2
     ·exact False.elim (FQ.f3 _k2 5 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 6 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 6 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 7 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 4 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k16 15 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut ez z0x0 d0x0 d1x0 d1x3 d2x1
     ·exact _P fun z=>FQ.f16 _k16 16 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.limit re ut ez z0x0 d0x0 d1x0 d1x3 d2x1 d2x2
     ·exact False.elim (FQ.f3 _k2 5 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 6 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 6 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 7 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 4 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k16 17 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ez erz az z0x0 d1x0 d1x2 d1x3 d2x1
     ·exact _P fun z=>FQ.f16 _k16 18 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi ut ez erz az z0x0 d1x0 d1x2 d1x3 d2x1 d2x2
     ·exact False.elim (FQ.f3 _k2 5 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 6 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 6 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 7 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 4 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k16 19 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut ez ezr z0x0 d0x0 d1x0 d1x3 d2x1
     ·exact _P fun z=>FQ.f16 _k16 20 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.limit ut ez ezr z0x0 d0x0 d1x0 d1x3 d2x1 d2x2
     ·exact False.elim (FQ.f3 _k2 5 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 6 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 6 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 7 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 4 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k16 21 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut ez ezr z0x0 d0x0 d1x0 d1x3 d2x1
     ·exact _P fun z=>FQ.f16 _k16 22 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.limit ut ez ezr z0x0 d0x0 d1x0 d1x3 d2x1 d2x2
     ·exact False.elim (FQ.f3 _k2 5 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 6 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 6 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 7 z0x0 d2x0)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 _k11 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 _k0 0 d0x0 d1x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 9 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 9 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 10 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 10 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k16 23 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 d1x1 d2x1
     ·exact False.elim (FQ.f3 _k2 11 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 11 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 12 z0x0 d2x0)
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 _k0 0 d1x0 d2x0)
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k2 9 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 9 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 10 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 10 z0x0 d3x0)
      ·exact _P fun z=>FQ.f16 _k16 24 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz um ezr erz az z0x0 d0x0 d2x1 d3x1
      ·exact False.elim (FQ.f3 _k2 11 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 11 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 12 z0x0 d3x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 9 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 9 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 10 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 10 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k16 25 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut ez ezr z0x0 d0x0 d1x0 d1x1 d2x1
     ·exact False.elim (FQ.f3 _k2 11 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 11 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 12 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 9 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 9 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 10 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 10 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k16 26 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut erz z0x0 d0x0 d1x0 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k2 11 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 11 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 12 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 9 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 9 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 10 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 10 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k16 27 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut ez z0x0 d0x0 d1x0 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k2 11 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 11 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 12 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 9 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 9 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 10 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 10 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k16 28 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ez erz az z0x0 d1x0 d1x2 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k2 11 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 11 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 12 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 9 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 9 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 10 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 10 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k16 29 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut ez ezr z0x0 d0x0 d1x0 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k2 11 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 11 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 12 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 9 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 9 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 10 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 10 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k16 30 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut ez ezr z0x0 d0x0 d1x0 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k2 11 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 11 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 12 z0x0 d2x0)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 _k11 3 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 _k0 0 d0x0 d1x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 13 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 13 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 14 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 14 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k16 31 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.floor av ezr erz z0x0 d1x1 d2x1
     ·exact False.elim (FQ.f3 _k2 15 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 15 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 16 z0x0 d2x0)
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 _k0 0 d1x0 d2x0)
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k2 13 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 13 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 14 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 14 z0x0 d3x0)
      ·exact _P fun z=>FQ.f16 _k17 0 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz um ezr erz az z0x0 d0x0 d2x1 d3x1
      ·exact False.elim (FQ.f3 _k2 15 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 15 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 16 z0x0 d3x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 13 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 13 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 14 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 14 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k17 1 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut ez ezr z0x0 d0x0 d1x0 d1x1 d2x1
     ·exact False.elim (FQ.f3 _k2 15 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 15 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 16 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 13 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 13 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 14 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 14 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k17 2 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut erz z0x0 d0x0 d1x0 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k2 15 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 15 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 16 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 13 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 13 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 14 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 14 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k17 3 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut ez z0x0 d0x0 d1x0 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k2 15 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 15 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 16 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 13 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 13 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 14 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 14 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k17 4 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ez erz az z0x0 d1x0 d1x2 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k2 15 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 15 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 16 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 13 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 13 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 14 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 14 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k17 5 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut ez ezr z0x0 d0x0 d1x0 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k2 15 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 15 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 16 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 13 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 13 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 14 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 14 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k17 6 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut ez ezr z0x0 d0x0 d1x0 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k2 15 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 15 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 16 z0x0 d2x0)
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 _k2 17 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k2 17 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k2 18 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k2 18 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k2 19 z0x0 d0x0)
   ·exact _P fun z=>FQ.f15 _k15 0 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kwz z0x0 d0x1 d0x2
   ·exact _P fun z=>FQ.f15 _k15 1 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uv uk ez kwz z0x0 d0x1 d0x2
   ·exact _P fun z=>FQ.f15 _k15 2 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kwz d0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact _P fun z=>FQ.f16 _k17 7 hg h.q.hX cm d1x1 h.q.hL d0x0 z h.bi uv ie h.pay.pole.1 h.cz h.pay.pos z0x0 h.so h.q.hv.2 ut
    ·exact _P fun z=>FQ.f16 _k17 8 hg h.q.hX cm d1x2 h.q.hL d0x0 z h.bi uv ie h.pay.pole.1 h.cz h.pay.pos z0x0 h.so h.q.hv.2 ut
    ·exact False.elim (FQ.f3 _k2 20 z0x0 d1x0)
    ·exact False.elim (FQ.f3 _k2 21 z0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact _P fun z=>FQ.f17 _k18 2 z h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 d0x0 d1x1
    ·exact _P fun z=>FQ.f17 _k18 3 z h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 d0x0 d1x2
    ·exact False.elim (FQ.f3 _k2 20 z0x0 d1x0)
    ·exact False.elim (FQ.f3 _k2 21 z0x0 d1x0)
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 22 z0x0 d2x0)
     ·exact _P fun z=>FQ.f16 _k17 9 hg cm d2x2 h.q.hL d0x0 z h.bi uv ie z0x0 h.pay.pole.1 h.cz d1x0 h.pay.pos h.so h.q.hv.2 ut
     ·exact False.elim (FQ.f3 _k2 23 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 24 z0x0 d2x0)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 _k0 2 d1x0 d2x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k2 22 z0x0 d3x0)
      ·exact _P fun z=>FQ.f16 _k17 10 z h.q.hL h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie z0x0 d0x0 d1x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 _k2 23 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 24 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k2 22 z0x0 d3x0)
      ·exact _P fun z=>FQ.f16 _k17 11 z h.q.hL h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie z0x0 d0x0 d2x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 _k2 23 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 24 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k2 22 z0x0 d3x0)
      ·exact _P fun z=>FQ.f16 _k17 12 d2x0 d2x1 h.q.hX d3x2 h.q.hL d0x0 z h.bi uv ie z0x0 h.pay.pole.1 h.cz h.pay.pos ut h.so h.q.hv.2
      ·exact False.elim (FQ.f3 _k2 23 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 24 z0x0 d3x0)
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k2 22 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k18 4 z h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 d0x0 d1x0 d2x2
     ·exact False.elim (FQ.f3 _k2 23 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k2 24 z0x0 d2x0)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 _k0 2 d1x0 d2x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k2 22 z0x0 d3x0)
      ·exact _P fun z=>FQ.f17 _k18 5 z h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ie z0x0 d0x0 d1x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 _k2 23 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 24 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k2 22 z0x0 d3x0)
      ·exact _P fun z=>FQ.f17 _k18 6 z h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ie z0x0 d0x0 d2x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 _k2 23 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 24 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k2 22 z0x0 d3x0)
      ·exact _P fun z=>FQ.f17 _k18 7 z h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ie z0x0 d0x0 d2x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 _k2 23 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 24 z0x0 d3x0)
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 _k2 25 z0x0 d0x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 _k2 26 z0x0 d1x0)
    ·exact False.elim (FQ.f3 _k2 25 z0x0 d1x1)
    ·exact _P fun z=>FQ.f16 _k17 13 z h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv cm hg ie ef gr her d0x0 d0x1 d1x2
    ·exact False.elim (FQ.f3 _k2 27 d0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 _k2 28 d0x0 d1x0)
    ·exact False.elim (FQ.f3 _k2 29 d0x0 d1x1)
    ·exact False.elim (FQ.f3 _k2 30 d0x0 d1x0)
    ·exact _P fun z=>FQ.f17 _k18 8 z h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ut av cm ie gr her hw d0x0 d1x1
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 _k2 31 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k3 0 z0x0 d0x1)
   ·exact False.elim (FQ.f3 _k3 1 z0x0 d0x0)
   ·exact _P fun z=>FQ.f17 _k18 9 z h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ut av cm ie gr her hw z0x0 d0x1
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 _k3 2 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k3 3 z0x0 d0x1)
   ·exact False.elim (FQ.f3 _k3 4 z0x0 d0x0)
   ·exact _P fun z=>FQ.f17 _k18 10 z h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ut av cm ie gr her hw z0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f18 _k24 0 hg d2x0 hX d2x1 av z h.bi d0x0 hs un h.q.he.1 ie h.q.hc h.pay.pole.1 h.cz h.pay.pos hL hk h.q.hv.1
      ·exact _P fun z=>FQ.f18 _k24 1 hg wax0 d2x1 av z h.bi d1x0 hs un h.q.he.1 ie h.q.hc h.pay.pole.1 h.cz d2x2 h.pay.pos d2x3 hk h.q.hv.1
      ·exact _P fun z=>FQ.f18 _k24 2 hg wax0 d2x2 d2x1 d2x3 av z h.bi d1x0 hs un h.q.he.1 ie h.q.hc h.pay.pole.1 h.cz h.pay.pos hk h.q.hv.1
      ·exact _P fun z=>FQ.f18 _k24 3 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 d1x0 d2x0 d2x1 d2x2
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f17 _k18 11 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs hL hX wax0 d1x0 d2x1
      ·exact _P fun z=>FQ.f17 _k18 12 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 d1x0 d2x1 d2x2 d2x3
      ·exact _P fun z=>FQ.f17 _k18 13 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 d1x0 d2x1 d2x2 d2x3
      ·exact _P fun z=>FQ.f17 _k18 14 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 d1x0 d2x0 d2x1 d2x2
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact _P fun z=>FQ.f17 _k18 15 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs hL hX d0x0 d3x0 d3x1
       ·exact _P fun z=>FQ.f18 _k24 4 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 d2x0 d3x1 d3x2 d3x3
       ·exact _P fun z=>FQ.f18 _k24 5 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 d2x0 d3x1 d3x2 d3x3
       ·exact _P fun z=>FQ.f18 _k24 3 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 d2x0 d3x0 d3x1 d3x2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact _P fun z=>FQ.f17 _k18 15 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs hL hX d0x0 d3x0 d3x1
       ·exact _P fun z=>FQ.f17 _k18 12 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 d2x0 d3x1 d3x2 d3x3
       ·exact _P fun z=>FQ.f17 _k18 13 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 d2x0 d3x1 d3x2 d3x3
       ·exact _P fun z=>FQ.f17 _k18 14 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 d2x0 d3x0 d3x1 d3x2
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f2 _k1 0 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 1 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 2 hg d1x1 d3x0)
       ·exact _P fun z=>FQ.f18 _k24 6 hg d3x1 d3x2 wax0 av z h.bi d2x0 hs un h.q.he.1 ie h.q.hc d1x0 h.pay.pole.1 h.cz h.pay.pos hk h.q.hv.1
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f2 _k1 0 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 1 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 2 hg d1x1 d3x0)
       ·exact _P fun z=>FQ.f17 _k18 16 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 d1x0 d2x0 d3x1 d3x2
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f18 _k24 7 hg d2x0 wax1 d2x1 av z h.bi d0x0 hs un h.q.he.1 ie h.q.hc h.pay.pole.1 h.cz wax2 h.pay.pos hk h.q.hv.1
      ·exact _P fun z=>FQ.f18 _k24 8 hg d2x0 wax1 av z h.bi d0x0 hs un h.q.he.1 ie h.q.hc h.pay.pole.1 h.cz wax2 h.pay.pos d2x3 hk h.q.hv.1
      ·exact _P fun z=>FQ.f18 _k24 9 hg wax0 d2x2 wax1 d2x3 av z h.bi d1x0 hs un h.q.he.1 ie h.q.hc h.pay.pole.1 h.cz h.pay.pos hk h.q.hv.1
      ·exact _P fun z=>FQ.f18 _k24 10 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 d1x0 d2x0 d2x1 d2x2
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f18 _k24 11 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax1 wax2 d0x0 d2x0 d2x1
      ·exact _P fun z=>FQ.f17 _k18 17 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 wax2 d1x0 d2x3
      ·exact _P fun z=>FQ.f17 _k18 18 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 d1x0 d2x2 d2x3
      ·exact _P fun z=>FQ.f17 _k18 19 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 d1x0 d2x0 d2x1 d2x2
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact _P fun z=>FQ.f17 _k18 20 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax1 wax2 d0x0 d3x0 d3x1
       ·exact _P fun z=>FQ.f17 _k18 21 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax1 wax2 d0x0 d3x0 d3x3
       ·exact _P fun z=>FQ.f18 _k24 12 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 wax1 d2x0 d3x2 d3x3
       ·exact _P fun z=>FQ.f18 _k24 10 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 d2x0 d3x0 d3x1 d3x2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact _P fun z=>FQ.f17 _k18 20 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax1 wax2 d0x0 d3x0 d3x1
       ·exact _P fun z=>FQ.f17 _k18 21 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax1 wax2 d0x0 d3x0 d3x3
       ·exact _P fun z=>FQ.f17 _k18 18 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 d2x0 d3x2 d3x3
       ·exact _P fun z=>FQ.f17 _k18 19 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 d2x0 d3x0 d3x1 d3x2
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f2 _k1 0 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 1 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 2 hg d1x1 d3x0)
       ·exact _P fun z=>FQ.f18 _k24 13 hg wax0 d3x1 d3x2 av z h.bi d2x0 hs un h.q.he.1 ie h.q.hc d1x0 h.pay.pole.1 h.cz h.pay.pos hk h.q.hv.1
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f2 _k1 0 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 1 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 2 hg d1x1 d3x0)
       ·exact _P fun z=>FQ.f17 _k18 22 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 d1x0 d2x0 d3x1 d3x2
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f18 _k24 14 hg d2x0 wax2 wax1 d2x1 av z h.bi d0x0 hs un h.q.he.1 ie h.q.hc h.pay.pole.1 h.cz h.pay.pos hk h.q.hv.1
      ·exact _P fun z=>FQ.f18 _k24 15 hg d2x0 wax2 wax1 av z h.bi d0x0 hs un h.q.he.1 ie h.q.hc h.pay.pole.1 h.cz h.pay.pos d2x3 hk h.q.hv.1
      ·exact _P fun z=>FQ.f18 _k24 16 hg d2x0 wax2 wax1 d2x3 av z h.bi d0x0 hs un h.q.he.1 ie h.q.hc h.pay.pole.1 h.cz h.pay.pos hk h.q.hv.1
      ·exact _P fun z=>FQ.f18 _k24 17 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 d1x0 d2x0 d2x1 d2x2
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact _P fun z=>FQ.f18 _k24 18 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax1 wax2 d0x0 d3x0 d3x1
       ·exact _P fun z=>FQ.f18 _k24 19 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax1 wax2 d0x0 d3x0 d3x3
       ·exact _P fun z=>FQ.f18 _k24 20 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av ie hk hs g0x0 wax1 wax2 d0x0 d2x0 d3x3
       ·exact _P fun z=>FQ.f18 _k24 21 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av ie hk hs g0x0 d0x0 d2x0 d3x0 d3x1 d3x2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f2 _k1 0 hg d2x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 1 hg d2x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 2 hg d2x1 d3x0)
       ·exact _P fun z=>FQ.f17 _k18 23 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 d1x0 d2x0 d3x1 d3x2
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact _P fun z=>FQ.f17 _k18 24 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax1 wax2 d0x0 d3x0 d3x1
       ·exact _P fun z=>FQ.f17 _k18 25 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax1 wax2 d0x0 d3x0 d3x3
       ·exact _P fun z=>FQ.f18 _k24 22 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 wax1 wax2 d2x0 d3x3
       ·exact _P fun z=>FQ.f18 _k24 17 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 d2x0 d3x0 d3x1 d3x2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact _P fun z=>FQ.f17 _k18 24 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax1 wax2 d0x0 d3x0 d3x1
       ·exact _P fun z=>FQ.f17 _k18 25 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax1 wax2 d0x0 d3x0 d3x3
       ·exact _P fun z=>FQ.f17 _k18 26 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv ie hk hs g0x0 wax1 wax2 d0x0 d1x0 d3x3
       ·exact _P fun z=>FQ.f17 _k18 27 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv ie hk hs g0x0 d0x0 d1x0 d3x0 d3x1 d3x2
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f2 _k1 0 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 1 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 2 hg d1x1 d3x0)
       ·exact _P fun z=>FQ.f18 _k24 23 hg wax0 d3x1 d3x2 av z h.bi d2x0 hs un h.q.he.1 ie h.q.hc d1x0 h.pay.pole.1 h.cz h.pay.pos hk h.q.hv.1
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f2 _k1 0 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 1 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 2 hg d1x1 d3x0)
       ·exact _P fun z=>FQ.f17 _k18 28 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 d1x0 d2x0 d3x1 d3x2
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f18 _k24 24 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 wax1 d0x0 d2x0 d2x1
      ·exact _P fun z=>FQ.f18 _k24 25 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 wax1 d0x0 d2x0 d2x3
      ·exact _P fun z=>FQ.f18 _k24 26 z h.q.hc h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 wax1 d0x0 d2x0 d2x3
      ·exact _P fun z=>FQ.f18 _k24 27 hg d2x2 xmu2 lmu2 z av h.bi d0x0 hs h.q.he.1 un rv ie h.q.hc h.pay.pole.1 h.cz h.pay.pos hk h.q.hr
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f18 _k24 28 hg wax1 d2x0 wax0 d2x1 av z h.bi d0x0 hs un h.q.he.1 ie h.q.hc h.pay.pole.1 h.cz h.pay.pos hk h.q.hv.1
      ·exact _P fun z=>FQ.f18 _k24 29 hg d2x0 wax1 wax0 av z h.bi d0x0 hs un h.q.he.1 ie h.q.hc h.pay.pole.1 h.cz h.pay.pos d2x3 hk h.q.hv.1
      ·exact _P fun z=>FQ.f18 _k24 30 hg d2x0 wax1 wax0 d2x3 av z h.bi d0x0 hs un h.q.he.1 ie h.q.hc h.pay.pole.1 h.cz h.pay.pos hk h.q.hv.1
      ·exact _P fun z=>FQ.f18 _k24 27 hg d2x2 xmu2 lmu2 z av h.bi d0x0 hs h.q.he.1 un rv ie h.q.hc h.pay.pole.1 h.cz h.pay.pos hk h.q.hr
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f17 _k18 29 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 d0x0 d2x0 d2x1
      ·exact _P fun z=>FQ.f17 _k18 30 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 d0x0 d2x0 d2x3
      ·exact _P fun z=>FQ.f17 _k18 31 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 d0x0 d2x0 d2x3
      ·exact _P fun z=>FQ.f18 _k24 27 hg d2x2 xmu lmu z av h.bi d1x0 hs h.q.he.1 un rv ie h.q.hc h.pay.pole.1 h.cz h.pay.pos hk h.q.hr
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f17 _k18 29 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 d0x0 d2x0 d2x1
      ·exact _P fun z=>FQ.f17 _k18 30 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 d0x0 d2x0 d2x3
      ·exact _P fun z=>FQ.f17 _k18 31 z h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 d0x0 d2x0 d2x3
      ·exact _P fun z=>FQ.f16 _k17 14 z h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut ur ie hk hs rv g0x0 wax0 wax1 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·exact _P fun z=>FQ.f18 _k24 31 z h.q.he.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av cm ie hk hs hX lmu2 xmu2 g0x0 y2 d0x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·exact _P fun z=>FQ.f17 _k19 0 z h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv cm ie hk hs lmu2 xmu2 g0x0 y2 d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 _k0 2 g0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k19 1 z h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut ur ie hk hs rv xmu2 g0x0 y2 d1x0 d1x1 d2x1
     ·exact _P fun z=>FQ.f17 _k19 2 z h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut ur ie hk hs rv xmu2 y2 d1x0 d1x1 d2x0 d2x1
     ·exact _P fun z=>FQ.f17 _k19 3 d2x1 xmu2 y2 cm z h.bi ur rv ie h.q.hi d1x1 d1x0 h.pay.pole.1 h.cz h.pay.pos hk hs un
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k11 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k11 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (FQ.f3 _k3 5 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 6 wax0 d0x0)
    ·exact _P fun z=>FQ.f17 _k19 4 z h.q.hc h.q.hX h.q.hv.1 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg ie la hw high.eq wax0 wax1 d0x2
    ·exact False.elim (FQ.f3 _k3 7 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 8 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 9 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 10 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 11 wax0 d0x0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (FQ.f3 _k3 12 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 13 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 14 wax0 d0x0)
    ·exact _P fun z=>FQ.f17 _k19 5 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 d0x1
    ·exact False.elim (FQ.f3 _k3 15 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 16 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 17 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 18 wax0 d0x0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (FQ.f3 _k3 19 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 20 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 21 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 22 wax0 d0x0)
    ·exact _P fun z=>FQ.f17 _k19 6 z h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 wax2 d0x3
    ·exact False.elim (FQ.f3 _k3 23 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 24 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 25 wax0 d0x0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (FQ.f3 _k3 26 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 27 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 28 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 29 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k3 30 wax0 d0x0)
    ·rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
     ·exact _P fun z=>FQ.f17 _k19 7 z h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 d0x2 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact _P fun z=>FQ.f16 _k17 15 z h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x2 d1x0 d2x0
      ·exact _P fun z=>FQ.f17 _k19 8 z h.q.hc h.q.hL h.q.he.1 h.bi h.so h.cz h.pay.pos um uv hg ie high.eq wax0 wax1 d0x2 d2x1 d2x2
    ·exact False.elim (FQ.f3 _k3 31 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k4 0 wax0 d0x0)
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 _k0 0 d0x0 d1x0)
     ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
      ·exact False.elim (FQ.f3 _k4 1 wax0 d2x0)
      ·exact False.elim (FQ.f3 _k4 2 wax0 d2x0)
      ·exact False.elim (FQ.f3 _k4 3 wax0 d2x0)
      ·exact False.elim (FQ.f3 _k4 4 wax0 d2x0)
      ·exact False.elim (FQ.f3 _k4 5 wax0 d2x0)
      ·exact False.elim (FQ.f3 _k4 6 wax0 d2x0)
      ·rcases splitGap53 h.q.hp (by decide) (84) with d3x0|d3x0
       ·exact False.elim (FQ.f6 _k9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d3x0)
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases splitGap53 h.modT (by decide) (87) with d5x0|d5x0
         ·rcases step53 w (341) with d6x0|d6x0
          ·exact _P fun z=>FQ.f17 _k19 9 z h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz un av hg ie high.eq wax0 wax1 d1x1 d2x2 d5x0 d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·rcases step53 T (341) with d8x0|d8x0
            ·rcases splitGap53 h.q.hp (by decide) (85) with d9x0|d9x0
             ·exact False.elim (FQ.f7 _k10 0 h.q.hv.1 h.q.ha ie lm high.eq d6x0 d7x0 d9x0)
             ·exact _P fun z=>FQ.f17 _k19 10 z h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d9x0
            ·rcases splitGap53 h.modT (by decide) (85) with d9x0|d9x0
             ·exact False.elim (FQ.f2 _k1 3 d4x0 d8x0 d9x0)
             ·exact _P fun z=>FQ.f17 _k19 11 z h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 d2x2 d4x0 d6x0 d7x0 d9x0
           ·exact _P fun z=>FQ.f17 _k19 12 z h.q.hc h.q.hX h.q.hv.2 h.bi h.cz lm high.eq high.w2 high.w5 g0x0 wax0 wax1 d1x1 d2x2 d4x0 d5x0 d7x0
         ·rcases step53 a (0) with d6x0|d6x0
          ·rcases step53 w (341) with d7x0|d7x0
           ·exact _P fun z=>FQ.f17 _k19 13 z h.q.hc h.q.hX h.q.ha h.bi h.cz h.pay.floor un av hg ie high.eq wax0 wax1 d1x1 d2x2 d5x0 d7x0
           ·exact False.elim (FQ.f7 _k10 1 h.q.hv.1 ie lm high.eq g0x0 d3x0 d6x0 d7x0)
          ·rcases splitGap53 h.modT (by decide) (88) with d7x0|d7x0
           ·rcases step53 e (0) with d8x0|d8x0
            ·exact _P fun z=>FQ.f17 _k19 14 z h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 d2x2 d4x0 d5x0 d6x0 d8x0
            ·rcases h.vCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4,d9x5⟩
             ·rcases step53 p (283) with d10x0|d10x0
              ·rcases step53 a (1) with d11x0|d11x0
               ·exact False.elim (FQ.f10 _k13 0 un lm high.eq g0x0 wax0 d1x1 d3x0 d7x0 d8x0 d10x0 d11x0)
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d12x0|d12x0
                ·exact False.elim (FQ.f2 _k1 4 ay d11x0 d12x0)
                ·rcases step53 k (212) with d13x0|d13x0
                 ·exact False.elim (FQ.f8 _k11 6 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d13x0)
                 ·exact _P fun z=>FQ.f17 _k19 15 z h.q.hc h.q.hX h.bi h.cz h.pay.floor high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d5x0 d8x0 d9x0 d11x0 d13x0
              ·rcases step53 k (212) with d11x0|d11x0
               ·exact False.elim (FQ.f8 _k11 6 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d11x0)
               ·exact _P fun z=>FQ.f17 _k19 16 z h.q.hc h.q.hX h.bi h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d6x0 d7x0 d8x0 d9x0 d11x0
             ·exact False.elim (FQ.f2 _k1 5 un d5x0 d9x4)
           ·rcases step53 k (212) with d8x0|d8x0
            ·exact False.elim (FQ.f8 _k11 6 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d8x0)
            ·rcases h.vCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4,d9x5⟩
             ·rcases step53 p (277) with d10x0|d10x0
              ·rcases step53 T (356) with d11x0|d11x0
               ·rcases step53 a (1) with d12x0|d12x0
                ·exact False.elim (FQ.f11 _k14 0 h.q.hv.1 h.pay.floor un ie high.eq g0x0 wax0 d1x1 d8x0 d10x0 d11x0 d12x0)
                ·exact _P fun z=>FQ.f17 _k19 17 z h.q.hc h.q.hX h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d7x0 d8x0 d9x0 d12x0
               ·rcases splitGap53 h.modT (by decide) (89) with d12x0|d12x0
                ·exact False.elim (FQ.f2 _k1 6 d4x0 d11x0 d12x0)
                ·exact _P fun z=>FQ.f17 _k19 18 z h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ie g0x0 wax0 wax1 d2x2 d3x0 d4x0 d6x0 d8x0 d12x0
              ·rcases step53 e (0) with d11x0|d11x0
               ·exact _P fun z=>FQ.f17 _k19 19 z h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 d2x2 d4x0 d6x0 d7x0 d11x0
               ·rcases step53 b (0) with d12x0|d12x0
                ·exact _P fun z=>FQ.f17 _k19 20 z h.q.hc h.q.hX h.cz h.pay.floor g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d6x0 d7x0 d8x0 d9x0 d11x0 d12x0
                ·exact _P fun z=>FQ.f17 _k19 21 z h.q.hc h.q.hX h.bi h.cz g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d6x0 d8x0 d9x0 d10x0 d11x0 d12x0
             ·exact False.elim (FQ.f2 _k1 7 un d7x0 d9x4)
        ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
         ·exact False.elim (FQ.f6 _k9 1 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d4x2 d5x0)
         ·rcases splitGap53 h.modT (by decide) (85) with d6x0|d6x0
          ·rcases step53 p (305) with d7x0|d7x0
           ·rcases step53 k (213) with d8x0|d8x0
            ·exact False.elim (FQ.f11 _k14 1 h.q.hv.1 ie lm high.eq high.w5 g0x0 wax0 d1x1 d4x0 d6x0 d7x0 d8x0)
            ·exact _P fun z=>FQ.f17 _k19 22 z h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz uv high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d6x0 d7x0 d8x0
           ·rcases step53 k (213) with d8x0|d8x0
            ·exact _P fun z=>FQ.f17 _k19 23 z h.q.hc h.q.hX h.q.hv.1 h.bi h.cz um ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d5x0 d6x0 d8x0
            ·exact _P fun z=>FQ.f17 _k19 24 z h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz uv high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d4x2 d6x0 d8x0
          ·rcases step53 a (3) with d7x0|d7x0
           ·rcases step53 k (213) with d8x0|d8x0
            ·exact False.elim (FQ.f8 _k11 7 h.q.hv.1 ie lm high.eq g0x0 wax0 d5x0 d7x0 d8x0)
            ·exact _P fun z=>FQ.f17 _k19 25 z h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d4x2 d8x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
            ·exact False.elim (FQ.f2 _k1 8 ay d7x0 d8x0)
            ·rcases step53 r (172) with d9x0|d9x0
             ·exact False.elim (FQ.f6 _k9 2 h.q.hv.1 hg ie lm d5x0 d7x0 d9x0)
             ·rcases splitGap53 h.modT (by decide) (88) with d10x0|d10x0
              ·exact _P fun z=>FQ.f17 _k19 26 z h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d9x0 d10x0
              ·exact _P fun z=>FQ.f17 _k19 27 z h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 d2x2 d9x0 d10x0
      ·exact False.elim (FQ.f3 _k4 7 wax0 d2x0)
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f3 _k4 1 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 2 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 3 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 4 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 5 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 6 wax0 d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exact False.elim (FQ.f6 _k9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
      ·rcases step53 p (798) with d3x0|d3x0
       ·exact _P fun z=>FQ.f17 _k19 28 z h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d1x2 d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 a (0) with d5x0|d5x0
         ·exact _P fun z=>FQ.f17 _k19 29 z h.q.hc h.q.hX h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x3 d1x2 d2x0 d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·exact _P fun z=>FQ.f17 _k19 30 z h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2 d4x0 d5x0 d6x0
          ·exact _P fun z=>FQ.f17 _k19 31 z h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x2 d1x2 d2x0 d3x0 d4x0 d5x0 d6x0
        ·exact _P fun z=>FQ.f17 _k20 0 z h.q.hc h.q.hX h.q.hv.2 h.bi h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 wax0 wax1 d0x3 d1x2 d4x0 d4x1 d4x5
     ·exact False.elim (FQ.f3 _k4 7 wax0 d1x0)
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f3 _k4 1 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 2 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 3 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 4 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 5 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 6 wax0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact False.elim (FQ.f1 _k0 1 d0x0 d3x0)
       ·exact _P fun z=>FQ.f17 _k20 1 z h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0
       ·exact _P fun z=>FQ.f17 _k20 2 z h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x2 d2x0 d3x1 d3x2 d3x3
       ·rcases splitGap53 h.q.hp (by decide) (104) with d4x0|d4x0
        ·rcases step53 k (220) with d5x0|d5x0
         ·rcases step53 b (0) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·exact _P fun z=>FQ.f17 _k20 3 z h.q.hc h.q.hX h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d0x1 d1x2 d2x0 d3x3 d5x0 d6x0 d7x0
           ·exact False.elim (FQ.f3 _k4 8 h.q.he.2 d0x1 d2x0 d7x0)
          ·exact False.elim (FQ.f4 _k8 0 h.q.he.2 h.bi d0x1 d2x0 d6x0)
         ·rcases step53 p (324) with d6x0|d6x0
          ·exact _P fun z=>FQ.f17 _k20 4 z h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut hg high.eq wax0 wax1 d0x0 d1x2 d2x0 d3x3 d4x0 d5x0 d6x0
          ·rcases step53 a (68) with d7x0|d7x0
           ·exact _P fun z=>FQ.f17 _k20 5 z h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d1x2 d2x0 d3x3 d5x0 d7x0
           ·exact _P fun z=>FQ.f17 _k20 6 z h.q.hc h.q.hX h.bi h.cz ut hg high.eq high.w5 wax0 wax1 d0x0 d1x2 d2x0 d4x0 d5x0 d6x0 d7x0
        ·rcases step53 b (0) with d5x0|d5x0
         ·exact _P fun z=>FQ.f17 _k20 7 z h.q.hc h.q.hX h.q.he.2 h.cz h.pay.floor ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d0x1 d1x2 d2x0 d4x0 d5x0
         ·exact False.elim (FQ.f4 _k8 0 h.q.he.2 h.bi d0x1 d2x0 d5x0)
      ·exact False.elim (FQ.f6 _k9 3 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
     ·exact False.elim (FQ.f3 _k4 7 wax0 d1x0)
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f3 _k4 1 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 2 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 3 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 4 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 5 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 6 wax0 d1x0)
     ·exact _P fun z=>FQ.f17 _k20 8 z h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
     ·exact False.elim (FQ.f3 _k4 7 wax0 d1x0)
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f3 _k4 1 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 2 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 3 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 4 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 5 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k4 6 wax0 d1x0)
     ·exact _P fun z=>FQ.f17 _k20 9 z h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
     ·exact False.elim (FQ.f3 _k4 7 wax0 d1x0)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 _k0 0 d0x0 d1x0)
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·exact False.elim (FQ.f3 _k4 9 wax0 d2x0)
       ·exact False.elim (FQ.f3 _k4 10 wax0 d2x0)
       ·exact False.elim (FQ.f3 _k3 4 wax0 d2x0)
       ·exact False.elim (FQ.f3 _k4 11 wax0 d2x0)
       ·exact False.elim (FQ.f3 _k4 12 wax0 d2x0)
       ·exact False.elim (FQ.f3 _k4 13 wax0 d2x0)
       ·exact False.elim (FQ.f3 _k4 14 wax0 d2x0)
       ·exact _P fun z=>FQ.f17 _k20 10 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 d1x1 d2x1
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f3 _k4 9 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 10 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k3 4 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 11 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 12 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 13 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 14 wax0 d1x0)
      ·exact _P fun z=>FQ.f17 _k20 11 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie high.eq high.w2 g0x0 wax0 d0x0 d0x2 d0x3 d1x1
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f3 _k4 9 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 10 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k3 4 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 11 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 12 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 13 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 14 wax0 d1x0)
      ·exact _P fun z=>FQ.f17 _k20 12 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.floor ut ie high.eq high.w5 g0x0 wax0 d0x0 d0x1 d0x3 d1x1
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f3 _k4 9 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 10 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k3 4 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 11 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 12 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 13 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 14 wax0 d1x0)
      ·exact _P fun z=>FQ.f17 _k20 13 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f3 _k4 9 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 10 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k3 4 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 11 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 12 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 13 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k4 14 wax0 d1x0)
      ·exact _P fun z=>FQ.f17 _k20 14 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 _k0 0 d0x0 d1x0)
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·exact False.elim (FQ.f3 _k4 15 ge8 d2x0)
       ·exact False.elim (FQ.f3 _k4 16 ge8 d2x0)
       ·exact False.elim (FQ.f3 _k4 17 ge8 d2x0)
       ·exact False.elim (FQ.f3 _k4 18 ge8 d2x0)
       ·exact False.elim (FQ.f3 _k4 19 ge8 d2x0)
       ·exact False.elim (FQ.f3 _k4 20 ge8 d2x0)
       ·exact False.elim (FQ.f3 _k4 21 ge8 d2x0)
       ·exact _P fun z=>FQ.f17 _k20 15 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 ge8 d1x1 d2x1
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f3 _k4 15 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 16 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 17 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 18 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 19 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 20 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 21 ge8 d1x0)
      ·exact _P fun z=>FQ.f17 _k20 16 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie high.eq high.w2 g0x0 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f3 _k4 15 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 16 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 17 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 18 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 19 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 20 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 21 ge8 d1x0)
      ·exact _P fun z=>FQ.f17 _k20 17 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.floor ut ie high.eq high.w5 g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f3 _k4 15 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 16 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 17 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 18 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 19 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 20 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 21 ge8 d1x0)
      ·exact _P fun z=>FQ.f17 _k20 18 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f3 _k4 15 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 16 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 17 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 18 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 19 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 20 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k4 21 ge8 d1x0)
      ·exact _P fun z=>FQ.f17 _k20 19 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f17 _k20 20 z h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor un av ie lm high.eq high.w2 g0x0 g0x1 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f17 _k20 21 z h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor un av ie lm high.eq high.w2 g0x0 g0x1 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f17 _k20 22 z h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor un av ie lm high.eq high.w2 g0x0 g0x1 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x302:MixRules62 .aux 512 ⟨30000003000,30000003000,-29766848874,9071073438,18263654589,-27334712027,-385746893,0,3728324814,5000,818312003,1624133669,-16110779707,30000000100,1293133774,1683118477,32145581⟩ 373305664:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact _P fun z=>FQ.f16 _k17 16 z h.q.hc h.q.hi h.q.hs h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact _P fun z=>FQ.f16 _k17 17 d0x3 d0x4 z erz ue ezr z0x0 h.q.hi un h.q.hc z0x2 h.pay.pole.1 z0x1 h.pay.pos z0x3 h.q.hs
   ·exact False.elim (FQ.f3 _k4 22 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k4 22 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k4 23 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k4 24 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k4 24 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k4 25 z0x0 d0x0)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 _k11 8 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 _k0 0 d0x0 d1x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k4 26 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 26 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k20 23 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor ezr erz az z0x0 z0x1 d1x1 d2x1
     ·exact _P fun z=>FQ.f17 _k20 24 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.pay.floor ezr erz az z0x0 z0x1 d1x1 d2x1 d2x2
     ·exact False.elim (FQ.f3 _k4 27 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 28 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 28 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 29 z0x0 d2x0)
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 _k0 0 d1x0 d2x0)
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k4 26 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k4 26 z0x0 d3x0)
      ·exact _P fun z=>FQ.f17 _k20 25 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact _P fun z=>FQ.f17 _k20 26 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
      ·exact False.elim (FQ.f3 _k4 27 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k4 28 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k4 28 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k4 29 z0x0 d3x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k4 26 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 26 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k20 27 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact _P fun z=>FQ.f17 _k20 28 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1 d2x2
     ·exact False.elim (FQ.f3 _k4 27 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 28 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 28 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 29 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k4 26 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 26 z0x0 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 _k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 8 d1x1 d3x0)
      ·exact _P fun z=>FQ.f17 _k20 29 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.cz h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d1x2 d1x3 d2x1 d3x0
      ·exact _P fun z=>FQ.f17 _k20 30 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact _P fun z=>FQ.f17 _k20 31 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d2x1 d3x0
      ·exact _P fun z=>FQ.f17 _k21 0 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0
      ·exact _P fun z=>FQ.f17 _k21 1 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact _P fun z=>FQ.f17 _k21 2 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact _P fun z=>FQ.f17 _k21 3 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
     ·exact False.elim (FQ.f3 _k4 27 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 28 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 28 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 29 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k4 26 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 26 z0x0 d2x0)
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 _k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 8 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 _k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 _k2 8 d1x1 d4x0)
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 _k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 _k2 8 d1x1 d5x0)
        ·exact _P fun z=>FQ.f17 _k21 4 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d4x0 d5x0
        ·exact _P fun z=>FQ.f17 _k21 5 z h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0 d5x1
        ·exact _P fun z=>FQ.f17 _k21 6 z h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact _P fun z=>FQ.f17 _k21 7 z h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact _P fun z=>FQ.f17 _k21 8 z h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
       ·exact _P fun z=>FQ.f17 _k21 9 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 10 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact _P fun z=>FQ.f17 _k21 11 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 12 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 13 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact _P fun z=>FQ.f17 _k21 14 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d3x0
     ·exact _P fun z=>FQ.f17 _k21 15 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
     ·exact False.elim (FQ.f3 _k4 27 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 28 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 28 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 29 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k4 26 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 26 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k21 16 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact _P fun z=>FQ.f17 _k21 17 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
     ·exact False.elim (FQ.f3 _k4 27 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 28 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 28 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 29 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k4 26 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 26 z0x0 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 _k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 8 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 _k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 _k2 8 d1x1 d4x0)
       ·exact _P fun z=>FQ.f17 _k21 18 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact _P fun z=>FQ.f17 _k21 19 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 20 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d2x1 d4x1
       ·exact _P fun z=>FQ.f17 _k21 21 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 1 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 22 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 _k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 _k2 8 d1x1 d4x0)
       ·exact _P fun z=>FQ.f17 _k21 23 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d1x3 d2x1 d3x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 19 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 24 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x1
       ·exact _P fun z=>FQ.f17 _k21 25 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 26 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 27 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
      ·exact _P fun z=>FQ.f17 _k21 28 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 _k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 _k2 8 d1x1 d4x0)
       ·exact _P fun z=>FQ.f17 _k21 29 z h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact _P fun z=>FQ.f17 _k20 30 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 24 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x1
       ·exact _P fun z=>FQ.f17 _k21 25 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 26 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 27 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 _k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 _k2 8 d1x1 d4x0)
       ·exact _P fun z=>FQ.f17 _k21 30 z h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact _P fun z=>FQ.f17 _k21 19 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 24 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x1
       ·exact _P fun z=>FQ.f17 _k21 25 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 26 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 27 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
     ·exact _P fun z=>FQ.f17 _k21 31 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
     ·exact False.elim (FQ.f3 _k4 27 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 28 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 28 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 29 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k4 26 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 26 z0x0 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 _k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 _k2 8 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 _k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 _k2 8 d1x1 d4x0)
       ·exact _P fun z=>FQ.f17 _k22 0 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact _P fun z=>FQ.f17 _k21 19 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 20 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d2x1 d4x1
       ·exact _P fun z=>FQ.f17 _k22 1 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 1 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 2 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 _k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 _k2 8 d1x1 d4x0)
       ·exact _P fun z=>FQ.f17 _k22 2 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw z0x0 z0x1 d1x3 d2x1 d3x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 19 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 24 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x1
       ·exact _P fun z=>FQ.f17 _k22 3 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 26 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 27 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
      ·exact _P fun z=>FQ.f17 _k22 4 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 _k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 _k2 8 d1x1 d4x0)
       ·exact _P fun z=>FQ.f17 _k22 5 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact _P fun z=>FQ.f17 _k20 30 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 24 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x1
       ·exact _P fun z=>FQ.f17 _k22 3 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 26 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 13 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 _k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 _k2 8 d1x1 d4x0)
       ·exact _P fun z=>FQ.f17 _k22 6 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact _P fun z=>FQ.f17 _k20 30 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 24 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d4x1
       ·exact _P fun z=>FQ.f17 _k22 7 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 12 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact _P fun z=>FQ.f17 _k21 13 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact _P fun z=>FQ.f17 _k22 8 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
     ·exact False.elim (FQ.f3 _k4 27 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 28 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 28 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 29 z0x0 d2x0)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 _k11 9 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 _k0 0 d0x0 d1x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k4 30 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 30 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 31 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 31 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k22 9 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor ezr erz az z0x0 z0x1 d1x1 d2x1
     ·exact False.elim (FQ.f3 _k5 0 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 0 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 1 z0x0 d2x0)
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 _k0 0 d1x0 d2x0)
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k4 30 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k4 30 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k4 31 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k4 31 z0x0 d3x0)
      ·exact _P fun z=>FQ.f17 _k22 10 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact False.elim (FQ.f3 _k5 0 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k5 0 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k5 1 z0x0 d3x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k4 30 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 30 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 31 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 31 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k22 11 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact False.elim (FQ.f3 _k5 0 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 0 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 1 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k4 30 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 30 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 31 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 31 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k22 12 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k5 0 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 0 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 1 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k4 30 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 30 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 31 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 31 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k22 13 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k5 0 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 0 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 1 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k4 30 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 30 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 31 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 31 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k22 14 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k5 0 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 0 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 1 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k4 30 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 30 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 31 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 31 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k22 15 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k5 0 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 0 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 1 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k4 30 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 30 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 31 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k4 31 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k22 16 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k5 0 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 0 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 1 z0x0 d2x0)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 _k11 10 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 _k0 0 d0x0 d1x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k5 2 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 2 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 3 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 3 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k22 17 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor ezr erz az z0x0 z0x1 d1x1 d2x1
     ·exact False.elim (FQ.f3 _k5 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 5 z0x0 d2x0)
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 _k0 0 d1x0 d2x0)
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k5 2 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k5 2 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k5 3 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k5 3 z0x0 d3x0)
      ·exact _P fun z=>FQ.f17 _k22 18 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact False.elim (FQ.f3 _k5 4 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k5 4 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k5 5 z0x0 d3x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k5 2 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 2 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 3 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 3 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k22 19 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact False.elim (FQ.f3 _k5 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 5 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k5 2 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 2 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 3 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 3 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k22 20 z h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k5 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 5 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k5 2 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 2 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 3 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 3 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k22 21 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k5 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 5 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k5 2 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 2 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 3 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 3 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k22 22 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k5 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 5 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k5 2 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 2 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 3 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 3 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k22 23 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k5 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 5 z0x0 d2x0)
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k5 2 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 2 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 3 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 3 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k22 24 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
     ·exact False.elim (FQ.f3 _k5 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 4 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 5 z0x0 d2x0)
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 _k5 6 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k5 6 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k5 7 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k5 7 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k5 8 z0x0 d0x0)
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·exact False.elim (FQ.f6 _k9 4 h.q.hv.1 ez kwz z0x0 d2x0)
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exact False.elim (FQ.f1 _k0 1 d1x0 d5x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (128) with d7x0|d7x0
          ·exact _P fun z=>FQ.f16 _k17 18 z h.q.hc h.q.hL h.q.hK h.cz h.pay.pos ut z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0 d7x0
          ·exact _P fun z=>FQ.f18 _k25 0 z h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut ay ez z0x1 d0x0 d0x1 d0x2 d1x0 d4x0 d5x1 d6x0 d7x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact _P fun z=>FQ.f16 _k17 19 z h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos ut z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d4x0 d7x0
          ·exact _P fun z=>FQ.f16 _k17 20 z h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d7x0
        ·exact _P fun z=>FQ.f17 _k22 25 z h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.floor ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d5x1 d5x2
        ·exact _P fun z=>FQ.f17 _k22 26 z h.q.hc h.q.hL h.q.he.2 h.b0 h.so h.cz ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d4x0 d5x1 d5x2 d5x3
        ·exact _P fun z=>FQ.f17 _k22 25 z h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.floor ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d5x1 d5x2
        ·exact _P fun z=>FQ.f17 _k22 27 z h.q.hc h.q.hL h.q.he.2 h.b0 h.so h.cz ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d4x0 d5x1 d5x2 d5x3
        ·exact _P fun z=>FQ.f17 _k22 28 z h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.so h.cz ut ez z0x0 z0x1 d0x1 d0x2 d1x0 d5x1 d5x2 d5x3
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact _P fun z=>FQ.f16 _k17 21 z h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d3x0 d4x0 d4x3 d4x5 ve
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact _P fun z=>FQ.f16 _k17 22 z h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut kwz z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact _P fun z=>FQ.f16 _k17 23 z h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d3x1 d4x0 d4x5 ve
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 _k0 0 d1x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
       ·exact False.elim (FQ.f6 _k9 4 h.q.hv.1 ez kwz z0x0 d4x0)
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 _k1 9 d1x0 d3x0 d5x0)
        ·exact _P fun z=>FQ.f16 _k17 24 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x1 d3x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
       ·exact False.elim (FQ.f6 _k9 4 h.q.hv.1 ez kwz z0x0 d4x0)
       ·rcases step53 T (10) with d5x0|d5x0
        ·exact _P fun z=>FQ.f17 _k22 29 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz uk z0x0 z0x1 d0x1 d0x2 d1x1 d2x1 d3x0 d3x2 d4x0 d5x0
        ·rcases splitGap53 h.modT (by decide) (2) with d6x0|d6x0
         ·exact False.elim (FQ.f2 _k1 10 um d5x0 d6x0)
         ·exact _P fun z=>FQ.f16 _k17 25 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos um uk z0x1 d0x0 d0x1 d0x2 d1x1 d4x0 d6x0
   ·exact _P fun z=>FQ.f16 _k17 26 z h.q.hc h.q.hL h.q.hX h.q.hi h.pay.pos um ut uv uk ez kwz z0x0 z0x1 d0x1 d0x2
   ·exact _P fun z=>FQ.f16 _k17 27 z h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos um ut uv uk ez kwz z0x1 d0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact _P fun z=>FQ.f18 _k25 1 hg cm h.q.hX d1x1 h.q.hL z0x1 d0x0 z h.cz h.q.he.2 h.q.hi h.q.hv.2 uv h.q.hK ut h.pay.pos h.pay.floor av
    ·exact _P fun z=>FQ.f17 _k22 30 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x1 d0x0 d1x0 d1x2
    ·exact False.elim (FQ.f3 _k5 9 z0x0 d1x0)
    ·exact False.elim (FQ.f3 _k5 10 z0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact _P fun z=>FQ.f18 _k25 2 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact _P fun z=>FQ.f18 _k25 3 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x2
    ·exact False.elim (FQ.f3 _k5 9 z0x0 d1x0)
    ·exact False.elim (FQ.f3 _k5 10 z0x0 d1x0)
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k5 11 z0x0 d2x0)
     ·exact _P fun z=>FQ.f17 _k22 31 z h.q.hL h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 d0x0 d1x0 d2x2
     ·exact False.elim (FQ.f3 _k5 12 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 13 z0x0 d2x0)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 _k0 3 d1x0 d2x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k5 11 z0x0 d3x0)
      ·exact _P fun z=>FQ.f17 _k23 0 z h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 _k5 12 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k5 13 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k5 11 z0x0 d3x0)
      ·exact _P fun z=>FQ.f17 _k23 1 z h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 _k5 12 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k5 13 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k5 11 z0x0 d3x0)
      ·exact _P fun z=>FQ.f17 _k23 2 z h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 _k5 12 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k5 13 z0x0 d3x0)
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f3 _k5 11 z0x0 d2x0)
     ·exact _P fun z=>FQ.f18 _k25 4 z h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x0 d2x2
     ·exact False.elim (FQ.f3 _k5 12 z0x0 d2x0)
     ·exact False.elim (FQ.f3 _k5 13 z0x0 d2x0)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 _k0 3 d1x0 d2x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k5 11 z0x0 d3x0)
      ·exact _P fun z=>FQ.f18 _k25 5 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 _k5 12 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k5 13 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k5 11 z0x0 d3x0)
      ·exact _P fun z=>FQ.f18 _k25 6 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 _k5 12 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k5 13 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f3 _k5 11 z0x0 d3x0)
      ·exact _P fun z=>FQ.f18 _k25 7 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
      ·exact False.elim (FQ.f3 _k5 12 z0x0 d3x0)
      ·exact False.elim (FQ.f3 _k5 13 z0x0 d3x0)
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 _k5 14 z0x0 d0x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 _k5 15 z0x0 d1x0)
    ·exact False.elim (FQ.f3 _k5 14 z0x0 d1x1)
    ·exact _P fun z=>FQ.f17 _k23 3 z h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm gr her z0x0 z0x2 d0x1 d1x2
    ·exact False.elim (FQ.f3 _k5 16 d0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 _k5 17 d0x0 d1x0)
    ·exact False.elim (FQ.f3 _k5 18 d0x0 d1x1)
    ·exact False.elim (FQ.f3 _k5 19 d0x0 d1x0)
    ·exact _P fun z=>FQ.f18 _k25 8 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm gr her hw z0x2 d0x0 d1x1
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 _k5 20 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k5 21 z0x0 d0x1)
   ·exact False.elim (FQ.f3 _k5 22 z0x0 d0x0)
   ·exact _P fun z=>FQ.f18 _k25 9 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x2 d0x1
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 _k5 23 z0x0 d0x0)
   ·exact False.elim (FQ.f3 _k5 24 z0x0 d0x1)
   ·exact False.elim (FQ.f3 _k5 25 z0x0 d0x0)
   ·exact _P fun z=>FQ.f18 _k25 10 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x1 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f19 _k27 0 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax1 d0x0 d2x0 d2x1
      ·exact _P fun z=>FQ.f19 _k27 1 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3
      ·exact _P fun z=>FQ.f19 _k27 2 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3
      ·exact _P fun z=>FQ.f19 _k27 3 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 d1x0 d2x0 d2x1 d2x2
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f18 _k25 11 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk hL hX wax0 wax1 d1x0 d2x1
      ·exact _P fun z=>FQ.f18 _k25 12 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3
      ·exact _P fun z=>FQ.f18 _k25 13 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3
      ·exact _P fun z=>FQ.f18 _k25 14 z h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 d1x0 d2x0 d2x1 d2x2
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact _P fun z=>FQ.f18 _k25 15 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk hL hX wax1 d0x0 d3x0 d3x1
       ·exact _P fun z=>FQ.f19 _k27 1 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 d2x0 d3x1 d3x2 d3x3
       ·exact _P fun z=>FQ.f19 _k27 2 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 d2x0 d3x1 d3x2 d3x3
       ·exact _P fun z=>FQ.f19 _k27 4 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 d2x0 d3x0 d3x1 d3x2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact _P fun z=>FQ.f18 _k25 15 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk hL hX wax1 d0x0 d3x0 d3x1
       ·exact _P fun z=>FQ.f18 _k25 12 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax0 wax1 d2x0 d3x1 d3x2 d3x3
       ·exact _P fun z=>FQ.f18 _k25 13 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax0 wax1 d2x0 d3x1 d3x2 d3x3
       ·exact _P fun z=>FQ.f18 _k25 16 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax0 wax1 d2x0 d3x0 d3x1 d3x2
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f2 _k1 11 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 12 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 13 hg d1x1 d3x0)
       ·exact _P fun z=>FQ.f19 _k27 5 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 d1x0 d2x0 d3x1 d3x2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f2 _k1 11 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 12 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 13 hg d1x1 d3x0)
       ·exact _P fun z=>FQ.f18 _k25 17 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax0 wax1 d1x0 d2x0 d3x1 d3x2
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f19 _k27 6 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1
      ·exact _P fun z=>FQ.f19 _k27 7 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
      ·exact _P fun z=>FQ.f19 _k27 8 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d1x0 d2x2 d2x3
      ·exact _P fun z=>FQ.f19 _k27 9 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax3 d1x0 d2x0 d2x1 d2x2
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f19 _k27 6 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1
      ·exact _P fun z=>FQ.f18 _k25 18 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax0 wax1 wax2 wax3 d1x0 d2x3
      ·exact _P fun z=>FQ.f18 _k25 19 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax0 wax1 wax3 d1x0 d2x2 d2x3
      ·exact _P fun z=>FQ.f18 _k25 20 z h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax3 d1x0 d2x0 d2x1 d2x2
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact _P fun z=>FQ.f18 _k25 21 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x1
       ·exact _P fun z=>FQ.f18 _k25 22 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
       ·exact _P fun z=>FQ.f19 _k27 8 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d2x0 d3x2 d3x3
       ·exact _P fun z=>FQ.f19 _k27 10 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax3 d2x0 d3x0 d3x1 d3x2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact _P fun z=>FQ.f18 _k25 21 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x1
       ·exact _P fun z=>FQ.f18 _k25 22 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
       ·exact _P fun z=>FQ.f18 _k25 19 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax0 wax1 wax3 d2x0 d3x2 d3x3
       ·exact _P fun z=>FQ.f18 _k25 23 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax0 wax3 d2x0 d3x0 d3x1 d3x2
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f2 _k1 11 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 12 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 13 hg d1x1 d3x0)
       ·exact _P fun z=>FQ.f19 _k27 11 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax3 d1x0 d2x0 d3x1 d3x2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f2 _k1 11 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 12 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 13 hg d1x1 d3x0)
       ·exact _P fun z=>FQ.f18 _k25 24 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax0 wax3 d1x0 d2x0 d3x1 d3x2
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f19 _k27 12 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1
      ·exact _P fun z=>FQ.f19 _k27 13 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
      ·exact _P fun z=>FQ.f19 _k27 14 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
      ·exact _P fun z=>FQ.f19 _k27 15 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax3 d1x0 d2x0 d2x1 d2x2
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact _P fun z=>FQ.f19 _k27 12 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d3x0 d3x1
       ·exact _P fun z=>FQ.f19 _k27 13 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
       ·exact _P fun z=>FQ.f19 _k27 16 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hk g0x0 wax1 wax2 wax3 d0x0 d2x0 d3x3
       ·exact _P fun z=>FQ.f19 _k27 17 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hk g0x0 wax3 d0x0 d2x0 d3x0 d3x1 d3x2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f2 _k1 11 hg d2x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 12 hg d2x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 13 hg d2x1 d3x0)
       ·exact _P fun z=>FQ.f18 _k25 25 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax0 wax3 d1x0 d2x0 d3x1 d3x2
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact _P fun z=>FQ.f18 _k25 26 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x1
       ·exact _P fun z=>FQ.f18 _k25 27 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
       ·exact _P fun z=>FQ.f19 _k27 18 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d2x0 d3x3
       ·exact _P fun z=>FQ.f19 _k27 19 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax3 d2x0 d3x0 d3x1 d3x2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact _P fun z=>FQ.f18 _k25 26 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x1
       ·exact _P fun z=>FQ.f18 _k25 27 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
       ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
        ·exact _P fun z=>FQ.f18 _k25 28 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0
        ·exact _P fun z=>FQ.f17 _k23 4 z h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hk g0x0 wax1 wax2 wax3 d3x3 d4x0
       ·exact _P fun z=>FQ.f18 _k25 29 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hk g0x0 wax3 d0x0 d1x0 d3x0 d3x1 d3x2
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f2 _k1 11 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 12 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 13 hg d1x1 d3x0)
       ·exact _P fun z=>FQ.f19 _k27 20 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax3 d1x0 d2x0 d3x1 d3x2
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f2 _k1 11 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 12 hg d1x1 d3x0)
       ·exact False.elim (FQ.f2 _k1 13 hg d1x1 d3x0)
       ·exact _P fun z=>FQ.f18 _k25 30 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax0 wax3 d1x0 d2x0 d3x1 d3x2
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f19 _k27 21 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 d0x0 d2x0 d2x1
      ·exact _P fun z=>FQ.f19 _k27 22 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 d0x0 d2x0 d2x3
      ·exact _P fun z=>FQ.f19 _k27 23 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 d0x0 d2x0 d2x3
      ·exact _P fun z=>FQ.f19 _k27 24 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue hg hs lmu2 xmu2 wax2 d0x0 d2x2
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f19 _k27 25 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 d0x0 d2x0 d2x1
      ·exact _P fun z=>FQ.f19 _k27 26 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3
      ·exact _P fun z=>FQ.f19 _k27 27 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3
      ·exact _P fun z=>FQ.f19 _k27 24 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue hg hs lmu2 xmu2 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f18 _k25 31 z h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax2 d0x0 d2x0 d2x1
      ·exact _P fun z=>FQ.f18 _k26 0 z h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax2 d0x0 d2x0 d2x3
      ·exact _P fun z=>FQ.f18 _k26 1 z h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax2 d0x0 d2x0 d2x3
      ·exact _P fun z=>FQ.f19 _k27 24 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue hg hs lmu xmu wax2 d1x0 d2x2
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact _P fun z=>FQ.f18 _k26 2 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x1
      ·exact _P fun z=>FQ.f18 _k26 3 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3
      ·exact _P fun z=>FQ.f18 _k26 4 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
        ·exact _P fun z=>FQ.f18 _k26 5 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d4x0
        ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·exact _P fun z=>FQ.f18 _k26 5 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d5x0
         ·rcases step53 w (0) with d6x0|d6x0
          ·exact _P fun z=>FQ.f19 _k27 28 z h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 h.oddLimit un ue yn hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·exact _P fun z=>FQ.f17 _k23 5 z h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax1 wax2 d2x2 d6x0 d7x0
           ·exact _P fun z=>FQ.f17 _k23 6 z h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d7x0 d7x1
       ·have vr:=hv d3x0
        rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
        ·exact _P fun z=>FQ.f18 _k26 6 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
        ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·exact _P fun z=>FQ.f18 _k26 6 z h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d3x5 d5x0
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exact False.elim (FQ.f2 _k1 14 h.q.he.2 vr d6x0)
          ·exact _P fun z=>FQ.f17 _k23 7 z h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d3x5 d6x0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact _P fun z=>FQ.f20 _k29 0 z h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact _P fun z=>FQ.f20 _k29 1 z h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu2 xmu2 xmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact _P fun z=>FQ.f20 _k29 2 z h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs xmu2 lmu xmu g0x0 y2 y d0x0 d2x0
     ·exact _P fun z=>FQ.f19 _k27 29 z h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact _P fun z=>FQ.f20 _k29 3 z h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm hs lmu xmu g0x0 y2 y d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 _k0 3 g0x0 d3x0)
      ·exact _P fun z=>FQ.f19 _k27 30 z h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue hk rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact _P fun z=>FQ.f19 _k27 31 z h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact _P fun z=>FQ.f21 _k30 0 z h.q.hi h.cz h.pay.pos h.pay.pole.1 h.oddLimit un ue yn hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·exact _P fun z=>FQ.f19 _k28 0 z h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs xmu y2 y d1x1 d3x0 d3x1 d5x0 d5x1 d6x0 d7x0
          ·exact _P fun z=>FQ.f19 _k28 1 z h.q.he.2 h.q.hi h.cz h.pay.pos uk ur hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d7x0 d7x1
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact _P fun z=>FQ.f19 _k28 2 z h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d4x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact False.elim (FQ.f2 _k1 14 h.q.he.2 vr d6x0)
         ·exact _P fun z=>FQ.f19 _k28 3 z h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d4x5 d5x0 d5x1 d6x0
      ·exact _P fun z=>FQ.f19 _k28 4 z h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue cm hk rv xmu2 y2 y d1x0 d1x1 d2x0 d3x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k11 11 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k11 12 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (FQ.f3 _k5 26 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k5 27 wax0 d0x0)
    ·exact _P fun z=>FQ.f18 _k26 7 z h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2 d0x2
    ·exact False.elim (FQ.f3 _k5 28 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k5 29 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k5 30 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k5 31 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k6 0 wax0 d0x0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (FQ.f3 _k6 1 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k6 2 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k6 3 wax0 d0x0)
    ·exact _P fun z=>FQ.f18 _k26 8 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 d0x1
    ·exact False.elim (FQ.f3 _k6 4 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k6 5 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k6 6 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k6 7 wax0 d0x0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (FQ.f3 _k6 8 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k6 9 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k6 10 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k6 11 wax0 d0x0)
    ·exact _P fun z=>FQ.f18 _k26 9 z h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3 d0x3
    ·exact False.elim (FQ.f3 _k6 12 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k6 13 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k6 14 wax0 d0x0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (FQ.f3 _k6 15 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k6 16 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k6 17 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k6 18 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k6 19 wax0 d0x0)
    ·rcases step53 r (358) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exact False.elim (FQ.f9 _k12 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact False.elim (FQ.f9 _k12 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact _P fun z=>FQ.f17 _k23 8 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0
       ·rcases splitGap53 h.q.hp (by decide) (179) with d4x0|d4x0
        ·exact False.elim (FQ.f6 _k9 5 h.q.he.2 hg high.eq wax0 d3x1 d3x3 d4x0)
        ·exact _P fun z=>FQ.f18 _k26 10 z h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d0x2 d2x0 d3x0 d3x1 d4x0
      ·exact _P fun z=>FQ.f18 _k26 11 z h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d0x2 d2x1 d2x2
    ·exact False.elim (FQ.f3 _k6 20 wax0 d0x0)
    ·exact False.elim (FQ.f3 _k6 21 wax0 d0x0)
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 _k0 0 d0x0 d1x0)
     ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
      ·exact False.elim (FQ.f3 _k6 22 wax0 d2x0)
      ·exact False.elim (FQ.f3 _k6 23 wax0 d2x0)
      ·exact False.elim (FQ.f3 _k6 24 wax0 d2x0)
      ·exact False.elim (FQ.f3 _k6 25 wax0 d2x0)
      ·exact False.elim (FQ.f3 _k6 26 wax0 d2x0)
      ·exact False.elim (FQ.f3 _k6 27 wax0 d2x0)
      ·exact _P fun z=>FQ.f18 _k26 12 z h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2
      ·exact False.elim (FQ.f3 _k6 28 wax0 d2x0)
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f3 _k6 22 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 23 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 24 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 25 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 26 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 27 wax0 d1x0)
     ·rcases step53 p (1653) with d2x0|d2x0
      ·exact _P fun z=>FQ.f18 _k26 13 z h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 k (426) with d4x0|d4x0
        ·exact _P fun z=>FQ.f18 _k26 14 z h.q.hc h.q.hX h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x2 d2x0 d3x0 d4x0
        ·exact _P fun z=>FQ.f18 _k26 15 z h.q.hc h.q.hX h.q.he.2 h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d3x0 d4x0
       ·exact _P fun z=>FQ.f18 _k26 16 z h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d3x0 d3x1 d3x5
     ·exact False.elim (FQ.f3 _k6 28 wax0 d1x0)
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f3 _k6 22 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 23 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 24 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 25 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 26 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 27 wax0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact _P fun z=>FQ.f18 _k26 17 z h.q.hc h.q.hX h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0
      ·exact False.elim (FQ.f6 _k9 3 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
     ·exact False.elim (FQ.f3 _k6 28 wax0 d1x0)
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f3 _k6 22 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 23 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 24 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 25 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 26 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 27 wax0 d1x0)
     ·exact _P fun z=>FQ.f18 _k26 18 z h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
     ·exact False.elim (FQ.f3 _k6 28 wax0 d1x0)
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f3 _k6 22 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 23 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 24 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 25 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 26 wax0 d1x0)
     ·exact False.elim (FQ.f3 _k6 27 wax0 d1x0)
     ·exact _P fun z=>FQ.f18 _k26 18 z h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
     ·exact False.elim (FQ.f3 _k6 28 wax0 d1x0)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 _k0 0 d0x0 d1x0)
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·exact False.elim (FQ.f3 _k6 29 wax0 d2x0)
       ·exact False.elim (FQ.f3 _k6 30 wax0 d2x0)
       ·exact False.elim (FQ.f3 _k5 25 wax0 d2x0)
       ·exact False.elim (FQ.f3 _k6 31 wax0 d2x0)
       ·exact False.elim (FQ.f3 _k7 0 wax0 d2x0)
       ·exact False.elim (FQ.f3 _k7 1 wax0 d2x0)
       ·exact False.elim (FQ.f3 _k7 2 wax0 d2x0)
       ·exact _P fun z=>FQ.f18 _k26 19 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f3 _k6 29 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k6 30 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k5 25 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k6 31 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k7 0 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k7 1 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k7 2 wax0 d1x0)
      ·exact _P fun z=>FQ.f18 _k26 20 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f3 _k6 29 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k6 30 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k5 25 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k6 31 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k7 0 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k7 1 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k7 2 wax0 d1x0)
      ·exact _P fun z=>FQ.f18 _k26 21 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f3 _k6 29 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k6 30 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k5 25 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k6 31 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k7 0 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k7 1 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k7 2 wax0 d1x0)
      ·exact _P fun z=>FQ.f18 _k26 22 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f3 _k6 29 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k6 30 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k5 25 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k6 31 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k7 0 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k7 1 wax0 d1x0)
      ·exact False.elim (FQ.f3 _k7 2 wax0 d1x0)
      ·exact _P fun z=>FQ.f18 _k26 23 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 _k0 0 d0x0 d1x0)
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·exact False.elim (FQ.f3 _k7 3 ge8 d2x0)
       ·exact False.elim (FQ.f3 _k7 4 ge8 d2x0)
       ·exact False.elim (FQ.f3 _k7 5 ge8 d2x0)
       ·exact False.elim (FQ.f3 _k7 6 ge8 d2x0)
       ·exact False.elim (FQ.f3 _k7 7 ge8 d2x0)
       ·exact False.elim (FQ.f3 _k7 8 ge8 d2x0)
       ·exact False.elim (FQ.f3 _k7 9 ge8 d2x0)
       ·exact _P fun z=>FQ.f18 _k26 24 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f3 _k7 3 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 4 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 5 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 6 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 7 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 8 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 9 ge8 d1x0)
      ·exact _P fun z=>FQ.f18 _k26 25 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f3 _k7 3 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 4 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 5 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 6 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 7 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 8 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 9 ge8 d1x0)
      ·exact _P fun z=>FQ.f18 _k26 26 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f3 _k7 3 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 4 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 5 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 6 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 7 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 8 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 9 ge8 d1x0)
      ·exact _P fun z=>FQ.f18 _k26 27 z h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f3 _k7 3 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 4 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 5 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 6 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 7 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 8 ge8 d1x0)
      ·exact False.elim (FQ.f3 _k7 9 ge8 d1x0)
      ·exact _P fun z=>FQ.f18 _k26 28 z h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f18 _k26 29 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f18 _k26 30 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f18 _k26 31 z h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
