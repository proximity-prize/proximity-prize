import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def fg73r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fg73r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fg73r2:FQ.R:=.le (.v 0) (.k 128)
private noncomputable def fg73r3:FQ.R:=.le (.mul (4) (.v 1)) (.v 0)
private noncomputable def fg73r4:FQ.R:=.le (.k 128) (.v 1)
private noncomputable def fg73r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def fg73r6:FQ.R:=.le (.v 1) (.mul (2) (.k 128))
private noncomputable def fg73r7:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fg73r8:FQ.R:=.le (.v 1) (.mul (3) (.k 128))
private noncomputable def fg73r9:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r10:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def fg73r11:FQ.R:=.le (.v 0) (.k 174)
private noncomputable def fg73r12:FQ.R:=.le (.mul (4) (.add (.k 43) (.k 1))) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r13:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r14:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 43))
private noncomputable def fg73r15:FQ.R:=.le (.add (.k 174) (.k 1)) (.v 1)
private noncomputable def fg73r16:FQ.R:=.le (.mul (4) (.add (.k 44) (.k 1))) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r17:FQ.R:=.le (.k 1) (.v 1)
private noncomputable def fg73r18:FQ.R:=.le (.v 0) (.k 180)
private noncomputable def fg73r19:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r20:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r21:FQ.R:=.le (.v 0) (.sub (.v 1) (.mul (2) (.v 2)))
private noncomputable def fg73r22:FQ.R:=.le (.add (.sub (.v 1) (.mul (2) (.v 2))) (.k 1)) (.v 0)
private noncomputable def fg73r23:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def fg73r24:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 128))
private noncomputable def fg73r25:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fg73r26:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def fg73r27:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r28:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r29:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r30:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r31:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r32:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r33:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r34:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def fg73r35:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def fg73r36:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fg73r37:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def fg73r38:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 3) (.v 2))
private noncomputable def fg73r39:FQ.R:=.le (.v 3) (.k 86)
private noncomputable def fg73r40:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def fg73r41:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r42:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fg73r43:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 5)) (.mul (2) (.v 3)))
private noncomputable def fg73r44:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r45:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 42))
private noncomputable def fg73r46:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r47:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def fg73r48:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r49:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r50:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r51:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r52:FQ.R:=.le (.v 4) (.add (.v 5) (.v 1))
private noncomputable def fg73r53:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r54:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.v 7)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 1))) (.k 1))
private noncomputable def fg73r55:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r56:FQ.R:=.le (.sub (.mul (2) (.v 4)) (.mul (2) (.v 1))) (.v 7)
private noncomputable def fg73r57:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.k 128)
private noncomputable def fg73r58:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (2) (.k 128))
private noncomputable def fg73r59:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4)))
private noncomputable def fg73r60:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r61:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r62:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r63:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def fg73r64:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r65:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r66:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 128))
private noncomputable def fg73r67:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def fg73r68:FQ.R:=.le (.add (.v 2) (.v 0)) (.k 1)
private noncomputable def fg73r69:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def fg73r70:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fg73r71:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r72:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 4))
private noncomputable def fg73r73:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fg73r74:FQ.R:=.le (.v 0) (.k 69)
private noncomputable def fg73r75:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r76:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 7)) (.sub (.mul (2) (.v 0)) (.v 1))
private noncomputable def fg73r77:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r78:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (3) (.k 128))
private noncomputable def fg73r79:FQ.R:=.le (.add (.v 5) (.v 6)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 7)) (.v 1)) (.mul (3) (.v 0))) (.mul (4) (.v 8))) (.v 6)) (.v 3)) (.v 0))
private noncomputable def fg73r80:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r81:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r82:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 57))
private noncomputable def fg73r83:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 1))) (.mul (3) (.k 128))
private noncomputable def fg73r84:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fg73r85:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fg73r86:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 6)) (.sub (.mul (2) (.v 7)) (.v 2))
private noncomputable def fg73r87:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fg73r88:FQ.R:=.le (.add (.v 5) (.k 1)) (.v 2)
private noncomputable def fg73r89:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 2)) (.k 1)) (.v 8)) (.v 4)) (.sub (.add (.mul (3) (.v 8)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def fg73r90:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def fg73r91:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 5)) (.v 2))) (.mul (3) (.k 128))
private noncomputable def fg73r92:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.v 2)) (.v 3))) (.mul (15) (.v 3))) (.mul (42) (.v 4))) (.k 31)) (.mul (15) (.v 2))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 1)) (.k 1)) (.v 3)) (.v 2)))) (.mul (2) (.v 6))
private noncomputable def fg73r93:FQ.R:=.le (.add (.v 4) (.v 7)) (.k 1)
private noncomputable def fg73r94:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 5)) (.v 1)) (.v 3)) (.v 2))
private noncomputable def fg73r95:FQ.R:=.le (.v 6) (.k 373)
private noncomputable def fg73r96:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 8)) (.v 2)) (.v 5))
private noncomputable def fg73r97:FQ.R:=.eq (.v 8) (.k 128)
private noncomputable def fg73r98:FQ.R:=.le (.sub (.v 5) (.v 3)) (.mul (2) (.k 42))
private noncomputable def fg73r99:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 5)) (.v 1))) (.mul (6) (.k 128))
private noncomputable def fg73r100:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (256007009280000) (.sub (.v 0) (.v 1))) (.mul (245693070751744) (.v 1))) (.mul (-243386312857600) (.v 2))) (.mul (55112996127376) (.v 3))) (.mul (142506449632624) (.sub (.v 4) (.v 5)))) (.mul (-197619445760000) (.v 6))) (.mul (-38829730872944) (.sub (.v 7) (.v 5)))) (.mul (5794120758855) (.v 8))) (.mul (3609249695744) (.v 9))) (.mul (5352353241984) (.v 10))) (.mul (65793279985422) (.v 11))) (.mul (7700053156653) (.v 12))) (.mul (1686254028921) (.v 13))) (.mul (4648670631473) (.v 14))) (.mul (1110467012072) (.v 15))) (.k 0)
private noncomputable def fg73r101:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r102:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r103:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r104:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r105:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r106:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r107:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r108:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r109:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r110:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r111:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r112:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r113:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def fg73r114:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def fg73r115:FQ.R:=.le (.mul (0) (.k 128)) (.v 14)
private noncomputable def fg73r116:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r117:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r118:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fg73r119:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def fg73r120:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def fg73r121:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def fg73r122:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def fg73r123:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def fg73r124:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fg73r125:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r126:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r127:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r128:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fg73r129:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def fg73r130:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r131:FQ.R:=.le (.mul (-4) (.k 128)) (.v 15)
private noncomputable def fg73r132:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fg73r133:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r134:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r135:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fg73r136:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r137:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r138:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def fg73r139:FQ.R:=.le (.mul (-3) (.k 128)) (.v 14)
private noncomputable def fg73r140:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r141:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r142:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r143:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fg73r144:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r145:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r146:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r147:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r148:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r149:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fg73r150:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r151:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r152:FQ.R:=.le (.v 16) (.mul (2) (.v 4))
private noncomputable def fg73r153:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def fg73r154:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r155:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r156:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r157:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def fg73r158:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r159:FQ.R:=.le (.mul (-8) (.k 128)) (.v 13)
private noncomputable def fg73r160:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def fg73r161:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def fg73r162:FQ.R:=.le (.mul (-12) (.k 128)) (.v 13)
private noncomputable def fg73r163:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r164:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (256007009280000) (.sub (.v 0) (.v 1))) (.mul (245693070751744) (.v 1))) (.mul (-243386312857600) (.v 2))) (.mul (55112996127376) (.v 3))) (.mul (142506449632624) (.sub (.v 4) (.v 5)))) (.mul (-197619445760000) (.v 6))) (.mul (-38829730872944) (.sub (.v 7) (.v 5)))) (.mul (5794120758855) (.v 8))) (.mul (243386312857600) (.v 6))) (.mul (3609249695744) (.v 9))) (.mul (5352353241984) (.v 10))) (.mul (-78310390724027) (.v 11))) (.mul (65793279985422) (.v 12))) (.mul (7700053156653) (.v 13))) (.mul (1686254028921) (.v 14))) (.mul (4648670631473) (.v 15))) (.mul (1110467012072) (.v 16))) (.k 0)
private noncomputable def fg73r165:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def fg73r166:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r167:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r168:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def fg73r169:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r170:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r171:FQ.R:=.le (.mul (-4) (.k 128)) (.v 16)
private noncomputable def fg73r172:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r173:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r174:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def fg73r175:FQ.R:=.le (.mul (-12) (.k 128)) (.v 14)
private noncomputable def fg73r176:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fg73r177:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fg73r178:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 14)
private noncomputable def fg73r179:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r180:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r181:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def fg73r182:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r183:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r184:FQ.R:=.le (.mul (4) (.k 128)) (.v 16)
private noncomputable def fg73r185:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def fg73r186:FQ.R:=.le (.mul (6) (.k 128)) (.v 15)
private noncomputable def fg73r187:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def fg73r188:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r189:FQ.R:=.le (.mul (9) (.k 128)) (.v 14)
private noncomputable def fg73r190:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def fg73r191:FQ.R:=.le (.v 3) (.k 70)
private noncomputable def fg73r192:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r193:FQ.R:=.le (.mul (-2) (.k 128)) (.v 16)
private noncomputable def fg73r194:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def fg73r195:FQ.R:=.le (.add (.k 70) (.k 1)) (.v 3)
private noncomputable def fg73r196:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def fg73r197:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fg73r198:FQ.R:=.le (.mul (0) (.k 128)) (.v 16)
private noncomputable def fg73r199:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def fg73r200:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def fg73r201:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fg73r202:FQ.R:=.le (.sub (.v 16) (.v 17)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def fg73r203:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r204:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def fg73r205:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def fg73r206:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r207:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def fg73r208:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fg73r209:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def fg73r210:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r211:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def fg73r212:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def fg73r213:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r214:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r215:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r216:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def fg73r217:FQ.R:=.le (.mul (-5) (.k 128)) (.v 14)
private noncomputable def fg73r218:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def fg73r219:FQ.R:=.le (.mul (2) (.k 128)) (.v 14)
private noncomputable def fg73r220:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def fg73r221:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def fg73r222:FQ.R:=.le (.v 17) (.mul (3) (.k 128))
private noncomputable def fg73r223:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r224:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 17)) (.v 4))
private noncomputable def fg73r225:FQ.R:=.le (.mul (-9) (.k 128)) (.v 14)
private noncomputable def fg73r226:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def fg73r227:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fg73r228:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fg73r229:FQ.R:=.le (.v 17) (.k 1)
private noncomputable def fg73r230:FQ.R:=.le (.k 2) (.v 17)
private noncomputable def fg73r231:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def fg73r232:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fg73r233:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def fg73r234:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fg73r235:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def fg73r236:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r237:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r238:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def fg73r239:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r240:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def fg73r241:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def fg73r242:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def fg73r243:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def fg73r244:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r245:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 42))
private noncomputable def fg73r246:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def fg73r247:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 43))
private noncomputable def fg73r248:FQ.R:=.le (.mul (4) (.add (.k 43) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def fg73r249:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 43))
private noncomputable def fg73r250:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 44))
private noncomputable def fg73r251:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 4)
private noncomputable def fg73r252:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 10)
private noncomputable def fg73r253:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r254:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r255:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def fg73r256:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def fg73r257:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def fg73r258:FQ.R:=.le (.v 9) (.k 399)
private noncomputable def fg73r259:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def fg73r260:FQ.R:=.le (.add (.k 399) (.k 1)) (.v 9)
private noncomputable def fg73r261:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r262:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r263:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r264:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def fg73r265:FQ.R:=.le (.mul (-8) (.k 128)) (.v 14)
private noncomputable def fg73r266:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r267:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fg73r268:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 128))
private noncomputable def fg73r269:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def fg73r270:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 128))
private noncomputable def fg73r271:FQ.R:=.le (.mul (11) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r272:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def fg73r273:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 128))
private noncomputable def fg73r274:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def fg73r275:FQ.R:=.le (.mul (17) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r276:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def fg73r277:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def fg73r278:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r279:FQ.R:=.le (.v 18) (.k 128)
private noncomputable def fg73r280:FQ.R:=.le (.sub (.v 18) (.k 128)) (.v 13)
private noncomputable def fg73r281:FQ.R:=.le (.v 18) (.mul (2) (.k 128))
private noncomputable def fg73r282:FQ.R:=.le (.v 18) (.mul (3) (.k 128))
private noncomputable def fg73r283:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 18))) (.v 15)
private noncomputable def fg73r284:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def fg73r285:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 19))) (.v 14)
private noncomputable def fg73r286:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def fg73r287:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 17))) (.v 16)
private noncomputable def fg73r288:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fg73r289:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def fg73r290:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def fg73r291:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 17))) (.v 15)
private noncomputable def fg73r292:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 18))) (.v 14)
private noncomputable def fg73r293:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 19))) (.v 16)
private noncomputable def fg73r294:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 19))) (.v 15)
private noncomputable def fg73r295:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 20))) (.v 14)
private noncomputable def fg73r296:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 20)
private noncomputable def fg73r297:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 18))) (.v 16)
private noncomputable def fg73r298:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r299:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r300:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fg73r301:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 17))) (.v 14)
private noncomputable def fg73r302:FQ.R:=.le (.sub (.v 19) (.k 128)) (.v 13)
private noncomputable def fg73r303:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 20))) (.v 15)
private noncomputable def fg73r304:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 18)
private noncomputable def fg73r305:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 20)
private noncomputable def fg73r306:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 20)
private noncomputable def fg73r307:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r308:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (0) (.v 20))) (.v 16)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r1,fg73r0],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r2,fg73r3,fg73r4],[1,1,4]⟩,⟨[fg73r5,fg73r6,fg73r7],[1,1,4]⟩,⟨[fg73r5,fg73r7,fg73r8],[1,4,1]⟩,⟨[fg73r0,fg73r9,fg73r10],[1,2,1]⟩,⟨[fg73r11,fg73r12,fg73r13],[1,1,2]⟩,⟨[fg73r1,fg73r14,fg73r15],[2,1,1]⟩,⟨[fg73r16,fg73r17,fg73r18],[1,2,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r19,fg73r20],[1,1]⟩,⟨[fg73r21,fg73r22],[1,1]⟩,⟨[fg73r23,fg73r24],[-1,1]⟩,⟨[fg73r25,fg73r26],[1,-1]⟩,⟨[fg73r25,fg73r27],[1,1]⟩,⟨[fg73r28,fg73r25],[-1,1]⟩,⟨[fg73r28,fg73r26],[1,-1]⟩,⟨[fg73r28,fg73r27],[1,1]⟩,⟨[fg73r29,fg73r30],[1,1]⟩,⟨[fg73r25,fg73r30],[1,1]⟩,⟨[fg73r26,fg73r27],[1,1]⟩,⟨[fg73r29,fg73r27],[1,1]⟩,⟨[fg73r25,fg73r31],[1,1]⟩,⟨[fg73r29,fg73r31],[1,1]⟩,⟨[fg73r26,fg73r31],[1,1]⟩,⟨[fg73r25,fg73r32],[1,1]⟩,⟨[fg73r29,fg73r32],[1,1]⟩,⟨[fg73r26,fg73r32],[1,1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r33,fg73r34,fg73r35,fg73r36,fg73r37,fg73r38,fg73r39],[3,3,1,3,4,2,8]⟩,⟨[fg73r7,fg73r40,fg73r41,fg73r42,fg73r43,fg73r44,fg73r45],[8,2,3,19,3,6,12]⟩,⟨[fg73r33,fg73r46,fg73r47,fg73r48,fg73r49,fg73r50],[1,1,1,2,-3,1]⟩]
private theorem fg73k3:WidePrice73.allOkay73 6 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r51,fg73r52,fg73r53,fg73r54,fg73r55,fg73r44,fg73r56,fg73r33,fg73r57],[2,4,1,1,43,2,1,51,-1]⟩,⟨[fg73r51,fg73r52,fg73r53,fg73r56,fg73r54,fg73r44,fg73r33,fg73r55,fg73r58],[2,4,1,1,1,2,51,43,-1]⟩,⟨[fg73r51,fg73r52,fg73r53,fg73r56,fg73r54,fg73r44,fg73r33,fg73r55,fg73r59],[2,4,1,1,1,2,51,43,1]⟩,⟨[fg73r60,fg73r61,fg73r62,fg73r63,fg73r53,fg73r64,fg73r65,fg73r66,fg73r67],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r33,fg73r13,fg73r68,fg73r69,fg73r53,fg73r70,fg73r71,fg73r72,fg73r73],[14,1,6,1,2,5,2,-1,2]⟩,⟨[fg73r74,fg73r75,fg73r63,fg73r53,fg73r65,fg73r76,fg73r77,fg73r67,fg73r78],[20,-4,24,56,4,8,8,8,-1]⟩]
private theorem fg73k4:WidePrice73.allOkay73 8 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r1,fg73r75,fg73r79,fg73r80,fg73r65,fg73r53,fg73r81,fg73r67,fg73r82,fg73r83],[8,-6,2,8,4,4,8,12,10,1]⟩,⟨[fg73r84,fg73r85,fg73r86,fg73r87,fg73r88,fg73r53,fg73r89,fg73r90,fg73r13,fg73r91],[2,-2,2,4,2,2,2,4,8,1]⟩,⟨[fg73r92,fg73r77,fg73r93,fg73r94,fg73r95,fg73r96,fg73r97,fg73r48,fg73r98,fg73r99],[1,42,42,15,2,25,50,20,5,-10]⟩]
private theorem fg73k5:WidePrice73.allOkay73 9 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r100,fg73r101,fg73r102,fg73r103,fg73r104,fg73r80,fg73r105,fg73r33,fg73r106,fg73r107,fg73r44,fg73r108,fg73r109,fg73r110,fg73r111,fg73r112],[1,-55112996127376,51838359379840,93942727000320,51838359379840,5794120758855,10313938528256,151750343751424,3609249695744,5352353241984,48175859902720,65793279985422,7700053156653,1686254028921,4648670631473,1110467012072]⟩,⟨[fg73r100,fg73r101,fg73r102,fg73r103,fg73r104,fg73r80,fg73r105,fg73r33,fg73r106,fg73r107,fg73r44,fg73r109,fg73r110,fg73r111,fg73r113,fg73r114],[1,-55112996127376,51838359379840,93942727000320,51838359379840,5794120758855,10313938528256,151750343751424,3609249695744,5352353241984,48175859902720,7700053156653,1686254028921,4648670631473,1110467012072,65793279985422]⟩,⟨[fg73r100,fg73r101,fg73r102,fg73r103,fg73r104,fg73r80,fg73r105,fg73r33,fg73r106,fg73r107,fg73r44,fg73r109,fg73r110,fg73r115,fg73r112,fg73r114],[1,-55112996127376,51838359379840,93942727000320,51838359379840,5794120758855,10313938528256,151750343751424,3609249695744,5352353241984,48175859902720,7700053156653,1686254028921,4648670631473,1110467012072,65793279985422]⟩,⟨[fg73r100,fg73r101,fg73r102,fg73r103,fg73r104,fg73r80,fg73r105,fg73r33,fg73r106,fg73r107,fg73r44,fg73r109,fg73r110,fg73r115,fg73r113,fg73r114],[1,-55112996127376,51838359379840,93942727000320,51838359379840,5794120758855,10313938528256,151750343751424,3609249695744,5352353241984,48175859902720,7700053156653,1686254028921,4648670631473,1110467012072,65793279985422]⟩,⟨[fg73r100,fg73r114,fg73r116,fg73r117,fg73r80,fg73r105,fg73r103,fg73r44,fg73r62,fg73r118,fg73r119,fg73r120,fg73r121,fg73r122,fg73r115,fg73r123,fg73r124],[3,197379839956266,226262478796288,320737653330688,17382362276565,30941815584768,272120683949312,134820082656512,94475174534400,247735509285888,177170576313984,3609249695744,23100159469959,5058762086763,13946011894419,3331401036216,-77427244052972]⟩,⟨[fg73r100,fg73r114,fg73r116,fg73r117,fg73r80,fg73r105,fg73r103,fg73r44,fg73r62,fg73r118,fg73r119,fg73r120,fg73r121,fg73r122,fg73r115,fg73r113,fg73r124],[3,197379839956266,226262478796288,320737653330688,17382362276565,30941815584768,272120683949312,134820082656512,94475174534400,247735509285888,177170576313984,3609249695744,23100159469959,5058762086763,13946011894419,3331401036216,-77427244052972]⟩,⟨[fg73r100,fg73r117,fg73r125,fg73r80,fg73r105,fg73r33,fg73r126,fg73r106,fg73r127,fg73r119,fg73r108,fg73r121,fg73r128,fg73r129,fg73r130,fg73r131,fg73r132],[1,197619445760000,103676718759680,5794120758855,10313938528256,245693070751744,78363533059584,3609249695744,14608479216128,5352353241984,65793279985422,7700053156653,1686254028921,4648670631473,15579193940736,1110467012072,30567850321393]⟩,⟨[fg73r100,fg73r114,fg73r117,fg73r125,fg73r80,fg73r105,fg73r33,fg73r126,fg73r106,fg73r127,fg73r119,fg73r121,fg73r128,fg73r129,fg73r130,fg73r113,fg73r132],[1,65793279985422,197619445760000,103676718759680,5794120758855,10313938528256,245693070751744,78363533059584,3609249695744,14608479216128,5352353241984,7700053156653,1686254028921,4648670631473,15579193940736,1110467012072,30567850321393]⟩,⟨[fg73r100,fg73r114,fg73r117,fg73r125,fg73r80,fg73r105,fg73r33,fg73r126,fg73r106,fg73r127,fg73r119,fg73r121,fg73r128,fg73r115,fg73r130,fg73r131,fg73r132],[1,65793279985422,197619445760000,103676718759680,5794120758855,10313938528256,245693070751744,78363533059584,3609249695744,14608479216128,5352353241984,7700053156653,1686254028921,4648670631473,15579193940736,1110467012072,30567850321393]⟩,⟨[fg73r100,fg73r114,fg73r117,fg73r125,fg73r80,fg73r105,fg73r33,fg73r126,fg73r106,fg73r127,fg73r119,fg73r121,fg73r128,fg73r115,fg73r130,fg73r113,fg73r132],[1,65793279985422,197619445760000,103676718759680,5794120758855,10313938528256,245693070751744,78363533059584,3609249695744,14608479216128,5352353241984,7700053156653,1686254028921,4648670631473,15579193940736,1110467012072,30567850321393]⟩,⟨[fg73r100,fg73r117,fg73r125,fg73r80,fg73r105,fg73r33,fg73r126,fg73r106,fg73r127,fg73r119,fg73r108,fg73r121,fg73r128,fg73r133,fg73r130,fg73r134,fg73r135],[1,197619445760000,103676718759680,5794120758855,10313938528256,245693070751744,78363533059584,3609249695744,14608479216128,5352353241984,65793279985422,7700053156653,1686254028921,4648670631473,15579193940736,1110467012072,25919179689920]⟩]
private theorem fg73k6:WidePrice73.allOkay73 16 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r100,fg73r120,fg73r136,fg73r117,fg73r102,fg73r137,fg73r80,fg73r105,fg73r138,fg73r118,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r140,fg73r123,fg73r124],[3,3609249695744,498383162745600,320737653330688,94475174534400,177645509414912,17382362276565,30941815584768,498383162745600,247735509285888,177170576313984,197379839956266,23100159469959,5058762086763,13946011894419,409421285242112,3331401036216,-202023034739372]⟩,⟨[fg73r100,fg73r114,fg73r136,fg73r117,fg73r102,fg73r137,fg73r80,fg73r105,fg73r138,fg73r118,fg73r119,fg73r120,fg73r121,fg73r122,fg73r139,fg73r140,fg73r113,fg73r124],[3,197379839956266,498383162745600,320737653330688,94475174534400,177645509414912,17382362276565,30941815584768,498383162745600,247735509285888,177170576313984,3609249695744,23100159469959,5058762086763,13946011894419,409421285242112,3331401036216,-202023034739372]⟩,⟨[fg73r100,fg73r120,fg73r33,fg73r117,fg73r141,fg73r142,fg73r80,fg73r105,fg73r138,fg73r119,fg73r118,fg73r108,fg73r121,fg73r122,fg73r139,fg73r143,fg73r123,fg73r124],[3,3609249695744,907804447987712,592858337280000,1091241500025600,137300601292800,17382362276565,30941815584768,498383162745600,177170576313984,247735509285888,197379839956266,23100159469959,5058762086763,13946011894419,498383162745600,3331401036216,-202023034739372]⟩,⟨[fg73r100,fg73r114,fg73r33,fg73r117,fg73r141,fg73r142,fg73r80,fg73r105,fg73r138,fg73r119,fg73r118,fg73r120,fg73r121,fg73r122,fg73r139,fg73r143,fg73r113,fg73r124],[3,197379839956266,907804447987712,592858337280000,1091241500025600,137300601292800,17382362276565,30941815584768,498383162745600,177170576313984,247735509285888,3609249695744,23100159469959,5058762086763,13946011894419,498383162745600,3331401036216,-202023034739372]⟩,⟨[fg73r100,fg73r144,fg73r103,fg73r44,fg73r33,fg73r80,fg73r105,fg73r116,fg73r62,fg73r118,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r136,fg73r123,fg73r124],[1,1804624847872,188596321520640,97713833226240,21817354704640,5794120758855,10313938528256,13623896352000,31491724844800,46486006137856,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,18046248478720,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r114,fg73r103,fg73r44,fg73r33,fg73r80,fg73r105,fg73r116,fg73r62,fg73r118,fg73r119,fg73r144,fg73r121,fg73r122,fg73r139,fg73r136,fg73r113,fg73r124],[1,65793279985422,188596321520640,97713833226240,21817354704640,5794120758855,10313938528256,13623896352000,31491724844800,46486006137856,51838359379840,1804624847872,7700053156653,1686254028921,4648670631473,18046248478720,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r62,fg73r103,fg73r53,fg73r33,fg73r80,fg73r105,fg73r118,fg73r145,fg73r44,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r136,fg73r123,fg73r124],[1,31491724844800,202220217872640,94832014506240,21817354704640,5794120758855,10313938528256,46486006137856,1804624847872,124961625930240,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,18046248478720,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r136,fg73r146,fg73r102,fg73r103,fg73r33,fg73r80,fg73r105,fg73r118,fg73r44,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r62,fg73r123,fg73r124],[1,18046248478720,1804624847872,13445476366080,130035223957760,21817354704640,5794120758855,10313938528256,46486006137856,16684135057920,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,54138745436160,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r147,fg73r148,fg73r149,fg73r33,fg73r80,fg73r105,fg73r118,fg73r103,fg73r44,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r62,fg73r123,fg73r124],[25,18966402901248,26149218295552,215484461829120,709277463811840,144853018971375,257848463206400,1162150153446400,3538193214716160,991728607992320,1295958984496000,1644831999635550,192501328916325,42156350723025,116216765786825,1637964679422720,27761675301800,-795612437764100]⟩,⟨[fg73r100,fg73r150,fg73r103,fg73r102,fg73r33,fg73r80,fg73r105,fg73r118,fg73r136,fg73r44,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r62,fg73r123,fg73r124],[3,902312423936,390105671873280,22290180619520,65452064113920,17382362276565,30941815584768,139458018413568,36092496957440,50052405173760,155515078139520,197379839956266,23100159469959,5058762086763,13946011894419,180462484787200,3331401036216,-95473492531692]⟩,⟨[fg73r100,fg73r151,fg73r103,fg73r33,fg73r136,fg73r53,fg73r80,fg73r105,fg73r118,fg73r44,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r62,fg73r123,fg73r124],[3,451156211968,426198168830720,65452064113920,18046248478720,13802316337920,17382362276565,30941815584768,139458018413568,122237399088640,155515078139520,197379839956266,23100159469959,5058762086763,13946011894419,202752665406720,3331401036216,-95473492531692]⟩,⟨[fg73r100,fg73r62,fg73r118,fg73r53,fg73r44,fg73r80,fg73r105,fg73r152,fg73r145,fg73r33,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r103,fg73r123,fg73r124],[1,31491724844800,46486006137856,94832014506240,124961625930240,5794120758855,10313938528256,18046248478720,1804624847872,39863603183360,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,202220217872640,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r152,fg73r146,fg73r102,fg73r33,fg73r44,fg73r80,fg73r105,fg73r118,fg73r62,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r103,fg73r123,fg73r124],[1,18046248478720,1804624847872,13445476366080,39863603183360,16684135057920,5794120758855,10313938528256,46486006137856,54138745436160,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,130035223957760,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r147,fg73r148,fg73r62,fg73r33,fg73r80,fg73r105,fg73r53,fg73r44,fg73r104,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r103,fg73r123,fg73r124],[1,902312423936,902312423936,39144464143104,39863603183360,5794120758855,10313938528256,28528967652096,109656147333632,46486006137856,5352353241984,65793279985422,7700053156653,1686254028921,4648670631473,130035223957760,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r150,fg73r33,fg73r102,fg73r44,fg73r80,fg73r105,fg73r118,fg73r152,fg73r62,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r103,fg73r123,fg73r124],[3,902312423936,101544561071360,22290180619520,50052405173760,17382362276565,30941815584768,139458018413568,36092496957440,180462484787200,155515078139520,197379839956266,23100159469959,5058762086763,13946011894419,390105671873280,3331401036216,-95473492531692]⟩,⟨[fg73r100,fg73r151,fg73r152,fg73r33,fg73r44,fg73r62,fg73r80,fg73r105,fg73r118,fg73r153,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r103,fg73r123,fg73r124],[3,451156211968,31848564816640,97300628930560,94632766412800,195851507237760,17382362276565,30941815584768,139458018413568,6901158168960,155515078139520,197379839956266,23100159469959,5058762086763,13946011894419,412395852492800,3331401036216,-95473492531692]⟩,⟨[fg73r100,fg73r114,fg73r104,fg73r117,fg73r103,fg73r80,fg73r105,fg73r33,fg73r107,fg73r137,fg73r102,fg73r147,fg73r121,fg73r122,fg73r139,fg73r136,fg73r113,fg73r124],[1,65793279985422,51838359379840,24009134012160,57850230042880,5794120758855,10313938528256,81918985674240,5352353241984,3060238705920,51838359379840,1804624847872,7700053156653,1686254028921,4648670631473,54138745436160,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r154,fg73r118,fg73r33,fg73r102,fg73r103,fg73r80,fg73r105,fg73r153,fg73r44,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r123,fg73r124],[1,1804624847872,46486006137856,21817354704640,40514849084160,148081472436480,5794120758855,10313938528256,27069372718080,52776632015360,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r114,fg73r118,fg73r33,fg73r102,fg73r103,fg73r80,fg73r105,fg73r153,fg73r44,fg73r119,fg73r154,fg73r121,fg73r122,fg73r139,fg73r113,fg73r124],[1,65793279985422,46486006137856,21817354704640,40514849084160,148081472436480,5794120758855,10313938528256,27069372718080,52776632015360,51838359379840,1804624847872,7700053156653,1686254028921,4648670631473,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r136,fg73r33,fg73r62,fg73r44,fg73r80,fg73r105,fg73r145,fg73r103,fg73r118,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r53,fg73r123,fg73r124],[1,18046248478720,21817354704640,31491724844800,124961625930240,5794120758855,10313938528256,1804624847872,202220217872640,46486006137856,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,94832014506240,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r114,fg73r33,fg73r62,fg73r44,fg73r80,fg73r105,fg73r145,fg73r103,fg73r118,fg73r119,fg73r136,fg73r121,fg73r122,fg73r139,fg73r53,fg73r113,fg73r124],[1,65793279985422,21817354704640,31491724844800,124961625930240,5794120758855,10313938528256,1804624847872,202220217872640,46486006137856,51838359379840,18046248478720,7700053156653,1686254028921,4648670631473,94832014506240,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r136,fg73r146,fg73r103,fg73r53,fg73r80,fg73r105,fg73r119,fg73r104,fg73r33,fg73r44,fg73r108,fg73r121,fg73r122,fg73r139,fg73r62,fg73r123,fg73r124],[1,18046248478720,1804624847872,130035223957760,33040529771776,5794120758855,10313938528256,5352353241984,46486006137856,21817354704640,109656147333632,65793279985422,7700053156653,1686254028921,4648670631473,21098215664384,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r114,fg73r146,fg73r103,fg73r53,fg73r80,fg73r105,fg73r119,fg73r104,fg73r33,fg73r44,fg73r136,fg73r121,fg73r122,fg73r139,fg73r62,fg73r113,fg73r124],[1,65793279985422,1804624847872,130035223957760,33040529771776,5794120758855,10313938528256,5352353241984,46486006137856,21817354704640,109656147333632,18046248478720,7700053156653,1686254028921,4648670631473,21098215664384,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r155,fg73r148,fg73r44,fg73r116,fg73r62,fg73r80,fg73r105,fg73r103,fg73r33,fg73r118,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r123,fg73r124],[1,492170413056,1312454434816,15685431050240,13623896352000,67584221802240,5794120758855,10313938528256,129535871953920,26739058835200,46486006137856,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r114,fg73r148,fg73r44,fg73r116,fg73r62,fg73r80,fg73r105,fg73r103,fg73r33,fg73r118,fg73r119,fg73r155,fg73r121,fg73r122,fg73r139,fg73r113,fg73r124],[1,65793279985422,1312454434816,15685431050240,13623896352000,67584221802240,5794120758855,10313938528256,129535871953920,26739058835200,46486006137856,51838359379840,492170413056,7700053156653,1686254028921,4648670631473,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r150,fg73r102,fg73r33,fg73r62,fg73r80,fg73r105,fg73r103,fg73r136,fg73r118,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r44,fg73r123,fg73r124],[3,902312423936,22290180619520,65452064113920,180462484787200,17382362276565,30941815584768,390105671873280,36092496957440,139458018413568,155515078139520,197379839956266,23100159469959,5058762086763,13946011894419,50052405173760,3331401036216,-95473492531692]⟩,⟨[fg73r100,fg73r114,fg73r102,fg73r33,fg73r62,fg73r80,fg73r105,fg73r103,fg73r136,fg73r118,fg73r119,fg73r150,fg73r121,fg73r122,fg73r139,fg73r44,fg73r113,fg73r124],[3,197379839956266,22290180619520,65452064113920,180462484787200,17382362276565,30941815584768,390105671873280,36092496957440,139458018413568,155515078139520,902312423936,23100159469959,5058762086763,13946011894419,50052405173760,3331401036216,-95473492531692]⟩,⟨[fg73r100,fg73r151,fg73r116,fg73r33,fg73r62,fg73r80,fg73r105,fg73r103,fg73r136,fg73r118,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r44,fg73r123,fg73r124],[3,451156211968,13802316337920,65452064113920,202752665406720,17382362276565,30941815584768,412395852492800,18046248478720,139458018413568,155515078139520,197379839956266,23100159469959,5058762086763,13946011894419,94632766412800,3331401036216,-95473492531692]⟩,⟨[fg73r100,fg73r114,fg73r116,fg73r33,fg73r62,fg73r80,fg73r105,fg73r103,fg73r136,fg73r118,fg73r119,fg73r151,fg73r121,fg73r122,fg73r139,fg73r44,fg73r113,fg73r124],[3,197379839956266,13802316337920,65452064113920,202752665406720,17382362276565,30941815584768,412395852492800,18046248478720,139458018413568,155515078139520,451156211968,23100159469959,5058762086763,13946011894419,94632766412800,3331401036216,-95473492531692]⟩,⟨[fg73r100,fg73r136,fg73r146,fg73r119,fg73r53,fg73r80,fg73r105,fg73r104,fg73r103,fg73r33,fg73r62,fg73r44,fg73r108,fg73r121,fg73r122,fg73r139,fg73r123,fg73r124],[1,18046248478720,1804624847872,5352353241984,33040529771776,5794120758855,10313938528256,46486006137856,130035223957760,21817354704640,21098215664384,109656147333632,65793279985422,7700053156653,1686254028921,4648670631473,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r114,fg73r146,fg73r119,fg73r53,fg73r80,fg73r105,fg73r104,fg73r103,fg73r33,fg73r62,fg73r44,fg73r136,fg73r121,fg73r122,fg73r139,fg73r113,fg73r124],[1,65793279985422,1804624847872,5352353241984,33040529771776,5794120758855,10313938528256,46486006137856,130035223957760,21817354704640,21098215664384,109656147333632,18046248478720,7700053156653,1686254028921,4648670631473,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r156,fg73r148,fg73r44,fg73r116,fg73r62,fg73r80,fg73r105,fg73r103,fg73r33,fg73r118,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r123,fg73r124],[5,2706937271808,6316186967552,100574823838720,81654168119040,337921109011200,28970603794275,51569692641280,658753194063360,109086773523200,232430030689280,259191796899200,328966399927110,38500265783265,8431270144605,23243353157365,5552335060360,-159122487552820]⟩]
private theorem fg73k7:WidePrice73.allOkay73 17 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r100,fg73r114,fg73r148,fg73r44,fg73r116,fg73r62,fg73r80,fg73r105,fg73r103,fg73r33,fg73r118,fg73r119,fg73r156,fg73r121,fg73r122,fg73r139,fg73r113,fg73r124],[5,328966399927110,6316186967552,100574823838720,81654168119040,337921109011200,28970603794275,51569692641280,658753194063360,109086773523200,232430030689280,259191796899200,2706937271808,38500265783265,8431270144605,23243353157365,5552335060360,-159122487552820]⟩,⟨[fg73r100,fg73r150,fg73r33,fg73r44,fg73r102,fg73r62,fg73r80,fg73r105,fg73r103,fg73r136,fg73r118,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r123,fg73r124],[3,902312423936,65452064113920,50052405173760,22290180619520,180462484787200,17382362276565,30941815584768,390105671873280,36092496957440,139458018413568,155515078139520,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,-95473492531692]⟩,⟨[fg73r100,fg73r114,fg73r33,fg73r44,fg73r102,fg73r62,fg73r80,fg73r105,fg73r103,fg73r136,fg73r118,fg73r119,fg73r150,fg73r121,fg73r122,fg73r139,fg73r113,fg73r124],[3,197379839956266,65452064113920,50052405173760,22290180619520,180462484787200,17382362276565,30941815584768,390105671873280,36092496957440,139458018413568,155515078139520,902312423936,23100159469959,5058762086763,13946011894419,3331401036216,-95473492531692]⟩,⟨[fg73r100,fg73r151,fg73r33,fg73r116,fg73r62,fg73r80,fg73r105,fg73r103,fg73r136,fg73r118,fg73r119,fg73r108,fg73r121,fg73r122,fg73r139,fg73r44,fg73r123,fg73r124],[3,451156211968,65452064113920,13802316337920,202752665406720,17382362276565,30941815584768,412395852492800,18046248478720,139458018413568,155515078139520,197379839956266,23100159469959,5058762086763,13946011894419,94632766412800,3331401036216,-95473492531692]⟩,⟨[fg73r100,fg73r114,fg73r33,fg73r116,fg73r62,fg73r80,fg73r105,fg73r103,fg73r136,fg73r118,fg73r119,fg73r151,fg73r121,fg73r122,fg73r139,fg73r44,fg73r113,fg73r124],[3,197379839956266,65452064113920,13802316337920,202752665406720,17382362276565,30941815584768,412395852492800,18046248478720,139458018413568,155515078139520,451156211968,23100159469959,5058762086763,13946011894419,94632766412800,3331401036216,-95473492531692]⟩,⟨[fg73r100,fg73r157,fg73r136,fg73r117,fg73r104,fg73r107,fg73r80,fg73r105,fg73r138,fg73r158,fg73r102,fg73r108,fg73r121,fg73r159,fg73r160,fg73r33,fg73r131,fg73r161],[3,3609249695744,444244417309440,372059423394560,179049757589120,16057059725952,17382362276565,30941815584768,498383162745600,47069358899200,23702907817600,197379839956266,23100159469959,5058762086763,13946011894419,329233996636160,3331401036216,-202023034739372]⟩,⟨[fg73r100,fg73r144,fg73r103,fg73r44,fg73r62,fg73r80,fg73r105,fg73r116,fg73r33,fg73r118,fg73r119,fg73r108,fg73r121,fg73r159,fg73r160,fg73r136,fg73r131,fg73r161],[1,1804624847872,188596321520640,97713833226240,31491724844800,5794120758855,10313938528256,13623896352000,21817354704640,46486006137856,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,18046248478720,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r147,fg73r104,fg73r44,fg73r103,fg73r80,fg73r105,fg73r33,fg73r137,fg73r107,fg73r158,fg73r108,fg73r121,fg73r159,fg73r160,fg73r136,fg73r131,fg73r161],[1,1804624847872,103676718759680,79667584747520,57850230042880,5794120758855,10313938528256,57909851662080,27069372718080,5352353241984,103676718759680,65793279985422,7700053156653,1686254028921,4648670631473,54138745436160,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r154,fg73r118,fg73r33,fg73r102,fg73r103,fg73r80,fg73r105,fg73r153,fg73r44,fg73r119,fg73r108,fg73r121,fg73r159,fg73r160,fg73r131,fg73r161],[1,1804624847872,46486006137856,21817354704640,40514849084160,148081472436480,5794120758855,10313938528256,27069372718080,52776632015360,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r155,fg73r157,fg73r117,fg73r33,fg73r80,fg73r105,fg73r104,fg73r137,fg73r107,fg73r158,fg73r108,fg73r121,fg73r159,fg73r160,fg73r136,fg73r131,fg73r161],[1,1661277209152,95565092480,108217869253120,143781043274880,5794120758855,10313938528256,67584221802240,13033143196480,5352353241984,31491724844800,65793279985422,7700053156653,1686254028921,4648670631473,131468700344960,1110467012072,-31346672048164]⟩,⟨[fg73r100,fg73r156,fg73r103,fg73r117,fg73r33,fg73r80,fg73r105,fg73r104,fg73r137,fg73r107,fg73r158,fg73r108,fg73r121,fg73r159,fg73r160,fg73r136,fg73r131,fg73r161],[1,1804624847872,21757733085440,64702403082240,86519757786880,5794120758855,10313938528256,67584221802240,34551963550720,5352353241984,31491724844800,65793279985422,7700053156653,1686254028921,4648670631473,126323739351040,1110467012072,-31824497510564]⟩,⟨[fg73r100,fg73r157,fg73r136,fg73r117,fg73r104,fg73r107,fg73r80,fg73r105,fg73r138,fg73r158,fg73r102,fg73r108,fg73r121,fg73r162,fg73r160,fg73r33,fg73r131,fg73r163],[3,3609249695744,444244417309440,372059423394560,179049757589120,16057059725952,17382362276565,30941815584768,498383162745600,47069358899200,23702907817600,197379839956266,23100159469959,5058762086763,13946011894419,329233996636160,3331401036216,202023034739372]⟩,⟨[fg73r100,fg73r144,fg73r103,fg73r44,fg73r62,fg73r80,fg73r105,fg73r116,fg73r33,fg73r118,fg73r119,fg73r108,fg73r121,fg73r162,fg73r160,fg73r136,fg73r131,fg73r163],[1,1804624847872,188596321520640,97713833226240,31491724844800,5794120758855,10313938528256,13623896352000,21817354704640,46486006137856,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,18046248478720,1110467012072,31824497510564]⟩,⟨[fg73r100,fg73r147,fg73r104,fg73r44,fg73r103,fg73r80,fg73r105,fg73r33,fg73r137,fg73r107,fg73r158,fg73r108,fg73r121,fg73r162,fg73r160,fg73r136,fg73r131,fg73r163],[1,1804624847872,103676718759680,79667584747520,57850230042880,5794120758855,10313938528256,57909851662080,27069372718080,5352353241984,103676718759680,65793279985422,7700053156653,1686254028921,4648670631473,54138745436160,1110467012072,31824497510564]⟩,⟨[fg73r100,fg73r154,fg73r118,fg73r33,fg73r102,fg73r103,fg73r80,fg73r105,fg73r153,fg73r44,fg73r119,fg73r108,fg73r121,fg73r162,fg73r160,fg73r131,fg73r163],[1,1804624847872,46486006137856,21817354704640,40514849084160,148081472436480,5794120758855,10313938528256,27069372718080,52776632015360,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,1110467012072,31824497510564]⟩,⟨[fg73r100,fg73r155,fg73r157,fg73r117,fg73r33,fg73r80,fg73r105,fg73r104,fg73r137,fg73r107,fg73r158,fg73r108,fg73r121,fg73r162,fg73r160,fg73r136,fg73r131,fg73r163],[1,1661277209152,95565092480,108217869253120,143781043274880,5794120758855,10313938528256,67584221802240,13033143196480,5352353241984,31491724844800,65793279985422,7700053156653,1686254028921,4648670631473,131468700344960,1110467012072,31346672048164]⟩,⟨[fg73r100,fg73r156,fg73r103,fg73r117,fg73r33,fg73r80,fg73r105,fg73r104,fg73r137,fg73r107,fg73r158,fg73r108,fg73r121,fg73r162,fg73r160,fg73r136,fg73r131,fg73r163],[1,1804624847872,21757733085440,64702403082240,86519757786880,5794120758855,10313938528256,67584221802240,34551963550720,5352353241984,31491724844800,65793279985422,7700053156653,1686254028921,4648670631473,126323739351040,1110467012072,31824497510564]⟩,⟨[fg73r164,fg73r33,fg73r165,fg73r166,fg73r126,fg73r80,fg73r105,fg73r106,fg73r167,fg73r119,fg73r109,fg73r168,fg73r169,fg73r170,fg73r137,fg73r171,fg73r114],[1,291459937849344,103676718759680,243386312857600,92972012275712,5794120758855,10313938528256,3609249695744,970714724608,5352353241984,65793279985422,7700053156653,1686254028921,4648670631473,197619445760000,1110467012072,129043046795333]⟩,⟨[fg73r164,fg73r172,fg73r173,fg73r166,fg73r33,fg73r80,fg73r13,fg73r165,fg73r106,fg73r127,fg73r119,fg73r109,fg73r168,fg73r169,fg73r174,fg73r53,fg73r171,fg73r114],[1,31314242333440,3179889951887,25157331248128,52230652434688,5794120758855,21000303805184,134990961093120,3609249695744,92972012275712,5352353241984,65793279985422,7700053156653,1686254028921,4648670631473,20609535849472,1110467012072,191671531462213]⟩,⟨[fg73r164,fg73r172,fg73r124,fg73r33,fg73r80,fg73r13,fg73r166,fg73r165,fg73r106,fg73r127,fg73r119,fg73r109,fg73r168,fg73r175,fg73r174,fg73r53,fg73r171,fg73r114],[1,31314242333440,1878872134876,52230652434688,5794120758855,21000303805184,25157331248128,134990961093120,3609249695744,92972012275712,5352353241984,65793279985422,7700053156653,1686254028921,4648670631473,20609535849472,1110467012072,191671531462213]⟩,⟨[fg73r164,fg73r106,fg73r172,fg73r166,fg73r176,fg73r177,fg73r13,fg73r53,fg73r33,fg73r127,fg73r119,fg73r109,fg73r110,fg73r178,fg73r174,fg73r80,fg73r171,fg73r179],[1,3609249695744,31314242333440,25157331248128,56680570369093,78310390724027,21000303805184,77290106218565,187221613527808,92972012275712,5352353241984,65793279985422,7700053156653,1686254028921,4648670631473,5794120758855,1110467012072,3179889951887]⟩,⟨[fg73r164,fg73r172,fg73r180,fg73r33,fg73r181,fg73r13,fg73r53,fg73r182,fg73r106,fg73r183,fg73r119,fg73r109,fg73r184,fg73r185,fg73r186,fg73r187,fg73r188,fg73r189],[5,97690645280512,37577442697520,577891380709120,362581349825860,46120952639232,228834335488000,29440283193344,18046248478720,232430030689280,26761766209920,328966399927110,5552335060360,28970603794275,23243353157365,38500265783265,413084491582976,8431270144605]⟩,⟨[fg73r164,fg73r41,fg73r190,fg73r191,fg73r192,fg73r181,fg73r185,fg73r172,fg73r44,fg73r106,fg73r13,fg73r109,fg73r168,fg73r160,fg73r131,fg73r166,fg73r193,fg73r194],[1,92972012275712,5352353241984,514233165705600,306402016328320,72516269965172,5794120758855,202725297568640,919683760842880,3609249695744,192411359040384,65793279985422,7700053156653,1686254028921,4648670631473,352168883425920,1110467012072,-40973891673924]⟩,⟨[fg73r164,fg73r192,fg73r140,fg73r105,fg73r33,fg73r181,fg73r53,fg73r185,fg73r195,fg73r106,fg73r41,fg73r109,fg73r168,fg73r160,fg73r131,fg73r190,fg73r193,fg73r194],[1,103676718759680,243386312857600,10313938528256,245693070751744,72516269965172,149443585857280,5794120758855,93942727000320,3609249695744,92972012275712,65793279985422,7700053156653,1686254028921,4648670631473,5352353241984,1110467012072,9707432718236]⟩,⟨[fg73r164,fg73r166,fg73r106,fg73r44,fg73r196,fg73r181,fg73r13,fg73r185,fg73r197,fg73r172,fg73r41,fg73r119,fg73r109,fg73r168,fg73r115,fg73r113,fg73r198,fg73r199],[3,137300601292800,10827749087232,614237168230400,623493448131840,217548809895516,270832060792832,17382362276565,612804032656640,301773876377600,278916036827136,16057059725952,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,-46321170939692]⟩,⟨[fg73r164,fg73r53,fg73r33,fg73r197,fg73r41,fg73r181,fg73r105,fg73r140,fg73r185,fg73r106,fg73r200,fg73r119,fg73r109,fg73r168,fg73r115,fg73r113,fg73r198,fg73r199],[1,45766867097600,245693070751744,103676718759680,92972012275712,72516269965172,10313938528256,243386312857600,5794120758855,3609249695744,93942727000320,5352353241984,65793279985422,7700053156653,1686254028921,4648670631473,1110467012072,9707432718236]⟩]
private theorem fg73k8:WidePrice73.allOkay73 17 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r100,fg73r201,fg73r116,fg73r62,fg73r183,fg73r202,fg73r80,fg73r105,fg73r103,fg73r203,fg73r44,fg73r204,fg73r108,fg73r121,fg73r122,fg73r139,fg73r205,fg73r123,fg73r124],[1,2271161385248,12824119430784,29796962548960,31705513420768,3163915519520,5794120758855,10313938528256,188657842822272,1338088310496,142890975724672,8961602937728,65793279985422,7700053156653,1686254028921,4648670631473,3163915519520,1110467012072,-31701454907300]⟩,⟨[fg73r100,fg73r114,fg73r116,fg73r62,fg73r183,fg73r202,fg73r80,fg73r105,fg73r103,fg73r203,fg73r44,fg73r204,fg73r201,fg73r121,fg73r122,fg73r139,fg73r205,fg73r113,fg73r124],[1,65793279985422,12824119430784,29796962548960,31705513420768,3163915519520,5794120758855,10313938528256,188657842822272,1338088310496,142890975724672,8961602937728,2271161385248,7700053156653,1686254028921,4648670631473,3163915519520,1110467012072,-31701454907300]⟩,⟨[fg73r100,fg73r114,fg73r116,fg73r62,fg73r183,fg73r202,fg73r80,fg73r105,fg73r103,fg73r203,fg73r44,fg73r204,fg73r201,fg73r121,fg73r122,fg73r115,fg73r205,fg73r123,fg73r124],[1,65793279985422,12824119430784,29796962548960,31705513420768,3163915519520,5794120758855,10313938528256,188657842822272,1338088310496,142890975724672,8961602937728,2271161385248,7700053156653,1686254028921,4648670631473,3163915519520,1110467012072,-31701454907300]⟩,⟨[fg73r100,fg73r114,fg73r116,fg73r62,fg73r183,fg73r202,fg73r80,fg73r105,fg73r103,fg73r203,fg73r44,fg73r204,fg73r201,fg73r121,fg73r122,fg73r115,fg73r205,fg73r113,fg73r124],[1,65793279985422,12824119430784,29796962548960,31705513420768,3163915519520,5794120758855,10313938528256,188657842822272,1338088310496,142890975724672,8961602937728,2271161385248,7700053156653,1686254028921,4648670631473,3163915519520,1110467012072,-31701454907300]⟩,⟨[fg73r100,fg73r201,fg73r116,fg73r62,fg73r183,fg73r202,fg73r80,fg73r105,fg73r103,fg73r203,fg73r44,fg73r204,fg73r108,fg73r121,fg73r159,fg73r160,fg73r205,fg73r131,fg73r161],[1,2271161385248,12824119430784,29796962548960,31705513420768,3163915519520,5794120758855,10313938528256,188657842822272,1338088310496,142890975724672,8961602937728,65793279985422,7700053156653,1686254028921,4648670631473,3163915519520,1110467012072,-31701454907300]⟩,⟨[fg73r100,fg73r157,fg73r116,fg73r205,fg73r183,fg73r204,fg73r80,fg73r105,fg73r203,fg73r103,fg73r202,fg73r62,fg73r108,fg73r121,fg73r159,fg73r160,fg73r44,fg73r131,fg73r161],[3,2271161385248,97522554308800,2678262402816,54235635327840,54138745436160,17382362276565,30941815584768,4014264931488,561431205696320,2678262402816,34883014400928,197379839956266,23100159469959,5058762086763,13946011894419,446842218256000,3331401036216,-104189010262892]⟩,⟨[fg73r100,fg73r201,fg73r116,fg73r62,fg73r183,fg73r202,fg73r80,fg73r105,fg73r103,fg73r203,fg73r44,fg73r204,fg73r108,fg73r121,fg73r162,fg73r160,fg73r205,fg73r131,fg73r163],[1,2271161385248,12824119430784,29796962548960,31705513420768,3163915519520,5794120758855,10313938528256,188657842822272,1338088310496,142890975724672,8961602937728,65793279985422,7700053156653,1686254028921,4648670631473,3163915519520,1110467012072,31701454907300]⟩,⟨[fg73r100,fg73r157,fg73r116,fg73r202,fg73r183,fg73r44,fg73r80,fg73r105,fg73r203,fg73r103,fg73r62,fg73r204,fg73r108,fg73r121,fg73r162,fg73r160,fg73r205,fg73r131,fg73r163],[3,2271161385248,97522554308800,2678262402816,54235635327840,446842218256000,17382362276565,30941815584768,4014264931488,561431205696320,34883014400928,54138745436160,197379839956266,23100159469959,5058762086763,13946011894419,2678262402816,3331401036216,104189010262892]⟩,⟨[fg73r164,fg73r206,fg73r207,fg73r53,fg73r172,fg73r208,fg73r80,fg73r13,fg73r33,fg73r209,fg73r106,fg73r107,fg73r44,fg73r109,fg73r168,fg73r169,fg73r170,fg73r171,fg73r114],[3,17011606577856,242983729967616,137300601292800,174937303656192,139307011207936,17382362276565,143995488071424,243209116871424,103676718759680,10827749087232,16057059725952,73266994811648,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,251036287763151]⟩,⟨[fg73r164,fg73r172,fg73r206,fg73r44,fg73r53,fg73r33,fg73r80,fg73r13,fg73r209,fg73r207,fg73r106,fg73r107,fg73r158,fg73r109,fg73r168,fg73r169,fg73r174,fg73r171,fg73r114],[1,58312434552064,10319206157425,70858002006528,45766867097600,81069705623808,5794120758855,47998496023808,80994576655872,80994576655872,3609249695744,5352353241984,139307011207936,65793279985422,7700053156653,1686254028921,4648670631473,1110467012072,83678762587717]⟩,⟨[fg73r164,fg73r172,fg73r124,fg73r44,fg73r53,fg73r33,fg73r80,fg73r13,fg73r209,fg73r207,fg73r106,fg73r107,fg73r158,fg73r109,fg73r168,fg73r175,fg73r174,fg73r171,fg73r114],[1,58312434552064,15377968244188,70858002006528,45766867097600,81069705623808,5794120758855,47998496023808,80994576655872,80994576655872,3609249695744,5352353241984,139307011207936,65793279985422,7700053156653,1686254028921,4648670631473,1110467012072,83678762587717]⟩,⟨[fg73r164,fg73r210,fg73r211,fg73r166,fg73r137,fg73r176,fg73r177,fg73r105,fg73r209,fg73r185,fg73r33,fg73r127,fg73r119,fg73r109,fg73r168,fg73r178,fg73r174,fg73r171,fg73r163],[1,137253723349248,3609249695744,157632799973376,91533233168500,16723450011532,72516269965172,10313938528256,3609249695744,5794120758855,291439130157056,82144263188480,5352353241984,65793279985422,7700053156653,1686254028921,4648670631473,1110467012072,26055510510095]⟩,⟨[fg73r164,fg73r210,fg73r211,fg73r166,fg73r209,fg73r137,fg73r176,fg73r177,fg73r105,fg73r119,fg73r185,fg73r127,fg73r33,fg73r109,fg73r168,fg73r212,fg73r174,fg73r171,fg73r213],[1,137253723349248,3609249695744,157632799973376,3609249695744,91533233168500,16723450011532,72516269965172,10313938528256,5352353241984,5794120758855,82144263188480,291439130157056,65793279985422,7700053156653,1686254028921,4648670631473,1110467012072,20996748423332]⟩,⟨[fg73r164,fg73r210,fg73r211,fg73r166,fg73r209,fg73r137,fg73r176,fg73r177,fg73r105,fg73r127,fg73r185,fg73r33,fg73r119,fg73r109,fg73r168,fg73r175,fg73r174,fg73r171,fg73r214],[1,137253723349248,3609249695744,157632799973376,3609249695744,91533233168500,16723450011532,72516269965172,10313938528256,82144263188480,5794120758855,291439130157056,5352353241984,65793279985422,7700053156653,1686254028921,4648670631473,1110467012072,20996748423332]⟩,⟨[fg73r164,fg73r172,fg73r180,fg73r33,fg73r215,fg73r80,fg73r13,fg73r166,fg73r106,fg73r127,fg73r119,fg73r109,fg73r216,fg73r217,fg73r131,fg73r218,fg73r53,fg73r171,fg73r114],[1,31314242333440,7515488539504,52230652434688,67495480546560,5794120758855,21000303805184,25157331248128,3609249695744,92972012275712,5352353241984,65793279985422,59795427389907,1686254028921,4648670631473,7700053156653,20609535849472,1110467012072,191671531462213]⟩,⟨[fg73r164,fg73r172,fg73r180,fg73r33,fg73r80,fg73r13,fg73r166,fg73r106,fg73r127,fg73r119,fg73r109,fg73r219,fg73r220,fg73r114,fg73r113,fg73r215,fg73r53,fg73r193,fg73r221],[1,31314242333440,7515488539504,52230652434688,5794120758855,21000303805184,25157331248128,3609249695744,92972012275712,5352353241984,65793279985422,1686254028921,67495480546560,191671531462213,4648670631473,67495480546560,20609535849472,1110467012072,7700053156653]⟩,⟨[fg73r164,fg73r172,fg73r180,fg73r33,fg73r222,fg73r80,fg73r13,fg73r166,fg73r106,fg73r127,fg73r119,fg73r109,fg73r114,fg73r215,fg73r113,fg73r218,fg73r53,fg73r193,fg73r189],[1,31314242333440,7515488539504,52230652434688,59795427389907,5794120758855,21000303805184,25157331248128,3609249695744,92972012275712,5352353241984,65793279985422,191671531462213,67495480546560,4648670631473,7700053156653,20609535849472,1110467012072,1686254028921]⟩,⟨[fg73r164,fg73r223,fg73r44,fg73r119,fg73r209,fg73r166,fg73r172,fg73r80,fg73r13,fg73r208,fg73r114,fg73r224,fg73r106,fg73r109,fg73r110,fg73r225,fg73r174,fg73r193,fg73r161],[3,317091431803520,707209180506112,16057059725952,92972012275712,137300601292800,301773876377600,17382362276565,270832060792832,213430004052608,377872860484559,-306402016328320,10827749087232,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,109552191093268]⟩,⟨[fg73r164,fg73r166,fg73r224,fg73r226,fg73r208,fg73r227,fg73r80,fg73r228,fg73r142,fg73r114,fg73r106,fg73r209,fg73r119,fg73r109,fg73r168,fg73r160,fg73r131,fg73r193,fg73r194],[3,152771509085184,-163250532035712,15470907792384,54807611967616,1281440691798016,17382362276565,398665989659520,422531786042368,91569891899343,10827749087232,92972012275712,16057059725952,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,66067204215540]⟩,⟨[fg73r164,fg73r192,fg73r224,fg73r33,fg73r229,fg73r181,fg73r105,fg73r194,fg73r106,fg73r166,fg73r53,fg73r119,fg73r109,fg73r168,fg73r160,fg73r131,fg73r41,fg73r193,fg73r185],[1,291562172760320,93942727000320,489079383609344,93942727000320,260401723965812,10313938528256,-13778249031844,3609249695744,243386312857600,93942727000320,5352353241984,65793279985422,7700053156653,1686254028921,4648670631473,92972012275712,1110467012072,5794120758855]⟩,⟨[fg73r164,fg73r194,fg73r230,fg73r172,fg73r166,fg73r80,fg73r13,fg73r224,fg73r114,fg73r106,fg73r33,fg73r119,fg73r109,fg73r168,fg73r160,fg73r131,fg73r53,fg73r193,fg73r41],[1,15377968244188,80994576655872,58312434552064,10136574649344,5794120758855,47998496023808,-80994576655872,83678762587717,3609249695744,91206280273152,5352353241984,65793279985422,7700053156653,1686254028921,4648670631473,35630292448256,1110467012072,92972012275712]⟩,⟨[fg73r164,fg73r114,fg73r172,fg73r224,fg73r231,fg73r127,fg73r80,fg73r13,fg73r194,fg73r53,fg73r33,fg73r232,fg73r44,fg73r109,fg73r168,fg73r160,fg73r131,fg73r106,fg73r193],[1,83678762587717,58312434552064,-80994576655872,80994576655872,103676718759680,5794120758855,47998496023808,15377968244188,45766867097600,81069705623808,5352353241984,93540144110336,65793279985422,7700053156653,1686254028921,4648670631473,3609249695744,1110467012072]⟩,⟨[fg73r164,fg73r13,fg73r224,fg73r172,fg73r53,fg73r33,fg73r80,fg73r44,fg73r106,fg73r114,fg73r209,fg73r107,fg73r158,fg73r109,fg73r110,fg73r139,fg73r123,fg73r171,fg73r233],[1,47998496023808,-80994576655872,58312434552064,45766867097600,81069705623808,5794120758855,70858002006528,3609249695744,83678762587717,80994576655872,5352353241984,139307011207936,65793279985422,7700053156653,1686254028921,4648670631473,1110467012072,15377968244188]⟩,⟨[fg73r164,fg73r44,fg73r172,fg73r234,fg73r208,fg73r224,fg73r80,fg73r13,fg73r106,fg73r114,fg73r166,fg73r209,fg73r119,fg73r109,fg73r168,fg73r115,fg73r113,fg73r198,fg73r199],[3,707209180506112,301773876377600,634182863607040,530521435856128,-623493448131840,17382362276565,270832060792832,10827749087232,1012055724091599,137300601292800,92972012275712,16057059725952,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,109552191093268]⟩,⟨[fg73r164,fg73r33,fg73r224,fg73r172,fg73r231,fg73r13,fg73r80,fg73r140,fg73r114,fg73r106,fg73r232,fg73r81,fg73r109,fg73r168,fg73r115,fg73r113,fg73r53,fg73r198,fg73r199],[1,81069705623808,-80994576655872,58312434552064,80994576655872,47998496023808,5794120758855,10136574649344,83678762587717,3609249695744,5352353241984,103676718759680,65793279985422,7700053156653,1686254028921,4648670631473,45766867097600,1110467012072,15377968244188]⟩,⟨[fg73r164,fg73r166,fg73r224,fg73r33,fg73r172,fg73r235,fg73r106,fg73r80,fg73r209,fg73r13,fg73r114,fg73r236,fg73r119,fg73r109,fg73r168,fg73r115,fg73r113,fg73r198,fg73r199],[3,137300601292800,-242983729967616,380509718164224,174937303656192,-150011717691904,10827749087232,17382362276565,92972012275712,143995488071424,251036287763151,-199862889620480,16057059725952,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,46133904732564]⟩,⟨[fg73r164,fg73r44,fg73r208,fg73r137,fg73r237,fg73r238,fg73r80,fg73r105,fg73r211,fg73r239,fg73r142,fg73r240,fg73r209,fg73r109,fg73r110,fg73r212,fg73r241,fg73r193,fg73r242],[12,7360075159472915,451149409150099,2121734083367925,2417783547036672,234931172172081,69529449106260,123767262339072,27253936622976,16057059725952,248393382998547,3013406895963942,361183342618880,789519359825064,92400637879836,20235048347052,55784047577676,13325604144864,-380417458887600]⟩,⟨[fg73r164,fg73r44,fg73r185,fg73r224,fg73r243,fg73r166,fg73r244,fg73r181,fg73r105,fg73r238,fg73r239,fg73r245,fg73r41,fg73r109,fg73r110,fg73r212,fg73r241,fg73r193,fg73r242],[1,163178221283968,5794120758855,843547838767744,533050130022784,406564534141568,67584221802240,658943160448628,10313938528256,275167196763008,3609249695744,9084645540992,85753512884224,65793279985422,7700053156653,1686254028921,4648670631473,1110467012072,-183133278494980]⟩,⟨[fg73r164,fg73r245,fg73r33,fg73r53,fg73r242,fg73r185,fg73r224,fg73r181,fg73r105,fg73r140,fg73r239,fg73r246,fg73r41,fg73r109,fg73r110,fg73r212,fg73r241,fg73r244,fg73r193],[1,9084645540992,418937056147456,131397337378560,23242119077276,5794120758855,18046248478720,108608766922612,10313938528256,243386312857600,3609249695744,292451460266240,85753512884224,65793279985422,7700053156653,1686254028921,4648670631473,67584221802240,1110467012072]⟩,⟨[fg73r164,fg73r44,fg73r244,fg73r243,fg73r185,fg73r238,fg73r181,fg73r105,fg73r166,fg73r239,fg73r41,fg73r211,fg73r109,fg73r110,fg73r212,fg73r241,fg73r224,fg73r193,fg73r242],[1,87094314878160,85753512884224,377475575133296,5794120758855,189998644816208,470436765473044,10313938528256,330480627735760,1338088310496,90295835654720,2271161385248,65793279985422,7700053156653,1686254028921,4648670631473,578957537386352,1110467012072,-126070348690624]⟩,⟨[fg73r164,fg73r246,fg73r247,fg73r185,fg73r53,fg73r244,fg73r140,fg73r181,fg73r105,fg73r224,fg73r239,fg73r41,fg73r109,fg73r110,fg73r212,fg73r241,fg73r33,fg73r193,fg73r242],[1,292451460266240,9084645540992,5794120758855,131397337378560,67584221802240,243386312857600,108608766922612,10313938528256,18046248478720,3609249695744,85753512884224,65793279985422,7700053156653,1686254028921,4648670631473,418937056147456,1110467012072,23242119077276]⟩,⟨[fg73r164,fg73r246,fg73r41,fg73r185,fg73r244,fg73r53,fg73r33,fg73r181,fg73r105,fg73r140,fg73r211,fg73r248,fg73r109,fg73r110,fg73r212,fg73r241,fg73r224,fg73r193,fg73r242],[1,133644473653504,92972012275712,5794120758855,96458219368192,145834336161536,133806330183680,79734769356660,10313938528256,243386312857600,3609249695744,5352353241984,65793279985422,7700053156653,1686254028921,4648670631473,3609249695744,1110467012072,12414369990044]⟩]
private theorem fg73k9:WidePrice73.allOkay73 18 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r164,fg73r224,fg73r185,fg73r231,fg73r166,fg73r249,fg73r181,fg73r105,fg73r250,fg73r239,fg73r238,fg73r81,fg73r109,fg73r110,fg73r212,fg73r241,fg73r140,fg73r193,fg73r242],[1,310497708744960,5794120758855,133262532505696,6776936624480,198940843209152,125893030425844,10313938528256,9084645540992,3609249695744,141904664257312,85753512884224,65793279985422,7700053156653,1686254028921,4648670631473,236609376233120,1110467012072,-49870745989284]⟩,⟨[fg73r164,fg73r251,fg73r224,fg73r185,fg73r249,fg73r252,fg73r238,fg73r181,fg73r105,fg73r33,fg73r140,fg73r211,fg73r109,fg73r110,fg73r212,fg73r241,fg73r127,fg73r193,fg73r242],[3,571147482138112,411761170047744,17382362276565,281772824033536,16057059725952,133644473653504,506493255376988,30941815584768,485569590528,419128782293760,10827749087232,197379839956266,23100159469959,5058762086763,13946011894419,311030156279040,3331401036216,-62990245269996]⟩,⟨[fg73r164,fg73r211,fg73r185,fg73r224,fg73r253,fg73r33,fg73r181,fg73r105,fg73r166,fg73r239,fg73r53,fg73r81,fg73r109,fg73r110,fg73r212,fg73r241,fg73r254,fg73r193,fg73r242],[5,11355806926240,28970603794275,44808014688640,192520359315328,1451906301275680,1222278816464452,51569692641280,1216931564288000,6690441552480,63039428255744,451479178273600,328966399927110,38500265783265,8431270144605,23243353157365,621287923736448,5552335060360,-158507274536500]⟩,⟨[fg73r164,fg73r209,fg73r255,fg73r240,fg73r208,fg73r224,fg73r80,fg73r105,fg73r114,fg73r256,fg73r142,fg73r107,fg73r44,fg73r109,fg73r110,fg73r212,fg73r241,fg73r193,fg73r242],[3,103676718759680,1011987119573760,2161274840440320,1638469339386880,-730158938572800,17382362276565,30941815584768,1225386704973519,10827749087232,1286895026892288,16057059725952,1672399926652928,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,-41334747095532]⟩,⟨[fg73r164,fg73r257,fg73r224,fg73r140,fg73r258,fg73r166,fg73r181,fg73r105,fg73r259,fg73r185,fg73r118,fg73r119,fg73r109,fg73r110,fg73r212,fg73r241,fg73r244,fg73r193,fg73r242],[31,197568328304512,6395320476117760,6863591103100160,283249916040960,681384595485440,15038645321155852,319732094375936,4419637193072640,179617743524505,1441066190273536,1606989140775040,2039591679548082,238701647856243,52273874896551,144108789575663,3682248908532480,34424477374232,-2402809003032284]⟩,⟨[fg73r164,fg73r224,fg73r53,fg73r140,fg73r244,fg73r181,fg73r105,fg73r185,fg73r260,fg73r33,fg73r118,fg73r119,fg73r109,fg73r110,fg73r212,fg73r241,fg73r259,fg73r193,fg73r242],[1,46971363500160,149443585857280,243386312857600,150648082259840,166458996965492,10313938528256,5794120758855,3609249695744,245693070751744,46486006137856,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,46971363500160,1110467012072,-13778249031844]⟩,⟨[fg73r164,fg73r257,fg73r224,fg73r237,fg73r236,fg73r33,fg73r181,fg73r105,fg73r166,fg73r185,fg73r127,fg73r119,fg73r109,fg73r110,fg73r212,fg73r241,fg73r235,fg73r193,fg73r242],[1,1804624847872,44878665356800,121249055558400,-380348788749312,94416638680320,162273600678772,10313938528256,45766867097600,5794120758855,92972012275712,5352353241984,65793279985422,7700053156653,1686254028921,4648670631473,26832416878080,1110467012072,-31824497510564]⟩,⟨[fg73r164,fg73r261,fg73r224,fg73r244,fg73r33,fg73r181,fg73r105,fg73r185,fg73r262,fg73r140,fg73r118,fg73r119,fg73r109,fg73r110,fg73r212,fg73r241,fg73r238,fg73r193,fg73r242],[9,16241623630848,1819981960853760,283425523603200,667330713209600,1649412755177748,92825446754304,52147086829695,235487260433920,2750796548769280,418374055240704,466545234418560,592139519868798,69300478409877,15176286260289,41838035683257,660799399054080,9994203108648,-286420477595076]⟩,⟨[fg73r164,fg73r263,fg73r44,fg73r185,fg73r224,fg73r238,fg73r264,fg73r181,fg73r105,fg73r53,fg73r118,fg73r119,fg73r109,fg73r110,fg73r212,fg73r241,fg73r166,fg73r193,fg73r242],[3,10827749087232,43004291616000,17382362276565,1134245791641600,427619903870720,202752665406720,775560777695836,30941815584768,427619903870720,139458018413568,155515078139520,197379839956266,23100159469959,5058762086763,13946011894419,773163230188800,3331401036216,-149612237967852]⟩,⟨[fg73r164,fg73r263,fg73r53,fg73r44,fg73r264,fg73r224,fg73r181,fg73r105,fg73r185,fg73r238,fg73r118,fg73r119,fg73r109,fg73r110,fg73r212,fg73r241,fg73r166,fg73r193,fg73r242],[3,10827749087232,427619903870720,43004291616000,202752665406720,1134245791641600,775560777695836,30941815584768,17382362276565,427619903870720,139458018413568,155515078139520,197379839956266,23100159469959,5058762086763,13946011894419,773163230188800,3331401036216,-149612237967852]⟩,⟨[fg73r164,fg73r211,fg73r185,fg73r224,fg73r166,fg73r33,fg73r181,fg73r105,fg73r238,fg73r239,fg73r237,fg73r53,fg73r209,fg73r109,fg73r168,fg73r265,fg73r174,fg73r171,fg73r214],[3,6813484155744,17382362276565,527777019415936,333187633545152,383876640083040,484852120384092,30941815584768,197062682085824,4014264931488,76668867343232,28060458646656,90295835654720,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,95104364721900]⟩,⟨[fg73r164,fg73r257,fg73r224,fg73r33,fg73r44,fg73r238,fg73r53,fg73r181,fg73r105,fg73r185,fg73r118,fg73r119,fg73r109,fg73r168,fg73r265,fg73r174,fg73r237,fg73r171,fg73r214],[1,1804624847872,98543499112960,21817354704640,26950574351360,26832416878080,72599283975680,162273600678772,10313938528256,5794120758855,46486006137856,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,67584221802240,1110467012072,31824497510564]⟩,⟨[fg73r164,fg73r261,fg73r33,fg73r185,fg73r253,fg73r237,fg73r181,fg73r105,fg73r166,fg73r118,fg73r238,fg73r119,fg73r109,fg73r168,fg73r265,fg73r174,fg73r224,fg73r171,fg73r214],[1,1804624847872,58324141722880,5794120758855,29251280854400,60743005699200,162273600678772,10313938528256,36506787018240,46486006137856,4422352126720,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,-4779192098560,1110467012072,31824497510564]⟩,⟨[fg73r164,fg73r263,fg73r44,fg73r53,fg73r224,fg73r238,fg73r181,fg73r105,fg73r264,fg73r185,fg73r118,fg73r119,fg73r109,fg73r168,fg73r265,fg73r174,fg73r166,fg73r171,fg73r214],[3,10827749087232,43004291616000,427619903870720,1134245791641600,427619903870720,775560777695836,30941815584768,202752665406720,17382362276565,139458018413568,155515078139520,197379839956266,23100159469959,5058762086763,13946011894419,773163230188800,3331401036216,149612237967852]⟩,⟨[fg73r164,fg73r263,fg73r44,fg73r185,fg73r264,fg73r53,fg73r181,fg73r105,fg73r224,fg73r238,fg73r118,fg73r119,fg73r109,fg73r168,fg73r265,fg73r174,fg73r166,fg73r171,fg73r214],[3,10827749087232,43004291616000,17382362276565,202752665406720,427619903870720,775560777695836,30941815584768,1134245791641600,427619903870720,139458018413568,155515078139520,197379839956266,23100159469959,5058762086763,13946011894419,773163230188800,3331401036216,149612237967852]⟩,⟨[fg73r164,fg73r211,fg73r185,fg73r53,fg73r166,fg73r224,fg73r181,fg73r105,fg73r33,fg73r239,fg73r237,fg73r238,fg73r209,fg73r109,fg73r168,fg73r175,fg73r174,fg73r171,fg73r266],[3,6813484155744,17382362276565,28060458646656,333187633545152,527777019415936,484852120384092,30941815584768,383876640083040,4014264931488,76668867343232,197062682085824,90295835654720,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,95104364721900]⟩,⟨[fg73r164,fg73r257,fg73r224,fg73r237,fg73r44,fg73r238,fg73r53,fg73r181,fg73r105,fg73r185,fg73r33,fg73r118,fg73r119,fg73r109,fg73r168,fg73r175,fg73r174,fg73r171,fg73r266],[1,1804624847872,98543499112960,67584221802240,26950574351360,26832416878080,72599283975680,162273600678772,10313938528256,5794120758855,21817354704640,46486006137856,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,1110467012072,31824497510564]⟩,⟨[fg73r164,fg73r261,fg73r166,fg73r185,fg73r253,fg73r33,fg73r181,fg73r105,fg73r237,fg73r118,fg73r238,fg73r119,fg73r109,fg73r168,fg73r175,fg73r174,fg73r224,fg73r171,fg73r266],[1,1804624847872,36506787018240,5794120758855,29251280854400,58324141722880,162273600678772,10313938528256,60743005699200,46486006137856,4422352126720,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,-4779192098560,1110467012072,31824497510564]⟩,⟨[fg73r164,fg73r263,fg73r238,fg73r53,fg73r224,fg73r264,fg73r181,fg73r105,fg73r44,fg73r185,fg73r118,fg73r119,fg73r109,fg73r168,fg73r175,fg73r174,fg73r166,fg73r171,fg73r266],[3,10827749087232,427619903870720,427619903870720,1134245791641600,202752665406720,775560777695836,30941815584768,43004291616000,17382362276565,139458018413568,155515078139520,197379839956266,23100159469959,5058762086763,13946011894419,773163230188800,3331401036216,149612237967852]⟩,⟨[fg73r164,fg73r263,fg73r44,fg73r185,fg73r264,fg73r53,fg73r181,fg73r105,fg73r224,fg73r238,fg73r118,fg73r119,fg73r109,fg73r168,fg73r175,fg73r174,fg73r166,fg73r171,fg73r266],[3,10827749087232,43004291616000,17382362276565,202752665406720,427619903870720,775560777695836,30941815584768,1134245791641600,427619903870720,139458018413568,155515078139520,197379839956266,23100159469959,5058762086763,13946011894419,773163230188800,3331401036216,149612237967852]⟩,⟨[fg73r164,fg73r209,fg73r224,fg73r226,fg73r267,fg73r33,fg73r268,fg73r13,fg73r53,fg73r172,fg73r106,fg73r107,fg73r44,fg73r109,fg73r168,fg73r139,fg73r123,fg73r193,fg73r269],[3,103676718759680,-242983729967616,139307011207936,-17382362276565,103902105663488,46133904732564,283302499279360,276607612500736,35630292448256,10827749087232,16057059725952,73266994811648,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,-268418650039716]⟩,⟨[fg73r164,fg73r172,fg73r33,fg73r209,fg73r267,fg73r224,fg73r53,fg73r13,fg73r106,fg73r269,fg73r44,fg73r107,fg73r158,fg73r109,fg73r110,fg73r139,fg73r123,fg73r193,fg73r270],[1,58312434552064,81069705623808,80994576655872,-5794120758855,-80994576655872,45766867097600,47998496023808,3609249695744,-89472883346572,70858002006528,5352353241984,139307011207936,65793279985422,7700053156653,1686254028921,4648670631473,1110467012072,15377968244188]⟩,⟨[fg73r164,fg73r211,fg73r267,fg73r237,fg73r166,fg73r224,fg73r269,fg73r105,fg73r238,fg73r239,fg73r33,fg73r53,fg73r209,fg73r109,fg73r168,fg73r139,fg73r123,fg73r193,fg73r271],[3,6813484155744,-17382362276565,76668867343232,333187633545152,527777019415936,484852120384092,30941815584768,197062682085824,4014264931488,383876640083040,28060458646656,90295835654720,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,95104364721900]⟩,⟨[fg73r164,fg73r257,fg73r53,fg73r33,fg73r267,fg73r238,fg73r224,fg73r44,fg73r105,fg73r269,fg73r118,fg73r119,fg73r109,fg73r168,fg73r139,fg73r123,fg73r237,fg73r193,fg73r271],[1,1804624847872,72599283975680,21817354704640,-5794120758855,26832416878080,98543499112960,26950574351360,10313938528256,162273600678772,46486006137856,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,67584221802240,1110467012072,31824497510564]⟩,⟨[fg73r164,fg73r261,fg73r267,fg73r269,fg73r253,fg73r237,fg73r33,fg73r105,fg73r166,fg73r118,fg73r238,fg73r119,fg73r109,fg73r168,fg73r139,fg73r123,fg73r224,fg73r193,fg73r271],[1,1804624847872,-5794120758855,162273600678772,29251280854400,60743005699200,58324141722880,10313938528256,36506787018240,46486006137856,4422352126720,51838359379840,65793279985422,7700053156653,1686254028921,4648670631473,-4779192098560,1110467012072,31824497510564]⟩,⟨[fg73r164,fg73r263,fg73r238,fg73r44,fg73r224,fg73r264,fg73r269,fg73r105,fg73r267,fg73r166,fg73r53,fg73r118,fg73r119,fg73r109,fg73r168,fg73r139,fg73r123,fg73r193,fg73r271],[3,10827749087232,427619903870720,43004291616000,1134245791641600,202752665406720,775560777695836,30941815584768,-17382362276565,773163230188800,427619903870720,139458018413568,155515078139520,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,149612237967852]⟩,⟨[fg73r164,fg73r263,fg73r267,fg73r53,fg73r264,fg73r166,fg73r224,fg73r269,fg73r105,fg73r44,fg73r238,fg73r118,fg73r119,fg73r109,fg73r168,fg73r139,fg73r123,fg73r193,fg73r271],[3,10827749087232,-17382362276565,427619903870720,202752665406720,773163230188800,1134245791641600,775560777695836,30941815584768,43004291616000,427619903870720,139458018413568,155515078139520,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,149612237967852]⟩,⟨[fg73r164,fg73r209,fg73r272,fg73r226,fg73r273,fg73r33,fg73r224,fg73r13,fg73r53,fg73r172,fg73r106,fg73r107,fg73r44,fg73r109,fg73r168,fg73r139,fg73r123,fg73r193,fg73r274],[3,103676718759680,5794120758855,139307011207936,46133904732564,103902105663488,-242983729967616,283302499279360,276607612500736,35630292448256,10827749087232,16057059725952,73266994811648,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,-262624529280861]⟩,⟨[fg73r164,fg73r106,fg73r272,fg73r33,fg73r209,fg73r53,fg73r224,fg73r237,fg73r13,fg73r44,fg73r208,fg73r107,fg73r172,fg73r109,fg73r110,fg73r139,fg73r123,fg73r193,fg73r274],[3,10827749087232,5794120758855,366232862824928,103676718759680,137300601292800,-119959984014112,153779682441880,51727678606296,319314486718656,16283265254432,16057059725952,82669494191064,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,-16577037373853]⟩,⟨[fg73r164,fg73r275,fg73r274,fg73r33,fg73r238,fg73r224,fg73r166,fg73r211,fg73r105,fg73r53,fg73r185,fg73r237,fg73r209,fg73r119,fg73r109,fg73r168,fg73r139,fg73r123,fg73r193],[3,62990245269996,313576816640604,130977949399296,130158266561024,308330536494592,223464392084480,10827749087232,30941815584768,54822224856576,17382362276565,103430633553152,92972012275712,16057059725952,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216]⟩,⟨[fg73r164,fg73r209,fg73r224,fg73r53,fg73r33,fg73r276,fg73r238,fg73r13,fg73r166,fg73r172,fg73r106,fg73r107,fg73r158,fg73r109,fg73r168,fg73r139,fg73r123,fg73r193,fg73r277],[3,196849825235052,33819698427768,11559305940248,491974158177480,17382362276565,76889841220940,51727678606296,202631136573492,82669494191064,10827749087232,16057059725952,279519319426116,197379839956266,23100159469959,5058762086763,13946011894419,3331401036216,4988795856143]⟩]
private theorem fg73k10:WidePrice73.allOkay73 18 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r164,fg73r180,fg73r53,fg73r172,fg73r208,fg73r278,fg73r80,fg73r13,fg73r44,fg73r33,fg73r106,fg73r209,fg73r119,fg73r109,fg73r279,fg73r217,fg73r131,fg73r280,fg73r171,fg73r114],[3,184535618930256,137300601292800,174937303656192,150011717691904,60745932491904,17382362276565,143995488071424,62562288327680,243209116871424,10827749087232,92972012275712,16057059725952,197379839956266,37645773021945,5058762086763,13946011894419,23100159469959,3331401036216,251036287763151]⟩,⟨[fg73r164,fg73r180,fg73r53,fg73r172,fg73r208,fg73r80,fg73r13,fg73r44,fg73r33,fg73r106,fg73r209,fg73r119,fg73r109,fg73r219,fg73r281,fg73r114,fg73r113,fg73r278,fg73r193,fg73r221],[3,184535618930256,137300601292800,174937303656192,150011717691904,17382362276565,143995488071424,62562288327680,243209116871424,10827749087232,92972012275712,16057059725952,197379839956266,5058762086763,60745932491904,251036287763151,13946011894419,60745932491904,3331401036216,23100159469959]⟩,⟨[fg73r164,fg73r180,fg73r53,fg73r172,fg73r208,fg73r282,fg73r80,fg73r13,fg73r44,fg73r33,fg73r106,fg73r209,fg73r119,fg73r109,fg73r114,fg73r278,fg73r113,fg73r280,fg73r193,fg73r189],[3,184535618930256,137300601292800,174937303656192,150011717691904,37645773021945,17382362276565,143995488071424,62562288327680,243209116871424,10827749087232,92972012275712,16057059725952,197379839956266,251036287763151,60745932491904,13946011894419,23100159469959,3331401036216,5058762086763]⟩,⟨[fg73r164,fg73r180,fg73r102,fg73r172,fg73r166,fg73r278,fg73r181,fg73r13,fg73r126,fg73r33,fg73r106,fg73r209,fg73r119,fg73r109,fg73r184,fg73r185,fg73r186,fg73r280,fg73r62,fg73r189],[3,84718265267612,3771438475940,124171565231056,141072039768740,23100159469959,32747534135844,93229749646288,1714123187628,534864248727944,10827749087232,92400637879836,16057059725952,197379839956266,3331401036216,17382362276565,13946011894419,23100159469959,246629007274484,5058762086763]⟩]
private theorem fg73k11:WidePrice73.allOkay73 19 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r164,fg73r172,fg73r180,fg73r33,fg73r215,fg73r166,fg73r13,fg73r185,fg73r106,fg73r127,fg73r119,fg73r109,fg73r283,fg73r284,fg73r285,fg73r218,fg73r286,fg73r53,fg73r287,fg73r288,fg73r289],[1,31314242333440,7515488539504,52230652434688,53139377196851,25157331248128,21000303805184,5794120758855,3609249695744,92972012275712,5352353241984,65793279985422,4648670631473,45439324040198,1686254028921,7700053156653,5058762086763,20609535849472,1110467012072,9297341262946,15708356060276]⟩,⟨[fg73r164,fg73r172,fg73r290,fg73r33,fg73r44,fg73r13,fg73r53,fg73r185,fg73r106,fg73r119,fg73r109,fg73r180,fg73r291,fg73r188,fg73r292,fg73r288,fg73r183,fg73r293,fg73r215,fg73r289],[1,31314242333440,7700053156653,86866069442406,1456152987852,21000303805184,45766867097600,5794120758855,3609249695744,5352353241984,65793279985422,7515488539504,4648670631473,59792748255846,1686254028921,5058762086763,46486006137856,1110467012072,9297341262946,15708356060276]⟩]
private theorem fg73k12:WidePrice73.allOkay73 20 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r164,fg73r180,fg73r53,fg73r172,fg73r208,fg73r278,fg73r33,fg73r13,fg73r44,fg73r185,fg73r106,fg73r209,fg73r119,fg73r109,fg73r294,fg73r295,fg73r110,fg73r280,fg73r296,fg73r297,fg73r298,fg73r289],[3,184535618930256,137300601292800,174937303656192,150011717691904,17677622442777,243209116871424,143995488071424,62562288327680,17382362276565,10827749087232,92972012275712,16057059725952,197379839956266,13946011894419,5058762086763,5422537027182,17677622442777,15176286260289,3331401036216,27892023788838,268418650039716]⟩,⟨[fg73r164,fg73r185,fg73r180,fg73r215,fg73r53,fg73r299,fg73r172,fg73r13,fg73r107,fg73r44,fg73r33,fg73r300,fg73r109,fg73r301,fg73r106,fg73r62,fg73r302,fg73r303,fg73r304,fg73r293,fg73r305,fg73r289],[3,17382362276565,158525620975304,15176286260289,137300601292800,23100159469959,161932304678716,130990489093948,16057059725952,21246998901744,251871541283274,100292014275508,197379839956266,5058762086763,10827749087232,34672422366802,23100159469959,13946011894419,103676718759680,3331401036216,27892023788838,251093801216016]⟩,⟨[fg73r164,fg73r185,fg73r180,fg73r215,fg73r53,fg73r299,fg73r172,fg73r13,fg73r107,fg73r158,fg73r33,fg73r300,fg73r109,fg73r291,fg73r106,fg73r302,fg73r62,fg73r295,fg73r304,fg73r293,fg73r305,fg73r289],[1,5794120758855,41538995855280,9297341262946,45766867097600,7700053156653,48325995991328,38012057463072,5352353241984,46570267917184,92434338780124,952932081376,65793279985422,4648670631473,3609249695744,7700053156653,31337510277788,1686254028921,50082328892288,1110467012072,5058762086763,66743617033940]⟩,⟨[fg73r164,fg73r185,fg73r180,fg73r215,fg73r102,fg73r299,fg73r172,fg73r13,fg73r126,fg73r119,fg73r33,fg73r166,fg73r109,fg73r291,fg73r106,fg73r62,fg73r295,fg73r306,fg73r304,fg73r293,fg73r302,fg73r289],[3,17382362276565,84718265267612,27892023788838,3771438475940,23100159469959,124171565231056,93229749646288,1714123187628,16057059725952,448727628629690,141072039768740,197379839956266,13946011894419,10827749087232,160492387176230,5058762086763,15176286260289,92400637879836,3331401036216,23100159469959,139525706060664]⟩,⟨[fg73r164,fg73r185,fg73r180,fg73r215,fg73r53,fg73r299,fg73r172,fg73r13,fg73r33,fg73r44,fg73r107,fg73r300,fg73r109,fg73r106,fg73r302,fg73r295,fg73r294,fg73r305,fg73r304,fg73r287,fg73r218,fg73r289],[21,121676535935955,1248369036294336,54225370271820,961104209049600,302719912539759,1202870977484616,986278268391240,1659083521882512,426108371246624,112399418081664,910078634129368,1381658879693862,75794243610624,107475746017893,35411334607341,97622083260933,106234003822023,725737031317760,23319807253512,54225370271820,1965691142712924]⟩,⟨[fg73r164,fg73r185,fg73r180,fg73r215,fg73r53,fg73r299,fg73r172,fg73r13,fg73r107,fg73r44,fg73r33,fg73r300,fg73r109,fg73r295,fg73r106,fg73r284,fg73r302,fg73r294,fg73r304,fg73r287,fg73r306,fg73r289],[3,17382362276565,158525620975304,17336211183401,137300601292800,50992183258797,161932304678716,130990489093948,16057059725952,21246998901744,217199118916472,100292014275508,197379839956266,5058762086763,10827749087232,17336211183401,23100159469959,13946011894419,103676718759680,3331401036216,15176286260289,251093801216016]⟩,⟨[fg73r164,fg73r185,fg73r180,fg73r215,fg73r53,fg73r299,fg73r172,fg73r13,fg73r107,fg73r158,fg73r33,fg73r300,fg73r109,fg73r303,fg73r106,fg73r302,fg73r284,fg73r285,fg73r304,fg73r287,fg73r306,fg73r289],[1,5794120758855,41538995855280,15668755138894,45766867097600,12758815243416,48325995991328,38012057463072,5352353241984,46570267917184,61096828502336,952932081376,65793279985422,4648670631473,3609249695744,7700053156653,15668755138894,1686254028921,50082328892288,1110467012072,9297341262946,66743617033940]⟩,⟨[fg73r164,fg73r290,fg73r53,fg73r218,fg73r300,fg73r307,fg73r33,fg73r13,fg73r44,fg73r185,fg73r106,fg73r304,fg73r119,fg73r109,fg73r172,fg73r285,fg73r291,fg73r299,fg73r308,fg73r180,fg73r289],[3,5422537027182,137300601292800,17677622442777,150011717691904,45569646231615,243209116871424,143995488071424,62562288327680,17382362276565,10827749087232,92972012275712,16057059725952,197379839956266,174937303656192,5058762086763,13946011894419,15176286260289,3331401036216,184535618930256,290108798148444]⟩,⟨[fg73r164,fg73r185,fg73r62,fg73r215,fg73r53,fg73r299,fg73r172,fg73r13,fg73r107,fg73r302,fg73r33,fg73r300,fg73r109,fg73r44,fg73r106,fg73r301,fg73r294,fg73r304,fg73r308,fg73r180,fg73r289],[3,17382362276565,34672422366802,15176286260289,137300601292800,50992183258797,161932304678716,130990489093948,16057059725952,23100159469959,251871541283274,100292014275508,197379839956266,21246998901744,10827749087232,5058762086763,13946011894419,103676718759680,3331401036216,158525620975304,251093801216016]⟩,⟨[fg73r164,fg73r185,fg73r62,fg73r215,fg73r53,fg73r299,fg73r172,fg73r13,fg73r107,fg73r302,fg73r33,fg73r300,fg73r109,fg73r158,fg73r106,fg73r285,fg73r291,fg73r304,fg73r308,fg73r180,fg73r289],[1,5794120758855,31337510277788,9297341262946,45766867097600,12758815243416,48325995991328,38012057463072,5352353241984,7700053156653,92434338780124,952932081376,65793279985422,46570267917184,3609249695744,1686254028921,4648670631473,50082328892288,1110467012072,41538995855280,66743617033940]⟩]
private theorem fg73k13:WidePrice73.allOkay73 21 fg73c13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G128Jet73psiex165a0n0C1:JRules72 .e .psi 128 ⟨256007009280000,245693070751744,-243386312857600,55112996127376,142506449632624,-197619445760000,-38829730872944,0,5794120758855,243386312857600,3609249695744,5352353241984,-78310390724027,65793279985422,7700053156653,0,1686254028921⟩ 4648670631473 1110467012072:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k6 0 ζ z0x0 re erz ezr h.q.hc h.bi h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 h.cz z0x1 z0x3 d0x3 d1x3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k6 1 ζ z0x0 re erz ezr h.q.hc h.bi h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x3 d1x4 d1x3
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k6 2 ζ z0x0 re erz ezr h.q.hc h.bi h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x4 d1x3 d0x3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k6 3 ζ z0x0 re erz ezr h.q.hc h.bi h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x4 d1x4 d0x3
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d2x0 d0x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 0 ζ rb h.limit ez re h.q.he.2 h.q.hc h.bi d2x1 d0x0 ut h.cz h.q.hL z0x1 d1x1 d3x0 d4x1 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 1 ζ d4x1 h.limit ez re h.q.he.2 h.q.hc h.bi d2x1 d0x0 ut rb h.q.hL z0x1 d1x1 d3x0 d4x2 z0x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 2 ζ rb h.q.hi ez vr h.q.hv.2 h.q.hc h.bi d2x1 ut d0x0 h.cz h.q.hL z0x1 d1x1 d3x1 d4x1 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 3 ζ d4x1 h.q.hi ez vr h.q.hv.2 h.q.hc h.bi d2x1 ut d0x0 rb h.q.hL z0x1 d1x1 d3x1 d4x2 z0x0
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 4 ζ d2x3 erz h.q.hv.1 h.q.hi h.q.hc h.bi hz.hw h.q.hr d0x0 ut h.cz h.q.hL z0x1 d1x1 h.limit d3x1 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 5 ζ d3x1 erz h.q.hv.1 h.q.hi h.q.hc h.bi hz.hw h.q.hr d0x0 ut d2x3 h.q.hL z0x1 d1x1 h.limit d3x2 z0x0
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d0x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x1 d4x0)
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (WidePrice73.f1 fg73k0 0 d5x0 d0x0)
        ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 6 ζ h.q.hr erz h.q.he.1 h.q.hi h.q.hc h.bi d0x0 d5x0 h.q.hv.1 ut h.cz h.q.hL z0x1 d1x1 h.limit d3x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 7 ζ h.limit d5x1 re erz h.q.hi h.q.hc h.bi d0x0 h.q.hv.1 ut h.cz h.q.hL z0x1 d1x1 h.q.hr d3x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 8 ζ d2x3 d5x0 h.q.ha h.q.hi h.q.hc h.bi d0x0 erz h.q.hv.1 ut h.cz h.q.hL z0x1 d1x1 h.q.hr d3x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 9 ζ d5x0 erz re h.q.hi h.q.hc h.bi d0x0 h.limit h.q.hv.1 ut h.cz h.q.hL z0x1 d1x1 h.q.hr d3x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 10 ζ d5x0 erz h.q.hi h.limit h.q.he.1 h.q.hc h.bi d0x0 h.q.hv.1 ut h.cz h.q.hL z0x1 d1x1 h.q.hr d3x1 z0x0
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (WidePrice73.f1 fg73k0 1 d0x0 d5x0)
        ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 11 ζ h.q.hr d0x0 h.q.he.1 h.q.hv.1 h.q.hc h.bi d4x0 d5x0 h.q.hi ut h.cz h.q.hL z0x1 d1x1 erz d3x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 12 ζ d4x0 d5x1 re h.q.hi h.q.hv.1 h.q.hc h.bi d0x0 h.q.hr ut h.cz h.q.hL z0x1 d1x1 erz d3x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 13 ζ d2x3 d5x0 h.q.hr h.q.hi h.q.hc h.bi h.q.he.1 h.q.hv.1 ezr ut h.cz h.q.hL z0x1 d1x1 erz d3x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 14 ζ d5x0 h.q.hi re h.q.hv.1 h.q.hc h.bi d0x0 d4x0 h.q.hr ut h.cz h.q.hL z0x1 d1x1 erz d3x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 15 ζ d5x0 d4x0 h.q.hi h.q.hv.1 h.q.hr h.q.hc h.bi d0x0 d2x2 ut h.cz h.q.hL z0x1 d1x1 erz d3x1 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 16 ζ d3x1 ezr ez erz h.q.hc h.bi h.q.hi h.pay.pole.1 h.q.he.2 re d2x3 h.q.hL z0x1 d1x1 h.limit d3x2 z0x0
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 17 ζ d2x3 d0x0 h.q.hi re erz h.q.hc h.bi d2x2 h.q.hv.1 ut h.cz h.q.hL z0x1 d1x1 d3x1 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 18 ζ d3x1 d0x0 h.q.hi re erz h.q.hc h.bi d2x2 h.q.hv.1 ut d2x3 h.q.hL z0x1 d1x1 d3x2 z0x0
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact False.elim (WidePrice73.f8 fg73k4 0 h.so hz.hw h.q.he.1 d3x0 h.q.hv.2 h.b0 az h.q.hv.1 z0x0)
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d0x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d0x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 1 d4x0 d2x1)
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 19 ζ h.limit h.q.hi h.q.hr h.q.hv.1 h.q.hc h.bi d4x0 erz d0x0 ut h.cz h.q.hL z0x1 d1x1 h.q.he.1 d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 20 ζ d5x1 h.q.hi h.q.hr h.q.hv.1 h.q.hc h.bi d4x0 erz d0x0 ut h.limit h.q.hL z0x1 d1x1 h.q.he.1 d5x2 z0x0
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 21 ζ h.limit d4x1 erz h.q.he.1 h.q.hc h.bi ut ezr h.q.hi h.q.hv.1 h.cz h.q.hL z0x1 d1x1 h.q.hr d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 22 ζ d5x1 d4x1 erz h.q.he.1 h.q.hc h.bi ut ezr h.q.hi h.q.hv.1 h.limit h.q.hL z0x1 d1x1 h.q.hr d5x2 z0x0
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 23 ζ d2x3 d4x0 h.q.hv.1 hz.hw h.q.hr h.q.hc h.bi erz h.q.hi d0x0 ut h.cz h.q.hL z0x1 d1x1 d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 24 ζ d5x1 d4x0 h.q.hv.1 hz.hw h.q.hr h.q.hc h.bi erz h.q.hi d0x0 ut d2x3 h.q.hL z0x1 d1x1 d5x2 z0x0
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 25 ζ d4x0 re h.q.hi h.q.hr h.q.hc h.bi erz h.limit d0x0 ut h.cz h.q.hL z0x1 d1x1 h.q.hv.1 d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 26 ζ d5x1 re h.q.hi h.q.hr h.q.hc h.bi erz h.limit d0x0 ut d4x0 h.q.hL z0x1 d1x1 h.q.hv.1 d5x2 z0x0
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 27 ζ d4x0 hz.hw h.q.hi h.q.hr h.q.hc h.bi erz h.limit d0x0 ut h.cz h.q.hL z0x1 d1x1 h.q.hv.1 d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 28 ζ d5x1 hz.hw h.q.hi h.q.hr h.q.hc h.bi erz h.limit d0x0 ut d4x0 h.q.hL z0x1 d1x1 h.q.hv.1 d5x2 z0x0
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact False.elim (WidePrice73.f8 fg73k4 0 h.so hz.hw h.q.he.1 d3x0 h.q.hv.2 h.b0 az h.q.hv.1 z0x0)
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d0x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d0x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 1 d4x0 d2x1)
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 19 ζ h.limit h.q.hi h.q.hr h.q.hv.1 h.q.hc h.bi d4x0 erz d0x0 ut h.cz h.q.hL z0x1 d1x1 h.q.he.1 d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 20 ζ d5x1 h.q.hi h.q.hr h.q.hv.1 h.q.hc h.bi d4x0 erz d0x0 ut h.limit h.q.hL z0x1 d1x1 h.q.he.1 d5x2 z0x0
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 29 ζ h.limit d4x1 ut h.q.he.1 h.q.hc h.bi ezr erz h.q.hi h.q.hr h.q.hv.1 h.cz h.q.hL z0x1 d1x1 d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 30 ζ d5x1 d4x1 ut h.q.he.1 h.q.hc h.bi ezr erz h.q.hi h.q.hr h.q.hv.1 h.limit h.q.hL z0x1 d1x1 d5x2 z0x0
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k7 31 ζ d2x3 d4x0 h.q.hv.1 hz.hw h.q.hr h.q.hc h.bi erz h.q.hi d0x0 ut h.cz h.q.hL z0x1 d1x1 d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 0 ζ d5x1 d4x0 h.q.hv.1 hz.hw h.q.hr h.q.hc h.bi erz h.q.hi d0x0 ut d2x3 h.q.hL z0x1 d1x1 d5x2 z0x0
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 1 ζ d4x0 h.q.hi h.q.hv.1 re h.q.hr h.q.hc h.bi erz h.limit d0x0 ut h.cz h.q.hL z0x1 d1x1 d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 2 ζ d5x1 h.q.hi h.q.hv.1 re h.q.hr h.q.hc h.bi erz h.limit d0x0 ut d4x0 h.q.hL z0x1 d1x1 d5x2 z0x0
       ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
        try simp only[JSpec72,eSpec] at jetCostZ
        rcases jetCostZ with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 3 ζ d4x0 h.q.hi hz.hw h.q.hr h.q.hc h.bi erz h.limit d0x0 ut h.cz h.q.hL z0x1 d1x1 h.q.hv.1 d5x1 z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 4 ζ d5x1 h.q.hi hz.hw h.q.hr h.q.hc h.bi erz h.limit d0x0 ut d4x0 h.q.hL z0x1 d1x1 h.q.hv.1 d5x2 z0x0
    ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k6 4 ζ d1x1 hz.hw ez h.q.hc h.bi erz h.q.hv.1 h.q.hr d0x0 ut rb h.q.hL z0x1 d1x2 d2x1 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k6 5 ζ d1x1 hz.hw ez h.q.hc h.bi erz h.q.hv.1 h.q.hr d0x0 ut rb h.q.hL z0x1 d1x2 d2x2 z0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 0 ζ h.pay.floor hz.hw h.q.hr ur h.oddLimit h.q.hc h.bi erz d1x1 h.q.hv.1 av h.cz h.q.hL z0x1 d2x1 yn d3x1 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 1 ζ d3x1 hz.hw h.q.hr ur h.oddLimit h.q.hc h.bi erz d1x1 h.q.hv.1 av h.pay.floor h.q.hL z0x1 d2x1 yn d3x2 z0x0
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 2 ζ d2x1 hz.hw h.q.hr ur h.oddLimit h.q.hc h.bi erz d1x1 h.q.hv.1 av h.pay.floor h.q.hL z0x1 d2x2 yn d3x1 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 3 ζ d2x1 hz.hw h.q.hr ur h.oddLimit h.q.hc h.bi erz d1x1 h.q.hv.1 av h.pay.floor h.q.hL z0x1 d2x2 yn d3x2 z0x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k4 1 h.so hz.hw h.q.he.1 az d0x0 h.b0 h.q.hv.1 h.q.hv.2 z0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 4 ζ h.pay.floor hz.hw h.q.hr ur h.oddLimit h.q.hc h.bi erz d1x1 h.q.hv.1 av h.cz h.q.hL z0x1 d2x1 yn d3x1 z0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x0)
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 5 ζ d0x0 hz.hw yn ur av h.q.hc h.bi d2x1 erz h.oddLimit h.q.hr h.cz h.q.hL z0x1 d3x1 h.q.hv.1 d4x1 z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 5 ζ d0x0 h.limit ez ezr h.pay.pole.1 h.q.hc h.bi d1x1 un re h.cz h.q.hL z0x1 d2x1 h.q.hi d3x1 z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 6 ζ d1x3 erz h.q.hv.1 h.q.hr h.q.hc h.bi hz.hw h.q.hi d1x0 ut h.cz h.q.hL z0x1 d2x1 h.limit d3x1 z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 7 ζ d1x3 ezr h.q.hv.1 erz h.q.hc h.bi h.q.hi h.q.he.2 h.pay.pole.1 un h.cz h.q.hL z0x1 d2x1 h.limit d3x1 z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 8 ζ d1x3 d1x0 h.q.hi re erz h.q.hc h.bi d1x2 h.q.hv.1 ut h.cz h.q.hL z0x1 d2x1 d3x1 z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 9 ζ d1x3 d0x0 ez h.q.hi h.q.hc h.bi ezr h.q.he.2 h.pay.pole.1 un h.cz h.q.hL z0x1 d2x1 h.limit d3x1 z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 10 ζ d1x3 erz ez h.q.hi h.q.hc h.bi ezr h.q.he.2 h.pay.pole.1 un h.cz h.q.hL z0x1 d2x1 h.limit d3x1 z0x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k4 2 h.so hz.hw h.q.he.1 az d0x0 h.b0 h.q.hv.1 h.q.hv.2 z0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 6 ζ h.pay.floor hz.hw h.q.hr ur h.oddLimit h.q.hc h.bi erz d1x1 h.q.hv.1 av h.cz h.q.hL z0x1 d2x1 yn d3x1 z0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x0)
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 7 ζ d0x0 hz.hw h.oddLimit ur h.q.hv.1 h.q.hc h.bi d2x1 erz h.q.hr av h.cz h.q.hL z0x1 d3x1 yn d4x1 z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 11 ζ d0x0 h.limit ez ezr h.pay.pole.1 h.q.hc h.bi d1x1 un re h.cz h.q.hL z0x1 d2x1 h.q.hi d3x1 z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 12 ζ d1x3 erz h.q.hv.1 h.q.hr h.q.hc h.bi hz.hw h.q.hi d1x0 ut h.cz h.q.hL z0x1 d2x1 h.limit d3x1 z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 13 ζ d1x3 ezr h.q.hv.1 erz h.q.hc h.bi h.q.hi h.q.he.2 h.pay.pole.1 un h.cz h.q.hL z0x1 d2x1 h.limit d3x1 z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 14 ζ d1x3 d1x0 h.q.hi re erz h.q.hc h.bi d1x2 h.q.hv.1 ut h.cz h.q.hL z0x1 d2x1 d3x1 z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 15 ζ d1x3 d0x0 ez h.q.hi h.q.hc h.bi ezr h.q.he.2 h.pay.pole.1 un h.cz h.q.hL z0x1 d2x1 h.limit d3x1 z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 16 ζ d1x3 erz ez h.q.hi h.q.hc h.bi ezr h.q.he.2 h.pay.pole.1 un h.cz h.q.hL z0x1 d2x1 h.limit d3x1 z0x0
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k6 6 ζ ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.cz h.q.hL z0x1 d0x2 kz d1x2 z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k6 7 ζ d1x1 ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.q.hL z0x1 d0x2 kz d1x2 z0x0
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d0x0 d1x0)
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k6 8 ζ d0x1 ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.q.hL z0x1 d0x2 kz d1x2 z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k6 9 ζ d0x1 ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.q.hL z0x1 d0x2 kz d1x2 z0x0
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d0x0 d1x0)
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 d0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k6 10 ζ ez kwz h.q.hc h.bi h.q.hi uk h.pay.pos uv ut h.cz h.q.hL z0x1 d0x1 kz d1x1 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 17 ζ h.q.hi d0x0 ie uk h.q.hc h.bi h.pay.pos h.q.hK ut h.cz h.q.hL z0x1 d1x1 h.q.he.2 jetCost hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 18 ζ h.so d1x0 ie h.q.hi h.q.hc h.b0 d0x0 h.pay.pos uv ut h.cz h.q.hL z0x1 d1x2 h.q.he.1 jetCost hg
    ·exact False.elim (WidePrice73.f3 fg73k2 3 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 4 z0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 8 ζ z0x0 d0x0 h.q.he.1 h.so h.q.ha h.q.hc h.b0 h.q.hi av h.pay.pos h.pay.pole.1 h.q.hv.1 h.cz h.q.hL z0x1 d1x1 jetCost hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 9 ζ h.so z0x0 h.q.hv.1 h.q.he.1 h.q.hi h.q.hc h.b0 av d0x0 h.pay.pos h.pay.pole.1 un h.cz h.q.hL z0x1 d1x2 jetCost hg
    ·exact False.elim (WidePrice73.f3 fg73k2 3 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 4 z0x0 d1x0)
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 5 z0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 19 ζ h.so z0x0 h.q.hi h.q.hc h.b0 ie d0x0 h.pay.pos uv ut h.cz h.q.hL z0x1 d1x2 h.q.he.1 jetCost hg
    ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 7 z0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 5 z0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 10 ζ h.so z0x0 h.q.hv.1 h.q.he.1 h.q.hi h.q.hc h.b0 av d0x0 h.pay.pos h.pay.pole.1 un h.cz h.q.hL z0x1 d1x2 jetCost hg
    ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 7 z0x0 d1x0)
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 8 d0x0 z0x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 9 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 8 d1x1 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 20 ζ h.pay.pos h.so ie her gr h.b0 h.q.he.1 h.q.hi uv ut h.cz d0x1 z0x2 d1x2 h.q.hc jetCost z0x0
    ·exact False.elim (WidePrice73.f3 fg73k2 10 d0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 4 d1x0 d0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 11 d1x1 d0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 10 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 11 ζ hw h.pay.floor ie h.q.he.2 her gr h.bi av cm h.q.hi uv ut h.cz h.q.hL z0x2 d1x1 jetCost d0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 12 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 13 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 14 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 12 ζ hw h.pay.floor ie av h.q.he.2 her gr h.bi ut cm uv h.q.hi h.cz h.q.hL z0x2 d0x1 jetCost z0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 15 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 16 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 17 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 13 ζ hw h.pay.floor ie av h.q.he.2 her gr h.bi uv cm h.q.hi ut h.cz h.q.hL z0x1 d0x1 jetCost z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1⟩:=mixCell
     obtain ⟨d4x0,d4x1⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k11 0 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 h.q.hv.1 h.q.hi h.pay.pos av ut h.cz wax0 wax1 d3x1 lmu d4x1 hg
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      obtain ⟨d5x0,d5x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 14 ζ h.so hk h.q.hi d0x0 h.q.hc h.b0 ie h.pay.pos uv ut h.cz wax0 wax1 d4x1 lmu h.q.he.1 d5x1 hg
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      obtain ⟨d5x0,d5x1⟩:=jetCell
      exact False.elim (WidePrice73.f2 fg73k1 0 d5x0 d1x1 hg)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k11 1 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 h.q.hv.1 h.q.hi h.pay.pos av ut h.cz wax3 wax0 hg d3x3 d2x0 d4x3 wax1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 15 ζ h.so hk h.q.hi h.q.hc h.b0 ie h.pay.pos uv ut h.cz wax3 wax0 hg d4x3 d3x0 h.q.he.1 d5x3 wax1
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exact False.elim (WidePrice73.f2 fg73k1 1 d1x1 d5x0 hg)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k11 2 ζ hk h.q.he.1 h.so h.q.ha wax0 h.q.hc h.b0 h.q.hv.1 h.q.hi h.pay.pos av ut h.cz hg d0x0 d3x3 lmu d4x3 wax3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 16 ζ h.so hk h.q.hi wax0 h.q.hc h.b0 ie h.pay.pos uv ut h.cz hg d0x0 d4x3 lmu h.q.he.1 d5x3 wax3
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exact False.elim (WidePrice73.f2 fg73k1 2 d1x1 hg d5x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k11 3 ζ hk re h.so ie d0x0 g0x0 h.b0 uk h.q.hi h.pay.pos av ut h.cz d4x2 cm d3x2 lmu h.q.hr wax2
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 21 ζ h.so hk h.q.hi g0x0 h.b0 h.q.he.1 h.q.hs h.pay.pos ur ut h.cz d4x2 cm d3x2 wax0 rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k13 0 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hi h.b0 h.q.hv.1 cm h.pay.pos av ut h.cz y2 y hL lmu3 d2x0 y3 d1x0 g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k13 1 ζ cm hk d2x0 h.q.he.1 d0x0 h.so h.b0 h.pay.pole.1 h.q.hv.1 h.q.hi h.q.ha h.cz y h.pay.pos h.q.hr lmu3 y2 av y3 d1x0 g0x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k13 2 ζ cm hk d1x0 h.q.he.1 d0x0 h.so h.b0 h.pay.pole.1 un h.q.hi h.q.ha h.cz y2 h.pay.pos lmu3 h.q.hr y av y3 d2x0 g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k13 3 ζ cm hk d1x0 re d0x0 h.so h.b0 uk ut h.q.hi ie h.cz y2 h.pay.pos h.q.hr y d2x0 av y3 lmu3 g0x0
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k13 4 ζ cm hk d0x0 h.q.he.1 d2x0 h.so h.b0 h.q.hi h.q.hv.1 h.pay.pole.1 h.q.ha h.cz h.pay.pos lmu2 y y2 d3x0 av y3 lmu3 g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k13 5 ζ cm hk d0x0 h.q.he.1 d2x0 h.so h.b0 h.pay.pole.1 h.q.hv.1 h.q.hi h.q.ha h.cz y h.pay.pos d1x0 lmu2 y2 av y3 d3x0 g0x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k13 6 ζ cm hk d0x0 h.q.he.1 d3x0 h.so h.b0 h.pay.pole.1 un h.q.hi h.q.ha h.cz y2 h.pay.pos lmu d1x0 y av y3 d2x0 g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k12 0 ζ h.so hk h.q.hi d0x0 ie h.b0 cm h.pay.pos uv ut h.cz y2 d1x0 y lmu3 d3x0 h.q.he.1 y3 d2x0 g0x0
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k13 7 ζ d1x0 h.q.he.1 lmu2 h.q.ha d2x0 h.q.hi h.b0 h.q.hv.1 cm h.pay.pos av ut h.cz h.so y y2 d3x0 y3 hk g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k13 8 ζ cm h.q.hr d3x0 h.q.he.1 d2x0 h.so h.b0 h.pay.pole.1 lmu2 h.q.hi h.q.ha h.cz h.q.hv.1 h.pay.pos y y2 av y3 hk g0x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k13 9 ζ cm h.q.hr d2x0 h.q.he.1 d3x0 h.so h.b0 h.pay.pole.1 lmu h.q.hi h.q.ha h.cz un h.pay.pos y y2 av y3 hk g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k12 1 ζ h.so d1x0 h.q.hi h.q.hv.1 h.b0 h.q.he.1 cm h.pay.pos ut h.cz hk y2 rv y d3x0 ur y3 d2x0 g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (WidePrice73.f8 fg73k4 3 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k4 4 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 17 ζ hw h.q.hv.1 ut av ie h.so h.q.hc h.b0 h.q.ha hg high.eq h.pay.pos h.cz wax1 wax2 d0x2 d1x2 wax0
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (57) with d1x0|d1x0
    ·rcases step53 k (69) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f8 fg73k4 5 d2x0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 hg wax0)
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f9 fg73k5 0 d3x0 high.eq la h.q.hv.1 h.q.ha h.b0 h.q.he.2 hg d1x0 wax0)
      ·obtain ⟨d4x0,d4x1⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 18 ζ ie high.eq la h.q.ha d3x0 h.q.hc d2x0 h.q.hv.2 hg h.pay.pos av ut h.cz h.q.hL wax1 d0x1 d4x1 wax0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f2 fg73k1 3 d3x0 d2x0 d5x0)
        ·rcases step53 k (70) with d6x0|d6x0
         ·obtain ⟨d7x0,d7x1⟩:=jetCell
          exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 22 ζ d2x0 d5x0 d6x0 d1x0 g0x0 cm h.so h.q.hv.1 h.pay.pos h.b0 h.cz h.q.hL wax1 d0x1 ie d7x1 wax0
         ·obtain ⟨d7x0,d7x1⟩:=jetCell
          exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 23 ζ d1x0 d4x0 h.bi h.q.hi g0x0 h.q.he.1 cm d6x0 h.pay.pos d2x0 h.cz h.q.hL wax1 d0x1 d5x0 d7x1 wax0
       ·exact False.elim (WidePrice73.f1 fg73k0 1 d4x4 d3x0)
      ·obtain ⟨d4x0,d4x1⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 19 ζ d1x0 high.eq h.q.hi d3x0 g0x0 h.bi wax0 h.pay.pos ie h.q.he.1 ut h.cz h.q.hL wax1 d0x1 d2x0 d4x1 cm
      ·obtain ⟨d4x0,d4x1⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 20 ζ wax0 d3x1 h.so ie h.q.hc h.b0 high.eq hg h.pay.pos h.q.hi ut h.cz h.q.hL wax1 d0x1 h.q.he.1 d4x1 d2x0
      ·exact False.elim (WidePrice73.f9 fg73k5 1 h.q.hv.2 high.eq h.so h.q.he.2 hw h.b0 d3x2 hg h.q.hv.1 wax0)
     ·obtain ⟨d3x0,d3x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 21 ζ hg h.so high.eq d2x2 uv h.q.hc h.b0 wax0 h.q.he.1 h.q.hi d2x1 h.q.hv.1 h.cz h.q.hL wax1 d0x1 h.pay.pos d3x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 22 ζ h.b0 high.eq h.so h.q.he.1 h.q.hi h.q.hc h.q.hv.1 h.pay.pos hg av h.pay.pole.1 un h.cz wax1 wax3 d0x3 d1x3 wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases step53 r (89) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 23 ζ h.q.hv.1 h.so d2x0 h.q.ha high.eq h.q.hc h.b0 h.pay.pos hg ie av ut h.cz h.q.hL wax2 d0x2 d1x2 wax0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases step53 k (83) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 24 ζ ie h.pay.pos h.q.hv.1 d5x0 g0x0 h.b0 cm d2x0 h.so d4x0 ut h.cz h.q.hL wax2 d0x2 d1x2 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 25 ζ h.q.he.1 h.q.hi d2x0 d4x0 g0x0 h.bi d3x0 cm h.pay.pos d5x0 ut h.cz h.q.hL wax2 d0x2 d1x2 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 24 ζ h.q.hi high.eq h.so d4x2 h.b0 h.q.hc d3x0 hg h.pay.pos d4x1 um h.cz h.q.hL wax2 d0x2 h.q.he.1 d1x2 wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 25 ζ ie high.eq h.q.hi h.so d3x1 h.pay.pos h.q.hc av h.b0 hg d3x0 ut h.cz h.q.hL wax2 d0x2 d1x2 wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 26 ζ h.q.hv.1 h.q.ha h.q.he.2 high.w2 lm h.q.hc h.bi h.pay.floor d1x1 h.q.hv.2 d4x0 av h.cz wax1 wax2 d2x2 d3x2 wax0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases splitGap53 h.modT (by decide) (42) with d7x0|d7x0
         ·rcases step53 k (106) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 27 ζ h.q.hv.1 cm high.eq d8x0 ie d4x0 g0x0 h.bi lm d1x1 d7x0 d6x0 h.cz wax1 wax2 d2x2 d3x2 wax0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 28 ζ d7x0 h.q.hi h.q.he.1 wax0 cm high.eq g0x0 h.bi d5x0 d1x1 d8x0 d6x0 h.cz wax1 wax2 d2x2 d4x0 d3x2
         ·rcases step53 k (106) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 29 ζ h.q.hv.1 d4x0 d8x0 cm lm g0x0 h.bi ie d1x1 d6x0 h.pay.floor h.cz wax1 wax2 d2x2 high.eq d3x2 wax0
          ·rcases step53 T (174) with d9x0|d9x0
           ·rcases splitGap53 h.modT (by decide) (43) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 30 ζ d8x0 d10x0 cm h.q.he.1 d4x0 d5x0 g0x0 h.bi high.eq d1x1 d6x0 h.cz wax1 wax2 d2x2 h.q.hi d3x2 wax0
            ·exact False.elim (WidePrice73.f2 fg73k1 4 d9x0 d10x0 un)
           ·rcases splitGap53 h.modT (by decide) (43) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f2 fg73k1 5 d6x0 d10x0 d9x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k9 31 ζ d8x0 d6x0 cm d4x0 h.q.he.1 h.q.hi g0x0 h.bi d5x0 h.pay.floor d10x0 h.cz wax1 wax2 d2x2 high.eq d3x2 wax0
        ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
         ·rcases step53 T (180) with d8x0|d8x0
          ·rcases splitGap53 h.modT (by decide) (44) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 0 ζ high.eq cm d6x2 ie d7x0 g0x0 h.bi d9x0 d1x1 lm um h.cz wax1 wax2 d2x2 d5x0 d3x2 wax0
           ·exact False.elim (WidePrice73.f2 fg73k1 6 d9x0 d6x0 d8x0)
          ·rcases step53 r (86) with d9x0|d9x0
           ·exact False.elim (WidePrice73.f6 fg73k3 0 h.q.hv.1 ie lm d6x2 hg d4x0 d9x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 1 ζ d9x0 high.eq cm d7x0 d8x0 lm g0x0 h.bi h.q.hi d5x0 h.pay.floor h.cz wax1 wax2 d2x2 uv d3x2 wax0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 2 ζ h.pay.floor cm high.eq high.w5 h.q.hi g0x0 h.bi ie d1x1 h.q.he.1 um h.cz wax1 wax2 d2x2 d7x0 d3x2 wax0
       ·exact False.elim (WidePrice73.f1 fg73k0 1 d5x4 d0x0)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
     ·rcases step53 p (373) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f9 fg73k5 2 d0x3 h.q.hv.1 h.q.hv.2 d0x1 d3x0 high.eq g0x0 h.q.he.2 d2x0 wax0)
      ·obtain ⟨d4x0,d4x1,d4x2,_⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 3 ζ av d0x2 d2x0 h.q.ha high.eq h.q.hc h.bi hg d3x0 h.q.hv.2 h.pay.pole.1 h.q.hv.1 h.cz wax1 wax2 d1x2 d4x2 wax0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (399) with d4x0|d4x0
       ·obtain ⟨d5x0,d5x1,d5x2,_⟩:=jetCell
        exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 4 ζ d0x3 high.eq d3x0 d4x0 ie g0x0 h.bi d0x1 cm d0x0 ut h.cz wax1 wax2 d1x2 d2x0 d5x2 wax0
       ·obtain ⟨d5x0,d5x1,d5x2,_⟩:=jetCell
        exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 5 ζ high.eq h.q.he.1 d3x0 d2x0 g0x0 h.bi cm d4x0 h.q.hi d0x0 ut h.cz wax1 wax2 d1x2 d0x1 d5x2 wax0
      ·obtain ⟨d4x0,d4x1,d4x2,_⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 6 ζ d0x3 high.eq high.w2 d3x0 h.q.hi g0x0 h.bi ie cm uv ut h.cz wax1 wax2 d1x2 d3x1 d4x2 wax0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f6 fg73k3 1 hg lm d2x0 h.q.he.2 d0x1 h.q.ha d3x0)
      ·obtain ⟨d4x0,d4x1,d4x2,_⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 7 ζ d0x3 high.eq d3x0 h.q.hi g0x0 h.bi cm d0x1 d2x0 d0x0 ut h.cz wax1 wax2 d1x2 lm d4x2 wax0
     ·exact False.elim (WidePrice73.f6 fg73k3 2 h.q.hi d0x2 high.w2 h.q.he.2 d2x0 d2x1)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 8 ζ d0x3 h.q.hv.1 cm high.eq lm d0x1 g0x0 h.bi h.q.he.1 d0x0 ut h.cz wax1 wax2 d1x2 ie d2x2 wax0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 9 ζ d0x3 h.q.he.1 h.q.hv.1 d0x1 high.eq g0x0 h.bi cm lm d0x0 ut h.cz wax1 wax2 d1x2 ie d2x2 wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 10 ζ h.pay.floor cm high.eq ie h.q.hi g0x0 h.bi lm d1x1 high.w2 h.q.he.1 av h.cz h.q.hL y7 d2x1 d3x1 wax0
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 11 ζ d0x3 high.eq h.q.hi h.q.hv.1 lm h.q.he.1 g0x0 h.bi cm d0x0 ut h.cz h.q.hL y7 d1x1 high.w2 d2x1 wax0
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 12 ζ d0x3 h.q.hi cm high.w5 high.w2 g0x0 h.bi ie d0x0 lm ut h.cz h.q.hL y7 d1x1 high.eq d2x1 wax0
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 13 ζ d0x3 h.q.hv.1 h.q.he.1 high.eq lm g0x0 h.bi d0x1 cm d0x0 ut h.cz h.q.hL y7 d1x1 ie d2x1 wax0
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 14 ζ d0x3 h.q.hv.1 cm d0x1 h.q.he.1 g0x0 h.bi high.eq lm d0x0 ut h.cz h.q.hL y7 d1x1 ie d2x1 wax0
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 15 ζ h.pay.floor cm h.q.he.1 ie high.eq g0x0 h.bi h.q.hi d1x1 high.w2 lm av h.cz h.q.hL wax1 d2x1 d3x1 ge8
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 16 ζ d0x3 high.eq high.w2 h.q.hv.1 lm h.q.he.1 g0x0 h.bi cm h.q.hi d0x0 ut h.cz h.q.hL wax1 d1x1 d2x1 ge8
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 17 ζ d0x3 ie cm high.w5 h.q.hi g0x0 h.bi high.w2 d0x0 lm ut h.cz h.q.hL wax1 d1x1 high.eq d2x1 ge8
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 18 ζ d0x3 lm h.q.he.1 high.eq d0x1 g0x0 h.bi h.q.hv.1 cm d0x0 ut h.cz h.q.hL wax1 d1x1 ie d2x1 ge8
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 19 ζ d0x3 h.q.hv.1 cm d0x1 h.q.he.1 g0x0 h.bi high.eq lm d0x0 ut h.cz h.q.hL wax1 d1x1 ie d2x1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 20 ζ av high.eq la g0x1 h.q.hi d0x0 h.b0 h.q.he.1 h.so h.pay.pos h.pay.pole.1 h.q.hv.1 h.cz h.q.hL y y2 y3 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 21 ζ h.so h.q.hi av g0x1 high.eq h.q.he.1 h.b0 h.pay.pos g0x0 h.q.hv.1 h.pay.pole.1 un h.cz d0x1 y y2 y3 d0x0
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 22 ζ h.pay.floor g0x1 high.w2 ie high.eq g0x0 h.bi lm d2x1 h.q.hi h.q.he.1 av h.cz h.q.hL y y2 y3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 23 ζ d1x3 h.q.he.1 h.q.hi g0x1 lm high.eq h.q.hv.1 h.bi g0x0 d1x0 ut h.cz h.q.hL y y2 high.w2 y3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 24 ζ d1x3 g0x1 g0x0 high.w5 high.w2 h.q.hi h.bi ie d1x0 lm ut h.cz h.q.hL y y2 high.eq y3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 25 ζ d1x3 lm h.q.hv.1 high.eq d1x1 g0x0 h.bi g0x1 ie h.q.he.1 d1x0 ut h.cz h.q.hL y y2 y3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 26 ζ d1x3 g0x1 h.q.he.1 d1x1 ie high.eq g0x0 h.bi h.q.hv.1 lm d1x0 ut h.cz h.q.hL y y2 y3 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 27 ζ av g0x1 la d0x0 h.q.hi high.eq h.b0 h.q.he.1 h.so h.pay.pos h.pay.pole.1 h.q.hv.1 h.cz h.q.hL y y2 y3 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 28 ζ h.pay.pos g0x1 h.q.hi av h.q.he.1 high.eq high.w2 h.b0 h.q.hv.1 h.q.ha h.pay.pole.1 h.so h.cz d0x1 y y2 y3 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 29 ζ d0x0 g0x0 h.q.hi lm high.eq ie h.pay.floor h.bi h.q.he.1 cm high.w2 av ut h.cz h.q.hL y y2 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 30 ζ av high.eq h.q.he.1 h.q.hi g0x1 lm h.b0 ie h.so h.pay.pos h.pay.pole.1 un h.cz h.q.hL y y2 y3 g0x0
