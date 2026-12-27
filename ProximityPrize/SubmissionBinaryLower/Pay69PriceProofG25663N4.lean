import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def fg73r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fg73r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fg73r2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def fg73r3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def fg73r4:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fg73r5:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def fg73r6:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r7:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 1)
private noncomputable def fg73r8:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 128))
private noncomputable def fg73r9:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def fg73r10:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def fg73r11:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def fg73r12:FQ.R:=.le (.v 1) (.mul (2) (.k 256))
private noncomputable def fg73r13:FQ.R:=.le (.v 1) (.mul (3) (.k 256))
private noncomputable def fg73r14:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def fg73r15:FQ.R:=.le (.add (.k 255) (.k 1)) (.v 1)
private noncomputable def fg73r16:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 127))
private noncomputable def fg73r17:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r18:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r19:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r20:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def fg73r21:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 256))
private noncomputable def fg73r22:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r23:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def fg73r24:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r25:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def fg73r26:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def fg73r27:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def fg73r28:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fg73r29:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fg73r30:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def fg73r31:FQ.R:=.le (.v 2) (.v 3)
private noncomputable def fg73r32:FQ.R:=.le (.add (.mul (2) (.v 1)) (.v 4)) (.add (.v 2) (.v 3))
private noncomputable def fg73r33:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fg73r34:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 128))
private noncomputable def fg73r35:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mul (2) (.k 256))
private noncomputable def fg73r36:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 4)) (.add (.v 3) (.v 2))
private noncomputable def fg73r37:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r38:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r39:FQ.R:=.le (.v 2) (.k 257)
private noncomputable def fg73r40:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def fg73r41:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (5) (.k 256))
private noncomputable def fg73r42:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r43:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 4)) (.v 1))
private noncomputable def fg73r44:FQ.R:=.le (.v 3) (.k 180)
private noncomputable def fg73r45:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r46:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def fg73r47:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def fg73r48:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 256))
private noncomputable def fg73r49:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 31))
private noncomputable def fg73r50:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r51:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r52:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r53:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (5) (.k 256))
private noncomputable def fg73r54:FQ.R:=.le (.v 5) (.k 179)
private noncomputable def fg73r55:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 4)
private noncomputable def fg73r56:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r57:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def fg73r58:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r59:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def fg73r60:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def fg73r61:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 84))
private noncomputable def fg73r62:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def fg73r63:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def fg73r64:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r65:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def fg73r66:FQ.R:=.le (.add (.v 6) (.k 1)) (.v 4)
private noncomputable def fg73r67:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 6)) (.v 4))) (.mul (2) (.k 256))
private noncomputable def fg73r68:FQ.R:=.le (.mul (2) (.add (.k 127) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def fg73r69:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r70:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def fg73r71:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def fg73r72:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def fg73r73:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def fg73r74:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 256))
private noncomputable def fg73r75:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def fg73r76:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r77:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def fg73r78:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def fg73r79:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def fg73r80:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def fg73r81:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def fg73r82:FQ.R:=.le (.v 7) (.k 255)
private noncomputable def fg73r83:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def fg73r84:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 6))
private noncomputable def fg73r85:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def fg73r86:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r87:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 7))
private noncomputable def fg73r88:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def fg73r89:FQ.R:=.le (.v 7) (.k 179)
private noncomputable def fg73r90:FQ.R:=.le (.v 7) (.k 178)
private noncomputable def fg73r91:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def fg73r92:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def fg73r93:FQ.R:=.eq (.v 1) (.k 256)
private noncomputable def fg73r94:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul (6) (.k 256))
private noncomputable def fg73r95:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 3)))
private noncomputable def fg73r96:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fg73r97:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def fg73r98:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (358362232) (.sub (.v 0) (.v 1))) (.mul (250819430) (.v 1))) (.mul (-349537901) (.v 2))) (.mul (114112800) (.v 3))) (.mul (172759064) (.sub (.v 4) (.v 5)))) (.mul (-286855864) (.v 6))) (.mul (-17355980) (.sub (.v 7) (.v 5)))) (.mul (37665050) (.v 8))) (.mul (5835646) (.v 9))) (.mul (14378479) (.v 10))) (.mul (23005404) (.v 11))) (.mul (11664559) (.v 12))) (.mul (11847343) (.v 13))) (.mul (1446332) (.v 14))) (.mul (3834217) (.v 15))) (.k 0)
private noncomputable def fg73r99:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r100:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r101:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r102:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r103:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r104:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r105:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r106:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r107:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r108:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r109:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r110:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r111:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r112:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r113:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r114:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def fg73r115:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def fg73r116:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def fg73r117:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r118:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r119:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def fg73r120:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def fg73r121:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def fg73r122:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r123:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r124:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r125:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def fg73r126:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r127:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r128:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def fg73r129:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fg73r130:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r131:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r132:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def fg73r133:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r134:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fg73r135:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r136:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r137:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fg73r138:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def fg73r139:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def fg73r140:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r141:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r142:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def fg73r143:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r144:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r145:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r146:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fg73r147:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def fg73r148:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r149:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def fg73r150:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def fg73r151:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r152:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def fg73r153:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r154:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def fg73r155:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fg73r156:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def fg73r157:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r158:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fg73r159:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r160:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r161:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r162:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r163:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r164:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r165:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r166:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fg73r167:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def fg73r168:FQ.R:=.le (.v 16) (.mul (2) (.v 4))
private noncomputable def fg73r169:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r170:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r171:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r172:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r173:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r174:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r175:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r176:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r177:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r178:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def fg73r179:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def fg73r180:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r181:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def fg73r182:FQ.R:=.le (.add (.sub (.v 16) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r183:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fg73r184:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fg73r185:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def fg73r186:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (358362232) (.sub (.v 0) (.v 1))) (.mul (250819430) (.v 1))) (.mul (-349537901) (.v 2))) (.mul (114112800) (.v 3))) (.mul (172759064) (.sub (.v 4) (.v 5)))) (.mul (-286855864) (.v 6))) (.mul (-17355980) (.sub (.v 7) (.v 5)))) (.mul (37665050) (.v 8))) (.mul (5000) (.v 6))) (.mul (5835646) (.v 9))) (.mul (14378479) (.v 10))) (.mul (-152724508) (.v 11))) (.mul (23005404) (.v 12))) (.mul (11664559) (.v 13))) (.mul (11847343) (.v 14))) (.mul (1446332) (.v 15))) (.mul (3834217) (.v 16))) (.k 0)
private noncomputable def fg73r187:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def fg73r188:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def fg73r189:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r190:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def fg73r191:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r192:FQ.R:=.le (.mul (-6) (.k 256)) (.v 16)
private noncomputable def fg73r193:FQ.R:=.le (.mul (-12) (.k 256)) (.v 15)
private noncomputable def fg73r194:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def fg73r195:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fg73r196:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def fg73r197:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def fg73r198:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def fg73r199:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def fg73r200:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r201:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 15)
private noncomputable def fg73r202:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fg73r203:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def fg73r204:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def fg73r205:FQ.R:=.le (.v 3) (.k 128)
private noncomputable def fg73r206:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 3)
private noncomputable def fg73r207:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fg73r208:FQ.R:=.le (.mul (2) (.add (.k 128) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r209:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r210:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def fg73r211:FQ.R:=.le (.mul (3) (.k 256)) (.v 14)
private noncomputable def fg73r212:FQ.R:=.le (.mul (9) (.k 256)) (.v 15)
private noncomputable def fg73r213:FQ.R:=.le (.mul (15) (.k 256)) (.v 16)
private noncomputable def fg73r214:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def fg73r215:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fg73r216:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r217:FQ.R:=.le (.mul (0) (.k 256)) (.v 15)
private noncomputable def fg73r218:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def fg73r219:FQ.R:=.le (.mul (-2) (.k 256)) (.v 16)
private noncomputable def fg73r220:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 4)
private noncomputable def fg73r221:FQ.R:=.le (.v 7) (.k 333)
private noncomputable def fg73r222:FQ.R:=.le (.add (.k 179) (.k 1)) (.v 4)
private noncomputable def fg73r223:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fg73r224:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 0))
private noncomputable def fg73r225:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def fg73r226:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def fg73r227:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fg73r228:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r229:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def fg73r230:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fg73r231:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def fg73r232:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def fg73r233:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fg73r234:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r235:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r236:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r237:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r238:FQ.R:=.le (.neg (.k 256)) (.v 14)
private noncomputable def fg73r239:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def fg73r240:FQ.R:=.le (.mul (-5) (.k 256)) (.v 15)
private noncomputable def fg73r241:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r242:FQ.R:=.le (.v 17) (.mul (2) (.k 256))
private noncomputable def fg73r243:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def fg73r244:FQ.R:=.le (.mul (2) (.k 256)) (.v 15)
private noncomputable def fg73r245:FQ.R:=.le (.mul (0) (.k 256)) (.v 16)
private noncomputable def fg73r246:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def fg73r247:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def fg73r248:FQ.R:=.le (.mul (3) (.k 256)) (.v 16)
private noncomputable def fg73r249:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r250:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def fg73r251:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r252:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def fg73r253:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 17)) (.v 4))
private noncomputable def fg73r254:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def fg73r255:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def fg73r256:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def fg73r257:FQ.R:=.le (.v 17) (.k 1)
private noncomputable def fg73r258:FQ.R:=.le (.k 2) (.v 17)
private noncomputable def fg73r259:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r260:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 4)
private noncomputable def fg73r261:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def fg73r262:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r263:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def fg73r264:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def fg73r265:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def fg73r266:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def fg73r267:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r268:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r269:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def fg73r270:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def fg73r271:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r272:FQ.R:=.le (.mul (-8) (.k 256)) (.v 15)
private noncomputable def fg73r273:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r274:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r275:FQ.R:=.le (.mul (-4) (.k 256)) (.v 16)
private noncomputable def fg73r276:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r277:FQ.R:=.le (.v 18) (.k 256)
private noncomputable def fg73r278:FQ.R:=.le (.v 18) (.mul (2) (.k 256))
private noncomputable def fg73r279:FQ.R:=.le (.v 18) (.mul (3) (.k 256))
private noncomputable def fg73r280:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def fg73r281:FQ.R:=.le (.sub (.v 18) (.k 256)) (.v 13)
private noncomputable def fg73r282:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 256))) (.v 14)
private noncomputable def fg73r283:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def fg73r284:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 256))) (.v 14)
private noncomputable def fg73r285:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def fg73r286:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 18))) (.v 15)
private noncomputable def fg73r287:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fg73r288:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r289:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def fg73r290:FQ.R:=.le (.mul (4) (.v 11)) (.v 17)
private noncomputable def fg73r291:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def fg73r292:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 17))) (.v 15)
private noncomputable def fg73r293:FQ.R:=.le (.mul (4) (.v 11)) (.v 18)
private noncomputable def fg73r294:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 19))) (.v 15)
private noncomputable def fg73r295:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r296:FQ.R:=.le (.sub (.v 19) (.k 256)) (.v 13)
private noncomputable def fg73r297:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def fg73r298:FQ.R:=.le (.sub (.v 19) (.mul (2) (.k 256))) (.v 14)
private noncomputable def fg73r299:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) (.v 19))) (.v 16)
private noncomputable def fg73r300:FQ.R:=.le (.mul (4) (.v 11)) (.v 19)
private noncomputable def fg73r301:FQ.R:=.le (.k 3) (.v 19)
private noncomputable def fg73r302:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 19)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r1,fg73r0],[1,1]⟩,⟨[fg73r2,fg73r3],[1,1]⟩]
private theorem fg73k0:FQ.allOk 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r1,fg73r4,fg73r5],[2,1,1]⟩,⟨[fg73r6,fg73r7,fg73r8],[1,1,1]⟩,⟨[fg73r9,fg73r10,fg73r11],[4,1,1]⟩,⟨[fg73r9,fg73r10,fg73r12],[4,1,1]⟩,⟨[fg73r9,fg73r10,fg73r13],[4,1,1]⟩,⟨[fg73r6,fg73r4,fg73r14],[1,1,1]⟩,⟨[fg73r6,fg73r15,fg73r16],[1,1,1]⟩]
private theorem fg73k1:FQ.allOk 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r17,fg73r18],[1,1]⟩,⟨[fg73r19,fg73r20],[1,1]⟩,⟨[fg73r21,fg73r22],[1,1]⟩,⟨[fg73r22,fg73r21],[1,1]⟩,⟨[fg73r6,fg73r23,fg73r24,fg73r25],[3,1,1,2]⟩]
private theorem fg73k2:FQ.allOk 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r6,fg73r26,fg73r27,fg73r28,fg73r29],[3,2,1,1,2]⟩]
private theorem fg73k3:FQ.allOk 4 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r6,fg73r30,fg73r31,fg73r32,fg73r33,fg73r34],[2,2,1,1,1,2]⟩,⟨[fg73r9,fg73r35,fg73r36,fg73r37,fg73r38,fg73r39],[12,1,6,-6,2,10]⟩,⟨[fg73r9,fg73r40,fg73r41,fg73r42,fg73r43,fg73r44],[12,-6,1,-6,2,10]⟩]
private theorem fg73k4:FQ.allOk 5 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r45,fg73r46,fg73r47,fg73r48,fg73r49],[4,4,4,1,4]⟩,⟨[fg73r45,fg73r50,fg73r51,fg73r52,fg73r53,fg73r54,fg73r55],[14,6,2,2,1,4,6]⟩,⟨[fg73r6,fg73r56,fg73r57,fg73r58,fg73r59,fg73r60,fg73r61],[5,3,3,3,4,1,6]⟩,⟨[fg73r6,fg73r56,fg73r62,fg73r63,fg73r37,fg73r64],[2,1,1,1,-3,1]⟩]
private theorem fg73k5:FQ.allOk 6 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r45,fg73r50,fg73r51,fg73r52,fg73r65,fg73r66,fg73r67,fg73r68],[14,4,2,2,2,6,1,2]⟩]
private theorem fg73k6:FQ.allOk 7 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r45,fg73r56,fg73r57,fg73r58,fg73r69,fg73r70,fg73r71,fg73r72,fg73r73],[1,51,43,2,2,1,4,-1,1]⟩,⟨[fg73r45,fg73r56,fg73r57,fg73r58,fg73r69,fg73r70,fg73r71,fg73r74,fg73r73],[1,51,43,2,2,1,4,-1,1]⟩,⟨[fg73r45,fg73r56,fg73r57,fg73r58,fg73r69,fg73r70,fg73r71,fg73r75,fg73r73],[1,51,43,2,2,1,4,1,1]⟩,⟨[fg73r45,fg73r50,fg73r51,fg73r58,fg73r76,fg73r77,fg73r78,fg73r79,fg73r80],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r45,fg73r50,fg73r51,fg73r58,fg73r76,fg73r77,fg73r78,fg73r79,fg73r81],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r45,fg73r50,fg73r51,fg73r58,fg73r76,fg73r77,fg73r79,fg73r74,fg73r82],[14,6,6,2,2,12,-6,1,10]⟩,⟨[fg73r45,fg73r50,fg73r51,fg73r52,fg73r83,fg73r66,fg73r84,fg73r67,fg73r85],[14,6,2,2,2,5,-1,1,1]⟩,⟨[fg73r45,fg73r56,fg73r51,fg73r86,fg73r77,fg73r87,fg73r88,fg73r89,fg73r28],[8,6,2,2,12,-6,1,10,6]⟩,⟨[fg73r45,fg73r50,fg73r51,fg73r58,fg73r76,fg73r77,fg73r79,fg73r88,fg73r90],[14,6,6,2,2,12,-6,1,10]⟩,⟨[fg73r91,fg73r92,fg73r93,fg73r94,fg73r95,fg73r96,fg73r28,fg73r97],[12,36,24,-9,4,4,28,36]⟩]
private theorem fg73k7:FQ.allOk 8 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r98,fg73r99,fg73r45,fg73r100,fg73r101,fg73r102,fg73r103,fg73r104,fg73r105,fg73r106,fg73r107,fg73r108,fg73r109,fg73r110,fg73r111,fg73r112,fg73r113],[2,75330100,14511473,215069604,16000,46010808,11671292,28756958,86632341,224205827,86616341,262889560,-228193600,23329118,23694686,2892664,7668434]⟩,⟨[fg73r98,fg73r99,fg73r45,fg73r100,fg73r101,fg73r103,fg73r104,fg73r105,fg73r106,fg73r107,fg73r108,fg73r109,fg73r110,fg73r111,fg73r112,fg73r114,fg73r115],[2,75330100,14511473,215069604,16000,11671292,28756958,86632341,224205827,86616341,262889560,-228193600,23329118,23694686,2892664,46010808,7668434]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r45,fg73r117,fg73r100,fg73r102,fg73r103,fg73r118,fg73r119,fg73r120,fg73r121,fg73r122,fg73r123,fg73r124,fg73r125,fg73r96],[1,37665050,11664559,250803430,16000,107542802,23005404,5835646,1446332,-32863196,11847343,3834217,349537901,286855864,126646126,14378479,131452780]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r126,fg73r51,fg73r56,fg73r101,fg73r102,fg73r103,fg73r127,fg73r128,fg73r118,fg73r120,fg73r121,fg73r124,fg73r125,fg73r129],[1,37665050,11664559,214910300,296151391,35893130,143435932,23005404,5835646,71945564,38850770,1446332,11847343,3834217,126646126,14378479,298839016]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r45,fg73r117,fg73r100,fg73r102,fg73r103,fg73r104,fg73r118,fg73r119,fg73r120,fg73r121,fg73r122,fg73r123,fg73r124,fg73r96],[1,37665050,11664559,250803430,16000,107542802,23005404,5835646,14378479,1446332,-32863196,11847343,3834217,349537901,286855864,155403084,131452780]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r126,fg73r51,fg73r56,fg73r101,fg73r102,fg73r103,fg73r104,fg73r127,fg73r128,fg73r118,fg73r120,fg73r121,fg73r124,fg73r129],[1,37665050,11664559,214910300,296151391,35893130,143435932,23005404,5835646,14378479,71945564,38850770,1446332,11847343,3834217,155403084,298839016]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r126,fg73r45,fg73r100,fg73r102,fg73r103,fg73r130,fg73r131,fg73r118,fg73r119,fg73r120,fg73r121,fg73r122,fg73r123,fg73r132],[1,37665050,11664559,131452780,119350650,107542802,23005404,5835646,23934304,131468780,1446332,-1,11847343,3834217,349537901,155403084,14378479]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r45,fg73r100,fg73r102,fg73r103,fg73r104,fg73r128,fg73r118,fg73r120,fg73r121,fg73r42,fg73r133,fg73r124,fg73r134,fg73r135],[1,37665050,11664559,250819430,107542802,23005404,5835646,14378479,38850770,1446332,11847343,3834217,349537901,143435932,155403084,286855864,298839016]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r45,fg73r100,fg73r102,fg73r103,fg73r104,fg73r136,fg73r128,fg73r118,fg73r120,fg73r121,fg73r42,fg73r124,fg73r134,fg73r137],[1,37665050,11664559,119350650,107542802,23005404,5835646,14378479,131468780,38850770,1446332,11847343,3834217,-68802743,155403084,286855864,155403084]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r45,fg73r100,fg73r103,fg73r139,fg73r140,fg73r131,fg73r127,fg73r136,fg73r141,fg73r128,fg73r118,fg73r114,fg73r115],[3,112995150,34993677,35542029,752410290,322628406,17506938,43135437,53036729,326901649,860567592,67504691,466209252,116552310,4338996,69016212,11502651]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r45,fg73r100,fg73r102,fg73r103,fg73r139,fg73r140,fg73r131,fg73r127,fg73r136,fg73r141,fg73r118,fg73r142,fg73r143],[3,112995150,34993677,35542029,752410290,322628406,69016212,17506938,43135437,53036729,326901649,860567592,67504691,466209252,4338996,116552310,11502651]⟩]
private theorem fg73k8:FQ.allOk 16 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r146,fg73r107,fg73r108,fg73r147,fg73r148,fg73r149,fg73r150,fg73r151,fg73r121],[4,150660200,46658236,47389372,815577971,80595663,220985563,430171208,92021616,8964105,238913773,827653183,80856500,506786937,-275825800,5785328,14378479,15336868]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r51,fg73r144,fg73r145,fg73r100,fg73r146,fg73r107,fg73r108,fg73r147,fg73r148,fg73r149,fg73r150,fg73r151,fg73r114,fg73r115],[4,150660200,46658236,47389372,815577971,80595663,220985563,430171208,8964105,238913773,827653183,80856500,506786937,-275825800,5785328,14378479,92021616,15336868]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r107,fg73r108,fg73r147,fg73r148,fg73r149,fg73r150,fg73r152,fg73r151,fg73r121],[4,150660200,46658236,47389372,875338671,152308503,149272723,430171208,92021616,238913773,821677113,116712920,512763007,-287777940,5785328,2988035,14378479,15336868]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r51,fg73r144,fg73r145,fg73r100,fg73r107,fg73r108,fg73r147,fg73r148,fg73r149,fg73r150,fg73r152,fg73r151,fg73r114,fg73r115],[4,150660200,46658236,47389372,875338671,152308503,149272723,430171208,238913773,821677113,116712920,512763007,-287777940,5785328,2988035,14378479,92021616,15336868]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r126,fg73r45,fg73r100,fg73r102,fg73r153,fg73r104,fg73r105,fg73r127,fg73r107,fg73r149,fg73r150,fg73r152,fg73r154,fg73r121],[3,112995150,34993677,35542029,73915531,19066761,322628406,69016212,657010410,43135437,116070492,466333959,291139872,-330077335,4338996,5835646,744545100,11502651]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r126,fg73r45,fg73r100,fg73r153,fg73r104,fg73r105,fg73r127,fg73r107,fg73r149,fg73r150,fg73r152,fg73r154,fg73r114,fg73r115],[3,112995150,34993677,35542029,73915531,19066761,322628406,657010410,43135437,116070492,466333959,291139872,-330077335,4338996,5835646,744545100,69016212,11502651]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r51,fg73r145,fg73r100,fg73r102,fg73r139,fg73r127,fg73r108,fg73r149,fg73r150,fg73r155,fg73r156,fg73r157,fg73r121,fg73r158],[4,150660200,46658236,47389372,491990618,675663857,430171208,92021616,310806168,54565930,1034501066,-230825720,5785328,253292252,95825787,11671292,15336868,308364494]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r159,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r153,fg73r139,fg73r108,fg73r149,fg73r150,fg73r155,fg73r121,fg73r160],[1,37665050,11664559,11847343,165573446,295914565,90732606,38690164,107542802,23005404,29178230,77701542,306538160,-57706430,1446332,63323063,3834217,2917823]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r51,fg73r144,fg73r100,fg73r102,fg73r153,fg73r104,fg73r105,fg73r107,fg73r108,fg73r148,fg73r149,fg73r150,fg73r121,fg73r161],[1,37665050,11664559,11847343,139837053,90732606,107542802,23005404,29178230,14378479,38690164,97046624,102274550,87550690,-57706430,1446332,3834217,2917823]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r159,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r139,fg73r108,fg73r149,fg73r150,fg73r155,fg73r156,fg73r121,fg73r162],[1,37665050,11664559,11847343,78038756,179201645,90732606,53279279,107542802,23005404,77701542,219003470,-57706430,1446332,63323063,43767345,3834217,2917823]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r159,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r153,fg73r139,fg73r108,fg73r149,fg73r150,fg73r155,fg73r121,fg73r163],[6,225990300,69987354,71084058,1380856,725071110,544395636,582279744,645256812,138032424,116712920,466209252,1138951440,-346238580,8677992,379938378,23005302,2917823]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r159,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r153,fg73r139,fg73r108,fg73r149,fg73r150,fg73r155,fg73r121,fg73r164],[12,451980600,139974708,142168116,236187552,1916993900,1088791272,1164559488,1290513624,276064848,116712920,932418504,2511328720,-692477160,17355984,759876756,46010604,2917823]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r159,fg73r51,fg73r144,fg73r145,fg73r100,fg73r153,fg73r139,fg73r108,fg73r149,fg73r150,fg73r155,fg73r157,fg73r114,fg73r115],[1,37665050,11664559,11847343,34271411,295914565,90732606,38690164,107542802,29178230,77701542,306538160,-57706430,1446332,63323063,2917823,23005404,3834217]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r45,fg73r145,fg73r100,fg73r102,fg73r104,fg73r105,fg73r107,fg73r108,fg73r149,fg73r150,fg73r165,fg73r121,fg73r166,fg73r158],[2,75330100,23329118,23694686,110317088,457631667,215085604,46010808,28756958,95820354,203313261,146224640,-115412860,2892664,5835646,7668434,194995597,175069380]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r159,fg73r144,fg73r100,fg73r102,fg73r153,fg73r139,fg73r107,fg73r108,fg73r148,fg73r149,fg73r150,fg73r155,fg73r121,fg73r160],[2,75330100,23329118,23694686,35232327,181465212,215085604,46010808,58356460,78022756,77380328,239781427,373294893,-115412860,2892664,49265798,7668434,5835646]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r144,fg73r145,fg73r100,fg73r102,fg73r153,fg73r104,fg73r105,fg73r107,fg73r108,fg73r149,fg73r150,fg73r121,fg73r166,fg73r167],[2,75330100,23329118,23694686,64752292,139869053,215085604,46010808,175069380,28756958,31068062,170937115,146224640,-115412860,2892664,7668434,81480593,5835646]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r139,fg73r108,fg73r149,fg73r150,fg73r155,fg73r165,fg73r121,fg73r166,fg73r162],[2,75330100,23329118,23694686,183333910,123108752,252449708,215085604,46010808,155403084,379650480,-115412860,2892664,126646126,2917823,7668434,33580983,2917823]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r126,fg73r45,fg73r51,fg73r100,fg73r102,fg73r104,fg73r105,fg73r107,fg73r108,fg73r149,fg73r150,fg73r165,fg73r121,fg73r168],[1,37665050,11664559,11847343,43751345,55158544,107492907,107542802,23005404,14378479,155403084,155403084,73112320,-57706430,1446332,2917823,3834217,87534690]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r126,fg73r51,fg73r100,fg73r153,fg73r104,fg73r105,fg73r127,fg73r107,fg73r108,fg73r149,fg73r150,fg73r165,fg73r114,fg73r115],[1,37665050,11664559,11847343,11375199,139869053,107542802,87534690,14378479,155403084,32376146,155403084,73112320,-57706430,1446332,2917823,23005404,3834217]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r139,fg73r127,fg73r108,fg73r149,fg73r150,fg73r155,fg73r156,fg73r169,fg73r121],[1,37665050,11664559,11847343,179201645,37469327,53279279,107542802,23005404,77701542,53263279,219003470,-57706430,1446332,63323063,43767345,2917823,3834217]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r51,fg73r144,fg73r145,fg73r100,fg73r139,fg73r127,fg73r108,fg73r149,fg73r150,fg73r155,fg73r156,fg73r169,fg73r114,fg73r115],[1,37665050,11664559,11847343,179201645,37469327,53279279,107542802,77701542,53263279,219003470,-57706430,1446332,63323063,43767345,2917823,23005404,3834217]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r159,fg73r51,fg73r145,fg73r100,fg73r102,fg73r139,fg73r108,fg73r149,fg73r150,fg73r155,fg73r170,fg73r121,fg73r171,fg73r158],[10,376650500,116645590,118473430,386175455,359074250,2201553760,1075428020,230054040,777015420,2142065960,-577064300,14463320,633230630,7694297,38342170,21483933,830383090]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r159,fg73r51,fg73r145,fg73r100,fg73r102,fg73r153,fg73r139,fg73r127,fg73r108,fg73r149,fg73r150,fg73r155,fg73r121,fg73r160],[1,37665050,11664559,11847343,256306052,295914565,38690164,107542802,23005404,29178230,77701542,90732606,306538160,-57706430,1446332,63323063,3834217,2917823]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r145,fg73r100,fg73r102,fg73r172,fg73r139,fg73r107,fg73r108,fg73r149,fg73r150,fg73r155,fg73r170,fg73r121,fg73r173,fg73r158],[10,376650500,116645590,118473430,1728371895,1075428020,230054040,437879660,312034555,464980865,1282708640,-577064300,14463320,168249765,7694297,38342170,21483933,830383090]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r153,fg73r139,fg73r127,fg73r108,fg73r149,fg73r150,fg73r155,fg73r121,fg73r161],[1,37665050,11664559,11847343,120845185,81236672,97046624,107542802,23005404,29178230,77701542,9495934,189825240,-57706430,1446332,63323063,3834217,2917823]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r159,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r139,fg73r108,fg73r149,fg73r150,fg73r155,fg73r170,fg73r121,fg73r174],[11,414315550,128310149,130320773,376985521,1708614025,910523976,1067512864,1182970822,253059444,854716962,2321503480,-634770730,15909652,696553693,8753469,42176387,23342584]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r145,fg73r100,fg73r102,fg73r172,fg73r139,fg73r107,fg73r108,fg73r149,fg73r150,fg73r155,fg73r170,fg73r121,fg73r175,fg73r158],[250,9416262500,2916139750,2961835750,42242520390,26885700500,5751351000,9765375185,6082149235,13343236265,30349001360,-14426607500,361583000,2487529485,213841358,958554250,85935732,20544737920]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r145,fg73r100,fg73r102,fg73r172,fg73r139,fg73r107,fg73r108,fg73r149,fg73r150,fg73r155,fg73r170,fg73r121,fg73r176,fg73r158],[130,4896456500,1516392670,1540154590,22361414970,13980564260,2990702520,5370176585,4056449215,6044751245,16675212320,-7501835900,188023160,2187246945,121509794,498448210,21483933,10580140840]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r126,fg73r45,fg73r100,fg73r153,fg73r104,fg73r105,fg73r127,fg73r107,fg73r149,fg73r150,fg73r152,fg73r170,fg73r114,fg73r115],[3,112995150,34993677,35542029,61506446,242430291,322628406,582555900,43135437,116070492,466333959,291139872,-168759230,4338996,872012,7445451,69016212,11502651]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r159,fg73r51,fg73r145,fg73r100,fg73r102,fg73r139,fg73r108,fg73r149,fg73r150,fg73r155,fg73r177,fg73r121,fg73r171,fg73r158],[15,564975750,174968385,177710145,252255560,307782465,3610102520,1613142030,345081060,1165523130,3059213000,-865596450,21694980,949845945,15388594,57513255,28378751,1360989090]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r145,fg73r100,fg73r102,fg73r172,fg73r139,fg73r107,fg73r108,fg73r149,fg73r150,fg73r155,fg73r177,fg73r121,fg73r173,fg73r158],[30,1129951500,349936770,355420290,5454416080,3226284060,690162120,1505996405,936103665,1394942595,3848125920,-1731192900,43389960,504749295,30777188,115026510,56757502,2721978180]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r159,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r139,fg73r108,fg73r149,fg73r150,fg73r155,fg73r177,fg73r121,fg73r174],[10,376650500,116645590,118473430,386481455,1792016450,907326060,970466240,1075428020,230054040,777015420,2190034700,-577064300,14463320,633230630,8753469,38342170,20424761]⟩]
private theorem fg73k9:FQ.allOk 17 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r145,fg73r100,fg73r102,fg73r172,fg73r139,fg73r107,fg73r108,fg73r149,fg73r150,fg73r155,fg73r177,fg73r121,fg73r175,fg73r158],[190,7156359500,2216266210,2250995170,34071655990,20433132380,4371026760,8875806375,4793506505,9969786475,23236314120,-10964221700,274803080,2061595495,213841358,728501230,56757502,17239195140]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r145,fg73r100,fg73r102,fg73r172,fg73r139,fg73r107,fg73r108,fg73r149,fg73r150,fg73r155,fg73r177,fg73r121,fg73r176,fg73r158],[200,7533010000,2332911800,2369468600,36551965540,21508560400,4601080800,9850784360,6240691100,9299617300,25654172800,-11541286000,289266400,3364995300,243019588,766843400,28378751,18146521200]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r126,fg73r45,fg73r100,fg73r153,fg73r104,fg73r105,fg73r127,fg73r107,fg73r108,fg73r149,fg73r150,fg73r177,fg73r114,fg73r115],[1,37665050,11664559,11847343,34531332,35200327,107542802,204247610,14378479,38690164,125932933,97046624,14755860,-57706430,1446332,2917823,23005404,3834217]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r146,fg73r107,fg73r108,fg73r147,fg73r148,fg73r178,fg73r179,fg73r151,fg73r115],[4,150660200,46658236,47389372,815577971,80595663,220985563,430171208,92021616,8964105,238913773,827653183,80856500,506786937,-275825800,5785328,14378479,15336868]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r107,fg73r108,fg73r147,fg73r148,fg73r178,fg73r179,fg73r152,fg73r151,fg73r115],[4,150660200,46658236,47389372,875338671,152308503,149272723,430171208,92021616,238913773,821677113,116712920,512763007,-287777940,5785328,2988035,14378479,15336868]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r126,fg73r45,fg73r100,fg73r102,fg73r153,fg73r104,fg73r105,fg73r127,fg73r107,fg73r178,fg73r179,fg73r152,fg73r154,fg73r115],[3,112995150,34993677,35542029,73915531,19066761,322628406,69016212,657010410,43135437,116070492,466333959,291139872,-330077335,4338996,5835646,744545100,11502651]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r159,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r153,fg73r139,fg73r108,fg73r178,fg73r179,fg73r155,fg73r157,fg73r115],[1,37665050,11664559,11847343,34271411,295914565,90732606,38690164,107542802,23005404,29178230,77701542,306538160,-57706430,1446332,63323063,2917823,3834217]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r126,fg73r51,fg73r100,fg73r102,fg73r153,fg73r104,fg73r105,fg73r127,fg73r107,fg73r108,fg73r178,fg73r179,fg73r165,fg73r115],[1,37665050,11664559,11847343,11375199,139869053,107542802,23005404,87534690,14378479,155403084,32376146,155403084,73112320,-57706430,1446332,2917823,3834217]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r139,fg73r127,fg73r108,fg73r178,fg73r179,fg73r155,fg73r156,fg73r169,fg73r115],[1,37665050,11664559,11847343,179201645,37469327,53279279,107542802,23005404,77701542,53263279,219003470,-57706430,1446332,63323063,43767345,2917823,3834217]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r126,fg73r45,fg73r100,fg73r102,fg73r153,fg73r104,fg73r105,fg73r127,fg73r107,fg73r178,fg73r179,fg73r152,fg73r170,fg73r115],[3,112995150,34993677,35542029,61506446,242430291,322628406,69016212,582555900,43135437,116070492,466333959,291139872,-168759230,4338996,872012,7445451,11502651]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r126,fg73r45,fg73r100,fg73r102,fg73r153,fg73r104,fg73r105,fg73r127,fg73r107,fg73r108,fg73r178,fg73r179,fg73r177,fg73r115],[1,37665050,11664559,11847343,34531332,35200327,107542802,23005404,204247610,14378479,38690164,125932933,97046624,14755860,-57706430,1446332,2917823,3834217]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r146,fg73r107,fg73r108,fg73r147,fg73r148,fg73r180,fg73r181,fg73r151,fg73r115],[4,150660200,46658236,47389372,815577971,80595663,220985563,430171208,92021616,8964105,238913773,827653183,80856500,506786937,275825800,5785328,14378479,15336868]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r107,fg73r108,fg73r147,fg73r148,fg73r180,fg73r181,fg73r152,fg73r151,fg73r115],[4,150660200,46658236,47389372,875338671,152308503,149272723,430171208,92021616,238913773,821677113,116712920,512763007,287777940,5785328,2988035,14378479,15336868]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r126,fg73r45,fg73r100,fg73r102,fg73r153,fg73r104,fg73r105,fg73r127,fg73r107,fg73r180,fg73r181,fg73r152,fg73r154,fg73r115],[3,112995150,34993677,35542029,73915531,19066761,322628406,69016212,657010410,43135437,116070492,466333959,291139872,330077335,4338996,5835646,744545100,11502651]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r159,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r153,fg73r139,fg73r108,fg73r180,fg73r181,fg73r155,fg73r157,fg73r115],[1,37665050,11664559,11847343,34271411,295914565,90732606,38690164,107542802,23005404,29178230,77701542,306538160,57706430,1446332,63323063,2917823,3834217]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r126,fg73r51,fg73r100,fg73r102,fg73r153,fg73r104,fg73r105,fg73r127,fg73r107,fg73r108,fg73r180,fg73r181,fg73r165,fg73r115],[1,37665050,11664559,11847343,11375199,139869053,107542802,23005404,87534690,14378479,155403084,32376146,155403084,73112320,57706430,1446332,2917823,3834217]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r51,fg73r144,fg73r145,fg73r100,fg73r102,fg73r139,fg73r127,fg73r108,fg73r180,fg73r181,fg73r155,fg73r156,fg73r169,fg73r115],[1,37665050,11664559,11847343,179201645,37469327,53279279,107542802,23005404,77701542,53263279,219003470,57706430,1446332,63323063,43767345,2917823,3834217]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r126,fg73r45,fg73r100,fg73r102,fg73r153,fg73r104,fg73r105,fg73r127,fg73r107,fg73r180,fg73r181,fg73r152,fg73r170,fg73r115],[3,112995150,34993677,35542029,61506446,242430291,322628406,69016212,582555900,43135437,116070492,466333959,291139872,168759230,4338996,872012,7445451,11502651]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r138,fg73r126,fg73r45,fg73r100,fg73r102,fg73r153,fg73r104,fg73r105,fg73r127,fg73r107,fg73r108,fg73r180,fg73r181,fg73r177,fg73r115],[1,37665050,11664559,11847343,34531332,35200327,107542802,23005404,204247610,14378479,38690164,125932933,97046624,14755860,57706430,1446332,2917823,3834217]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r126,fg73r100,fg73r101,fg73r102,fg73r104,fg73r146,fg73r127,fg73r128,fg73r118,fg73r120,fg73r121,fg73r122,fg73r124,fg73r182,fg73r156],[6,225990300,69987354,1322964188,253935040,391321772,138032424,86270874,35013876,363157120,546532751,8677992,71084058,23005302,168783198,932418504,2472411172,1253712524]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r126,fg73r45,fg73r100,fg73r101,fg73r102,fg73r104,fg73r128,fg73r118,fg73r120,fg73r121,fg73r122,fg73r124,fg73r182,fg73r156,fg73r165],[6,225990300,69987354,1633600494,127037144,323962792,321294020,138032424,86270874,546532751,8677992,71084058,23005302,812051326,932418504,3032633188,1253712524,17506938]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r126,fg73r45,fg73r100,fg73r101,fg73r102,fg73r104,fg73r128,fg73r118,fg73r120,fg73r121,fg73r122,fg73r124,fg73r182,fg73r156,fg73r170],[1,37665050,11664559,272266749,1720704,44267722,63275080,23005404,14378479,108109426,1446332,11847343,3834217,96437581,155403084,554069248,160321704,2917823]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r126,fg73r100,fg73r101,fg73r102,fg73r104,fg73r127,fg73r128,fg73r118,fg73r120,fg73r121,fg73r122,fg73r124,fg73r182,fg73r156,fg73r177],[6,225990300,69987354,1527211798,207249872,438006940,138032424,86270874,106388696,663245671,8677992,71084058,23005302,238810950,932418504,3266059028,1020286684,17506938]⟩,⟨[fg73r98,fg73r99,fg73r116,fg73r126,fg73r45,fg73r100,fg73r102,fg73r131,fg73r128,fg73r118,fg73r120,fg73r121,fg73r122,fg73r123,fg73r183,fg73r184,fg73r151,fg73r185],[1,37665050,11664559,218987470,49322898,107542802,23005404,481607540,29178229,1446332,11847343,3834217,349537901,38690164,384560916,29178230,5835646,8964105]⟩,⟨[fg73r186,fg73r120,fg73r187,fg73r126,fg73r45,fg73r144,fg73r100,fg73r101,fg73r110,fg73r103,fg73r139,fg73r140,fg73r188,fg73r114,fg73r189,fg73r190,fg73r191,fg73r192],[3,34993677,35542029,860552592,34642903,142800205,191159626,131468780,69016212,17506938,43135437,379938378,112995150,850177690,4338996,597678032,32867198,11502651]⟩,⟨[fg73r186,fg73r120,fg73r126,fg73r45,fg73r144,fg73r100,fg73r101,fg73r110,fg73r103,fg73r139,fg73r140,fg73r188,fg73r114,fg73r149,fg73r193,fg73r190,fg73r112,fg73r192],[3,34993677,860552592,34642903,142800205,191159626,131468780,69016212,17506938,43135437,379938378,112995150,850177690,-19850210,4338996,597678032,35542029,11502651]⟩,⟨[fg73r186,fg73r120,fg73r187,fg73r126,fg73r45,fg73r144,fg73r100,fg73r101,fg73r110,fg73r103,fg73r139,fg73r140,fg73r149,fg73r193,fg73r190,fg73r194,fg73r195,fg73r192],[3,34993677,35542029,860552592,34642903,142800205,191159626,131468780,69016212,17506938,43135437,379938378,-19850210,4338996,597678032,850177690,-112995150,11502651]⟩,⟨[fg73r186,fg73r120,fg73r187,fg73r126,fg73r45,fg73r144,fg73r100,fg73r101,fg73r110,fg73r103,fg73r139,fg73r140,fg73r149,fg73r193,fg73r190,fg73r196,fg73r197,fg73r192],[3,34993677,35542029,860552592,34642903,142800205,191159626,131468780,69016212,17506938,43135437,379938378,-19850210,4338996,597678032,-812512640,37665050,11502651]⟩,⟨[fg73r186,fg73r120,fg73r187,fg73r126,fg73r45,fg73r144,fg73r100,fg73r101,fg73r110,fg73r103,fg73r139,fg73r140,fg73r149,fg73r193,fg73r190,fg73r198,fg73r199,fg73r192],[3,34993677,35542029,860552592,34642903,142800205,191159626,131468780,69016212,17506938,43135437,379938378,-19850210,4338996,597678032,737182540,112995150,11502651]⟩,⟨[fg73r186,fg73r187,fg73r126,fg73r45,fg73r144,fg73r100,fg73r101,fg73r110,fg73r103,fg73r139,fg73r140,fg73r188,fg73r114,fg73r200,fg73r201,fg73r111,fg73r192,fg73r190],[3,35542029,860552592,34642903,142800205,191159626,131468780,69016212,17506938,43135437,379938378,112995150,850177690,32867198,4338996,34993677,11502651,597678032]⟩,⟨[fg73r186,fg73r99,fg73r187,fg73r51,fg73r56,fg73r101,fg73r110,fg73r103,fg73r104,fg73r202,fg73r203,fg73r200,fg73r201,fg73r111,fg73r192,fg73r204,fg73r124,fg73r205],[1,37665050,11847343,104291003,5914424,95466672,23005404,5835646,14378479,17990554,268860310,32861946,1446332,11664559,3834217,152724508,155403084,226893452]⟩,⟨[fg73r186,fg73r99,fg73r187,fg73r126,fg73r45,fg73r100,fg73r110,fg73r103,fg73r104,fg73r203,fg73r200,fg73r201,fg73r111,fg73r192,fg73r122,fg73r204,fg73r124,fg73r206],[1,37665050,11847343,131447780,250819430,107542802,23005404,5835646,14378479,155403084,1,1446332,11664559,3834217,349537901,152724508,155403084,131468780]⟩]
private theorem fg73k10:FQ.allOk 17 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r186,fg73r99,fg73r187,fg73r126,fg73r45,fg73r100,fg73r101,fg73r110,fg73r103,fg73r130,fg73r200,fg73r201,fg73r111,fg73r192,fg73r122,fg73r204,fg73r207,fg73r208],[3,112995150,35542029,262874560,489520730,191159626,131468780,69016212,17506938,466209252,32867198,4338996,34993677,11502651,522738583,458173524,43135437,597678032]⟩,⟨[fg73r186,fg73r99,fg73r187,fg73r126,fg73r45,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r200,fg73r201,fg73r111,fg73r192,fg73r42,fg73r124,fg73r204,fg73r208],[3,112995150,35542029,262874560,489520730,191159626,131468780,69016212,17506938,43135437,32867198,4338996,34993677,11502651,522738583,466209252,458173524,597678032]⟩,⟨[fg73r186,fg73r99,fg73r45,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r172,fg73r106,fg73r209,fg73r204,fg73r210,fg73r211,fg73r212,fg73r213,fg73r122,fg73r96],[1,37665050,95395346,107532302,10500,23005404,5835646,14378479,131447780,155403084,-114091800,152724508,11664559,11847343,1446332,3834217,349495901,131437280]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r51,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r214,fg73r204,fg73r210,fg73r211,fg73r212,fg73r213,fg73r129,fg73r124,fg73r1],[1,37665050,286850864,224205827,50486402,57056400,23005404,5835646,14378479,86379532,152724508,11664559,11847343,1446332,3834217,298839016,155403084,122431966]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r172,fg73r209,fg73r204,fg73r210,fg73r211,fg73r212,fg73r213,fg73r122,fg73r124,fg73r215],[3,112995150,262874560,191159626,131468780,69016212,17506938,43135437,597678032,-79400840,458173524,34993677,35542029,4338996,11502651,522738583,466209252,489520730]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r45,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r209,fg73r204,fg73r210,fg73r211,fg73r212,fg73r213,fg73r42,fg73r124,fg73r216],[3,112995150,262874560,489520730,191159626,131468780,69016212,17506938,43135437,-79400840,458173524,34993677,35542029,4338996,11502651,522738583,466209252,597678032]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r126,fg73r144,fg73r100,fg73r110,fg73r103,fg73r104,fg73r204,fg73r112,fg73r217,fg73r218,fg73r219,fg73r124,fg73r215,fg73r220,fg73r221],[1,37665050,11664559,286850864,349537901,107542802,23005404,5835646,14378479,152724508,11847343,1446332,-28528200,3834217,155403084,600357331,286871864,131468780]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r126,fg73r45,fg73r100,fg73r101,fg73r110,fg73r103,fg73r204,fg73r218,fg73r112,fg73r217,fg73r219,fg73r124,fg73r222,fg73r122,fg73r207],[3,112995150,34993677,860552592,489520730,191159626,131468780,69016212,17506938,458173524,-19850210,35542029,4338996,11502651,466209252,597678032,522738583,43135437]⟩]
private theorem fg73k11:FQ.allOk 17 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r98,fg73r99,fg73r116,fg73r51,fg73r56,fg73r101,fg73r102,fg73r103,fg73r104,fg73r223,fg73r127,fg73r118,fg73r120,fg73r121,fg73r123,fg73r124,fg73r154,fg73r224,fg73r129],[1,37665050,11664559,435001571,55728870,163271672,23005404,5835646,14378479,195074560,131452784,1446332,11847343,3834217,155403080,155403084,195074560,195074560,553420796]⟩,⟨[fg73r186,fg73r120,fg73r187,fg73r126,fg73r45,fg73r144,fg73r100,fg73r110,fg73r103,fg73r104,fg73r225,fg73r139,fg73r226,fg73r131,fg73r188,fg73r114,fg73r189,fg73r190,fg73r227],[2,23329118,23694686,573701726,626970854,699075800,215085604,46010808,11671290,4822669,2,23934289,2,262937584,75330100,391493404,2892664,310806160,7668434]⟩,⟨[fg73r186,fg73r120,fg73r187,fg73r126,fg73r45,fg73r51,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r105,fg73r226,fg73r188,fg73r114,fg73r228,fg73r189,fg73r229,fg73r227],[5,58322795,59236715,1434254320,417415862,523351103,119373366,418340644,115027020,29178230,71892395,1016018676,597678032,188325250,620058774,44834342,7231660,597678032,19171085]⟩,⟨[fg73r186,fg73r120,fg73r187,fg73r126,fg73r45,fg73r51,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r105,fg73r226,fg73r188,fg73r114,fg73r228,fg73r189,fg73r229,fg73r192],[5,58322795,59236715,1434254320,417415862,523351103,119373366,418340644,115027020,29178230,71892395,1016018676,597678032,188325250,620058774,44834342,7231660,597678032,19171085]⟩,⟨[fg73r186,fg73r120,fg73r126,fg73r45,fg73r51,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r226,fg73r188,fg73r114,fg73r149,fg73r193,fg73r229,fg73r112,fg73r192],[5,58322795,1434254320,417415862,184678211,338672892,119373366,418340644,115027020,29178230,71892395,259005140,188325250,620058774,66529322,7231660,597678032,59236715,19171085]⟩,⟨[fg73r186,fg73r120,fg73r187,fg73r126,fg73r45,fg73r51,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r226,fg73r149,fg73r193,fg73r229,fg73r194,fg73r195,fg73r192],[5,58322795,59236715,1434254320,417415862,184678211,338672892,119373366,418340644,115027020,29178230,71892395,259005140,66529322,7231660,597678032,620058774,-188325250,19171085]⟩,⟨[fg73r186,fg73r120,fg73r187,fg73r126,fg73r45,fg73r51,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r226,fg73r149,fg73r193,fg73r229,fg73r196,fg73r197,fg73r192],[15,174968385,177710145,4302762960,1252247586,554034633,1016018676,358120098,1255021932,345081060,87534690,215677185,777015420,199587966,21694980,1793034096,-1671851072,188325250,57513255]⟩,⟨[fg73r186,fg73r120,fg73r187,fg73r126,fg73r45,fg73r51,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r226,fg73r149,fg73r193,fg73r229,fg73r198,fg73r199,fg73r192],[5,58322795,59236715,1434254320,417415862,184678211,338672892,119373366,418340644,115027020,29178230,71892395,259005140,66529322,7231660,597678032,431733524,188325250,19171085]⟩,⟨[fg73r186,fg73r187,fg73r126,fg73r45,fg73r51,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r139,fg73r226,fg73r201,fg73r178,fg73r111,fg73r192,fg73r229,fg73r231,fg73r195],[15,177710145,4302762960,1252247586,410249843,1159803466,358120098,1255021932,345081060,87534690,215677185,633230630,21694980,134503026,174968385,57513255,1793034096,-1860176322,-564975750]⟩,⟨[fg73r186,fg73r187,fg73r126,fg73r45,fg73r51,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r139,fg73r226,fg73r201,fg73r178,fg73r111,fg73r192,fg73r229,fg73r196,fg73r197],[15,177710145,4302762960,1252247586,410249843,1159803466,358120098,1255021932,345081060,87534690,215677185,633230630,21694980,134503026,174968385,57513255,1793034096,-1671851072,188325250]⟩,⟨[fg73r186,fg73r187,fg73r126,fg73r45,fg73r51,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r139,fg73r226,fg73r201,fg73r178,fg73r111,fg73r192,fg73r229,fg73r198,fg73r199],[15,177710145,4302762960,1252247586,410249843,1159803466,358120098,1255021932,345081060,87534690,215677185,633230630,21694980,134503026,174968385,57513255,1793034096,1295200572,564975750]⟩,⟨[fg73r186,fg73r187,fg73r126,fg73r45,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r201,fg73r178,fg73r111,fg73r192,fg73r229,fg73r42,fg73r232,fg73r124,fg73r231,fg73r195],[5,59236715,1434254320,417415862,119373366,418340644,115027020,29178230,71892395,7231660,44834342,58322795,19171085,597678032,74326929,-597678032,777015420,-620058774,-188325250]⟩,⟨[fg73r186,fg73r187,fg73r126,fg73r45,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r201,fg73r178,fg73r111,fg73r192,fg73r229,fg73r42,fg73r232,fg73r124,fg73r196,fg73r197],[15,177710145,4302762960,1252247586,358120098,1255021932,345081060,87534690,215677185,21694980,134503026,174968385,57513255,1793034096,222980787,-1793034096,2331046260,-1671851072,188325250]⟩,⟨[fg73r186,fg73r187,fg73r126,fg73r45,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r201,fg73r178,fg73r111,fg73r192,fg73r229,fg73r42,fg73r232,fg73r124,fg73r198,fg73r199],[5,59236715,1434254320,417415862,119373366,418340644,115027020,29178230,71892395,7231660,44834342,58322795,19171085,597678032,74326929,-597678032,777015420,431733524,188325250]⟩,⟨[fg73r186,fg73r120,fg73r187,fg73r126,fg73r45,fg73r144,fg73r100,fg73r110,fg73r225,fg73r139,fg73r140,fg73r226,fg73r188,fg73r233,fg73r203,fg73r234,fg73r201,fg73r180,fg73r192],[1,11664559,11847343,264014176,304477471,234563067,107542802,23005404,5835646,14378479,109139188,5835646,37665050,115059458,17001042,201496532,1446332,44538488,3834217]⟩,⟨[fg73r186,fg73r120,fg73r187,fg73r126,fg73r45,fg73r144,fg73r100,fg73r110,fg73r225,fg73r139,fg73r140,fg73r226,fg73r188,fg73r233,fg73r203,fg73r234,fg73r235,fg73r121,fg73r192],[1,11664559,11847343,264014176,304477471,234563067,107542802,23005404,5835646,14378479,109139188,5835646,37665050,115059458,17001042,201496532,40199492,1446332,3834217]⟩,⟨[fg73r186,fg73r120,fg73r187,fg73r126,fg73r45,fg73r144,fg73r100,fg73r110,fg73r225,fg73r139,fg73r140,fg73r226,fg73r188,fg73r233,fg73r203,fg73r234,fg73r236,fg73r193,fg73r192],[1,11664559,11847343,264014176,304477471,234563067,107542802,23005404,5835646,14378479,109139188,5835646,37665050,115059458,17001042,201496532,40199492,1446332,3834217]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r139,fg73r140,fg73r114,fg73r237,fg73r209,fg73r111,fg73r238,fg73r239,fg73r240,fg73r241,fg73r219],[6,225990300,1937419788,382319252,262937560,138032424,35013876,34642903,51627971,829162562,1474365080,216314604,-158801680,69987354,71084058,597678032,8677992,597678032,23005302]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r139,fg73r140,fg73r114,fg73r237,fg73r209,fg73r111,fg73r238,fg73r240,fg73r241,fg73r239,fg73r219],[6,225990300,1937419788,382319252,262937560,138032424,35013876,34642903,51627971,829162562,1474365080,216314604,-158801680,69987354,71084058,8677992,597678032,597678032,23005302]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r139,fg73r140,fg73r114,fg73r237,fg73r209,fg73r242,fg73r243,fg73r112,fg73r244,fg73r241,fg73r245],[6,225990300,1937419788,382319252,262937560,138032424,35013876,34642903,51627971,829162562,1474365080,216314604,-158801680,597678032,69987354,71084058,8677992,597678032,23005302]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r139,fg73r140,fg73r114,fg73r237,fg73r209,fg73r243,fg73r112,fg73r244,fg73r241,fg73r242,fg73r245],[6,225990300,1937419788,382319252,262937560,138032424,35013876,34642903,51627971,829162562,1474365080,216314604,-158801680,69987354,71084058,8677992,597678032,597678032,23005302]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r139,fg73r140,fg73r237,fg73r209,fg73r204,fg73r243,fg73r246,fg73r212,fg73r241,fg73r247,fg73r248],[6,225990300,1937419788,382319252,262937560,138032424,35013876,34642903,51627971,829162562,216314604,-158801680,916347048,69987354,71084058,8677992,597678032,597678032,23005302]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r144,fg73r100,fg73r101,fg73r110,fg73r103,fg73r130,fg73r139,fg73r209,fg73r204,fg73r210,fg73r211,fg73r212,fg73r241,fg73r213,fg73r122,fg73r247],[3,112995150,860552592,108157302,191159626,131468780,69016212,17506938,379938378,43135437,-79400840,458173524,34993677,35542029,4338996,298839016,11502651,414581281,298839016]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r144,fg73r100,fg73r110,fg73r103,fg73r131,fg73r249,fg73r209,fg73r204,fg73r210,fg73r211,fg73r212,fg73r213,fg73r122,fg73r183,fg73r250,fg73r251],[4,150660200,1075511061,29181904,430171208,92021616,8964105,1388583860,334042756,356993500,610898032,46658236,47389372,5785328,15336868,1368969700,1578841826,71892395,14378479]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r144,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r209,fg73r204,fg73r210,fg73r211,fg73r212,fg73r241,fg73r213,fg73r42,fg73r124,fg73r247],[3,112995150,860552592,108157302,191159626,131468780,69016212,17506938,43135437,-79400840,458173524,34993677,35542029,4338996,298839016,11502651,414581281,466209252,298839016]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r187,fg73r126,fg73r45,fg73r51,fg73r56,fg73r101,fg73r110,fg73r103,fg73r139,fg73r226,fg73r114,fg73r252,fg73r253,fg73r254,fg73r115,fg73r245],[15,564975750,174968385,177710145,3142959494,450564218,410249843,801683368,95218466,345081060,87534690,215677185,633230630,1295200572,1159803466,-1793034096,199587966,21694980,57513255]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r45,fg73r51,fg73r56,fg73r101,fg73r110,fg73r103,fg73r139,fg73r226,fg73r114,fg73r252,fg73r253,fg73r255,fg73r111,fg73r238,fg73r256,fg73r248],[15,564975750,3142959494,450564218,410249843,801683368,95218466,345081060,87534690,215677185,633230630,1295200572,1159803466,-1793034096,199587966,174968385,177710145,21694980,57513255]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r126,fg73r45,fg73r100,fg73r110,fg73r103,fg73r104,fg73r253,fg73r204,fg73r218,fg73r112,fg73r217,fg73r219,fg73r124,fg73r222,fg73r122,fg73r257],[1,37665050,11664559,286850864,250819430,107542802,23005404,5835646,14378479,131468780,415662068,-28528200,11847343,1446332,3834217,155403084,418340644,349537901,131468780]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r126,fg73r45,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r114,fg73r253,fg73r218,fg73r112,fg73r217,fg73r219,fg73r124,fg73r122,fg73r258],[5,188325250,58322795,1434254320,417415862,119373366,418340644,115027020,29178230,71892395,431733524,-597678032,66529322,59236715,7231660,19171085,777015420,74326929,597678032]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r126,fg73r51,fg73r144,fg73r56,fg73r101,fg73r110,fg73r104,fg73r225,fg73r114,fg73r253,fg73r218,fg73r112,fg73r217,fg73r219,fg73r124,fg73r259],[1,37665050,11664559,1534727742,974307397,18203680,375581668,483124470,23005404,14378479,5835646,1089316724,-621020616,201362743,11847343,1446332,3834217,155403084,626856262]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r126,fg73r45,fg73r100,fg73r110,fg73r103,fg73r104,fg73r253,fg73r204,fg73r218,fg73r112,fg73r217,fg73r219,fg73r124,fg73r42,fg73r232,fg73r260],[1,37665050,11664559,286850864,250819430,107542802,23005404,5835646,14378479,131468780,415662068,-28528200,11847343,1446332,3834217,155403084,349537901,131468780,418340644]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r126,fg73r45,fg73r100,fg73r101,fg73r110,fg73r103,fg73r130,fg73r140,fg73r114,fg73r253,fg73r218,fg73r112,fg73r217,fg73r219,fg73r207,fg73r250],[5,188325250,58322795,1434254320,417415862,119373366,418340644,115027020,29178230,702688491,74326929,431733524,-597678032,66529322,59236715,7231660,19171085,71892395,597678032]⟩]
private theorem fg73k12:FQ.allOk 18 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r186,fg73r99,fg73r187,fg73r126,fg73r144,fg73r100,fg73r110,fg73r225,fg73r140,fg73r226,fg73r261,fg73r253,fg73r262,fg73r204,fg73r263,fg73r111,fg73r121,fg73r251,fg73r192],[12,451980600,142168116,1937906101,305554972,1290513624,276064848,26892315,514470189,306337483,1261734767,3721436318,767023042,4228627664,-827477400,139974708,17355984,43135437,46010604]⟩,⟨[fg73r186,fg73r99,fg73r187,fg73r100,fg73r110,fg73r139,fg73r261,fg73r253,fg73r204,fg73r263,fg73r111,fg73r121,fg73r155,fg73r264,fg73r265,fg73r266,fg73r192,fg73r267,fg73r122],[7,263655350,82931401,752799614,161037828,543910794,5204112,978565923,3005386954,-403945010,81651913,10124324,443261441,317564121,441141856,20424761,26839519,1438032345,2005623451]⟩,⟨[fg73r186,fg73r99,fg73r187,fg73r126,fg73r144,fg73r100,fg73r110,fg73r104,fg73r253,fg73r262,fg73r204,fg73r263,fg73r111,fg73r121,fg73r266,fg73r192,fg73r42,fg73r232,fg73r124],[1,37665050,11847343,286850864,50080324,107542802,23005404,14378479,69830512,178351188,292385532,-57706430,11664559,1446332,2917823,3834217,-413947175,40652282,155403084]⟩,⟨[fg73r186,fg73r99,fg73r187,fg73r126,fg73r45,fg73r230,fg73r110,fg73r139,fg73r253,fg73r204,fg73r263,fg73r111,fg73r121,fg73r155,fg73r268,fg73r192,fg73r122,fg73r24,fg73r269],[1,37665050,11847343,403563784,352526586,19345082,23005404,77701542,-48523312,55677884,31058938,11664559,1446332,63323063,2917823,3834217,407894361,107542802,355061472]⟩,⟨[fg73r186,fg73r99,fg73r187,fg73r126,fg73r51,fg73r100,fg73r110,fg73r139,fg73r237,fg73r261,fg73r253,fg73r204,fg73r263,fg73r111,fg73r121,fg73r155,fg73r270,fg73r271,fg73r192],[3,112995150,35542029,777367724,506141379,322628406,69016212,233104626,1554755082,646522558,1735962492,1344008276,-260653980,34993677,4338996,189969189,291139872,17506938,11502651]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r187,fg73r126,fg73r144,fg73r100,fg73r110,fg73r225,fg73r140,fg73r226,fg73r261,fg73r253,fg73r262,fg73r204,fg73r236,fg73r272,fg73r251,fg73r192],[12,451980600,139974708,142168116,1937906101,305554972,1290513624,276064848,26892315,514470189,306337483,1261734767,3721436318,767023042,4228627664,827477400,17355984,43135437,46010604]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r187,fg73r126,fg73r51,fg73r144,fg73r100,fg73r110,fg73r139,fg73r253,fg73r262,fg73r204,fg73r236,fg73r272,fg73r155,fg73r265,fg73r266,fg73r192],[1,37665050,11664559,11847343,205546300,332642611,90732606,107542802,23005404,77701542,69830512,137698906,292385532,57706430,1446332,63323063,40652282,2917823,3834217]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r187,fg73r126,fg73r100,fg73r110,fg73r139,fg73r237,fg73r261,fg73r253,fg73r262,fg73r273,fg73r204,fg73r236,fg73r272,fg73r155,fg73r268,fg73r192],[4,150660200,46658236,47389372,1581150592,430171208,92021616,310806168,362930424,71232770,96985390,317161755,162401099,1169542128,230825720,5785328,253292252,11671292,15336868]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r187,fg73r126,fg73r51,fg73r100,fg73r110,fg73r139,fg73r237,fg73r261,fg73r253,fg73r204,fg73r236,fg73r272,fg73r155,fg73r270,fg73r271,fg73r192],[3,112995150,34993677,35542029,777367724,506141379,322628406,69016212,233104626,1554755082,646522558,1735962492,1344008276,260653980,4338996,189969189,291139872,17506938,11502651]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r187,fg73r51,fg73r144,fg73r100,fg73r110,fg73r139,fg73r237,fg73r261,fg73r253,fg73r204,fg73r236,fg73r272,fg73r155,fg73r270,fg73r271,fg73r192],[3,112995150,34993677,35542029,506141379,777367724,322628406,69016212,233104626,777387358,646522558,1735962492,1344008276,260653980,4338996,189969189,291139872,17506938,11502651]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r187,fg73r126,fg73r144,fg73r100,fg73r110,fg73r225,fg73r140,fg73r226,fg73r261,fg73r253,fg73r262,fg73r204,fg73r193,fg73r274,fg73r251,fg73r192],[12,451980600,139974708,142168116,1937906101,305554972,1290513624,276064848,26892315,514470189,306337483,1261734767,3721436318,767023042,4228627664,17355984,827477400,43135437,46010604]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r187,fg73r126,fg73r51,fg73r144,fg73r100,fg73r110,fg73r139,fg73r253,fg73r262,fg73r204,fg73r193,fg73r274,fg73r155,fg73r265,fg73r266,fg73r192],[1,37665050,11664559,11847343,205546300,332642611,90732606,107542802,23005404,77701542,69830512,137698906,292385532,1446332,57706430,63323063,40652282,2917823,3834217]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r187,fg73r126,fg73r100,fg73r110,fg73r139,fg73r237,fg73r261,fg73r253,fg73r262,fg73r273,fg73r204,fg73r193,fg73r274,fg73r155,fg73r268,fg73r192],[4,150660200,46658236,47389372,1581150592,430171208,92021616,310806168,362930424,71232770,96985390,317161755,162401099,1169542128,5785328,230825720,253292252,11671292,15336868]⟩,⟨[fg73r186,fg73r99,fg73r120,fg73r187,fg73r126,fg73r51,fg73r100,fg73r110,fg73r139,fg73r237,fg73r261,fg73r253,fg73r204,fg73r193,fg73r274,fg73r155,fg73r270,fg73r271,fg73r192],[3,112995150,34993677,35542029,777367724,506141379,322628406,69016212,233104626,1554755082,646522558,1735962492,1344008276,4338996,260653980,189969189,291139872,17506938,11502651]⟩,⟨[fg73r186,fg73r120,fg73r187,fg73r126,fg73r45,fg73r56,fg73r101,fg73r110,fg73r103,fg73r139,fg73r226,fg73r261,fg73r252,fg73r253,fg73r262,fg73r231,fg73r195,fg73r256,fg73r275],[24,279949416,284336232,5290422914,1834165794,87380375,70299577,552129696,140055504,345083496,1013169008,294943799,1299054023,-1427391634,474581554,-1273131472,-903961200,34711968,92021208]⟩,⟨[fg73r186,fg73r120,fg73r187,fg73r126,fg73r45,fg73r56,fg73r101,fg73r110,fg73r103,fg73r139,fg73r226,fg73r261,fg73r252,fg73r253,fg73r262,fg73r196,fg73r197,fg73r256,fg73r275],[24,279949416,284336232,5290422914,1834165794,87380375,70299577,552129696,140055504,345083496,1013169008,294943799,1299054023,-1427391634,474581554,-971811072,301320400,34711968,92021208]⟩,⟨[fg73r186,fg73r120,fg73r187,fg73r126,fg73r45,fg73r56,fg73r101,fg73r110,fg73r103,fg73r139,fg73r226,fg73r261,fg73r252,fg73r253,fg73r262,fg73r198,fg73r199,fg73r256,fg73r275],[24,279949416,284336232,5290422914,1834165794,87380375,70299577,552129696,140055504,345083496,1013169008,294943799,1299054023,-1427391634,474581554,369170272,903961200,34711968,92021208]⟩]
private theorem fg73k13:FQ.allOk 18 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r186,fg73r99,fg73r126,fg73r45,fg73r51,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r226,fg73r114,fg73r209,fg73r111,fg73r238,fg73r240,fg73r276,fg73r277,fg73r219],[5,188325250,1434254320,417415862,184678211,338672892,119373366,418340644,115027020,29178230,71892395,259005140,431733524,266117288,58322795,59236715,7231660,149419508,149419508,19171085]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r45,fg73r51,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r226,fg73r114,fg73r209,fg73r243,fg73r112,fg73r244,fg73r276,fg73r278,fg73r245],[5,188325250,1434254320,417415862,184678211,338672892,119373366,418340644,115027020,29178230,71892395,259005140,431733524,266117288,58322795,59236715,7231660,149419508,149419508,19171085]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r45,fg73r51,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r226,fg73r114,fg73r209,fg73r243,fg73r246,fg73r212,fg73r276,fg73r279,fg73r248],[5,188325250,1434254320,417415862,184678211,338672892,119373366,418340644,115027020,29178230,71892395,259005140,431733524,266117288,58322795,59236715,7231660,149419508,149419508,19171085]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r45,fg73r51,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r226,fg73r209,fg73r204,fg73r243,fg73r246,fg73r212,fg73r276,fg73r280,fg73r248],[5,188325250,1434254320,417415862,184678211,338672892,119373366,418340644,115027020,29178230,71892395,259005140,266117288,165944508,58322795,59236715,7231660,149419508,149419508,19171085]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r45,fg73r51,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r226,fg73r114,fg73r209,fg73r279,fg73r243,fg73r246,fg73r212,fg73r276,fg73r248],[5,188325250,1434254320,417415862,184678211,338672892,119373366,418340644,115027020,29178230,71892395,259005140,431733524,266117288,149419508,58322795,59236715,7231660,149419508,19171085]⟩,⟨[fg73r186,fg73r99,fg73r126,fg73r45,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r105,fg73r226,fg73r106,fg73r114,fg73r209,fg73r281,fg73r282,fg73r212,fg73r276,fg73r213],[3,112995150,733112600,173985522,135594673,97112018,225516388,69016212,17506938,43135437,100875193,146548151,127439992,106112124,108694376,34993677,35542029,4338996,70535706,11502651]⟩,⟨[fg73r186,fg73r126,fg73r144,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r139,fg73r140,fg73r188,fg73r209,fg73r283,fg73r284,fg73r194,fg73r285,fg73r286,fg73r241,fg73r247,fg73r287],[6,1721105184,216314604,382319252,262937560,138032424,35013876,34642903,51627971,829162562,225990300,-158801680,69987354,71084058,162107220,23005302,8677992,571644056,384562040,26033976]⟩,⟨[fg73r186,fg73r126,fg73r45,fg73r100,fg73r101,fg73r110,fg73r103,fg73r139,fg73r140,fg73r106,fg73r209,fg73r288,fg73r284,fg73r194,fg73r285,fg73r286,fg73r289,fg73r290,fg73r287,fg73r195],[3,527056623,129990785,191159626,131468780,69016212,17506938,43135437,46442409,333495969,-79400840,238148087,35542029,81053610,11502651,4338996,34993677,58547331,13016988,-112995150]⟩,⟨[fg73r186,fg73r126,fg73r144,fg73r100,fg73r101,fg73r110,fg73r103,fg73r130,fg73r139,fg73r209,fg73r284,fg73r285,fg73r286,fg73r289,fg73r290,fg73r287,fg73r196,fg73r197,fg73r122,fg73r280],[3,860552592,108157302,191159626,131468780,69016212,17506938,379938378,43135437,-79400840,35542029,11502651,4338996,34993677,58547331,298839016,-43388560,37665050,414581281,285822028]⟩,⟨[fg73r186,fg73r45,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r172,fg73r106,fg73r209,fg73r284,fg73r291,fg73r292,fg73r293,fg73r196,fg73r197,fg73r122,fg73r289,fg73r290,fg73r96],[3,286186038,322596906,31500,69016212,17506938,43135437,394343340,466209252,-342275400,35542029,11502651,4338996,23005302,-43388560,37665050,1048487703,34993677,48559017,394311840]⟩,⟨[fg73r186,fg73r126,fg73r51,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r214,fg73r284,fg73r291,fg73r292,fg73r293,fg73r196,fg73r197,fg73r289,fg73r290,fg73r129,fg73r124,fg73r1],[3,860552592,672617481,151459206,171169200,69016212,17506938,43135437,259138596,35542029,11502651,4338996,23005302,-43388560,37665050,34993677,48559017,896517048,466209252,367295898]⟩,⟨[fg73r186,fg73r126,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r172,fg73r209,fg73r284,fg73r291,fg73r292,fg73r293,fg73r196,fg73r197,fg73r122,fg73r289,fg73r290,fg73r124,fg73r215],[3,262874560,191159626,131468780,69016212,17506938,43135437,597678032,-79400840,35542029,11502651,4338996,23005302,-43388560,37665050,522738583,34993677,48559017,466209252,489520730]⟩,⟨[fg73r186,fg73r126,fg73r144,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r209,fg73r284,fg73r285,fg73r286,fg73r289,fg73r290,fg73r287,fg73r196,fg73r197,fg73r42,fg73r124,fg73r280],[3,860552592,108157302,191159626,131468780,69016212,17506938,43135437,-79400840,35542029,11502651,4338996,34993677,58547331,298839016,-43388560,37665050,414581281,466209252,285822028]⟩,⟨[fg73r186,fg73r126,fg73r45,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r209,fg73r284,fg73r291,fg73r292,fg73r293,fg73r196,fg73r197,fg73r42,fg73r124,fg73r289,fg73r290,fg73r216],[3,262874560,489520730,191159626,131468780,69016212,17506938,43135437,-79400840,35542029,11502651,4338996,23005302,-43388560,37665050,522738583,466209252,34993677,48559017,597678032]⟩,⟨[fg73r186,fg73r126,fg73r45,fg73r100,fg73r101,fg73r110,fg73r103,fg73r139,fg73r140,fg73r106,fg73r188,fg73r209,fg73r288,fg73r284,fg73r285,fg73r286,fg73r289,fg73r290,fg73r287,fg73r199],[3,527056623,129990785,191159626,131468780,69016212,17506938,43135437,46442409,333495969,31941540,-79400840,238148087,35542029,11502651,4338996,34993677,58547331,13016988,81053610]⟩]
private theorem fg73k14:FQ.allOk 19 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r186,fg73r126,fg73r45,fg73r51,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r226,fg73r188,fg73r214,fg73r238,fg73r281,fg73r282,fg73r194,fg73r291,fg73r294,fg73r276,fg73r295],[5,1434254320,284357218,184678211,338672892,252432010,285282000,115027020,29178230,71892395,259005140,188325250,133058644,28177152,58322795,31059563,620058774,19171085,7231660,127724528,21694980]⟩,⟨[fg73r186,fg73r126,fg73r45,fg73r51,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r226,fg73r188,fg73r209,fg73r281,fg73r282,fg73r296,fg73r194,fg73r291,fg73r294,fg73r276,fg73r297],[7,2007956048,516757042,168382609,406516884,189664434,563135180,161037828,40849522,100649353,362607196,263655350,327480760,55670581,82931401,25981332,958249170,26839519,10124324,192281020,56354304]⟩,⟨[fg73r186,fg73r126,fg73r45,fg73r51,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r226,fg73r188,fg73r214,fg73r282,fg73r296,fg73r298,fg73r194,fg73r291,fg73r294,fg73r287,fg73r295],[7,2007956048,353016662,168382609,406516884,353404814,399394800,161037828,40849522,100649353,362607196,263655350,163740380,2675266,81651913,80256135,958249170,26839519,10124324,56354304,192281020]⟩,⟨[fg73r186,fg73r126,fg73r45,fg73r51,fg73r230,fg73r100,fg73r101,fg73r110,fg73r103,fg73r104,fg73r226,fg73r106,fg73r188,fg73r209,fg73r281,fg73r282,fg73r194,fg73r299,fg73r286,fg73r300,fg73r276],[9,2459677560,678160422,194176535,577083148,239268102,728617116,207048636,52520814,129406311,425549180,121980216,338985450,430219032,104981031,106626087,1245793158,34507953,13016988,69015906,250658082]⟩,⟨[fg73r186,fg73r126,fg73r144,fg73r100,fg73r110,fg73r103,fg73r131,fg73r249,fg73r209,fg73r284,fg73r291,fg73r292,fg73r293,fg73r196,fg73r197,fg73r122,fg73r289,fg73r290,fg73r183,fg73r301,fg73r302],[12,3226533183,87545712,1290513624,276064848,26892315,4165751580,1002128268,1070980500,142168116,46010604,17355984,92021208,-173554240,150660200,4106909100,139974708,194236068,4736525478,215677185,43135437]⟩]
private theorem fg73k15:FQ.allOk 20 fg73c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashG256x68p7a65db1022:MixRules62 .aux 256 ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217:=by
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
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k8 0 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k8 1 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 fg73k7 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.pay.floor ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 0 d1x0 d2x0)
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 fg73k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 fg73k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 fg73k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit ut ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 20 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 23 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 24 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 26 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 27 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 30 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 24 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 fg73k7 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 fg73k7 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact False.elim (FQ.f6 fg73k5 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 fg73k1 0 d3x0 d4x0 d5x0)
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k8 2 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k8 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ez z0x0 z0x1 d0x1 d0x2 d3x0 d5x0 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k8 4 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 0 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay ez z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k8 4 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k8 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 19 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 h.pay.floor ez z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 19 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 h.pay.floor ez z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 22 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact False.elim (FQ.f1 fg73k0 0 d3x1 d4x0)
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exact False.elim (FQ.f1 fg73k0 0 d3x1 d5x0)
        ·rcases step53 T (10) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d3x2 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k8 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d6x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k8 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d1x3 d1x5 ve d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k8 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d1x0 d1x5 ve d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 fg73k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1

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
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor ut av uk cm hg z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 24 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv cm hg z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 25 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 2 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 26 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 27 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 28 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 4 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 fg73k0 2 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 fg73k2 1 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 29 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x2 d0x1 d1x2 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 k (128) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 30 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ef her z0x0 z0x2 d0x1 d1x2 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k10 31 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 her z0x0 z0x2 d0x1 d1x2 d3x0 d4x0 d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (128) with d6x0|d6x0
         ·exact False.elim (FQ.f5 fg73k4 0 h.q.he.2 hg hw d2x0 d5x2 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k11 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos um z0x0 z0x2 d0x1 d1x2 d3x0 d4x0 d5x1 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 8 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 9 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 10 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
      ·rcases step53 r (257) with d4x0|d4x0
       ·exact False.elim (FQ.f5 fg73k4 1 hg d0x0 d2x0 d3x1 d3x3 d4x0)
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases splitGap53 h.q.hp (by decide) (128) with d6x0|d6x0
         ·exact False.elim (FQ.f2 fg73k1 1 h.q.he.2 d4x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k11 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d0x1 d1x2 d3x0 d3x5 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 11 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 12 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 13 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
    ·exact False.elim (FQ.f3 fg73k2 2 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 fg73k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x1 d0x1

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
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 17 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hL hX wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 18 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hL hX wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 18 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hL hX wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact False.elim (FQ.f2 fg73k1 2 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact False.elim (FQ.f2 fg73k1 2 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 19 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 20 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax1 wax2 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 20 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (FQ.f2 fg73k1 3 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (FQ.f2 fg73k1 3 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hk g0x0 wax1 wax2 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (FQ.f2 fg73k1 4 hg d2x1 d3x0)
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 21 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (FQ.f2 fg73k1 4 hg d1x1 d3x0)
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact False.elim (FQ.f2 fg73k1 4 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ue hg hk lmu2 xmu2 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ue hg hk lmu2 xmu2 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av ue hg hk lmu xmu wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 22 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d4x0
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 22 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k11 2 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 re ue hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k11 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d2x2 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k11 4 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 re hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d7x0 d8x0
          ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
           ·exact False.elim (FQ.f1 fg73k0 0 d7x1 d8x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 23 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d7x0 d7x2 d8x1
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 24 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 24 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d3x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact False.elim (FQ.f2 fg73k1 5 h.q.he.2 vr d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k11 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d3x5 d6x0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 fg73k15 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 fg73k15 1 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu2 xmu2 lmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 fg73k15 2 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hs xmu2 lmu xmu g0x0 y2 y d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 6 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 fg73k15 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ue cm hk lmu xmu g0x0 y2 y d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 fg73k0 2 g0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 7 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv ue hk rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 8 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 9 ζ h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 re ue hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 10 ζ h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hs xmu y2 y d1x1 d3x0 d3x1 d5x0 d5x1 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 11 ζ h.q.he.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 re hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d7x0 d8x0
          ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
           ·exact False.elim (FQ.f1 fg73k0 0 d7x1 d8x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f20 fg73k15 4 ζ h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos uk ur hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d7x0 d7x2 d8x1
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 12 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d4x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact False.elim (FQ.f2 fg73k1 5 h.q.he.2 vr d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 13 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d4x5 d5x0 d5x1 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 fg73k14 14 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv ue cm hk rv xmu2 y2 y d1x0 d1x1 d2x0 d3x1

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
   ·exact False.elim (FQ.f8 fg73k7 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 fg73k7 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases step53 r (255) with d2x0|d2x0
     ·exact False.elim (FQ.f8 fg73k7 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·exact False.elim (FQ.f2 fg73k1 6 h.q.he.2 d2x0 d3x0)
      ·exact False.elim (FQ.f7 fg73k6 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ie hw wax0 d3x0)
    ·exact False.elim (FQ.f8 fg73k7 6 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d1x2)
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases step53 r (179) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact False.elim (FQ.f8 fg73k7 7 h.q.hv.1 h.q.ha h.b0 h.so hg high.eq wax0 d2x0 d3x0)
      ·rcases step53 r (178) with d4x0|d4x0
       ·exact False.elim (FQ.f8 fg73k7 8 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d4x0)
       ·rcases step53 w (333) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k11 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 wax1 wax2 d0x0 d0x2 d1x0 d3x0 d4x0 d5x0
        ·exact False.elim (FQ.f6 fg73k5 1 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d2x0 d5x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 fg73k11 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d0x2 d1x0 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 d0x2 d1x0 d4x2
      ·rcases step53 r (180) with d4x0|d4x0
       ·exact False.elim (FQ.f5 fg73k4 2 hg high.eq wax0 d3x1 d3x3 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x0 d3x1 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k12 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d0x2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
     ·exact False.elim (FQ.f6 fg73k5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 1 ζ h.q.hc h.q.hX h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d3x0 d3x1 d3x5
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (213) with d5x0|d5x0
        ·exact False.elim (FQ.f8 fg73k7 9 lm high.eq g0x0 wax0 d0x1 d2x0 d4x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d2x0 d3x0 d5x0
       ·exact False.elim (FQ.f3 fg73k2 4 h.q.he.2 d0x1 d2x0 d4x0)
      ·exact False.elim (FQ.f4 fg73k3 0 h.q.he.2 h.bi d0x1 d2x0 d3x0)
     ·exact False.elim (FQ.f6 fg73k5 3 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 fg73k0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 fg73k13 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
