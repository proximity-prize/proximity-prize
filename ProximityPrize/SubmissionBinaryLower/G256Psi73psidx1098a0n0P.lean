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
private noncomputable def fg73r2:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r3:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def fg73r4:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r5:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r6:FQ.R:=.le (.v 0) (.sub (.v 1) (.mul (2) (.v 2)))
private noncomputable def fg73r7:FQ.R:=.le (.add (.sub (.v 1) (.mul (2) (.v 2))) (.k 1)) (.v 0)
private noncomputable def fg73r8:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 256))
private noncomputable def fg73r9:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-3) (.k 256))
private noncomputable def fg73r10:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 256))
private noncomputable def fg73r11:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r12:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 256))
private noncomputable def fg73r13:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fg73r14:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 256))
private noncomputable def fg73r15:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r16:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def fg73r17:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def fg73r18:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r19:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r20:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r21:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 256))
private noncomputable def fg73r22:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def fg73r23:FQ.R:=.le (.mul (4) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r24:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fg73r25:FQ.R:=.le (.v 0) (.add (.v 1) (.v 2))
private noncomputable def fg73r26:FQ.R:=.eq (.v 3) (.k 0)
private noncomputable def fg73r27:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 64))
private noncomputable def fg73r28:FQ.R:=.le (.mul (4) (.add (.sub (.v 1) (.v 4)) (.v 2))) (.mul (-2) (.k 256))
private noncomputable def fg73r29:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.v 1)) (.v 2))
private noncomputable def fg73r30:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 63))
private noncomputable def fg73r31:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r32:FQ.R:=.le (.add (.add (.v 4) (.v 2)) (.v 5)) (.k 1)
private noncomputable def fg73r33:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 3)) (.v 1))) (.mul (-2) (.k 256))
private noncomputable def fg73r34:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r35:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 63))
private noncomputable def fg73r36:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.v 3)) (.k 1)
private noncomputable def fg73r37:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (-2) (.k 256))
private noncomputable def fg73r38:FQ.R:=.le (.add (.add (.v 3) (.v 2)) (.v 4)) (.k 1)
private noncomputable def fg73r39:FQ.R:=.le (.sub (.v 5) (.v 3)) (.mul (2) (.k 63))
private noncomputable def fg73r40:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r41:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 5)) (.v 1))) (.mul (-2) (.k 256))
private noncomputable def fg73r42:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r43:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r44:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def fg73r45:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r46:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r47:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r48:FQ.R:=.le (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.mul (4) (.v 3)))
private noncomputable def fg73r49:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 0)) (.k 1)) (.v 4)) (.v 5)) (.sub (.add (.mul (3) (.v 4)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def fg73r50:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r51:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fg73r52:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r53:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r54:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 2)) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fg73r55:FQ.R:=.le (.v 2) (.k 170)
private noncomputable def fg73r56:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 4))
private noncomputable def fg73r57:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def fg73r58:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 6)) (.v 5)) (.v 2))
private noncomputable def fg73r59:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def fg73r60:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r61:FQ.R:=.le (.v 0) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.mul (4) (.v 4)))
private noncomputable def fg73r62:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def fg73r63:FQ.R:=.le (.add (.v 5) (.v 4)) (.k 1)
private noncomputable def fg73r64:FQ.R:=.le (.sub (.v 3) (.v 6)) (.mul (2) (.k 85))
private noncomputable def fg73r65:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r66:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r67:FQ.R:=.le (.v 4) (.add (.v 5) (.v 1))
private noncomputable def fg73r68:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r69:FQ.R:=.le (.sub (.mul (2) (.v 4)) (.mul (2) (.v 1))) (.v 7)
private noncomputable def fg73r70:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.v 7)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 1))) (.k 1))
private noncomputable def fg73r71:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.k 256)
private noncomputable def fg73r72:FQ.R:=.le (.sub (.mul (2) (.v 4)) (.mul (2) (.v 1))) (.v 6)
private noncomputable def fg73r73:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.v 6)) (.v 7)) (.sub (.add (.k 34) (.mul (31) (.v 1))) (.k 1))
private noncomputable def fg73r74:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r75:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (2) (.k 256))
private noncomputable def fg73r76:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4)))
private noncomputable def fg73r77:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r78:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r79:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def fg73r80:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r81:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 256))
private noncomputable def fg73r82:FQ.R:=.le (.k 256) (.v 2)
private noncomputable def fg73r83:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r84:FQ.R:=.le (.add (.v 2) (.v 0)) (.k 1)
private noncomputable def fg73r85:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def fg73r86:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fg73r87:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r88:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 4))
private noncomputable def fg73r89:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def fg73r90:FQ.R:=.le (.add (.sub (.mul (4) (.v 4)) (.mul (3) (.v 5))) (.v 6)) (.sub (.mul (2) (.v 7)) (.v 0))
private noncomputable def fg73r91:FQ.R:=.le (.v 7) (.k 165)
private noncomputable def fg73r92:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 0))) (.mul (5) (.k 256))
private noncomputable def fg73r93:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def fg73r94:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r95:FQ.R:=.eq (.v 1) (.k 256)
private noncomputable def fg73r96:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 5)) (.mul (2) (.v 3)))
private noncomputable def fg73r97:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def fg73r98:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def fg73r99:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def fg73r100:FQ.R:=.le (.add (.v 0) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 2)) (.v 3)) (.mul (3) (.v 4))) (.mul (4) (.v 5))) (.v 1)) (.v 6)) (.v 4))
private noncomputable def fg73r101:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fg73r102:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r103:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fg73r104:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 89))
private noncomputable def fg73r105:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 8)) (.v 3))) (.mul (5) (.k 256))
private noncomputable def fg73r106:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.v 2)) (.v 3))) (.mul (15) (.v 3))) (.mul (42) (.v 4))) (.k 31)) (.mul (15) (.v 2))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 1)) (.k 1)) (.v 3)) (.v 2)))) (.mul (2) (.v 6))
private noncomputable def fg73r107:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 5))
private noncomputable def fg73r108:FQ.R:=.le (.add (.v 4) (.v 8)) (.k 1)
private noncomputable def fg73r109:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r110:FQ.R:=.eq (.v 7) (.k 256)
private noncomputable def fg73r111:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 5)) (.v 1)) (.v 3)) (.v 2))
private noncomputable def fg73r112:FQ.R:=.le (.v 6) (.k 798)
private noncomputable def fg73r113:FQ.R:=.le (.sub (.v 5) (.v 3)) (.mul (2) (.k 85))
private noncomputable def fg73r114:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 5)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def fg73r115:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.v 2)) (.v 3))) (.mul (15) (.v 3))) (.mul (42) (.v 4))) (.k 31)) (.mul (15) (.v 2))) (.mul (20) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 4))))) (.mul (2) (.v 6))
private noncomputable def fg73r116:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 0)
private noncomputable def fg73r117:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def fg73r118:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r119:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 1)) (.k 1)) (.v 3)) (.v 2)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def fg73r120:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 8)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def fg73r121:FQ.R:=.le (.v 6) (.k 834)
private noncomputable def fg73r122:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (118583215751424) (.sub (.v 0) (.v 1))) (.mul (118583215751424) (.v 1))) (.mul (-179518456319232) (.v 2))) (.mul (31634859647800) (.v 3))) (.mul (71770716032200) (.sub (.v 4) (.v 5)))) (.mul (-103405575680000) (.v 6))) (.mul (-18960130144712) (.sub (.v 7) (.v 5)))) (.mul (2481229291594) (.v 8))) (.mul (1888561832192) (.add (.v 9) (.mul (25) (.v 10))))) (.mul (-5700258203520) (.v 11))) (.mul (1658929512561) (.v 12))) (.mul (4041199346005) (.v 13))) (.mul (245398450376) (.v 14))) (.mul (4003837185050) (.v 15))) (.k 0)
private noncomputable def fg73r123:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r124:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r125:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r126:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r127:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r128:FQ.R:=.le (.sub (.v 11) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r129:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r130:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r131:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r132:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r133:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r134:FQ.R:=.le (.sub (.v 11) (.k 2)) (.v 10)
private noncomputable def fg73r135:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 11) (.mul (2) (.v 5)))
private noncomputable def fg73r136:FQ.R:=.le (.mul (0) (.k 256)) (.v 15)
private noncomputable def fg73r137:FQ.R:=.le (.k 256) (.v 12)
private noncomputable def fg73r138:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r139:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r140:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r141:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r142:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def fg73r143:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r144:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def fg73r145:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r146:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def fg73r147:FQ.R:=.le (.mul (2) (.v 5)) (.v 11)
private noncomputable def fg73r148:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r149:FQ.R:=.le (.v 11) (.k 0)
private noncomputable def fg73r150:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r151:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.neg (.k 3)))
private noncomputable def fg73r152:FQ.R:=.le (.v 4) (.k 128)
private noncomputable def fg73r153:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r154:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fg73r155:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r156:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 4)
private noncomputable def fg73r157:FQ.R:=.le (.mul (256) (.add (.neg (.k 3)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r158:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fg73r159:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def fg73r160:FQ.R:=.le (.mul (2) (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r161:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-3) (.k 256))
private noncomputable def fg73r162:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def fg73r163:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def fg73r164:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 11))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r165:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r166:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r167:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def fg73r168:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 11))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r169:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def fg73r170:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def fg73r171:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def fg73r172:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def fg73r173:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def fg73r174:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r175:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def fg73r176:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r177:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r178:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fg73r179:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r180:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r181:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r182:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r183:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r184:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r185:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r186:FQ.R:=.le (.v 16) (.mul (2) (.v 4))
private noncomputable def fg73r187:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def fg73r188:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def fg73r189:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r190:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r191:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r192:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def fg73r193:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def fg73r194:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def fg73r195:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def fg73r196:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r197:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fg73r198:FQ.R:=.le (.add (.sub (.v 16) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r199:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fg73r200:FQ.R:=.le (.k 1) (.add (.v 3) (.v 0))
private noncomputable def fg73r201:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r202:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (118583215751424) (.sub (.v 0) (.v 1))) (.mul (118583215751424) (.v 1))) (.mul (-179518456319232) (.v 2))) (.mul (31634859647800) (.v 3))) (.mul (71770716032200) (.sub (.v 4) (.v 5)))) (.mul (-103405575680000) (.v 6))) (.mul (-18960130144712) (.sub (.v 7) (.v 5)))) (.mul (2481229291594) (.v 8))) (.mul (128923466526720) (.v 6))) (.mul (1888561832192) (.add (.v 9) (.mul (25) (.v 10))))) (.mul (-5700258203520) (.v 11))) (.mul (-42396406547704) (.v 12))) (.mul (1658929512561) (.v 13))) (.mul (4041199346005) (.v 14))) (.mul (245398450376) (.v 15))) (.mul (4003837185050) (.v 16))) (.k 0)
private noncomputable def fg73r203:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r204:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r205:FQ.R:=.le (.sub (.mul (2) (.v 12)) (.v 0)) (.v 4)
private noncomputable def fg73r206:FQ.R:=.le (.neg (.k 256)) (.v 14)
private noncomputable def fg73r207:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r208:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fg73r209:FQ.R:=.le (.mul (-6) (.k 256)) (.v 16)
private noncomputable def fg73r210:FQ.R:=.le (.sub (.add (.mul (2) (.v 12)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def fg73r211:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r212:FQ.R:=.le (.mul (-12) (.k 256)) (.v 15)
private noncomputable def fg73r213:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 15)
private noncomputable def fg73r214:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r215:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r216:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r217:FQ.R:=.eq (.v 12) (.k 256)
private noncomputable def fg73r218:FQ.R:=.le (.mul (6) (.k 256)) (.v 16)
private noncomputable def fg73r219:FQ.R:=.le (.mul (4) (.k 256)) (.v 14)
private noncomputable def fg73r220:FQ.R:=.le (.sub (.v 12) (.k 256)) (.v 8)
private noncomputable def fg73r221:FQ.R:=.le (.mul (9) (.k 256)) (.v 15)
private noncomputable def fg73r222:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r223:FQ.R:=.le (.mul (2) (.add (.k 90) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r224:FQ.R:=.le (.mul (0) (.k 256)) (.v 16)
private noncomputable def fg73r225:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def fg73r226:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r227:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fg73r228:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 0))
private noncomputable def fg73r229:FQ.R:=.le (.add (.v 17) (.mul (2) (.v 12))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def fg73r230:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def fg73r231:FQ.R:=.le (.add (.mul (2) (.v 12)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def fg73r232:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def fg73r233:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r234:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def fg73r235:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r236:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r237:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r238:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def fg73r239:FQ.R:=.le (.mul (-5) (.k 256)) (.v 15)
private noncomputable def fg73r240:FQ.R:=.le (.mul (-4) (.k 256)) (.v 16)
private noncomputable def fg73r241:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 14)
private noncomputable def fg73r242:FQ.R:=.le (.mul (4) (.v 12)) (.v 14)
private noncomputable def fg73r243:FQ.R:=.le (.mul (2) (.k 256)) (.v 15)
private noncomputable def fg73r244:FQ.R:=.le (.v 17) (.mul (2) (.k 256))
private noncomputable def fg73r245:FQ.R:=.le (.mul (2) (.k 256)) (.v 14)
private noncomputable def fg73r246:FQ.R:=.le (.v 17) (.mul (3) (.k 256))
private noncomputable def fg73r247:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r248:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fg73r249:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 12)) (.v 17)) (.v 4))
private noncomputable def fg73r250:FQ.R:=.le (.mul (-9) (.k 256)) (.v 15)
private noncomputable def fg73r251:FQ.R:=.le (.mul (-3) (.k 256)) (.v 16)
private noncomputable def fg73r252:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def fg73r253:FQ.R:=.le (.mul (-2) (.k 256)) (.v 16)
private noncomputable def fg73r254:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def fg73r255:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fg73r256:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def fg73r257:FQ.R:=.le (.v 17) (.k 1)
private noncomputable def fg73r258:FQ.R:=.le (.k 2) (.v 17)
private noncomputable def fg73r259:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r260:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def fg73r261:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 90))
private noncomputable def fg73r262:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def fg73r263:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def fg73r264:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 89))
private noncomputable def fg73r265:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (18) (.v 11))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r266:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def fg73r267:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r268:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def fg73r269:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def fg73r270:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def fg73r271:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def fg73r272:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def fg73r273:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def fg73r274:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def fg73r275:FQ.R:=.le (.v 9) (.k 834)
private noncomputable def fg73r276:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def fg73r277:FQ.R:=.le (.add (.k 834) (.k 1)) (.v 9)
private noncomputable def fg73r278:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def fg73r279:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r280:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r281:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 17)
private noncomputable def fg73r282:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r283:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def fg73r284:FQ.R:=.le (.mul (-8) (.k 256)) (.v 15)
private noncomputable def fg73r285:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r286:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r287:FQ.R:=.eq (.v 8) (.v 12)
private noncomputable def fg73r288:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 256))
private noncomputable def fg73r289:FQ.R:=.eq (.v 12) (.mul (2) (.k 256))
private noncomputable def fg73r290:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 256))
private noncomputable def fg73r291:FQ.R:=.le (.mul (11) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r292:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r293:FQ.R:=.le (.mul (2) (.v 12)) (.mul (3) (.v 8))
private noncomputable def fg73r294:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 256))
private noncomputable def fg73r295:FQ.R:=.eq (.v 12) (.mul (3) (.k 256))
private noncomputable def fg73r296:FQ.R:=.le (.mul (17) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r297:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def fg73r298:FQ.R:=.le (.mul (4) (.k 256)) (.v 12)
private noncomputable def fg73r299:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r300:FQ.R:=.le (.v 18) (.k 256)
private noncomputable def fg73r301:FQ.R:=.le (.sub (.v 18) (.k 256)) (.v 14)
private noncomputable def fg73r302:FQ.R:=.le (.v 18) (.mul (2) (.k 256))
private noncomputable def fg73r303:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 18)
private noncomputable def fg73r304:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r305:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def fg73r306:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 18))) (.v 15)
private noncomputable def fg73r307:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fg73r308:FQ.R:=.le (.mul (2) (.k 256)) (.v 12)
private noncomputable def fg73r309:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def fg73r310:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 12)) (.k 256))
private noncomputable def fg73r311:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 19))) (.v 15)
private noncomputable def fg73r312:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def fg73r313:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r314:FQ.R:=.le (.sub (.v 19) (.k 256)) (.v 14)
private noncomputable def fg73r315:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 17))) (.v 15)
private noncomputable def fg73r316:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 19))) (.v 16)
private noncomputable def fg73r317:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 20))) (.v 15)
private noncomputable def fg73r318:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 20)
private noncomputable def fg73r319:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r320:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 20))) (.v 16)
private noncomputable def fg73r321:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 20)
private noncomputable def fg73r322:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 20)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r0,fg73r2,fg73r3],[1,2,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r4,fg73r5],[1,1]⟩,⟨[fg73r6,fg73r7],[1,1]⟩,⟨[fg73r8,fg73r9],[-1,1]⟩,⟨[fg73r8,fg73r10],[-1,1]⟩,⟨[fg73r11,fg73r12],[1,1]⟩,⟨[fg73r13,fg73r14],[1,-1]⟩,⟨[fg73r13,fg73r15],[1,1]⟩,⟨[fg73r16,fg73r13],[-1,1]⟩,⟨[fg73r16,fg73r14],[1,-1]⟩,⟨[fg73r16,fg73r15],[1,1]⟩,⟨[fg73r17,fg73r18],[1,1]⟩,⟨[fg73r13,fg73r18],[1,1]⟩,⟨[fg73r14,fg73r15],[1,1]⟩,⟨[fg73r17,fg73r15],[1,1]⟩,⟨[fg73r13,fg73r19],[1,1]⟩,⟨[fg73r17,fg73r19],[1,1]⟩,⟨[fg73r14,fg73r19],[1,1]⟩,⟨[fg73r13,fg73r20],[1,1]⟩,⟨[fg73r17,fg73r20],[1,1]⟩,⟨[fg73r14,fg73r20],[1,1]⟩,⟨[fg73r21,fg73r22],[1,-1]⟩,⟨[fg73r22,fg73r23],[1,1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r24,fg73r25,fg73r26,fg73r27,fg73r28],[-4,4,4,4,1]⟩]
private theorem fg73k3:WidePrice73.allOkay73 5 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r29,fg73r30,fg73r31,fg73r32,fg73r33],[4,4,4,4,1]⟩,⟨[fg73r29,fg73r34,fg73r35,fg73r36,fg73r37],[4,4,4,4,1]⟩,⟨[fg73r29,fg73r38,fg73r39,fg73r40,fg73r41],[4,4,4,4,1]⟩,⟨[fg73r42,fg73r43,fg73r44,fg73r45,fg73r46,fg73r47],[1,1,1,2,-3,1]⟩,⟨[fg73r48,fg73r49,fg73r50,fg73r51,fg73r52,fg73r46],[1,1,1,2,-3,1]⟩]
private theorem fg73k4:WidePrice73.allOkay73 6 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r42,fg73r53,fg73r54,fg73r55,fg73r56,fg73r57,fg73r58,fg73r31],[3,3,1,9,1,6,-1,5]⟩,⟨[fg73r59,fg73r47,fg73r60,fg73r61,fg73r62,fg73r63,fg73r64,fg73r65],[-1,-5,-1,1,2,1,3,3]⟩]
private theorem fg73k5:WidePrice73.allOkay73 7 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r66,fg73r67,fg73r68,fg73r69,fg73r70,fg73r50,fg73r42,fg73r53,fg73r71],[2,4,1,1,1,2,51,43,-1]⟩,⟨[fg73r66,fg73r67,fg73r72,fg73r73,fg73r50,fg73r42,fg73r53,fg73r74,fg73r75],[2,4,1,1,2,51,43,1,-1]⟩,⟨[fg73r66,fg73r67,fg73r72,fg73r73,fg73r50,fg73r42,fg73r53,fg73r74,fg73r76],[2,4,1,1,2,51,43,1,1]⟩,⟨[fg73r77,fg73r78,fg73r40,fg73r79,fg73r68,fg73r80,fg73r34,fg73r81,fg73r82],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r42,fg73r83,fg73r84,fg73r85,fg73r68,fg73r86,fg73r87,fg73r88,fg73r89],[14,1,6,1,2,5,2,-1,2]⟩,⟨[fg73r59,fg73r40,fg73r63,fg73r50,fg73r90,fg73r68,fg73r62,fg73r91,fg73r92],[-4,56,24,4,8,8,8,20,-1]⟩,⟨[fg73r93,fg73r94,fg73r95,fg73r51,fg73r96,fg73r97,fg73r98,fg73r99],[4,6,8,14,6,12,12,-3]⟩]
private theorem fg73k6:WidePrice73.allOkay73 8 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r100,fg73r83,fg73r101,fg73r102,fg73r103,fg73r68,fg73r89,fg73r104,fg73r31,fg73r105],[2,4,8,8,-6,4,12,10,8,1]⟩,⟨[fg73r106,fg73r107,fg73r108,fg73r109,fg73r110,fg73r111,fg73r45,fg73r112,fg73r113,fg73r114],[1,25,42,42,50,15,20,2,5,-10]⟩,⟨[fg73r115,fg73r116,fg73r117,fg73r118,fg73r119,fg73r110,fg73r94,fg73r45,fg73r120,fg73r121],[8,412,76,164,8,152,168,336,23,16]⟩]
private theorem fg73k7:WidePrice73.allOkay73 9 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r122,fg73r123,fg73r124,fg73r125,fg73r126,fg73r109,fg73r42,fg73r127,fg73r128,fg73r31,fg73r129,fg73r130,fg73r131,fg73r132,fg73r133],[1,-31634859647800,13646347520384,50594989792512,39164238367104,2481229291594,67988225958912,1888561832192,5700258203520,14117374439680,1658929512561,4041199346005,245398450376,4003837185050,47214045804800]⟩,⟨[fg73r122,fg73r123,fg73r124,fg73r125,fg73r126,fg73r109,fg73r42,fg73r127,fg73r134,fg73r31,fg73r129,fg73r130,fg73r131,fg73r132,fg73r135],[1,-31634859647800,13646347520384,50594989792512,39164238367104,2481229291594,67988225958912,1888561832192,47214045804800,108545466049280,1658929512561,4041199346005,245398450376,4003837185050,41513787601280]⟩,⟨[fg73r122,fg73r123,fg73r124,fg73r125,fg73r126,fg73r109,fg73r42,fg73r127,fg73r134,fg73r31,fg73r130,fg73r131,fg73r136,fg73r133,fg73r137],[1,-31634859647800,13646347520384,50594989792512,39164238367104,2481229291594,67988225958912,1888561832192,5700258203520,25517890846720,4041199346005,245398450376,4003837185050,41513787601280,1658929512561]⟩,⟨[fg73r122,fg73r137,fg73r138,fg73r139,fg73r109,fg73r42,fg73r140,fg73r127,fg73r141,fg73r134,fg73r142,fg73r143,fg73r144,fg73r145,fg73r133,fg73r146],[3,4976788537683,310216727040000,158431757662464,7443687874782,355749647254272,73897284544256,5665685496576,77887684833280,17100774610560,12123598038015,736195351128,12011511555150,80544072829184,124541362803840,51619450970766]⟩,⟨[fg73r122,fg73r137,fg73r138,fg73r139,fg73r109,fg73r42,fg73r140,fg73r127,fg73r141,fg73r134,fg73r142,fg73r143,fg73r136,fg73r145,fg73r133,fg73r146],[3,4976788537683,310216727040000,158431757662464,7443687874782,355749647254272,73897284544256,5665685496576,77887684833280,17100774610560,12123598038015,736195351128,12011511555150,80544072829184,124541362803840,51619450970766]⟩,⟨[fg73r122,fg73r65,fg73r137,fg73r147,fg73r109,fg73r42,fg73r148,fg73r127,fg73r149,fg73r118,fg73r139,fg73r142,fg73r143,fg73r150,fg73r133,fg73r151],[1,103405575680000,1658929512561,26405292943744,2481229291594,15177640071424,50594989792512,1888561832192,32105551147264,179518456319232,52810585887488,4041199346005,245398450376,4003837185050,47214045804800,13202646471872]⟩,⟨[fg73r122,fg73r149,fg73r152,fg73r137,fg73r118,fg73r109,fg73r148,fg73r42,fg73r127,fg73r147,fg73r153,fg73r142,fg73r143,fg73r150,fg73r133],[1,32105551147264,50594989792512,1658929512561,179518456319232,2481229291594,50594989792512,67988225958912,1888561832192,26405292943744,103405575680000,4041199346005,245398450376,4003837185050,47214045804800]⟩,⟨[fg73r122,fg73r118,fg73r137,fg73r152,fg73r109,fg73r149,fg73r42,fg73r127,fg73r141,fg73r147,fg73r153,fg73r142,fg73r143,fg73r150,fg73r133],[1,179518456319232,1658929512561,50594989792512,2481229291594,6808056251008,67988225958912,1888561832192,50594989792512,1107798047488,103405575680000,4041199346005,245398450376,4003837185050,47214045804800]⟩,⟨[fg73r122,fg73r154,fg73r155,fg73r138,fg73r137,fg73r50,fg73r109,fg73r83,fg73r127,fg73r149,fg73r147,fg73r156,fg73r142,fg73r143,fg73r150,fg73r133,fg73r157],[3,514181404916736,221988791431424,310216727040000,4976788537683,659616523808000,7443687874782,221988791431424,5665685496576,96316653441792,79215878831232,380420549093888,12123598038015,736195351128,12011511555150,141642137414400,55497197857856]⟩,⟨[fg73r122,fg73r118,fg73r138,fg73r137,fg73r42,fg73r109,fg73r158,fg73r127,fg73r149,fg73r147,fg73r153,fg73r142,fg73r143,fg73r150,fg73r133],[1,128923466526720,50594989792512,1658929512561,169178205543936,2481229291594,50594989792512,1888561832192,32105551147264,26405292943744,52810585887488,4041199346005,245398450376,4003837185050,47214045804800]⟩,⟨[fg73r122,fg73r135,fg73r31,fg73r148,fg73r137,fg73r118,fg73r109,fg73r42,fg73r127,fg73r134,fg73r153,fg73r142,fg73r143,fg73r150,fg73r65],[1,41513787601280,30216989315072,50594989792512,1658929512561,179518456319232,2481229291594,67988225958912,1888561832192,47214045804800,52810585887488,4041199346005,245398450376,4003837185050,50594989792512]⟩,⟨[fg73r122,fg73r74,fg73r138,fg73r137,fg73r42,fg73r109,fg73r83,fg73r155,fg73r127,fg73r145,fg73r149,fg73r142,fg73r143,fg73r150,fg73r60,fg73r133,fg73r159],[1,104513373727488,103405575680000,1658929512561,66880427911424,2481229291594,51702787840000,51702787840000,1888561832192,52810585887488,5700258203520,4041199346005,245398450376,4003837185050,-183508856608256,47214045804800,13202646471872]⟩,⟨[fg73r122,fg73r138,fg73r149,fg73r137,fg73r42,fg73r109,fg73r147,fg73r127,fg73r145,fg73r160,fg73r142,fg73r143,fg73r150,fg73r133,fg73r140],[1,50594989792512,18238807676416,1658929512561,118583215751424,2481229291594,12538549472896,1888561832192,27733486941696,52810585887488,4041199346005,245398450376,4003837185050,47214045804800,50594989792512]⟩,⟨[fg73r122,fg73r138,fg73r139,fg73r109,fg73r42,fg73r140,fg73r127,fg73r141,fg73r134,fg73r129,fg73r142,fg73r143,fg73r150,fg73r145,fg73r133,fg73r161],[3,310216727040000,158431757662464,7443687874782,355749647254272,73897284544256,5665685496576,77887684833280,17100774610560,4976788537683,12123598038015,736195351128,12011511555150,80544072829184,124541362803840,39607939415616]⟩,⟨[fg73r122,fg73r138,fg73r139,fg73r109,fg73r42,fg73r140,fg73r127,fg73r141,fg73r134,fg73r129,fg73r142,fg73r143,fg73r162,fg73r145,fg73r163,fg73r133],[3,310216727040000,158431757662464,7443687874782,355749647254272,73897284544256,5665685496576,77887684833280,17100774610560,4976788537683,12123598038015,736195351128,12011511555150,80544072829184,51619450970766,124541362803840]⟩,⟨[fg73r122,fg73r138,fg73r139,fg73r109,fg73r42,fg73r140,fg73r127,fg73r141,fg73r134,fg73r129,fg73r142,fg73r143,fg73r144,fg73r145,fg73r146,fg73r133],[3,310216727040000,158431757662464,7443687874782,355749647254272,73897284544256,5665685496576,77887684833280,17100774610560,4976788537683,12123598038015,736195351128,12011511555150,80544072829184,51619450970766,124541362803840]⟩,⟨[fg73r122,fg73r137,fg73r138,fg73r139,fg73r109,fg73r42,fg73r140,fg73r127,fg73r141,fg73r134,fg73r142,fg73r143,fg73r136,fg73r145,fg73r146,fg73r133],[3,4976788537683,310216727040000,158431757662464,7443687874782,355749647254272,73897284544256,5665685496576,77887684833280,17100774610560,12123598038015,736195351128,12011511555150,80544072829184,51619450970766,124541362803840]⟩]
private theorem fg73k8:WidePrice73.allOkay73 16 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r122,fg73r164,fg73r165,fg73r40,fg73r166,fg73r167,fg73r109,fg73r134,fg73r125,fg73r168,fg73r50,fg73r169,fg73r129,fg73r142,fg73r170,fg73r171,fg73r172],[1,885983623568,69945933204992,12241079202304,2798270041344,21555769542560,2481229291594,47214045804800,93962766519040,1002578208624,17849885879808,9442809160960,1658929512561,4041199346005,245398450376,4003837185050,-26794333233870]⟩,⟨[fg73r122,fg73r137,fg73r165,fg73r40,fg73r166,fg73r167,fg73r109,fg73r134,fg73r125,fg73r168,fg73r50,fg73r169,fg73r164,fg73r142,fg73r170,fg73r136,fg73r172],[1,1658929512561,69945933204992,12241079202304,2798270041344,21555769542560,2481229291594,47214045804800,93962766519040,1002578208624,17849885879808,9442809160960,885983623568,4041199346005,245398450376,4003837185050,-26794333233870]⟩,⟨[fg73r122,fg73r164,fg73r165,fg73r134,fg73r166,fg73r169,fg73r109,fg73r168,fg73r125,fg73r167,fg73r40,fg73r129,fg73r142,fg73r170,fg73r171,fg73r50,fg73r172],[1,885983623568,69945933204992,47214045804800,2798270041344,9442809160960,2481229291594,1002578208624,93962766519040,21555769542560,12241079202304,1658929512561,4041199346005,245398450376,4003837185050,17849885879808,-26794333233870]⟩,⟨[fg73r122,fg73r137,fg73r165,fg73r134,fg73r166,fg73r169,fg73r109,fg73r168,fg73r125,fg73r167,fg73r40,fg73r164,fg73r142,fg73r170,fg73r136,fg73r50,fg73r172],[1,1658929512561,69945933204992,47214045804800,2798270041344,9442809160960,2481229291594,1002578208624,93962766519040,21555769542560,12241079202304,885983623568,4041199346005,245398450376,4003837185050,17849885879808,-26794333233870]⟩,⟨[fg73r122,fg73r173,fg73r174,fg73r138,fg73r124,fg73r65,fg73r109,fg73r175,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r118,fg73r133,fg73r172],[3,1888561832192,236770251826176,56656854965760,101774902696704,142342160216576,7443687874782,265098679309056,96316653441792,79215878831232,4976788537683,12123598038015,736195351128,12011511555150,481898513991936,141642137414400,-108886432885034]⟩,⟨[fg73r122,fg73r137,fg73r174,fg73r138,fg73r124,fg73r65,fg73r109,fg73r175,fg73r149,fg73r147,fg73r173,fg73r142,fg73r170,fg73r136,fg73r118,fg73r133,fg73r172],[3,4976788537683,236770251826176,56656854965760,101774902696704,142342160216576,7443687874782,265098679309056,96316653441792,79215878831232,1888561832192,12123598038015,736195351128,12011511555150,481898513991936,141642137414400,-108886432885034]⟩,⟨[fg73r122,fg73r173,fg73r42,fg73r138,fg73r176,fg73r177,fg73r109,fg73r175,fg73r145,fg73r149,fg73r129,fg73r142,fg73r170,fg73r171,fg73r178,fg73r133,fg73r172],[3,1888561832192,560237008155648,300773917879040,575315406349056,79349693416192,7443687874782,265098679309056,158431757662464,17100774610560,4976788537683,12123598038015,736195351128,12011511555150,236770251826176,141642137414400,-108886432885034]⟩,⟨[fg73r122,fg73r137,fg73r42,fg73r138,fg73r176,fg73r177,fg73r109,fg73r175,fg73r145,fg73r149,fg73r173,fg73r142,fg73r170,fg73r136,fg73r178,fg73r133,fg73r172],[3,4976788537683,560237008155648,300773917879040,575315406349056,79349693416192,7443687874782,265098679309056,158431757662464,17100774610560,1888561832192,12123598038015,736195351128,12011511555150,236770251826176,141642137414400,-108886432885034]⟩,⟨[fg73r122,fg73r179,fg73r125,fg73r68,fg73r40,fg73r109,fg73r165,fg73r174,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r133,fg73r172],[1,944280916096,99202037320576,517866221056,15039349243648,2481229291594,8049807437696,9442809160960,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r137,fg73r125,fg73r68,fg73r40,fg73r109,fg73r165,fg73r174,fg73r149,fg73r147,fg73r179,fg73r142,fg73r170,fg73r136,fg73r133,fg73r172],[1,1658929512561,99202037320576,517866221056,15039349243648,2481229291594,8049807437696,9442809160960,32105551147264,26405292943744,944280916096,4041199346005,245398450376,4003837185050,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r40,fg73r174,fg73r68,fg73r109,fg73r50,fg73r180,fg73r125,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r133,fg73r172],[1,15039349243648,9442809160960,51060314883072,2481229291594,16099614875392,944280916096,107251844758272,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r174,fg73r181,fg73r40,fg73r125,fg73r109,fg73r126,fg73r68,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r133,fg73r172],[1,9442809160960,944280916096,13646347520384,69480608114432,2481229291594,20278620045184,14682079962496,11826931102080,6126672898560,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r182,fg73r183,fg73r68,fg73r40,fg73r109,fg73r126,fg73r169,fg73r125,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r133,fg73r172],[1,354105343536,590175572560,14091904389936,19548103245984,2481229291594,7294757448864,7082106870720,78923417275392,14187633392320,8487375188800,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r184,fg73r125,fg73r109,fg73r126,fg73r174,fg73r68,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r40,fg73r133,fg73r172],[3,472140458048,208441824343296,7443687874782,60835860135552,18885618321920,53489049048448,35480793306240,18380018695680,4976788537683,12123598038015,736195351128,12011511555150,40939042561152,141642137414400,-52054572218730]⟩,⟨[fg73r122,fg73r185,fg73r125,fg73r174,fg73r68,fg73r109,fg73r126,fg73r40,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r133,fg73r172],[3,236070229024,227327442665216,9442809160960,53489049048448,7443687874782,41950241813632,59824660883072,54366411628160,37265637017600,4976788537683,12123598038015,736195351128,12011511555150,141642137414400,-52054572218730]⟩,⟨[fg73r122,fg73r42,fg73r50,fg73r40,fg73r68,fg73r109,fg73r186,fg73r180,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r125,fg73r133,fg73r172],[1,9442809160960,16099614875392,15039349243648,51060314883072,2481229291594,9442809160960,944280916096,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,107251844758272,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r124,fg73r68,fg73r42,fg73r186,fg73r125,fg73r109,fg73r118,fg73r187,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r133,fg73r172],[1,52810585887488,9442809160960,47214045804800,28328427482880,31709371470592,2481229291594,116099713378048,944280916096,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r182,fg73r183,fg73r186,fg73r68,fg73r109,fg73r169,fg73r125,fg73r126,fg73r149,fg73r31,fg73r129,fg73r142,fg73r170,fg73r171,fg73r133,fg73r172],[1,354105343536,590175572560,13032068830656,7575869974608,2481229291594,20114175701376,78923417275392,778723033536,5700258203520,9089387283712,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r184,fg73r186,fg73r125,fg73r68,fg73r109,fg73r169,fg73r42,fg73r126,fg73r149,fg73r40,fg73r129,fg73r142,fg73r170,fg73r171,fg73r133,fg73r172],[3,472140458048,37265637017600,208441824343296,44299039700608,7443687874782,18380018695680,18885618321920,51645850787712,17100774610560,13369014517632,4976788537683,12123598038015,736195351128,12011511555150,141642137414400,-52054572218730]⟩,⟨[fg73r122,fg73r185,fg73r186,fg73r42,fg73r125,fg73r40,fg73r109,fg73r118,fg73r188,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r133,fg73r172],[3,236070229024,20981616395776,20981616395776,215788635430400,96005499079296,7443687874782,106978098096896,5769403617408,96316653441792,79215878831232,4976788537683,12123598038015,736195351128,12011511555150,141642137414400,-52054572218730]⟩,⟨[fg73r122,fg73r137,fg73r124,fg73r42,fg73r125,fg73r109,fg73r118,fg73r65,fg73r149,fg73r147,fg73r182,fg73r142,fg73r170,fg73r136,fg73r174,fg73r133,fg73r172],[1,1658929512561,52810585887488,18885618321920,31709371470592,2481229291594,116099713378048,14164213741440,32105551147264,26405292943744,944280916096,4041199346005,245398450376,4003837185050,28328427482880,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r182,fg73r176,fg73r138,fg73r125,fg73r109,fg73r42,fg73r147,fg73r145,fg73r149,fg73r129,fg73r142,fg73r170,fg73r171,fg73r178,fg73r133,fg73r172],[1,944280916096,109467440853248,66974799628928,31709371470592,2481229291594,114188845433728,1842836069184,49124913749120,7543094272704,1658929512561,4041199346005,245398450376,4003837185050,28328427482880,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r137,fg73r176,fg73r138,fg73r125,fg73r109,fg73r42,fg73r147,fg73r145,fg73r149,fg73r182,fg73r142,fg73r170,fg73r136,fg73r178,fg73r133,fg73r172],[1,1658929512561,109467440853248,66974799628928,31709371470592,2481229291594,114188845433728,1842836069184,49124913749120,7543094272704,944280916096,4041199346005,245398450376,4003837185050,28328427482880,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r189,fg73r147,fg73r126,fg73r125,fg73r109,fg73r188,fg73r50,fg73r149,fg73r129,fg73r142,fg73r170,fg73r171,fg73r133,fg73r172],[1,944280916096,6644539119616,19760753824128,78923417275392,2481229291594,14164213741440,17849885879808,12344797323136,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r137,fg73r147,fg73r126,fg73r125,fg73r109,fg73r188,fg73r50,fg73r149,fg73r189,fg73r142,fg73r170,fg73r136,fg73r133,fg73r172],[1,1658929512561,6644539119616,19760753824128,78923417275392,2481229291594,14164213741440,17849885879808,12344797323136,944280916096,4041199346005,245398450376,4003837185050,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r174,fg73r50,fg73r40,fg73r109,fg73r180,fg73r68,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r125,fg73r133,fg73r172],[1,9442809160960,16099614875392,15039349243648,2481229291594,944280916096,51060314883072,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,107251844758272,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r181,fg73r125,fg73r40,fg73r68,fg73r109,fg73r174,fg73r126,fg73r149,fg73r50,fg73r129,fg73r142,fg73r170,fg73r171,fg73r133,fg73r172],[1,944280916096,69480608114432,7519674621824,20808752861056,2481229291594,9442809160960,26405292943744,5700258203520,12253345797120,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r190,fg73r183,fg73r68,fg73r40,fg73r109,fg73r125,fg73r42,fg73r126,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r133,fg73r172],[11,2832842748288,7554247328768,241766757455616,225652296011904,27293522207534,839829162546432,28328427482880,147522347209344,205638715410560,142935875171840,18248224638171,44453192806055,2699382954136,44042209035550,519354503852800,-190866764802010]⟩,⟨[fg73r122,fg73r184,fg73r68,fg73r40,fg73r109,fg73r125,fg73r174,fg73r126,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r133,fg73r172],[3,472140458048,53489049048448,40939042561152,7443687874782,208441824343296,18885618321920,60835860135552,35480793306240,18380018695680,4976788537683,12123598038015,736195351128,12011511555150,141642137414400,-52054572218730]⟩,⟨[fg73r122,fg73r185,fg73r68,fg73r125,fg73r109,fg73r174,fg73r40,fg73r126,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r133,fg73r172],[3,236070229024,53489049048448,227327442665216,7443687874782,9442809160960,59824660883072,41950241813632,54366411628160,37265637017600,4976788537683,12123598038015,736195351128,12011511555150,141642137414400,-52054572218730]⟩,⟨[fg73r122,fg73r137,fg73r173,fg73r42,fg73r118,fg73r109,fg73r124,fg73r65,fg73r149,fg73r147,fg73r190,fg73r142,fg73r170,fg73r136,fg73r174,fg73r133,fg73r172],[25,41473237814025,1010310862208,190606240224640,4487961407980800,62030732289850,848124189139200,1621505865504320,802638778681600,660132323593600,22091556609088,101029983650125,6134961259400,100095929626250,1752169865793920,1180351145120000,-428736547511710]⟩,⟨[fg73r122,fg73r190,fg73r173,fg73r138,fg73r42,fg73r109,fg73r176,fg73r177,fg73r145,fg73r149,fg73r129,fg73r142,fg73r170,fg73r171,fg73r178,fg73r133,fg73r172],[25,22091556609088,1010310862208,2469630054643520,5110472866812160,62030732289850,4352463920727040,698066706150080,1320264647187200,142506455088000,41473237814025,101029983650125,6134961259400,100095929626250,1752169865793920,1180351145120000,-428736547511710]⟩]
private theorem fg73k9:WidePrice73.allOkay73 17 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r122,fg73r137,fg73r173,fg73r138,fg73r42,fg73r109,fg73r176,fg73r177,fg73r145,fg73r149,fg73r190,fg73r142,fg73r170,fg73r136,fg73r178,fg73r133,fg73r172],[25,41473237814025,1010310862208,2469630054643520,5110472866812160,62030732289850,4352463920727040,698066706150080,1320264647187200,142506455088000,22091556609088,101029983650125,6134961259400,100095929626250,1752169865793920,1180351145120000,-428736547511710]⟩,⟨[fg73r122,fg73r50,fg73r40,fg73r109,fg73r174,fg73r180,fg73r68,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r125,fg73r133,fg73r172],[1,16099614875392,15039349243648,2481229291594,9442809160960,944280916096,51060314883072,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,107251844758272,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r181,fg73r68,fg73r40,fg73r174,fg73r109,fg73r126,fg73r125,fg73r149,fg73r50,fg73r129,fg73r142,fg73r170,fg73r171,fg73r133,fg73r172],[1,944280916096,20808752861056,7519674621824,9442809160960,2481229291594,26405292943744,69480608114432,5700258203520,12253345797120,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r191,fg73r183,fg73r126,fg73r109,fg73r125,fg73r40,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r68,fg73r133,fg73r172],[5,1416421374144,3304983206336,54179054421120,12406146457970,394617086376960,115445783406720,106348701315200,77847410297600,8294647562805,20205996730025,1226992251880,20019185925250,104099529585600,236070229024000,-86757620364550]⟩,⟨[fg73r122,fg73r184,fg73r40,fg73r118,fg73r174,fg73r109,fg73r125,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r124,fg73r133,fg73r172],[3,472140458048,94428091609600,121671720271104,18885618321920,7443687874782,208441824343296,96316653441792,79215878831232,4976788537683,12123598038015,736195351128,12011511555150,7346811087104,141642137414400,-52054572218730]⟩,⟨[fg73r122,fg73r185,fg73r125,fg73r68,fg73r174,fg73r109,fg73r40,fg73r149,fg73r147,fg73r129,fg73r142,fg73r170,fg73r171,fg73r126,fg73r133,fg73r172],[3,236070229024,227327442665216,53489049048448,9442809160960,7443687874782,59824660883072,54366411628160,37265637017600,4976788537683,12123598038015,736195351128,12011511555150,41950241813632,141642137414400,-52054572218730]⟩,⟨[fg73r122,fg73r137,fg73r125,fg73r118,fg73r109,fg73r124,fg73r65,fg73r149,fg73r147,fg73r191,fg73r142,fg73r170,fg73r136,fg73r174,fg73r133,fg73r172],[1,1658929512561,12823753148672,153870950021888,2481229291594,33924967565568,51935450385280,32105551147264,26405292943744,944280916096,4041199346005,245398450376,4003837185050,66099664126720,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r191,fg73r125,fg73r138,fg73r42,fg73r109,fg73r176,fg73r177,fg73r145,fg73r149,fg73r129,fg73r142,fg73r170,fg73r171,fg73r178,fg73r133,fg73r172],[1,944280916096,12823753148672,85860417950848,167160028261120,2481229291594,166124295819008,15199946183552,52810585887488,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,66099664126720,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r137,fg73r125,fg73r138,fg73r42,fg73r109,fg73r176,fg73r177,fg73r145,fg73r149,fg73r191,fg73r142,fg73r170,fg73r136,fg73r178,fg73r133,fg73r172],[1,1658929512561,12823753148672,85860417950848,167160028261120,2481229291594,166124295819008,15199946183552,52810585887488,5700258203520,944280916096,4041199346005,245398450376,4003837185050,66099664126720,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r164,fg73r165,fg73r40,fg73r166,fg73r169,fg73r109,fg73r134,fg73r168,fg73r50,fg73r167,fg73r129,fg73r142,fg73r192,fg73r193,fg73r125,fg73r194],[1,885983623568,69945933204992,12241079202304,2798270041344,9442809160960,2481229291594,47214045804800,1002578208624,17849885879808,21555769542560,1658929512561,4041199346005,245398450376,4003837185050,93962766519040,-26794333233870]⟩,⟨[fg73r122,fg73r164,fg73r165,fg73r167,fg73r166,fg73r50,fg73r109,fg73r168,fg73r125,fg73r40,fg73r169,fg73r129,fg73r142,fg73r192,fg73r193,fg73r134,fg73r194],[1,885983623568,69945933204992,21555769542560,2798270041344,17849885879808,2481229291594,1002578208624,93962766519040,12241079202304,9442809160960,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,-26794333233870]⟩,⟨[fg73r122,fg73r173,fg73r174,fg73r138,fg73r124,fg73r65,fg73r109,fg73r175,fg73r149,fg73r147,fg73r129,fg73r142,fg73r192,fg73r193,fg73r118,fg73r133,fg73r194],[3,1888561832192,236770251826176,56656854965760,101774902696704,142342160216576,7443687874782,265098679309056,96316653441792,79215878831232,4976788537683,12123598038015,736195351128,12011511555150,481898513991936,141642137414400,-108886432885034]⟩,⟨[fg73r122,fg73r173,fg73r42,fg73r138,fg73r176,fg73r177,fg73r109,fg73r175,fg73r145,fg73r149,fg73r129,fg73r142,fg73r192,fg73r193,fg73r178,fg73r133,fg73r194],[3,1888561832192,560237008155648,300773917879040,575315406349056,79349693416192,7443687874782,265098679309056,158431757662464,17100774610560,4976788537683,12123598038015,736195351128,12011511555150,236770251826176,141642137414400,-108886432885034]⟩,⟨[fg73r122,fg73r179,fg73r125,fg73r68,fg73r40,fg73r109,fg73r165,fg73r174,fg73r149,fg73r147,fg73r129,fg73r142,fg73r192,fg73r193,fg73r133,fg73r194],[1,944280916096,99202037320576,517866221056,15039349243648,2481229291594,8049807437696,9442809160960,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r182,fg73r124,fg73r42,fg73r125,fg73r109,fg73r118,fg73r65,fg73r149,fg73r147,fg73r129,fg73r142,fg73r192,fg73r193,fg73r174,fg73r133,fg73r194],[1,944280916096,52810585887488,18885618321920,31709371470592,2481229291594,116099713378048,14164213741440,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,28328427482880,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r182,fg73r176,fg73r138,fg73r125,fg73r109,fg73r42,fg73r147,fg73r145,fg73r149,fg73r129,fg73r142,fg73r192,fg73r193,fg73r178,fg73r133,fg73r194],[1,944280916096,109467440853248,66974799628928,31709371470592,2481229291594,114188845433728,1842836069184,49124913749120,7543094272704,1658929512561,4041199346005,245398450376,4003837185050,28328427482880,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r189,fg73r147,fg73r126,fg73r125,fg73r109,fg73r188,fg73r50,fg73r149,fg73r129,fg73r142,fg73r192,fg73r193,fg73r133,fg73r194],[1,944280916096,6644539119616,19760753824128,78923417275392,2481229291594,14164213741440,17849885879808,12344797323136,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r190,fg73r173,fg73r42,fg73r118,fg73r109,fg73r124,fg73r65,fg73r149,fg73r147,fg73r129,fg73r142,fg73r192,fg73r193,fg73r174,fg73r133,fg73r194],[25,22091556609088,1010310862208,190606240224640,4487961407980800,62030732289850,848124189139200,1621505865504320,802638778681600,660132323593600,41473237814025,101029983650125,6134961259400,100095929626250,1752169865793920,1180351145120000,-428736547511710]⟩,⟨[fg73r122,fg73r190,fg73r173,fg73r138,fg73r42,fg73r109,fg73r176,fg73r177,fg73r145,fg73r149,fg73r129,fg73r142,fg73r192,fg73r193,fg73r178,fg73r133,fg73r194],[25,22091556609088,1010310862208,2469630054643520,5110472866812160,62030732289850,4352463920727040,698066706150080,1320264647187200,142506455088000,41473237814025,101029983650125,6134961259400,100095929626250,1752169865793920,1180351145120000,-428736547511710]⟩,⟨[fg73r122,fg73r191,fg73r125,fg73r118,fg73r109,fg73r124,fg73r65,fg73r149,fg73r147,fg73r129,fg73r142,fg73r192,fg73r193,fg73r174,fg73r133,fg73r194],[1,944280916096,12823753148672,153870950021888,2481229291594,33924967565568,51935450385280,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,66099664126720,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r191,fg73r125,fg73r138,fg73r42,fg73r109,fg73r176,fg73r177,fg73r145,fg73r149,fg73r129,fg73r142,fg73r192,fg73r193,fg73r178,fg73r133,fg73r194],[1,944280916096,12823753148672,85860417950848,167160028261120,2481229291594,166124295819008,15199946183552,52810585887488,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,66099664126720,47214045804800,-17351524072910]⟩,⟨[fg73r122,fg73r164,fg73r165,fg73r40,fg73r166,fg73r169,fg73r109,fg73r134,fg73r168,fg73r50,fg73r167,fg73r129,fg73r142,fg73r195,fg73r193,fg73r125,fg73r196],[1,885983623568,69945933204992,12241079202304,2798270041344,9442809160960,2481229291594,47214045804800,1002578208624,17849885879808,21555769542560,1658929512561,4041199346005,245398450376,4003837185050,93962766519040,26794333233870]⟩,⟨[fg73r122,fg73r164,fg73r165,fg73r167,fg73r166,fg73r50,fg73r109,fg73r168,fg73r125,fg73r40,fg73r169,fg73r129,fg73r142,fg73r195,fg73r193,fg73r134,fg73r196],[1,885983623568,69945933204992,21555769542560,2798270041344,17849885879808,2481229291594,1002578208624,93962766519040,12241079202304,9442809160960,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,26794333233870]⟩,⟨[fg73r122,fg73r173,fg73r174,fg73r138,fg73r124,fg73r65,fg73r109,fg73r175,fg73r149,fg73r147,fg73r129,fg73r142,fg73r195,fg73r193,fg73r118,fg73r133,fg73r196],[3,1888561832192,236770251826176,56656854965760,101774902696704,142342160216576,7443687874782,265098679309056,96316653441792,79215878831232,4976788537683,12123598038015,736195351128,12011511555150,481898513991936,141642137414400,108886432885034]⟩,⟨[fg73r122,fg73r173,fg73r42,fg73r138,fg73r176,fg73r177,fg73r109,fg73r175,fg73r145,fg73r149,fg73r129,fg73r142,fg73r195,fg73r193,fg73r178,fg73r133,fg73r196],[3,1888561832192,560237008155648,300773917879040,575315406349056,79349693416192,7443687874782,265098679309056,158431757662464,17100774610560,4976788537683,12123598038015,736195351128,12011511555150,236770251826176,141642137414400,108886432885034]⟩,⟨[fg73r122,fg73r179,fg73r125,fg73r68,fg73r40,fg73r109,fg73r165,fg73r174,fg73r149,fg73r147,fg73r129,fg73r142,fg73r195,fg73r193,fg73r133,fg73r196],[1,944280916096,99202037320576,517866221056,15039349243648,2481229291594,8049807437696,9442809160960,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,17351524072910]⟩,⟨[fg73r122,fg73r182,fg73r124,fg73r42,fg73r125,fg73r109,fg73r118,fg73r65,fg73r149,fg73r147,fg73r129,fg73r142,fg73r195,fg73r193,fg73r174,fg73r133,fg73r196],[1,944280916096,52810585887488,18885618321920,31709371470592,2481229291594,116099713378048,14164213741440,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,28328427482880,47214045804800,17351524072910]⟩,⟨[fg73r122,fg73r182,fg73r176,fg73r138,fg73r125,fg73r109,fg73r42,fg73r147,fg73r145,fg73r149,fg73r129,fg73r142,fg73r195,fg73r193,fg73r178,fg73r133,fg73r196],[1,944280916096,109467440853248,66974799628928,31709371470592,2481229291594,114188845433728,1842836069184,49124913749120,7543094272704,1658929512561,4041199346005,245398450376,4003837185050,28328427482880,47214045804800,17351524072910]⟩,⟨[fg73r122,fg73r189,fg73r147,fg73r126,fg73r125,fg73r109,fg73r188,fg73r50,fg73r149,fg73r129,fg73r142,fg73r195,fg73r193,fg73r133,fg73r196],[1,944280916096,6644539119616,19760753824128,78923417275392,2481229291594,14164213741440,17849885879808,12344797323136,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,17351524072910]⟩,⟨[fg73r122,fg73r190,fg73r173,fg73r42,fg73r118,fg73r109,fg73r124,fg73r65,fg73r149,fg73r147,fg73r129,fg73r142,fg73r195,fg73r193,fg73r174,fg73r133,fg73r196],[25,22091556609088,1010310862208,190606240224640,4487961407980800,62030732289850,848124189139200,1621505865504320,802638778681600,660132323593600,41473237814025,101029983650125,6134961259400,100095929626250,1752169865793920,1180351145120000,428736547511710]⟩,⟨[fg73r122,fg73r190,fg73r173,fg73r138,fg73r42,fg73r109,fg73r176,fg73r177,fg73r145,fg73r149,fg73r129,fg73r142,fg73r195,fg73r193,fg73r178,fg73r133,fg73r196],[25,22091556609088,1010310862208,2469630054643520,5110472866812160,62030732289850,4352463920727040,698066706150080,1320264647187200,142506455088000,41473237814025,101029983650125,6134961259400,100095929626250,1752169865793920,1180351145120000,428736547511710]⟩,⟨[fg73r122,fg73r191,fg73r125,fg73r118,fg73r109,fg73r124,fg73r65,fg73r149,fg73r147,fg73r129,fg73r142,fg73r195,fg73r193,fg73r174,fg73r133,fg73r196],[1,944280916096,12823753148672,153870950021888,2481229291594,33924967565568,51935450385280,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,66099664126720,47214045804800,17351524072910]⟩]
private theorem fg73k10:WidePrice73.allOkay73 17 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r122,fg73r191,fg73r125,fg73r138,fg73r42,fg73r109,fg73r176,fg73r177,fg73r145,fg73r149,fg73r129,fg73r142,fg73r195,fg73r193,fg73r178,fg73r133,fg73r196],[1,944280916096,12823753148672,85860417950848,167160028261120,2481229291594,166124295819008,15199946183552,52810585887488,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,66099664126720,47214045804800,17351524072910]⟩,⟨[fg73r122,fg73r138,fg73r42,fg73r155,fg73r137,fg73r109,fg73r83,fg73r188,fg73r197,fg73r149,fg73r147,fg73r198,fg73r142,fg73r143,fg73r150,fg73r65,fg73r133,fg73r159],[3,253078689171200,219084576191744,71369169946624,4976788537683,7443687874782,71369169946624,218469556615936,5665685496576,96316653441792,79215878831232,431273427735296,12123598038015,736195351128,12011511555150,51472352372224,141642137414400,94225328569600]⟩,⟨[fg73r122,fg73r182,fg73r42,fg73r155,fg73r137,fg73r109,fg73r83,fg73r188,fg73r118,fg73r149,fg73r147,fg73r198,fg73r142,fg73r143,fg73r150,fg73r65,fg73r133,fg73r159],[3,2832842748288,56656854965760,60037798953472,4976788537683,7443687874782,60037798953472,218469556615936,298404173143808,96316653441792,79215878831232,521924395680512,12123598038015,736195351128,12011511555150,296052513298560,141642137414400,94225328569600]⟩,⟨[fg73r122,fg73r65,fg73r118,fg73r155,fg73r137,fg73r109,fg73r83,fg73r190,fg73r188,fg73r149,fg73r147,fg73r198,fg73r142,fg73r143,fg73r150,fg73r42,fg73r133,fg73r159],[3,296052513298560,260632936499968,69480608114432,4976788537683,7443687874782,69480608114432,2832842748288,171255510811136,96316653441792,79215878831232,569138441485312,12123598038015,736195351128,12011511555150,28328427482880,141642137414400,110750244601280]⟩,⟨[fg73r122,fg73r65,fg73r42,fg73r155,fg73r137,fg73r109,fg73r83,fg73r191,fg73r188,fg73r149,fg73r147,fg73r198,fg73r142,fg73r143,fg73r150,fg73r138,fg73r133,fg73r159],[1,24396937814144,74287233285376,26307805758464,1658929512561,2481229291594,26307805758464,944280916096,60232773324032,32105551147264,26405292943744,186565210774784,4041199346005,245398450376,4003837185050,74287233285376,47214045804800,37703648963840]⟩,⟨[fg73r122,fg73r199,fg73r153,fg73r137,fg73r134,fg73r109,fg73r200,fg73r164,fg73r147,fg73r118,fg73r138,fg73r142,fg73r143,fg73r150,fg73r201,fg73r65,fg73r159],[1,9442809160960,15039349243648,1658929512561,47214045804800,2481229291594,163908699724032,1888561832192,7519674621824,134192972346624,45325483972608,4041199346005,245398450376,4003837185050,18885618321920,33597933302784,9442809160960]⟩,⟨[fg73r202,fg73r155,fg73r203,fg73r204,fg73r42,fg73r177,fg73r109,fg73r83,fg73r205,fg73r127,fg73r145,fg73r134,fg73r130,fg73r206,fg73r207,fg73r208,fg73r133,fg73r137],[1,16864996597504,4216249149376,25517890846720,57560527515648,33729993195008,2481229291594,16864996597504,69675582484992,1888561832192,52810585887488,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,41513787601280,96954758422280]⟩,⟨[fg73r202,fg73r155,fg73r203,fg73r204,fg73r42,fg73r177,fg73r109,fg73r83,fg73r205,fg73r127,fg73r145,fg73r134,fg73r130,fg73r206,fg73r207,fg73r209,fg73r133,fg73r137],[1,16864996597504,212411964326,25517890846720,57560527515648,33729993195008,2481229291594,16864996597504,69675582484992,1888561832192,52810585887488,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,41513787601280,96954758422280]⟩,⟨[fg73r202,fg73r155,fg73r203,fg73r204,fg73r205,fg73r42,fg73r177,fg73r109,fg73r83,fg73r127,fg73r145,fg73r134,fg73r130,fg73r206,fg73r207,fg73r209,fg73r133,fg73r137],[1,16864996597504,212411964326,25517890846720,69675582484992,57560527515648,33729993195008,2481229291594,16864996597504,1888561832192,52810585887488,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,41513787601280,96954758422280]⟩,⟨[fg73r202,fg73r155,fg73r210,fg73r177,fg73r42,fg73r109,fg73r83,fg73r204,fg73r205,fg73r127,fg73r145,fg73r134,fg73r130,fg73r206,fg73r207,fg73r208,fg73r133,fg73r137],[1,16864996597504,8432498298752,33729993195008,57560527515648,2481229291594,16864996597504,25517890846720,61243084186240,1888561832192,52810585887488,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,41513787601280,96954758422280]⟩,⟨[fg73r202,fg73r155,fg73r211,fg73r204,fg73r42,fg73r177,fg73r109,fg73r83,fg73r210,fg73r127,fg73r145,fg73r134,fg73r130,fg73r206,fg73r207,fg73r209,fg73r133,fg73r137],[1,16864996597504,34625379278170,25517890846720,57560527515648,33729993195008,2481229291594,16864996597504,69675582484992,1888561832192,52810585887488,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,41513787601280,96954758422280]⟩,⟨[fg73r202,fg73r155,fg73r172,fg73r177,fg73r42,fg73r109,fg73r83,fg73r204,fg73r205,fg73r127,fg73r145,fg73r134,fg73r130,fg73r206,fg73r212,fg73r209,fg73r133,fg73r137],[1,16864996597504,523783386802,33729993195008,57560527515648,2481229291594,16864996597504,25517890846720,69675582484992,1888561832192,52810585887488,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,41513787601280,96954758422280]⟩,⟨[fg73r202,fg73r127,fg73r155,fg73r205,fg73r204,fg73r42,fg73r109,fg73r83,fg73r137,fg73r177,fg73r145,fg73r134,fg73r130,fg73r131,fg73r213,fg73r209,fg73r133,fg73r214],[1,1888561832192,16864996597504,69675582484992,25517890846720,57560527515648,2481229291594,16864996597504,96954758422280,33729993195008,52810585887488,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,41513787601280,212411964326]⟩,⟨[fg73r202,fg73r127,fg73r155,fg73r205,fg73r204,fg73r42,fg73r109,fg73r83,fg73r137,fg73r177,fg73r145,fg73r134,fg73r130,fg73r206,fg73r213,fg73r209,fg73r133,fg73r196],[1,1888561832192,16864996597504,69675582484992,25517890846720,57560527515648,2481229291594,16864996597504,96954758422280,33729993195008,52810585887488,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,41513787601280,212411964326]⟩,⟨[fg73r202,fg73r215,fg73r216,fg73r68,fg73r118,fg73r217,fg73r40,fg73r42,fg73r127,fg73r128,fg73r130,fg73r218,fg73r219,fg73r166,fg73r220,fg73r133,fg73r221],[1,2095133547208,8432498298752,25517890846720,179518456319232,39915177256110,29137533038976,35882674811648,1888561832192,5700258203520,1658929512561,4003837185050,4041199346005,32105551147264,2481229291594,47214045804800,245398450376]⟩,⟨[fg73r202,fg73r215,fg73r216,fg73r68,fg73r135,fg73r118,fg73r217,fg73r42,fg73r127,fg73r134,fg73r31,fg73r130,fg73r218,fg73r219,fg73r40,fg73r220,fg73r221],[1,2095133547208,8432498298752,25517890846720,41513787601280,179518456319232,39915177256110,67988225958912,1888561832192,47214045804800,30216989315072,1658929512561,4003837185050,4041199346005,61243084186240,2481229291594,245398450376]⟩,⟨[fg73r202,fg73r155,fg73r215,fg73r217,fg73r83,fg73r42,fg73r204,fg73r127,fg73r145,fg73r149,fg73r130,fg73r218,fg73r219,fg73r222,fg73r60,fg73r220,fg73r133,fg73r221],[1,16864996597504,2095133547208,39915177256110,16864996597504,93506116805632,25517890846720,1888561832192,52810585887488,5700258203520,1658929512561,4003837185050,4041199346005,69675582484992,-105621171774976,2481229291594,47214045804800,245398450376]⟩,⟨[fg73r202,fg73r127,fg73r223,fg73r155,fg73r118,fg73r217,fg73r68,fg73r201,fg73r83,fg73r42,fg73r128,fg73r130,fg73r206,fg73r136,fg73r224,fg73r220,fg73r133,fg73r225],[1,1888561832192,69675582484992,16864996597504,112058469929216,39915177256110,95193473331712,64211102294528,16864996597504,67988225958912,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,2481229291594,47214045804800,523783386802]⟩,⟨[fg73r202,fg73r204,fg73r226,fg73r127,fg73r65,fg73r220,fg73r217,fg73r83,fg73r31,fg73r135,fg73r134,fg73r130,fg73r206,fg73r136,fg73r224,fg73r155,fg73r42,fg73r225],[1,112058469929216,69675582484992,1888561832192,16864996597504,2481229291594,39915177256110,16864996597504,30216989315072,41513787601280,47214045804800,1658929512561,4041199346005,245398450376,4003837185050,16864996597504,180046695888128,523783386802]⟩]
private theorem fg73k11:WidePrice73.allOkay73 17 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r122,fg73r118,fg73r65,fg73r137,fg73r227,fg73r109,fg73r175,fg73r42,fg73r127,fg73r149,fg73r147,fg73r156,fg73r142,fg73r143,fg73r150,fg73r228,fg73r133,fg73r157],[1,179518456319232,103405575680000,1658929512561,50594989792512,2481229291594,50594989792512,118583215751424,1888561832192,32105551147264,26405292943744,154000565472512,4041199346005,245398450376,4003837185050,50594989792512,47214045804800,25297494896256]⟩,⟨[fg73r202,fg73r229,fg73r155,fg73r205,fg73r42,fg73r230,fg73r109,fg73r83,fg73r204,fg73r177,fg73r127,fg73r145,fg73r134,fg73r130,fg73r206,fg73r207,fg73r208,fg73r133,fg73r137],[5,50594989792512,101189979585024,264052929437440,355262623968256,50594989792512,12406146457970,101189979585024,127589454233600,202379959170048,9442809160960,112267960059904,28501291017600,8294647562805,20205996730025,1226992251880,20019185925250,207568938006400,417313805721384]⟩,⟨[fg73r202,fg73r211,fg73r231,fg73r204,fg73r155,fg73r42,fg73r109,fg73r83,fg73r68,fg73r230,fg73r127,fg73r134,fg73r31,fg73r130,fg73r206,fg73r207,fg73r208,fg73r133,fg73r137],[5,13756545495616,209026747454976,72563272251136,154000565472512,203477654590720,12406146457970,154000565472512,55026181982464,209026747454976,9442809160960,28501291017600,363027312927488,8294647562805,20205996730025,1226992251880,20019185925250,207568938006400,206071462171432]⟩,⟨[fg73r202,fg73r155,fg73r211,fg73r204,fg73r68,fg73r42,fg73r109,fg73r83,fg73r230,fg73r231,fg73r127,fg73r134,fg73r31,fg73r130,fg73r206,fg73r207,fg73r209,fg73r133,fg73r137],[5,154000565472512,33775731420866,72563272251136,55026181982464,203477654590720,12406146457970,154000565472512,209026747454976,209026747454976,9442809160960,28501291017600,363027312927488,8294647562805,20205996730025,1226992251880,20019185925250,207568938006400,206071462171432]⟩,⟨[fg73r202,fg73r155,fg73r172,fg73r204,fg73r68,fg73r42,fg73r109,fg73r83,fg73r230,fg73r231,fg73r127,fg73r134,fg73r31,fg73r130,fg73r206,fg73r212,fg73r209,fg73r133,fg73r137],[5,154000565472512,37456708176506,72563272251136,55026181982464,203477654590720,12406146457970,154000565472512,209026747454976,209026747454976,9442809160960,28501291017600,363027312927488,8294647562805,20205996730025,1226992251880,20019185925250,207568938006400,206071462171432]⟩,⟨[fg73r202,fg73r127,fg73r155,fg73r231,fg73r230,fg73r204,fg73r42,fg73r109,fg73r83,fg73r68,fg73r137,fg73r128,fg73r31,fg73r130,fg73r131,fg73r213,fg73r209,fg73r133,fg73r194],[5,9442809160960,154000565472512,209026747454976,209026747454976,72563272251136,203477654590720,12406146457970,154000565472512,55026181982464,206071462171432,28501291017600,306024730892288,8294647562805,20205996730025,1226992251880,20019185925250,236070229024000,33775731420866]⟩,⟨[fg73r202,fg73r135,fg73r155,fg73r231,fg73r134,fg73r204,fg73r42,fg73r109,fg73r83,fg73r68,fg73r137,fg73r31,fg73r127,fg73r130,fg73r131,fg73r213,fg73r209,fg73r230,fg73r194],[5,207568938006400,154000565472512,209026747454976,236070229024000,72563272251136,203477654590720,12406146457970,154000565472512,55026181982464,206071462171432,778165188940288,9442809160960,8294647562805,20205996730025,1226992251880,20019185925250,209026747454976,33775731420866]⟩,⟨[fg73r202,fg73r232,fg73r231,fg73r230,fg73r204,fg73r42,fg73r233,fg73r234,fg73r220,fg73r65,fg73r134,fg73r31,fg73r130,fg73r206,fg73r213,fg73r209,fg73r133,fg73r196],[1,1888561832192,19957588628055,21846150460247,157672305858985,217710104812457,93215320406871,5341161302610,2481229291594,124924691877463,5700258203520,12727865493253,1658929512561,4041199346005,245398450376,4003837185050,41513787601280,12422033927462]⟩,⟨[fg73r202,fg73r233,fg73r232,fg73r204,fg73r230,fg73r42,fg73r109,fg73r205,fg73r137,fg73r177,fg73r145,fg73r134,fg73r130,fg73r206,fg73r162,fg73r209,fg73r133,fg73r235],[1,73257731778816,1888561832192,27406452678912,1888561832192,145266454490880,2481229291594,45256338558720,48116270569736,103078541417216,47144900390912,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,41513787601280,11685838576334]⟩,⟨[fg73r202,fg73r232,fg73r231,fg73r230,fg73r204,fg73r234,fg73r65,fg73r233,fg73r220,fg73r42,fg73r134,fg73r31,fg73r130,fg73r206,fg73r162,fg73r209,fg73r133,fg73r235],[1,1888561832192,19957588628055,21846150460247,157672305858985,5341161302610,124924691877463,93215320406871,2481229291594,217710104812457,5700258203520,12727865493253,1658929512561,4041199346005,245398450376,4003837185050,41513787601280,11685838576334]⟩,⟨[fg73r202,fg73r233,fg73r232,fg73r204,fg73r230,fg73r42,fg73r109,fg73r205,fg73r137,fg73r177,fg73r145,fg73r134,fg73r130,fg73r206,fg73r212,fg73r209,fg73r133,fg73r236],[1,73257731778816,1888561832192,27406452678912,1888561832192,145266454490880,2481229291594,45256338558720,48116270569736,103078541417216,47144900390912,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,41513787601280,11685838576334]⟩,⟨[fg73r202,fg73r236,fg73r232,fg73r204,fg73r134,fg73r231,fg73r234,fg73r65,fg73r230,fg73r220,fg73r233,fg73r42,fg73r31,fg73r130,fg73r206,fg73r212,fg73r209,fg73r133],[1,11685838576334,1888561832192,157672305858985,5700258203520,19957588628055,5341161302610,124924691877463,21846150460247,2481229291594,93215320406871,217710104812457,12727865493253,1658929512561,4041199346005,245398450376,4003837185050,41513787601280]⟩,⟨[fg73r202,fg73r155,fg73r215,fg73r177,fg73r42,fg73r237,fg73r109,fg73r83,fg73r204,fg73r127,fg73r145,fg73r134,fg73r130,fg73r238,fg73r239,fg73r240,fg73r241,fg73r133,fg73r137],[1,16864996597504,2095133547208,33729993195008,57560527515648,34837791242496,2481229291594,16864996597504,25517890846720,1888561832192,52810585887488,5700258203520,1658929512561,30796591896491,245398450376,4003837185050,4041199346005,41513787601280,96954758422280]⟩,⟨[fg73r202,fg73r155,fg73r242,fg73r177,fg73r42,fg73r215,fg73r109,fg73r83,fg73r127,fg73r145,fg73r134,fg73r130,fg73r204,fg73r239,fg73r240,fg73r238,fg73r237,fg73r133,fg73r137],[1,16864996597504,4041199346005,33729993195008,57560527515648,2095133547208,2481229291594,16864996597504,1888561832192,52810585887488,5700258203520,1658929512561,25517890846720,245398450376,4003837185050,34837791242496,34837791242496,41513787601280,113119555806300]⟩,⟨[fg73r202,fg73r155,fg73r215,fg73r177,fg73r42,fg73r109,fg73r83,fg73r204,fg73r127,fg73r145,fg73r134,fg73r130,fg73r243,fg73r244,fg73r137,fg73r224,fg73r237,fg73r133,fg73r245],[1,16864996597504,2095133547208,33729993195008,57560527515648,2481229291594,16864996597504,25517890846720,1888561832192,52810585887488,5700258203520,1658929512561,245398450376,34837791242496,96954758422280,4003837185050,34837791242496,41513787601280,4041199346005]⟩,⟨[fg73r202,fg73r155,fg73r177,fg73r42,fg73r215,fg73r109,fg73r83,fg73r204,fg73r127,fg73r145,fg73r134,fg73r130,fg73r243,fg73r244,fg73r137,fg73r224,fg73r242,fg73r237,fg73r133],[1,16864996597504,33729993195008,57560527515648,2095133547208,2481229291594,16864996597504,25517890846720,1888561832192,52810585887488,5700258203520,1658929512561,245398450376,34837791242496,113119555806300,4003837185050,4041199346005,34837791242496,41513787601280]⟩,⟨[fg73r202,fg73r155,fg73r215,fg73r177,fg73r42,fg73r246,fg73r109,fg73r83,fg73r204,fg73r127,fg73r145,fg73r134,fg73r130,fg73r137,fg73r237,fg73r224,fg73r241,fg73r133,fg73r221],[1,16864996597504,2095133547208,33729993195008,57560527515648,30796591896491,2481229291594,16864996597504,25517890846720,1888561832192,52810585887488,5700258203520,1658929512561,96954758422280,34837791242496,4003837185050,4041199346005,41513787601280,245398450376]⟩,⟨[fg73r202,fg73r155,fg73r177,fg73r42,fg73r246,fg73r109,fg73r83,fg73r204,fg73r127,fg73r145,fg73r134,fg73r130,fg73r137,fg73r215,fg73r224,fg73r242,fg73r237,fg73r133,fg73r221],[1,16864996597504,33729993195008,57560527515648,34837791242496,2481229291594,16864996597504,25517890846720,1888561832192,52810585887488,5700258203520,1658929512561,113119555806300,2095133547208,4003837185050,4041199346005,34837791242496,41513787601280,245398450376]⟩,⟨[fg73r202,fg73r247,fg73r230,fg73r50,fg73r134,fg73r204,fg73r155,fg73r109,fg73r83,fg73r248,fg73r137,fg73r249,fg73r127,fg73r130,fg73r131,fg73r250,fg73r209,fg73r133,fg73r194],[3,129251918286592,52810585887488,167213315862528,17100774610560,76553672540160,144101106598144,7443687874782,144101106598144,98455846242816,175343644617496,-151266432130304,5665685496576,4976788537683,12123598038015,736195351128,12011511555150,124541362803840,48324408563222]⟩,⟨[fg73r202,fg73r204,fg73r249,fg73r230,fg73r155,fg73r68,fg73r42,fg73r109,fg73r83,fg73r127,fg73r137,fg73r134,fg73r31,fg73r130,fg73r206,fg73r193,fg73r251,fg73r133,fg73r252],[5,72563272251136,-209026747454976,209026747454976,154000565472512,55026181982464,203477654590720,12406146457970,154000565472512,9442809160960,206071462171432,28501291017600,363027312927488,8294647562805,20205996730025,1226992251880,20019185925250,207568938006400,37456708176506]⟩,⟨[fg73r202,fg73r83,fg73r249,fg73r155,fg73r68,fg73r42,fg73r109,fg73r204,fg73r127,fg73r230,fg73r134,fg73r31,fg73r130,fg73r131,fg73r171,fg73r253,fg73r137,fg73r133,fg73r254],[5,154000565472512,-209026747454976,154000565472512,55026181982464,203477654590720,12406146457970,72563272251136,9442809160960,209026747454976,28501291017600,363027312927488,8294647562805,20205996730025,1226992251880,20019185925250,206071462171432,207568938006400,37456708176506]⟩,⟨[fg73r202,fg73r127,fg73r255,fg73r204,fg73r249,fg73r109,fg73r256,fg73r248,fg73r137,fg73r177,fg73r230,fg73r128,fg73r130,fg73r206,fg73r136,fg73r224,fg73r133,fg73r225],[3,5665685496576,830093913917440,76553672540160,-79215878831232,7443687874782,231000848208768,15004776536704,31242538019352,397790594123008,64211102294528,17100774610560,4976788537683,12123598038015,736195351128,12011511555150,141642137414400,34024067316342]⟩,⟨[fg73r202,fg73r249,fg73r226,fg73r127,fg73r68,fg73r42,fg73r217,fg73r94,fg73r220,fg73r118,fg73r128,fg73r130,fg73r206,fg73r136,fg73r224,fg73r257,fg73r133,fg73r225],[1,50594989792512,154000565472512,1888561832192,179518456319232,118583215751424,141105156841134,64211102294528,2481229291594,179518456319232,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,50594989792512,47214045804800,-7908714911950]⟩,⟨[fg73r202,fg73r128,fg73r249,fg73r68,fg73r155,fg73r42,fg73r109,fg73r83,fg73r137,fg73r127,fg73r94,fg73r258,fg73r130,fg73r206,fg73r136,fg73r224,fg73r118,fg73r133,fg73r225],[5,28501291017600,-209026747454976,127589454233600,154000565472512,130914382339584,12406146457970,154000565472512,206071462171432,9442809160960,321055511472640,209026747454976,8294647562805,20205996730025,1226992251880,20019185925250,281590019706112,236070229024000,37456708176506]⟩,⟨[fg73r202,fg73r232,fg73r65,fg73r249,fg73r155,fg73r177,fg73r109,fg73r83,fg73r259,fg73r137,fg73r94,fg73r128,fg73r130,fg73r206,fg73r136,fg73r224,fg73r50,fg73r133,fg73r225],[1,1888561832192,409532660552960,-216580994783744,169436094392832,11331370993152,2481229291594,169436094392832,218469556615936,390765583019784,64211102294528,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,291087735629312,47214045804800,73032208620082]⟩,⟨[fg73r202,fg73r83,fg73r249,fg73r127,fg73r260,fg73r42,fg73r109,fg73r155,fg73r261,fg73r137,fg73r201,fg73r128,fg73r130,fg73r206,fg73r136,fg73r224,fg73r118,fg73r133,fg73r225],[5,179518456319232,-285580419995136,9442809160960,285580419995136,54360709799424,12406146457970,179518456319232,127589454233600,359178807251752,321055511472640,28501291017600,8294647562805,20205996730025,1226992251880,20019185925250,179518456319232,236070229024000,50215653599866]⟩,⟨[fg73r202,fg73r220,fg73r249,fg73r226,fg73r127,fg73r204,fg73r217,fg73r262,fg73r42,fg73r145,fg73r128,fg73r130,fg73r206,fg73r136,fg73r224,fg73r60,fg73r133,fg73r225],[1,2481229291594,50594989792512,154000565472512,1888561832192,179518456319232,141105156841134,50594989792512,298101672070656,64211102294528,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,-64211102294528,47214045804800,-7908714911950]⟩,⟨[fg73r202,fg73r263,fg73r83,fg73r134,fg73r155,fg73r249,fg73r109,fg73r248,fg73r127,fg73r137,fg73r135,fg73r31,fg73r264,fg73r130,fg73r206,fg73r136,fg73r224,fg73r230,fg73r225],[1,6795088724928,44057797733760,47214045804800,30467620283904,-61193137233984,2481229291594,23930428225152,1888561832192,79989867920264,41513787601280,121619850166784,32312979571648,1658929512561,4041199346005,245398450376,4003837185050,30467620283904,10722639592466]⟩,⟨[fg73r202,fg73r265,fg73r220,fg73r249,fg73r204,fg73r134,fg73r217,fg73r266,fg73r167,fg73r267,fg73r230,fg73r130,fg73r131,fg73r162,fg73r251,fg73r145,fg73r42,fg73r268],[27,50991169469184,66993190873038,3901045103371264,2224549374731264,1274779236729600,3757358094561882,1280610474523904,203031214789248,524489789177600,195742167546368,44791096839147,109112382342135,6625758160152,108103603996350,328747621631232,1059974987270400,-723446997314490]⟩,⟨[fg73r202,fg73r249,fg73r269,fg73r270,fg73r177,fg73r271,fg73r217,fg73r220,fg73r272,fg73r273,fg73r149,fg73r147,fg73r130,fg73r131,fg73r162,fg73r251,fg73r133,fg73r268],[1,99367224023552,224252338893824,148139458254592,80151232295680,376430148804864,238649625303214,2481229291594,1888561832192,99367224023552,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,-44943579475598]⟩,⟨[fg73r202,fg73r274,fg73r269,fg73r275,fg73r230,fg73r65,fg73r137,fg73r109,fg73r276,fg73r249,fg73r149,fg73r31,fg73r130,fg73r131,fg73r162,fg73r251,fg73r133,fg73r268],[7,19763869291904,2538861673094912,26307805758464,1256629194234624,2360236437167872,1821206156797240,17368605041158,2203710201539328,-1058990501315584,39901807424640,3400213481491456,11612506587927,28288395422035,1717789152632,28026860295350,330498320633600,297927853082142]⟩,⟨[fg73r202,fg73r249,fg73r269,fg73r230,fg73r248,fg73r273,fg73r217,fg73r220,fg73r277,fg73r271,fg73r149,fg73r118,fg73r130,fg73r131,fg73r162,fg73r251,fg73r133,fg73r268],[3,-26089854249600,432303319794432,52810585887488,151154091989248,177874823627136,67565823269130,7443687874782,5665685496576,360680545330560,17100774610560,307869959443072,4976788537683,12123598038015,736195351128,12011511555150,141642137414400,-23726144735850]⟩]
private theorem fg73k12:WidePrice73.allOkay73 18 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r202,fg73r274,fg73r249,fg73r118,fg73r68,fg73r42,fg73r217,fg73r278,fg73r220,fg73r149,fg73r147,fg73r130,fg73r131,fg73r162,fg73r251,fg73r279,fg73r133,fg73r268],[1,944280916096,48904517798656,179518456319232,59442858412288,78923417275392,137724212853422,39461708637696,2481229291594,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,73386676203264,47214045804800,-17351524072910]⟩,⟨[fg73r202,fg73r274,fg73r204,fg73r60,fg73r249,fg73r217,fg73r42,fg73r220,fg73r279,fg73r145,fg73r149,fg73r130,fg73r131,fg73r162,fg73r251,fg73r262,fg73r133,fg73r268],[1,944280916096,217289692963072,-90581822531328,88366226436352,216647630128814,296213110238464,2481229291594,191771802116352,52810585887488,5700258203520,1658929512561,4041199346005,245398450376,4003837185050,78923417275392,47214045804800,-17351524072910]⟩,⟨[fg73r202,fg73r280,fg73r249,fg73r65,fg73r281,fg73r220,fg73r217,fg73r276,fg73r118,fg73r149,fg73r147,fg73r130,fg73r131,fg73r162,fg73r251,fg73r42,fg73r133,fg73r268],[1,944280916096,-16962483782784,12253345797120,7519674621824,2481229291594,5990209690542,124214328541056,198404074641152,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,116694653919232,47214045804800,13702058062354]⟩,⟨[fg73r202,fg73r276,fg73r137,fg73r277,fg73r42,fg73r259,fg73r109,fg73r230,fg73r248,fg73r249,fg73r149,fg73r118,fg73r130,fg73r131,fg73r162,fg73r251,fg73r133,fg73r268],[3,288416102613888,69519374289432,5665685496576,432303319794432,38276836270080,7443687874782,52810585887488,7266874808704,-98354296966272,17100774610560,524021619340288,4976788537683,12123598038015,736195351128,12011511555150,141642137414400,48377880917622]⟩,⟨[fg73r202,fg73r282,fg73r42,fg73r68,fg73r249,fg73r266,fg73r217,fg73r283,fg73r220,fg73r149,fg73r147,fg73r130,fg73r131,fg73r162,fg73r251,fg73r204,fg73r133,fg73r268],[3,5665685496576,108378143701248,88716451836416,593501001868800,222315825694208,417484232729098,101774902696704,7443687874782,96316653441792,79215878831232,4976788537683,12123598038015,736195351128,12011511555150,538555368957696,141642137414400,-80382999701610]⟩,⟨[fg73r202,fg73r282,fg73r68,fg73r220,fg73r283,fg73r249,fg73r217,fg73r42,fg73r266,fg73r149,fg73r147,fg73r130,fg73r131,fg73r162,fg73r251,fg73r204,fg73r133,fg73r268],[3,5665685496576,88716451836416,7443687874782,101774902696704,593501001868800,417484232729098,108378143701248,222315825694208,96316653441792,79215878831232,4976788537683,12123598038015,736195351128,12011511555150,538555368957696,141642137414400,-80382999701610]⟩,⟨[fg73r202,fg73r265,fg73r220,fg73r204,fg73r249,fg73r217,fg73r134,fg73r167,fg73r267,fg73r266,fg73r230,fg73r130,fg73r206,fg73r284,fg73r209,fg73r145,fg73r42,fg73r236],[27,50991169469184,66993190873038,2224549374731264,3901045103371264,3757358094561882,1274779236729600,203031214789248,524489789177600,1280610474523904,195742167546368,44791096839147,109112382342135,6625758160152,108103603996350,328747621631232,1059974987270400,723446997314490]⟩,⟨[fg73r202,fg73r274,fg73r249,fg73r267,fg73r266,fg73r50,fg73r217,fg73r220,fg73r149,fg73r147,fg73r130,fg73r206,fg73r284,fg73r209,fg73r269,fg73r133,fg73r236],[1,944280916096,24053228308288,64312998128064,4870139715776,77733536193024,68541075009582,2481229291594,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,30388030562496,47214045804800,17351524072910]⟩,⟨[fg73r202,fg73r274,fg73r278,fg73r42,fg73r220,fg73r273,fg73r217,fg73r204,fg73r249,fg73r149,fg73r147,fg73r130,fg73r206,fg73r284,fg73r209,fg73r279,fg73r133,fg73r236],[1,944280916096,9442809160960,168385175164416,2481229291594,30018899476736,137724212853422,149499556842496,48904517798656,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,73386676203264,47214045804800,17351524072910]⟩,⟨[fg73r202,fg73r280,fg73r220,fg73r248,fg73r266,fg73r217,fg73r42,fg73r285,fg73r118,fg73r149,fg73r147,fg73r130,fg73r206,fg73r284,fg73r209,fg73r249,fg73r133,fg73r236],[3,2832842748288,7443687874782,22559023865472,124214328541056,266399286153738,35743836900992,29151430383232,624363654306688,96316653441792,79215878831232,4976788537683,12123598038015,736195351128,12011511555150,321755534274816,141642137414400,52054572218730]⟩,⟨[fg73r202,fg73r282,fg73r42,fg73r68,fg73r249,fg73r266,fg73r217,fg73r283,fg73r220,fg73r149,fg73r147,fg73r130,fg73r206,fg73r284,fg73r209,fg73r204,fg73r133,fg73r236],[3,5665685496576,108378143701248,88716451836416,593501001868800,222315825694208,417484232729098,101774902696704,7443687874782,96316653441792,79215878831232,4976788537683,12123598038015,736195351128,12011511555150,538555368957696,141642137414400,80382999701610]⟩,⟨[fg73r202,fg73r282,fg73r42,fg73r220,fg73r283,fg73r68,fg73r217,fg73r249,fg73r266,fg73r149,fg73r147,fg73r130,fg73r206,fg73r284,fg73r209,fg73r204,fg73r133,fg73r236],[3,5665685496576,108378143701248,7443687874782,101774902696704,88716451836416,417484232729098,593501001868800,222315825694208,96316653441792,79215878831232,4976788537683,12123598038015,736195351128,12011511555150,538555368957696,141642137414400,80382999701610]⟩,⟨[fg73r202,fg73r265,fg73r220,fg73r204,fg73r249,fg73r217,fg73r134,fg73r167,fg73r267,fg73r230,fg73r266,fg73r130,fg73r206,fg73r212,fg73r209,fg73r145,fg73r42,fg73r286],[27,50991169469184,66993190873038,2224549374731264,3901045103371264,3757358094561882,1274779236729600,203031214789248,524489789177600,195742167546368,1280610474523904,44791096839147,109112382342135,6625758160152,108103603996350,328747621631232,1059974987270400,723446997314490]⟩,⟨[fg73r202,fg73r274,fg73r249,fg73r278,fg73r266,fg73r68,fg73r217,fg73r220,fg73r42,fg73r267,fg73r149,fg73r147,fg73r130,fg73r206,fg73r212,fg73r209,fg73r133,fg73r286],[1,944280916096,32531965842304,10954646514240,4044836722368,18608081054848,88799762051246,2481229291594,21909293028480,44879614079808,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,47214045804800,17351524072910]⟩,⟨[fg73r202,fg73r280,fg73r42,fg73r220,fg73r248,fg73r217,fg73r266,fg73r285,fg73r118,fg73r149,fg73r147,fg73r130,fg73r206,fg73r212,fg73r209,fg73r249,fg73r133,fg73r286],[3,2832842748288,35743836900992,7443687874782,22559023865472,266399286153738,124214328541056,29151430383232,624363654306688,96316653441792,79215878831232,4976788537683,12123598038015,736195351128,12011511555150,321755534274816,141642137414400,52054572218730]⟩,⟨[fg73r202,fg73r282,fg73r266,fg73r68,fg73r249,fg73r283,fg73r217,fg73r42,fg73r220,fg73r149,fg73r147,fg73r130,fg73r206,fg73r212,fg73r209,fg73r204,fg73r133,fg73r286],[3,5665685496576,222315825694208,88716451836416,593501001868800,101774902696704,417484232729098,108378143701248,7443687874782,96316653441792,79215878831232,4976788537683,12123598038015,736195351128,12011511555150,538555368957696,141642137414400,80382999701610]⟩,⟨[fg73r202,fg73r282,fg73r42,fg73r220,fg73r283,fg73r68,fg73r217,fg73r249,fg73r266,fg73r149,fg73r147,fg73r130,fg73r206,fg73r212,fg73r209,fg73r204,fg73r133,fg73r286],[3,5665685496576,108378143701248,7443687874782,101774902696704,88716451836416,417484232729098,593501001868800,222315825694208,96316653441792,79215878831232,4976788537683,12123598038015,736195351128,12011511555150,538555368957696,141642137414400,80382999701610]⟩,⟨[fg73r202,fg73r230,fg73r249,fg73r68,fg73r287,fg73r42,fg73r288,fg73r83,fg73r204,fg73r155,fg73r127,fg73r134,fg73r31,fg73r130,fg73r206,fg73r171,fg73r253,fg73r133,fg73r289],[5,209026747454976,-209026747454976,55026181982464,-12406146457970,203477654590720,37456708176506,154000565472512,72563272251136,154000565472512,9442809160960,28501291017600,363027312927488,8294647562805,20205996730025,1226992251880,20019185925250,207568938006400,-218477608629402]⟩,⟨[fg73r202,fg73r155,fg73r42,fg73r230,fg73r287,fg73r249,fg73r68,fg73r83,fg73r127,fg73r289,fg73r204,fg73r134,fg73r31,fg73r130,fg73r131,fg73r171,fg73r253,fg73r133,fg73r290],[5,154000565472512,203477654590720,209026747454976,-12406146457970,-209026747454976,55026181982464,154000565472512,9442809160960,-218477608629402,72563272251136,28501291017600,363027312927488,8294647562805,20205996730025,1226992251880,20019185925250,207568938006400,37456708176506]⟩,⟨[fg73r202,fg73r265,fg73r287,fg73r267,fg73r266,fg73r230,fg73r204,fg73r289,fg73r249,fg73r134,fg73r42,fg73r130,fg73r206,fg73r171,fg73r253,fg73r145,fg73r167,fg73r291],[27,50991169469184,-66993190873038,524489789177600,1280610474523904,195742167546368,2224549374731264,3757358094561882,3901045103371264,1274779236729600,1059974987270400,44791096839147,109112382342135,6625758160152,108103603996350,328747621631232,203031214789248,723446997314490]⟩,⟨[fg73r202,fg73r274,fg73r68,fg73r42,fg73r287,fg73r266,fg73r249,fg73r278,fg73r289,fg73r149,fg73r147,fg73r130,fg73r206,fg73r171,fg73r253,fg73r267,fg73r133,fg73r291],[1,944280916096,18608081054848,21909293028480,-2481229291594,4044836722368,32531965842304,10954646514240,88799762051246,32105551147264,26405292943744,1658929512561,4041199346005,245398450376,4003837185050,44879614079808,47214045804800,17351524072910]⟩,⟨[fg73r202,fg73r280,fg73r287,fg73r289,fg73r292,fg73r267,fg73r42,fg73r204,fg73r147,fg73r145,fg73r149,fg73r130,fg73r206,fg73r171,fg73r253,fg73r249,fg73r133,fg73r291],[1,944280916096,-2481229291594,88799762051246,16942550779264,31981900022912,21631755761408,21631755761408,1982933549696,48844718788096,7683191753216,1658929512561,4041199346005,245398450376,4003837185050,-9442809160960,47214045804800,17351524072910]⟩,⟨[fg73r202,fg73r282,fg73r42,fg73r289,fg73r249,fg73r266,fg73r283,fg73r68,fg73r287,fg73r149,fg73r147,fg73r130,fg73r206,fg73r171,fg73r253,fg73r204,fg73r133,fg73r291],[3,5665685496576,108378143701248,417484232729098,593501001868800,222315825694208,101774902696704,88716451836416,-7443687874782,96316653441792,79215878831232,4976788537683,12123598038015,736195351128,12011511555150,538555368957696,141642137414400,80382999701610]⟩,⟨[fg73r202,fg73r282,fg73r287,fg73r42,fg73r283,fg73r249,fg73r68,fg73r289,fg73r266,fg73r149,fg73r147,fg73r130,fg73r206,fg73r171,fg73r253,fg73r204,fg73r133,fg73r291],[3,5665685496576,-7443687874782,108378143701248,101774902696704,593501001868800,88716451836416,417484232729098,222315825694208,96316653441792,79215878831232,4976788537683,12123598038015,736195351128,12011511555150,538555368957696,141642137414400,80382999701610]⟩,⟨[fg73r202,fg73r230,fg73r293,fg73r68,fg73r294,fg73r42,fg73r249,fg73r83,fg73r204,fg73r155,fg73r127,fg73r134,fg73r31,fg73r130,fg73r206,fg73r171,fg73r253,fg73r133,fg73r295],[15,627080242364928,12406146457970,165078545947392,112370124529518,610432963772160,-627080242364928,462001696417536,217689816753408,462001696417536,28328427482880,85503873052800,1089081938782464,24883942688415,60617990190075,3680976755640,60057557775750,622706814019200,-643026679430236]⟩,⟨[fg73r202,fg73r127,fg73r293,fg73r42,fg73r230,fg73r68,fg73r249,fg73r267,fg73r83,fg73r50,fg73r295,fg73r128,fg73r155,fg73r130,fg73r131,fg73r171,fg73r253,fg73r133,fg73r248],[3,5665685496576,2481229291594,138479362486160,64211102294528,76553672540160,-65485315390576,74913416353012,47452289471700,15118556635680,-8743869721228,17100774610560,47452289471700,4976788537683,12123598038015,736195351128,12011511555150,141642137414400,1274213096048]⟩,⟨[fg73r202,fg73r135,fg73r293,fg73r42,fg73r230,fg73r68,fg73r249,fg73r267,fg73r83,fg73r134,fg73r155,fg73r31,fg73r127,fg73r130,fg73r131,fg73r171,fg73r253,fg73r50,fg73r295],[3,124541362803840,2481229291594,138479362486160,65485315390576,76553672540160,-65485315390576,74913416353012,47452289471700,141642137414400,47452289471700,287106914116944,5665685496576,4976788537683,12123598038015,736195351128,12011511555150,16392769731728,-8743869721228]⟩,⟨[fg73r202,fg73r296,fg73r295,fg73r42,fg73r266,fg73r249,fg73r204,fg73r232,fg73r220,fg73r267,fg73r230,fg73r134,fg73r130,fg73r206,fg73r171,fg73r253,fg73r145,fg73r133],[9,105172547187006,527244954625566,211682858342400,171284790217984,426573760096256,417942864328192,16997056489728,22331063624346,232745825913088,104277667047424,51302323831680,14930365613049,36370794114045,2208586053384,36034534665450,162462271845120,373624088411520]⟩,⟨[fg73r202,fg73r230,fg73r249,fg73r68,fg73r267,fg73r297,fg73r266,fg73r83,fg73r42,fg73r155,fg73r127,fg73r134,fg73r31,fg73r130,fg73r206,fg73r171,fg73r253,fg73r133,fg73r298],[21,474789977465760,-425611668270576,552268477512848,491608375007628,52105815123474,16392769731728,332166026301900,952962767671392,332166026301900,39659798476032,119705422273920,315347628760032,34837519763781,84865186266105,5153367457896,84080580886050,871789539626880,26469877966280]⟩]
private theorem fg73k13:WidePrice73.allOkay73 18 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r202,fg73r215,fg73r68,fg73r155,fg73r42,fg73r299,fg73r109,fg73r83,fg73r204,fg73r230,fg73r127,fg73r134,fg73r31,fg73r130,fg73r300,fg73r239,fg73r240,fg73r301,fg73r133,fg73r137],[5,149826832706024,55026181982464,154000565472512,203477654590720,52256686863744,12406146457970,154000565472512,72563272251136,209026747454976,9442809160960,28501291017600,363027312927488,8294647562805,32050690133719,1226992251880,20019185925250,20205996730025,207568938006400,206071462171432]⟩,⟨[fg73r202,fg73r215,fg73r68,fg73r155,fg73r42,fg73r109,fg73r83,fg73r204,fg73r230,fg73r127,fg73r134,fg73r31,fg73r130,fg73r243,fg73r302,fg73r137,fg73r224,fg73r299,fg73r133,fg73r245],[5,149826832706024,55026181982464,154000565472512,203477654590720,12406146457970,154000565472512,72563272251136,209026747454976,9442809160960,28501291017600,363027312927488,8294647562805,1226992251880,52256686863744,206071462171432,20019185925250,52256686863744,207568938006400,20205996730025]⟩,⟨[fg73r202,fg73r215,fg73r68,fg73r155,fg73r42,fg73r246,fg73r109,fg73r83,fg73r204,fg73r303,fg73r127,fg73r134,fg73r31,fg73r130,fg73r137,fg73r304,fg73r224,fg73r241,fg73r133,fg73r221],[5,149826832706024,55026181982464,154000565472512,203477654590720,32050690133719,12406146457970,154000565472512,72563272251136,209026747454976,9442809160960,28501291017600,363027312927488,8294647562805,206071462171432,52256686863744,20019185925250,20205996730025,207568938006400,1226992251880]⟩,⟨[fg73r202,fg73r215,fg73r124,fg73r155,fg73r42,fg73r299,fg73r217,fg73r83,fg73r204,fg73r230,fg73r127,fg73r134,fg73r141,fg73r130,fg73r222,fg73r220,fg73r218,fg73r301,fg73r133,fg73r221],[3,42931189145092,84040203097836,62443593441104,316064161362672,12123598038015,22756747464210,62443593441104,160593875637996,48494392152060,5665685496576,17100774610560,12948581206284,4976788537683,39846363701612,7443687874782,12011511555150,12123598038015,124541362803840,736195351128]⟩,⟨[fg73r202,fg73r155,fg73r242,fg73r42,fg73r204,fg73r83,fg73r220,fg73r127,fg73r145,fg73r134,fg73r130,fg73r215,fg73r305,fg73r222,fg73r306,fg73r307,fg73r166,fg73r237,fg73r133,fg73r308],[1,16864996597504,4041199346005,58356954140660,25517890846720,16864996597504,2481229291594,1888561832192,17487739442456,5700258203520,1658929512561,2095133547208,4003837185050,34526419820020,245398450376,736195351128,17661423222516,8007674370100,41513787601280,11225099012822]⟩]
private theorem fg73k14:WidePrice73.allOkay73 19 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r202,fg73r155,fg73r215,fg73r177,fg73r42,fg73r237,fg73r204,fg73r83,fg73r220,fg73r127,fg73r145,fg73r134,fg73r130,fg73r309,fg73r310,fg73r311,fg73r241,fg73r312,fg73r307,fg73r133,fg73r308],[1,16864996597504,2095133547208,33729993195008,57560527515648,26093921521268,25517890846720,16864996597504,2481229291594,1888561832192,52810585887488,5700258203520,1658929512561,4003837185050,22052722175263,245398450376,4041199346005,736195351128,8007674370100,41513787601280,11225099012822]⟩,⟨[fg73r202,fg73r242,fg73r68,fg73r241,fg73r42,fg73r304,fg73r303,fg73r83,fg73r204,fg73r220,fg73r127,fg73r134,fg73r31,fg73r130,fg73r155,fg73r311,fg73r305,fg73r313,fg73r215,fg73r133,fg73r308],[5,11668658472421,55026181982464,8537338257604,203477654590720,48575710108104,209026747454976,154000565472512,72563272251136,12406146457970,9442809160960,28501291017600,363027312927488,8294647562805,154000565472512,1226992251880,20019185925250,3680976755640,149826832706024,207568938006400,265152242519086]⟩,⟨[fg73r202,fg73r220,fg73r242,fg73r237,fg73r68,fg73r313,fg73r155,fg73r83,fg73r134,fg73r314,fg73r42,fg73r31,fg73r130,fg73r204,fg73r127,fg73r315,fg73r316,fg73r303,fg73r215,fg73r133,fg73r308],[5,12406146457970,9091974743473,3680976755640,44719447066672,51152393837052,152528174770256,152528174770256,28501291017600,11114021986552,210839608102000,349775796607184,8294647562805,82870007166928,9442809160960,1226992251880,20019185925250,204609575348208,146882051301512,207568938006400,260735070412318]⟩,⟨[fg73r202,fg73r220,fg73r222,fg73r237,fg73r68,fg73r313,fg73r155,fg73r83,fg73r134,fg73r314,fg73r42,fg73r31,fg73r130,fg73r204,fg73r127,fg73r311,fg73r305,fg73r303,fg73r215,fg73r133,fg73r308],[3,7443687874782,65432807291716,24023023110300,5010928855668,14332184091399,69704568581044,69704568581044,17100774610560,12123598038015,170132638975032,13554451434324,4976788537683,71542743684492,5665685496576,736195351128,12011511555150,57328736365596,44504558218688,124541362803840,91004033404062]⟩]
private theorem fg73k15:WidePrice73.allOkay73 20 fg73c15=true:=by decide +kernel
@[reducible] private noncomputable def fg73c16:List FQ.C:=[⟨[fg73r202,fg73r215,fg73r68,fg73r155,fg73r42,fg73r299,fg73r230,fg73r83,fg73r204,fg73r220,fg73r127,fg73r134,fg73r31,fg73r130,fg73r316,fg73r317,fg73r131,fg73r301,fg73r318,fg73r319,fg73r133,fg73r308],[5,149826832706024,55026181982464,154000565472512,203477654590720,8537338257604,209026747454976,154000565472512,72563272251136,12406146457970,9442809160960,28501291017600,363027312927488,8294647562805,20019185925250,1226992251880,11668658472421,8537338257604,3680976755640,40038371850500,207568938006400,218477608629402]⟩,⟨[fg73r202,fg73r220,fg73r215,fg73r237,fg73r68,fg73r313,fg73r155,fg73r83,fg73r134,fg73r204,fg73r42,fg73r31,fg73r130,fg73r315,fg73r127,fg73r314,fg73r241,fg73r320,fg73r303,fg73r321,fg73r133,fg73r308],[7,17368605041158,191087712232560,23337316944842,11692167329892,10104445935089,206265864883580,206265864883580,39901807424640,166933068597148,331543350316692,424223897097052,11612506587927,1717789152632,13219932825344,10104445935089,18183949486946,28026860295350,264632666103156,56053720590700,290596513208960,343208359192910]⟩,⟨[fg73r202,fg73r220,fg73r215,fg73r237,fg73r68,fg73r313,fg73r155,fg73r83,fg73r134,fg73r204,fg73r42,fg73r31,fg73r130,fg73r305,fg73r127,fg73r314,fg73r222,fg73r317,fg73r303,fg73r321,fg73r133,fg73r308],[3,7443687874782,44504558218688,24023023110300,5010928855668,12123598038015,69704568581044,69704568581044,17100774610560,71542743684492,170132638975032,13554451434324,4976788537683,12011511555150,5665685496576,12123598038015,65432807291716,736195351128,57328736365596,2208586053384,124541362803840,91004033404062]⟩,⟨[fg73r202,fg73r220,fg73r215,fg73r166,fg73r237,fg73r313,fg73r155,fg73r83,fg73r134,fg73r204,fg73r42,fg73r145,fg73r130,fg73r305,fg73r127,fg73r222,fg73r317,fg73r322,fg73r303,fg73r314,fg73r133,fg73r308],[3,7443687874782,38614995409664,4489877515488,24023023110300,12123598038015,66759787176532,66759787176532,17100774610560,76553672540160,175070862421980,3968826175308,4976788537683,12011511555150,5665685496576,71249664692020,736195351128,2208586053384,48494392152060,12123598038015,124541362803840,82169689190526]⟩,⟨[fg73r202,fg73r220,fg73r215,fg73r237,fg73r68,fg73r313,fg73r155,fg73r83,fg73r42,fg73r204,fg73r134,fg73r31,fg73r130,fg73r127,fg73r314,fg73r317,fg73r316,fg73r321,fg73r303,fg73r241,fg73r133,fg73r308],[7,17368605041158,191087712232560,23337316944842,11692167329892,61004799067893,206265864883580,206265864883580,331543350316692,166933068597148,39901807424640,424223897097052,11612506587927,13219932825344,4951078477193,1717789152632,28026860295350,5153367457896,264632666103156,23337316944842,290596513208960,343208359192910]⟩,⟨[fg73r202,fg73r220,fg73r215,fg73r237,fg73r68,fg73r313,fg73r155,fg73r83,fg73r134,fg73r204,fg73r42,fg73r31,fg73r130,fg73r317,fg73r127,fg73r314,fg73r241,fg73r316,fg73r303,fg73r322,fg73r133,fg73r308],[7,17368605041158,191087712232560,18183949486946,11692167329892,66158166525789,206265864883580,206265864883580,39901807424640,166933068597148,331543350316692,424223897097052,11612506587927,1717789152632,13219932825344,10104445935089,18183949486946,28026860295350,264632666103156,5153367457896,290596513208960,343208359192910]⟩,⟨[fg73r202,fg73r220,fg73r215,fg73r177,fg73r237,fg73r313,fg73r155,fg73r83,fg73r134,fg73r204,fg73r42,fg73r31,fg73r130,fg73r320,fg73r127,fg73r314,fg73r310,fg73r311,fg73r303,fg73r322,fg73r133,fg73r308],[3,7443687874782,44504558218688,125854685727764,32716403645858,14332184091399,69704568581044,69704568581044,17100774610560,76553672540160,235565446266748,13554451434324,4976788537683,12011511555150,5665685496576,12123598038015,32716403645858,736195351128,57328736365596,24023023110300,124541362803840,91004033404062]⟩]
private theorem fg73k16:WidePrice73.allOkay73 21 fg73c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
private theorem geFarG256Psi73psidx1098a0n0P {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G256Psi73psidx1098a0n0P:JRulesB72 .d .psi 256 ⟨118583215751424,118583215751424,-179518456319232,31634859647800,71770716032200,-103405575680000,-18960130144712,0,2481229291594,128923466526720,1888561832192,-5700258203520,-42396406547704,1658929512561,4041199346005,0,245398450376⟩ 4003837185050 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 256≤z ∨ 4*(k-r+w)≤ -3*256 ∨ (4*(k-r+w)= -2*256 ∧ 4*256≤yJ ∧ -4*256≤yW) ∨ (4*(k-r+w)= -256 ∧ 2*256≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 0 ζ z0x0 re erz ezr h.q.hc h.q.hi h.pay.pos d1x0 un h.cz z0x1 z0x3 d0x3 bzero
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 1 ζ z0x0 re erz ezr h.q.hc h.q.hi h.pay.pos bone un h.cz z0x1 z0x3 d0x3 d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 2 ζ z0x0 re erz ezr h.q.hc h.q.hi h.pay.pos bone un z0x1 z0x3 d0x4 bzero d0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k6 0 h.so hz.hw h.q.he.1 az d0x0 h.b0 h.q.hv.1 h.q.hv.2 z0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 0 ζ d0x1 hz.hw h.q.hr ur d0x0 h.q.hc bone erz d1x1 h.q.hv.1 av h.cz h.q.hL z0x1 d2x1 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 1 ζ d2x1 hz.hw h.q.hr ur d0x0 h.q.hc bone erz d1x1 h.q.hv.1 av d0x1 h.q.hL z0x1 d2x2 z0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x0)
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 2 ζ d1x1 hz.hw bone ur av h.q.hc d2x1 erz d1x0 h.q.hr h.cz h.q.hL z0x1 d3x1 h.q.hv.1 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 3 ζ d3x1 hz.hw bone ur av h.q.hc d2x1 erz d1x0 h.q.hr d1x1 h.q.hL z0x1 d3x2 h.q.hv.1 z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 4 ζ d0x0 h.limit ez re h.q.he.2 h.q.hc d1x1 d1x0 ut h.cz h.q.hL z0x1 d3x1 d2x0 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 5 ζ d3x1 h.limit ez re h.q.he.2 h.q.hc d1x1 d1x0 ut d0x0 h.q.hL z0x1 d3x2 d2x0 bzero z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 6 ζ d0x0 h.q.hi ez vr h.q.hv.2 h.q.hc d1x1 uv d1x0 h.cz h.q.hL z0x1 d3x1 d2x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 7 ζ d3x1 h.q.hi ez vr h.q.hv.2 h.q.hc d1x1 uv d1x0 d0x0 h.q.hL z0x1 d3x2 d2x1 bzero z0x0
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 8 ζ d1x3 erz h.q.he.1 h.q.hr h.q.hc hz.hw h.limit d1x0 ut h.cz h.q.hL z0x1 d2x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 9 ζ d2x1 erz h.q.he.1 h.q.hr h.q.hc hz.hw h.limit d1x0 ut d1x3 h.q.hL z0x1 d2x2 bzero z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d1x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 0 d1x1 d4x0)
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (WidePrice73.f1 fg73k0 0 d5x0 d1x0)
        ·exact False.elim (WidePrice73.f3 fg73k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 10 ζ h.q.hr h.limit h.q.he.1 h.q.hc h.q.hv.1 d5x0 erz d1x0 ut h.cz h.q.hL z0x1 d3x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 11 ζ h.limit d5x1 h.q.hr erz h.q.hc ezr h.q.he.1 d1x0 ut h.cz h.q.hL z0x1 d3x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 12 ζ d1x3 d5x0 h.q.he.1 h.q.hr h.q.hc ezr av erz d1x0 ut h.cz h.q.hL z0x1 d3x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 13 ζ d5x0 erz h.q.hc ezr h.limit h.q.he.1 d1x0 ut h.cz h.q.hL z0x1 d3x1 h.q.hr bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 14 ζ d5x0 erz h.limit h.q.he.1 h.q.hc ezr h.q.hr d1x0 ut h.cz h.q.hL z0x1 d3x1 bzero z0x0
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (WidePrice73.f1 fg73k0 0 d5x0 d1x0)
        ·exact False.elim (WidePrice73.f3 fg73k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 15 ζ h.q.hi h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d4x0 d5x0 d1x0 ut h.cz h.q.hL z0x1 d3x1 erz bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 16 ζ re h.q.he.1 h.q.hi d4x0 erz h.q.hc d2x0 d5x0 d1x0 ut h.cz h.q.hL z0x1 d3x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 17 ζ d1x3 d5x0 d4x0 h.q.he.1 h.q.hc av erz ezr d1x0 un h.cz h.q.hL z0x1 d3x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 18 ζ d5x0 d4x0 erz h.q.he.1 h.q.hc av h.q.hi ezr d1x0 h.q.hr h.cz h.q.hL z0x1 d3x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 19 ζ d5x0 d4x0 h.q.hi erz h.q.hr h.q.hc d2x0 d1x2 d1x0 ut h.cz h.q.hL z0x1 d3x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 20 ζ d3x1 re h.q.hi erz h.q.hc d2x0 h.q.he.2 d1x0 ut d1x3 h.q.hL z0x1 d3x2 h.limit bzero z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 21 ζ d1x3 vr ez erz h.q.hc h.q.hi ut uv d1x0 h.cz h.q.hL z0x1 d3x1 d2x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 22 ζ d3x1 vr ez erz h.q.hc h.q.hi ut uv d1x0 d1x3 h.q.hL z0x1 d3x2 d2x1 bzero z0x0
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 23 ζ d1x3 ut ezr erz h.q.hc d1x2 h.q.hv.1 d1x0 h.cz h.q.hL z0x1 d2x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 24 ζ d2x1 ut ezr erz h.q.hc d1x2 h.q.hv.1 d1x0 d1x3 h.q.hL z0x1 d2x2 bzero z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d1x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 1 d4x0 d1x1)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 25 ζ h.limit h.q.hv.1 h.q.hr h.q.hc d4x0 h.q.he.1 d1x0 ut h.cz h.q.hL z0x1 d3x1 erz bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 26 ζ d4x1 erz h.q.hr h.q.he.1 h.q.hc h.limit ezr d1x0 h.q.hv.1 h.cz h.q.hL z0x1 d3x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 27 ζ d1x3 d4x0 h.q.he.1 h.q.hr h.q.hc erz h.q.hi ezr d1x0 ut h.cz h.q.hL z0x1 d3x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 28 ζ d4x0 h.q.he.1 h.q.hr h.q.hc erz h.limit ezr d1x0 ut h.cz h.q.hL z0x1 d3x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 29 ζ d4x0 h.q.he.1 erz h.q.hc h.limit h.q.hr ezr d1x0 ut h.cz h.q.hL z0x1 d3x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 30 ζ d3x1 d0x0 h.q.hi d2x0 h.q.hc re h.q.he.2 d1x0 ut d1x3 h.q.hL z0x1 d3x2 h.limit bzero z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 31 ζ d1x3 d0x0 ez h.q.hi h.q.hc vr h.q.hv.2 uv d1x0 h.cz h.q.hL z0x1 d3x1 d2x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 0 ζ d3x1 d0x0 ez h.q.hi h.q.hc vr h.q.hv.2 uv d1x0 d1x3 h.q.hL z0x1 d3x2 d2x1 bzero z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d1x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 1 d4x0 d1x1)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 1 ζ h.q.hv.1 h.q.hr h.q.hc h.limit d4x0 h.q.he.1 d1x0 ut h.cz h.q.hL z0x1 d3x1 erz bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 2 ζ d4x1 h.q.he.1 h.q.hr h.limit h.q.hc ezr erz d1x0 h.q.hv.1 h.cz h.q.hL z0x1 d3x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 3 ζ d1x3 d4x0 ezr h.q.hc erz h.q.hr d1x0 ut h.cz h.q.hL z0x1 d3x1 h.q.he.1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 4 ζ d4x0 h.q.hr d2x0 h.limit h.q.hc erz d1x0 ut h.cz h.q.hL z0x1 d3x1 re bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 5 ζ d4x0 erz h.q.he.1 h.limit h.q.hc h.q.hr d1x0 ut h.cz h.q.hL z0x1 d3x1 ezr bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 6 ζ d3x1 erz d2x0 h.q.hc re h.q.he.2 d1x0 ut d1x3 h.q.hL z0x1 d3x2 h.limit bzero z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_1 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 7 ζ d1x3 erz ez h.q.hi h.q.hc vr h.q.hv.2 uv d1x0 h.cz h.q.hL z0x1 d3x1 d2x1 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 8 ζ d3x1 erz ez h.q.hi h.q.hc vr h.q.hv.2 uv d1x0 d1x3 h.q.hL z0x1 d3x2 d2x1 bzero z0x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k6 1 h.so hz.hw az d0x0 h.b0 h.q.hv.1 h.q.hv.2 h.q.he.1 z0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 9 ζ d0x1 hz.hw h.q.hr ur av h.q.hc bone d1x1 h.q.hv.1 d0x0 h.cz h.q.hL z0x1 d2x1 erz z0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x0)
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 10 ζ d1x1 hz.hw d1x0 ur h.q.hv.1 h.q.hc d2x1 erz h.q.hr av h.cz h.q.hL z0x1 d3x1 bone z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 11 ζ d0x0 h.limit ez re h.q.he.2 h.q.hc d1x1 d1x0 ut h.cz h.q.hL z0x1 d3x1 d2x0 bzero z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 12 ζ d0x0 h.q.hi ez vr h.q.hv.2 h.q.hc d1x1 uv d1x0 h.cz h.q.hL z0x1 d3x1 d2x1 bzero z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 13 ζ d1x3 erz h.q.he.1 h.q.hr h.q.hc hz.hw h.limit d1x0 ut h.cz h.q.hL z0x1 d2x1 bzero z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 14 ζ d1x3 re h.q.hi erz h.q.hc d2x0 h.q.he.2 d1x0 ut h.cz h.q.hL z0x1 d3x1 h.limit bzero z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 15 ζ d1x3 vr ez erz h.q.hc h.q.hi ut uv d1x0 h.cz h.q.hL z0x1 d3x1 d2x1 bzero z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 16 ζ d1x3 ut ezr erz h.q.hc d1x2 h.q.hv.1 d1x0 h.cz h.q.hL z0x1 d2x1 bzero z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 17 ζ d1x3 d0x0 h.q.hi d2x0 h.q.hc re h.q.he.2 d1x0 ut h.cz h.q.hL z0x1 d3x1 h.limit bzero z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 18 ζ d1x3 d0x0 ez h.q.hi h.q.hc vr h.q.hv.2 uv d1x0 h.cz h.q.hL z0x1 d3x1 d2x1 bzero z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 19 ζ d1x3 erz d2x0 h.q.hc re h.q.he.2 d1x0 ut h.cz h.q.hL z0x1 d3x1 h.limit bzero z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 20 ζ d1x3 erz ez h.q.hi h.q.hc vr h.q.hv.2 uv d1x0 h.cz h.q.hL z0x1 d3x1 d2x1 bzero z0x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k6 2 h.so hz.hw az d0x0 h.b0 h.q.hv.1 h.q.hv.2 h.q.he.1 z0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 21 ζ d0x1 hz.hw h.q.hr ur av h.q.hc bone d1x1 h.q.hv.1 d0x0 h.cz h.q.hL z0x1 d2x1 erz z0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x0)
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 22 ζ d1x1 hz.hw d1x0 ur h.q.hv.1 h.q.hc d2x1 erz h.q.hr av h.cz h.q.hL z0x1 d3x1 bone z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 23 ζ d0x0 h.limit ez re h.q.he.2 h.q.hc d1x1 d1x0 ut h.cz h.q.hL z0x1 d3x1 d2x0 bzero z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 24 ζ d0x0 h.q.hi ez vr h.q.hv.2 h.q.hc d1x1 uv d1x0 h.cz h.q.hL z0x1 d3x1 d2x1 bzero z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 25 ζ d1x3 erz h.q.he.1 h.q.hr h.q.hc hz.hw h.limit d1x0 ut h.cz h.q.hL z0x1 d2x1 bzero z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 26 ζ d1x3 re h.q.hi erz h.q.hc d2x0 h.q.he.2 d1x0 ut h.cz h.q.hL z0x1 d3x1 h.limit bzero z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 27 ζ d1x3 vr ez erz h.q.hc h.q.hi ut uv d1x0 h.cz h.q.hL z0x1 d3x1 d2x1 bzero z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 28 ζ d1x3 ut ezr erz h.q.hc d1x2 h.q.hv.1 d1x0 h.cz h.q.hL z0x1 d2x1 bzero z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 29 ζ d1x3 d0x0 h.q.hi d2x0 h.q.hc re h.q.he.2 d1x0 ut h.cz h.q.hL z0x1 d3x1 h.limit bzero z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 30 ζ d1x3 d0x0 ez h.q.hi h.q.hc vr h.q.hv.2 uv d1x0 h.cz h.q.hL z0x1 d3x1 d2x1 bzero z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 31 ζ d1x3 erz d2x0 h.q.hc re h.q.he.2 d1x0 ut h.cz h.q.hL z0x1 d3x1 h.limit bzero z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 0 ζ d1x3 erz ez h.q.hi h.q.hc vr h.q.hv.2 uv d1x0 h.cz h.q.hL z0x1 d3x1 d2x1 bzero z0x0
  ·rcases cashZ with d0x0|d0x0|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|d0x0
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 3 ζ d0x0 ez kwz h.q.hc h.q.hi kz h.pay.pos uk bone h.q.hL z0x1 d1x2 uv bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 4 ζ d0x0 ez kwz h.q.hc h.q.hi kz h.pay.pos uk bone h.q.hL z0x1 d1x2 uv bzero z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f6 fg73k4 0 kwz d4x0 h.q.hv.1 ez d1x0)
       ·rcases splitMultiple53 hb0 (by decide) (-3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 5 ζ h.q.he.2 d0x0 ut h.q.hc h.q.hi h.q.hK h.pay.pos d3x0 d2x0 kwz h.q.hL z0x1 d1x1 bzero d5x0
        ·rcases h.zeros60 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
         ·exact False.elim (WidePrice73.f1 fg73k0 0 d6x0 d3x0)
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·rcases step53 r (128) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 6 ζ d3x0 d8x0 d0x0 d2x0 h.q.hc h.q.hK h.q.hi h.pay.pos ut d4x0 h.q.hL z0x1 d1x1 bzero
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 0 ζ d2x0 h.q.he.2 d0x0 ay h.q.hc d6x1 h.q.hi h.pay.pos d3x0 ut d8x0 h.q.hL z0x1 d1x1 d7x0 bzero d5x0
          ·rcases step53 k (0) with d8x0|d8x0
           ·rcases step53 r (128) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 7 ζ d2x0 d0x0 d9x0 h.q.hc d3x0 h.q.hi h.pay.pos uk ut d4x0 h.q.hL z0x1 d1x1 bzero
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 8 ζ d8x0 h.so ez d0x0 h.q.hv.1 h.q.hc h.b0 h.pay.pos d3x0 ut d9x0 h.q.hL z0x1 d1x1 bzero d5x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 9 ζ d2x0 ez d0x0 h.q.hi h.q.hc d8x0 h.pay.pos d3x0 ut d4x0 h.q.hL z0x1 d1x1 bzero
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 1 ζ ez h.q.hi h.so d0x0 h.q.hc h.b0 d6x2 h.pay.floor d3x0 ut d6x1 h.q.hL z0x1 d1x1 h.q.he.2 bzero d1x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 2 ζ d6x3 h.q.hi h.so d0x0 h.q.hc h.b0 d6x2 d2x0 d3x0 ut d6x1 h.q.hL z0x1 d1x1 h.q.he.2 bzero d1x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 1 ζ ez h.q.hi h.so d0x0 h.q.hc h.b0 d6x2 h.pay.floor d3x0 ut d6x1 h.q.hL z0x1 d1x1 h.q.he.2 bzero d1x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 3 ζ h.q.he.2 d2x0 h.so d0x0 h.q.hc h.b0 d6x3 d6x2 d3x0 ut d6x1 h.q.hL z0x1 d1x1 h.q.hi bzero d1x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 4 ζ h.q.he.2 h.q.hi h.so d0x0 h.q.hc h.b0 d6x3 d6x2 d3x0 ut d6x1 h.q.hL z0x1 d1x1 ez bzero d1x0
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (63) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f6 fg73k4 1 kwz h.q.hv.1 d5x0 ez d1x0)
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f2 fg73k1 0 d3x0 d4x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 10 ζ d6x0 un h.q.hK d0x0 d2x0 h.q.hc h.q.hi h.pay.pos bone d5x0 h.q.hL z0x1 d1x1 h.q.he.2
       ·rcases splitGap53 h.q.hp (by decide) (63) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f6 fg73k4 2 kwz ez d5x0 h.q.hv.1 d1x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 5 ζ d4x2 d5x0 d0x0 bone h.q.hc d4x4 d3x2 ut d2x0 ez h.q.hL z0x1 d1x1 um h.q.he.2 d1x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 11 ζ d3x0 ez d0x0 h.q.hi h.q.hc h.b0 h.so h.pay.pos uv d2x4 h.q.hL z0x1 d1x1 d2x0 bzero d1x0
      ·rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f5 fg73k3 0 d2x0 d3x1 ve d4x0 d1x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 12 ζ ez d2x4 d0x0 h.q.hi h.q.hc ut h.pay.pos uv d4x0 h.q.hL z0x1 d1x1 bzero kz
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 d0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 13 ζ ez kwz h.q.hc h.q.hi kz h.pay.pos uk bone h.cz h.q.hL z0x1 d1x1 uv bzero d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 14 ζ ez kwz h.q.hc h.q.hi kz h.pay.pos uk bone h.cz h.q.hL z0x1 d0x2 uv d0x0 bzero
   ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 15 ζ ez kwz h.q.hc h.q.hi kz h.pay.pos uk bone h.cz h.q.hL z0x1 d1x2 uv z0x0 bzero
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 16 ζ d1x1 ez kwz h.q.hc h.q.hi kz h.pay.pos uk bone h.q.hL z0x1 d1x2 uv z0x0 bzero
    ·exact False.elim (WidePrice73.f3 fg73k2 3 d0x0 d1x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 4 d0x0 z0x0)
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases geFarG256Psi73psidx1098a0n0P more with d1x0|d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 6 ζ h.so d1x0 ie h.q.hi h.q.hv.2 h.q.hc h.b0 d0x0 h.pay.pos uv bone h.cz h.q.hL z0x1 d2x1 bzero hg
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 7 ζ h.so d1x0 ie h.q.hi h.q.hv.2 h.q.hc h.b0 d0x0 h.pay.pos uv bone h.cz h.q.hL z0x1 d2x2 bzero hg
     ·exact False.elim (WidePrice73.f3 fg73k2 5 z0x0 d2x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d2x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 1 ζ d1x0 h.so d0x0 h.q.hi av h.q.hc h.b0 ie h.q.hv.2 h.pay.pos uv bone h.cz h.q.hL z0x1 d2x1 bzero hg
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 8 ζ h.so d2x0 ie d0x0 h.q.hi h.q.hv.2 h.q.hc h.b0 h.pay.pos uv bone h.cz h.q.hL z0x1 d2x2 bzero hg
     ·exact False.elim (WidePrice73.f3 fg73k2 5 z0x0 d2x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d2x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 9 ζ h.so d1x0 h.q.hv.2 h.q.hi h.q.hc h.b0 ie d0x0 h.pay.pos uv bone h.cz h.q.hL z0x1 d2x1 bzero hg
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 10 ζ h.so z0x0 ie h.q.hi h.q.hv.2 h.q.hc h.b0 d1x0 h.pay.pos uv bone h.cz h.q.hL z0x1 d2x2 bzero hg
     ·exact False.elim (WidePrice73.f3 fg73k2 5 z0x0 d2x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d2x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 2 ζ z0x0 d0x0 ie h.so h.q.hi h.q.hc h.b0 h.q.he.1 av h.pay.pos bone un h.cz h.q.hL z0x1 d1x1 bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 3 ζ h.so z0x0 ie h.q.he.1 h.q.hi h.q.hc h.b0 av d0x0 h.pay.pos bone un h.cz h.q.hL z0x1 d1x2 bzero hg
    ·exact False.elim (WidePrice73.f3 fg73k2 5 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d1x0)
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 7 z0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 11 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 ie d0x0 h.pay.pos uv bone h.cz h.q.hL z0x1 d1x2 bzero hg
    ·exact False.elim (WidePrice73.f3 fg73k2 8 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 9 z0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 7 z0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 4 ζ h.so z0x0 ie h.q.he.1 h.q.hi h.q.hc h.b0 av d0x0 h.pay.pos bone un h.cz h.q.hL z0x1 d1x2 bzero hg
    ·exact False.elim (WidePrice73.f3 fg73k2 8 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 9 z0x0 d1x0)
  ·rcases hf with d0x0|d0x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (WidePrice73.f3 fg73k2 10 d1x0 z0x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 11 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 10 d2x1 z0x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 12 ζ h.pay.pos h.so d0x0 ie h.q.hi h.q.hc h.b0 hg h.q.hv.2 uv bone h.cz d1x1 z0x2 d2x2 bzero z0x0
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d1x0 d2x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 6 d2x0 d1x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d2x1 d1x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d2x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 13 ζ h.pay.pos h.so d0x0 ie h.q.hi h.q.hc h.b0 hg h.q.hv.2 uv bone h.cz h.q.hL z0x2 d2x1 bzero d1x0
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (WidePrice73.f3 fg73k2 10 d1x0 z0x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 11 d2x0 z0x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 10 d2x1 z0x0)
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 5 ζ h.pay.pos h.so d0x0 av ie h.q.hi h.q.hc h.b0 h.q.he.1 hg d3x0 un h.cz d1x1 z0x2 d2x2 bzero d1x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 6 ζ d3x0 h.so d0x0 bone ie h.q.hi h.q.hc h.b0 h.q.he.1 hg un h.pay.pos h.cz d1x1 z0x2 d2x2 av d1x0
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d1x0 d2x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f3 fg73k2 6 d2x0 d1x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 13 d2x1 d1x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 12 d2x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 7 ζ h.pay.floor d0x0 av ie h.q.hi hw her cm h.q.he.2 bone un h.cz h.q.hL z0x2 d2x1 bzero d1x0
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 14 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 15 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 16 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 8 ζ hw h.pay.floor ie av h.q.hi h.q.hc d0x0 hg h.q.hv.2 uv bone h.cz h.q.hL z0x2 d1x1 bzero z0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 14 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 15 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 16 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 9 ζ h.pay.floor d0x0 av ie her h.q.he.2 hw cm h.q.hi bone un h.cz h.q.hL z0x2 d1x1 bzero z0x0
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 17 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 18 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 19 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 10 ζ hw h.pay.floor ie av h.q.hi h.q.hc d0x0 hg h.q.hv.2 uv bone h.cz h.q.hL z0x1 d1x1 bzero z0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 17 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 18 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 19 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 11 ζ z0x0 h.pay.floor ie bone d0x0 her h.q.he.2 av cm hw h.q.hi un h.cz h.q.hL z0x1 d1x1 bzero
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k14 0 ζ hk h.q.he.1 h.so h.q.hi d0x0 h.q.hc h.b0 ie av h.pay.pos bone un h.cz wax0 wax1 d3x1 lmu bzero hg
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 12 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie h.pay.pos uv bone h.cz wax0 wax1 d4x1 lmu bzero hg
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 13 ζ h.so d1x0 h.q.hv.2 h.q.hi hk h.q.hc h.b0 h.pay.pos uv bone h.cz ie wax1 d4x1 wax0 d3x0 bzero hg
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k14 1 ζ hk h.q.he.1 h.so h.q.hi h.q.hc h.b0 ie av h.pay.pos bone un h.cz wax3 wax0 hg d3x3 d2x0 bzero wax1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 14 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pos uv bone h.cz wax3 wax0 hg d4x3 d3x0 bzero wax1
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 15 ζ h.so h.q.hv.2 h.q.hi hk h.q.hc h.b0 ie h.pay.pos uv bone h.cz wax3 wax0 hg d4x3 d1x0 d3x0 bzero
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k14 2 ζ hk h.q.he.1 h.so h.q.hi wax0 h.q.hc h.b0 ie av h.pay.pos bone un h.cz hg d0x0 d3x3 lmu bzero wax3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 16 ζ h.so hk h.q.hv.2 h.q.hi wax0 h.q.hc h.b0 ie h.pay.pos uv bone h.cz hg d0x0 d4x3 lmu bzero wax3
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 17 ζ h.so h.q.hv.2 h.q.hi wax0 h.q.hc h.b0 ie h.pay.pos uv bone h.cz hg hk d4x3 d1x0 d3x0 bzero wax3
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k14 3 ζ hk re h.so h.q.hi d0x0 g0x0 h.b0 ie av h.pay.pos bone uk h.cz rv cm d3x2 lmu bzero wax2
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 14 ζ hk h.q.hs h.q.he.1 d5x0 g0x0 h.q.hr h.q.hi h.pay.pos d6x0 h.cz d3x2 wax0 ur cm bzero wax2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 15 ζ hk h.q.hs h.q.he.1 d6x0 d5x0 g0x0 h.q.hi h.pay.pos bone un h.cz d3x2 wax0 h.q.hr cm wax2
     ·have vr:=hv d5x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 16 ζ h.so hk g0x0 h.b0 h.q.hi ie h.pay.pos uv d5x4 h.cz d3x2 wax0 rv d5x0 cm bzero wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k16 0 ζ hk h.q.he.1 h.so h.q.hi d0x0 av h.b0 ie cm h.pay.pos bone un h.cz y2 y hL lmu3 d2x0 d1x0 bzero g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k16 1 ζ cm hk d2x0 h.q.he.1 d0x0 h.so h.b0 bone ie h.q.hi un h.cz y h.pay.pos lmu3 lmu y2 av d1x0 bzero g0x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k16 2 ζ cm hk d1x0 h.q.he.1 d0x0 h.so h.b0 bone ie h.q.hi un h.cz y2 h.pay.pos lmu3 rv y av d2x0 bzero g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k16 3 ζ cm hk ur d1x0 d0x0 h.so h.b0 bone ie h.q.hi uv h.cz y2 h.pay.pos rv y d2x0 av lmu3 bzero g0x0
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k16 4 ζ cm hk d0x0 h.q.he.1 d2x0 h.so h.b0 h.q.hi ie bone un h.cz h.pay.pos lmu2 y y2 d3x0 av lmu3 bzero g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k16 5 ζ cm hk d0x0 h.q.he.1 d2x0 h.so h.b0 bone ie h.q.hi un h.cz y h.pay.pos lmu2 lmu3 y2 av d3x0 bzero g0x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k16 6 ζ cm hk h.q.hv.2 d0x0 d3x0 h.so h.b0 bone ie h.q.hi un h.cz y2 h.pay.pos lmu d1x0 y av d2x0 bzero g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k15 0 ζ h.so hk h.q.hv.2 h.q.hi d0x0 ie h.b0 cm h.pay.pos uv bone h.cz y2 d1x0 y lmu3 d3x0 d2x0 bzero g0x0
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k15 1 ζ d1x0 h.q.he.1 lmu2 h.q.hi d2x0 av h.b0 ie cm h.pay.pos bone un h.cz h.so y y2 d3x0 hk bzero g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k15 2 ζ cm d1x0 d3x0 h.q.he.1 d2x0 h.so h.b0 bone lmu2 h.q.hi un h.cz ie h.pay.pos y y2 av hk bzero g0x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k15 3 ζ cm rv d2x0 h.q.he.1 d3x0 h.so h.b0 bone lmu h.q.hi un h.cz ie h.pay.pos y y2 av hk bzero g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k14 4 ζ h.so d1x0 h.q.hi ie h.b0 cm h.pay.pos uv bone h.cz hk y2 rv y d3x0 ur d2x0 bzero g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have fresh73:4*(k-r+w)≤2*256 ∨ 4*(k-r+w)=3*256 ∧ -3*256≤yW ∨ 4*256≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (WidePrice73.f8 fg73k6 3 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k6 4 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 18 ζ hw av h.q.hv.1 bone ie h.so h.q.hc h.b0 h.q.ha hg high.eq h.pay.pos h.cz wax1 wax2 d0x2 bzero wax0
   ·rcases fresh73 with d0x0|⟨d0x0,d0x1⟩|d0x0
    ·exact False.elim (WidePrice73.f3 fg73k2 20 d0x0 wax0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 19 ζ ie high.eq av h.so h.q.he.1 h.q.hi h.q.hc h.b0 h.pay.pos hg bone un h.cz h.q.hL wax1 d0x1 bzero wax0
    ·exact False.elim (WidePrice73.f3 fg73k2 21 wax0 d0x0)
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 20 ζ h.b0 high.eq h.so h.q.he.1 h.q.hi h.q.hc ie h.pay.pos av bone un h.cz wax1 wax3 d1x3 hg bzero wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (89) with d2x0|d2x0
     ·rcases step53 k (165) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f8 fg73k6 5 high.eq h.q.hv.1 h.q.hv.2 h.q.ha h.so h.b0 hg d3x0 wax0)
      ·rcases step53 i (0) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f9 fg73k7 0 la h.b0 d4x0 h.q.he.2 high.eq h.q.ha hg d2x0 h.q.hv.1 wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 21 ζ h.pay.pos d4x0 ie high.eq h.q.hc d3x0 h.q.ha hg h.q.hv.2 av d1x0 h.cz h.q.hL wax2 d0x2 bzero wax0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exact False.elim (WidePrice73.f2 fg73k1 0 d5x0 d4x0 d1x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 22 ζ high.eq d2x0 h.pay.pos h.q.he.1 h.q.hi g0x0 d4x0 cm d3x0 d1x0 h.cz h.q.hL wax2 d0x2 d5x0 bzero wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 23 ζ d1x0 high.eq h.q.he.1 h.so h.q.hi h.q.hc h.b0 hg h.pay.pos d4x0 d5x1 h.cz h.q.hL wax2 d0x2 d3x0 bzero wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 24 ζ h.pay.floor h.q.he.2 high.eq h.so h.q.hv.2 h.q.hc h.b0 d5x2 hg d4x0 d1x0 h.cz h.q.hL wax2 d0x2 h.q.hv.1 bzero wax0
       ·rcases splitGap53 h.q.hp (by decide) (90) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 25 ζ h.b0 high.eq h.pay.pos d4x2 h.q.hi h.q.hc h.so d5x0 hg um d1x0 h.cz h.q.hL wax2 d0x2 d3x0 bzero wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 17 ζ h.pay.pos d5x0 h.so d3x0 g0x0 h.q.he.1 um h.b0 h.q.hi d1x0 h.cz h.q.hL wax2 d0x2 cm bzero wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 26 ζ cm high.eq d2x0 h.pay.pos ie g0x0 d3x1 h.q.hi uv d1x0 h.cz h.q.hL wax2 d0x2 d3x0 bzero wax0
    ·rcases splitGap53 h.q.hp (by decide) (89) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 27 ζ la h.b0 bone h.so high.eq h.q.hc h.q.ha h.pay.pos hg d1x0 un d2x0 h.cz h.q.hL wax2 d0x2 av wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k11 18 ζ ie d2x0 h.pay.pos h.q.he.2 cm g0x0 h.b0 un d1x0 bone h.cz h.q.hL wax2 d0x2 h.so h.q.hi wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 28 ζ d0x1 cm high.eq ie bone g0x0 lm d0x0 high.w2 av h.cz wax1 wax2 d2x2 uv h.q.hi wax0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f7 fg73k5 0 h.q.hv.1 h.q.hv.2 d0x1 d3x0 lm hg high.eq h.q.ha)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (798) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f9 fg73k7 1 d0x3 high.eq h.q.hv.2 h.q.hv.1 g0x0 d0x1 h.q.he.2 d5x0 d2x0 wax0)
        ·rcases step53 k (213) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 29 ζ high.eq d2x0 d6x0 h.q.hv.2 d3x0 g0x0 cm d5x0 d0x2 d0x0 ut h.cz wax1 wax2 d1x2 bzero wax0
         ·rcases step53 p (834) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 30 ζ d0x3 d2x0 d7x0 av h.q.he.2 hg h.q.hc d6x0 high.eq d0x0 un h.cz wax1 wax2 d1x2 bzero wax0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 31 ζ high.eq d2x0 av h.q.ha d0x2 g0x0 cm d7x0 d3x0 d0x0 d4x0 h.cz wax1 wax2 d1x2 bzero wax0
       ·exact False.elim (WidePrice73.f7 fg73k5 1 high.eq d4x0 d4x1 high.w2 hg h.q.hv.2 d2x0 h.q.he.2)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 0 ζ d0x3 high.eq d3x0 h.q.he.1 h.q.hi g0x0 d0x1 cm d0x0 ut h.cz wax1 wax2 d1x2 d2x0 bzero wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 1 ζ d0x3 ie d3x0 high.eq g0x0 h.q.hi cm d2x0 uv d0x0 h.cz wax1 wax2 d1x2 d3x1 bzero wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      rcases step53 k (213) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f8 fg73k6 6 lm d1x0 g0x0 h.q.he.2 d0x1 d3x0 high.eq wax0)
      ·rcases step53 p (834) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f9 fg73k7 2 d0x3 d3x0 high.eq d5x0 d0x2 g0x0 d1x0 h.q.he.2 wax0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 2 ζ d0x3 high.eq h.q.he.2 d5x0 cm g0x0 d3x0 d1x0 d0x0 ut h.cz wax1 wax2 d2x2 h.q.hi bzero wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 3 ζ d3x0 hg d4x0 h.q.hi d0x2 h.q.hc av h.q.ha high.eq d0x0 d1x0 h.cz wax1 wax2 d2x2 bzero wax0
     ·exact False.elim (WidePrice73.f6 fg73k4 3 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 4 ζ d0x3 h.q.hi h.q.he.1 high.eq lm g0x0 d0x1 cm d0x0 ut h.cz wax1 wax2 d1x2 ie bzero wax0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 5 ζ d0x3 h.q.he.1 cm d0x1 high.eq g0x0 h.q.hi lm d0x0 ut h.cz wax1 wax2 d1x2 ie bzero wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 6 ζ d0x1 cm ie high.eq g0x0 bone d0x0 high.w2 lm av h.cz h.q.hL y7 d2x1 uv h.q.hi wax0
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 7 ζ d0x3 high.eq high.w2 lm h.q.hv.1 g0x0 cm d0x0 ut h.cz h.q.hL y7 d1x1 d2x0 bzero wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 8 ζ d0x3 d0x1 h.q.hi cm d0x2 g0x0 ie high.eq d0x0 ut h.cz h.q.hL y7 d1x1 d2x0 bzero wax0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 9 ζ d0x3 cm h.q.ha lm g0x0 h.q.hi d0x1 d1x0 d0x0 ut h.cz h.q.hL y7 d2x1 high.eq bzero wax0
      ·exact False.elim (WidePrice73.f6 fg73k4 3 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 10 ζ d0x3 h.q.hi h.q.he.1 high.eq lm g0x0 d0x1 cm d0x0 ut h.cz h.q.hL y7 d1x1 ie bzero wax0
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 11 ζ d0x3 h.q.hi cm d0x1 h.q.he.1 g0x0 high.eq lm d0x0 ut h.cz h.q.hL y7 d1x1 ie bzero wax0
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 12 ζ d0x1 cm ie high.eq g0x0 bone d0x0 high.w2 av lm h.cz h.q.hL wax1 d2x1 uv h.q.hi ge8
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 13 ζ d0x3 high.eq d0x1 lm h.q.he.1 g0x0 cm h.q.hi high.w2 d0x0 ut h.cz h.q.hL wax1 d1x1 bzero ge8
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 14 ζ d0x3 h.q.hi cm h.q.ha g0x0 lm d0x1 d1x0 d0x0 ut h.cz h.q.hL wax1 d2x1 high.eq bzero ge8
      ·exact False.elim (WidePrice73.f6 fg73k4 4 high.w2 d0x2 h.q.hi h.q.he.2 d1x0 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 15 ζ d0x3 lm h.q.he.1 high.eq d0x1 g0x0 h.q.hi cm d0x0 ut h.cz h.q.hL wax1 d1x1 ie bzero ge8
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 16 ζ d0x3 h.q.hi cm d0x1 h.q.he.1 g0x0 high.eq lm d0x0 ut h.cz h.q.hL wax1 d1x1 ie bzero ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 17 ζ av high.eq h.q.he.1 g0x1 h.q.hi d0x0 h.b0 ie h.so h.pay.pos bone un h.cz h.q.hL y y2 bzero g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 18 ζ h.so h.q.hi av g0x1 high.eq h.q.he.1 h.b0 h.pay.pos g0x0 ie bone un h.cz d0x1 y y2 bzero d0x0
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 19 ζ d1x1 g0x1 high.w2 lm av ie g0x0 high.eq bone h.q.hi h.cz h.q.hL y y2 uv d1x0 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 20 ζ d1x3 h.q.he.1 h.q.hi g0x1 lm high.eq d1x1 g0x0 d1x0 ut h.cz h.q.hL y y2 high.w2 bzero d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 21 ζ d1x3 g0x1 g0x0 high.w5 high.w2 h.q.hi ie ut uv d1x0 h.cz h.q.hL y y2 high.eq bzero d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 22 ζ d1x3 h.q.hi g0x0 high.eq lm d1x1 h.q.he.1 g0x1 d1x0 ut h.cz h.q.hL y y2 ie bzero d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 23 ζ d1x3 g0x1 h.q.hi d1x1 high.eq h.q.he.1 g0x0 lm d1x0 ut h.cz h.q.hL y y2 ie bzero d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 24 ζ av g0x1 h.q.he.1 d0x0 h.q.hi high.eq h.b0 ie h.so h.pay.pos bone un h.cz h.q.hL y y2 bzero g0x0
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 25 ζ h.pay.pos g0x1 h.q.hi av h.q.he.1 high.eq high.w2 h.b0 h.q.hv.1 g0x0 d1x0 h.so h.cz d0x1 y y2 bzero h.q.ha
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 26 ζ d1x0 g0x1 h.q.hi av h.q.he.1 high.eq high.w2 h.b0 bone h.so un h.pay.pos h.cz d0x1 y y2 h.q.hv.1 g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 27 ζ d0x0 g0x0 h.q.hi lm high.eq ie h.pay.floor cm high.w2 av bone h.cz h.q.hL y y2 uv bzero
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k13 28 ζ av high.eq h.q.he.1 high.w2 g0x1 lm h.b0 h.q.hi h.so h.pay.pos bone un h.cz h.q.hL y y2 bzero g0x0
