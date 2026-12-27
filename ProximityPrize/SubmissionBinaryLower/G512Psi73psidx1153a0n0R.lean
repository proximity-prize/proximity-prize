import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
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
private noncomputable def fg73r4:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r5:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r6:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r7:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r8:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 512))
private noncomputable def fg73r9:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 512))
private noncomputable def fg73r10:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r11:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fg73r12:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 512))
private noncomputable def fg73r13:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r14:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 512)
private noncomputable def fg73r15:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r16:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 512)
private noncomputable def fg73r17:FQ.R:=.le (.mul (5) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r18:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r19:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 512))
private noncomputable def fg73r20:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (3) (.k 512))
private noncomputable def fg73r21:FQ.R:=.le (.mul (4) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r22:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fg73r23:FQ.R:=.le (.v 0) (.add (.v 1) (.v 2))
private noncomputable def fg73r24:FQ.R:=.eq (.v 3) (.k 0)
private noncomputable def fg73r25:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 128))
private noncomputable def fg73r26:FQ.R:=.le (.mul (4) (.add (.sub (.v 1) (.v 4)) (.v 2))) (.mul (-2) (.k 512))
private noncomputable def fg73r27:FQ.R:=.le (.k 3) (.v 0)
private noncomputable def fg73r28:FQ.R:=.le (.v 1) (.k 360)
private noncomputable def fg73r29:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 1))
private noncomputable def fg73r30:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 4)
private noncomputable def fg73r31:FQ.R:=.le (.k 512) (.v 3)
private noncomputable def fg73r32:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 1)) (.v 2))) (.mul (5) (.k 512))
private noncomputable def fg73r33:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.v 1)) (.v 2))
private noncomputable def fg73r34:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 127))
private noncomputable def fg73r35:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r36:FQ.R:=.le (.add (.add (.v 4) (.v 2)) (.v 5)) (.k 1)
private noncomputable def fg73r37:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 3)) (.v 1))) (.mul (-2) (.k 512))
private noncomputable def fg73r38:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r39:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 127))
private noncomputable def fg73r40:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.v 3)) (.k 1)
private noncomputable def fg73r41:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (-2) (.k 512))
private noncomputable def fg73r42:FQ.R:=.le (.add (.add (.v 4) (.v 2)) (.v 3)) (.k 1)
private noncomputable def fg73r43:FQ.R:=.le (.sub (.v 5) (.v 4)) (.mul (2) (.k 127))
private noncomputable def fg73r44:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 5)) (.v 1))) (.mul (-2) (.k 512))
private noncomputable def fg73r45:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r46:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r47:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r48:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 179))
private noncomputable def fg73r49:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 1))
private noncomputable def fg73r50:FQ.R:=.le (.k 512) (.v 2)
private noncomputable def fg73r51:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 1))) (.mul (5) (.k 512))
private noncomputable def fg73r52:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r53:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r54:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def fg73r55:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r56:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r57:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r58:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fg73r59:FQ.R:=.le (.add (.v 2) (.v 3)) (.k 1)
private noncomputable def fg73r60:FQ.R:=.le (.add (.v 1) (.mul (2) (.v 0))) (.mul (2) (.v 4))
private noncomputable def fg73r61:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 0))) (.v 4)) (.v 5)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def fg73r62:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 0))) (.k 512)
private noncomputable def fg73r63:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r64:FQ.R:=.le (.v 4) (.add (.v 5) (.v 1))
private noncomputable def fg73r65:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r66:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.v 7)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 1))) (.k 1))
private noncomputable def fg73r67:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r68:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r69:FQ.R:=.le (.sub (.mul (2) (.v 4)) (.mul (2) (.v 1))) (.v 7)
private noncomputable def fg73r70:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.k 512)
private noncomputable def fg73r71:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r72:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r73:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r74:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def fg73r75:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r76:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 512))
private noncomputable def fg73r77:FQ.R:=.le (.add (.v 2) (.v 0)) (.k 1)
private noncomputable def fg73r78:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 512))
private noncomputable def fg73r79:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fg73r80:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r81:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 4))
private noncomputable def fg73r82:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def fg73r83:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fg73r84:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r85:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r86:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fg73r87:FQ.R:=.le (.sub (.v 8) (.v 5)) (.mul (2) (.k 178))
private noncomputable def fg73r88:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (5) (.k 512))
private noncomputable def fg73r89:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fg73r90:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 6))) (.v 7)) (.sub (.mul (2) (.v 8)) (.v 1))
private noncomputable def fg73r91:FQ.R:=.le (.v 4) (.k 358)
private noncomputable def fg73r92:FQ.R:=.le (.add (.v 6) (.v 0)) (.v 5)
private noncomputable def fg73r93:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r94:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 1))) (.mul (5) (.k 512))
private noncomputable def fg73r95:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def fg73r96:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fg73r97:FQ.R:=.le (.v 6) (.k 333)
private noncomputable def fg73r98:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 7))) (.v 8)) (.sub (.mul (2) (.v 6)) (.v 0))
private noncomputable def fg73r99:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r100:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def fg73r101:FQ.R:=.le (.add (.v 7) (.v 5)) (.v 4)
private noncomputable def fg73r102:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def fg73r103:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 3)) (.v 0))) (.mul (5) (.k 512))
private noncomputable def fg73r104:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fg73r105:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 179))
private noncomputable def fg73r106:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 7))) (.v 5)) (.sub (.mul (2) (.v 8)) (.v 0))
private noncomputable def fg73r107:FQ.R:=.le (.add (.v 7) (.v 6)) (.k 1)
private noncomputable def fg73r108:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 3)) (.v 0))) (.mul (5) (.k 512))
private noncomputable def fg73r109:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (421072896) (.sub (.v 0) (.v 1))) (.mul (421072896) (.v 1))) (.mul (-802616320) (.v 2))) (.mul (123302204) (.v 3))) (.mul (278005956) (.sub (.v 4) (.v 5)))) (.mul (-401308160) (.v 6))) (.mul (-71578820) (.sub (.v 7) (.v 5)))) (.mul (333092710) (.v 8))) (.mul (7296512) (.add (.v 9) (.mul (25) (.v 10))))) (.mul (-91206400) (.v 11))) (.mul (9010505) (.v 12))) (.mul (16253618) (.v 13))) (.mul (648483) (.v 14))) (.mul (15949256) (.v 15))) (.k 0)
private noncomputable def fg73r110:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r111:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r112:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r113:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r114:FQ.R:=.le (.sub (.v 11) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r115:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r116:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r117:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r118:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r119:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r120:FQ.R:=.le (.sub (.v 11) (.k 2)) (.v 10)
private noncomputable def fg73r121:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 11) (.mul (2) (.v 5)))
private noncomputable def fg73r122:FQ.R:=.le (.mul (0) (.k 512)) (.v 15)
private noncomputable def fg73r123:FQ.R:=.le (.k 512) (.v 12)
private noncomputable def fg73r124:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r125:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 11))) (.mul (4) (.v 5))))
private noncomputable def fg73r126:FQ.R:=.le (.neg (.k 512)) (.v 13)
private noncomputable def fg73r127:FQ.R:=.le (.mul (-4) (.k 512)) (.v 14)
private noncomputable def fg73r128:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 512)
private noncomputable def fg73r129:FQ.R:=.le (.mul (-12) (.k 512)) (.v 14)
private noncomputable def fg73r130:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def fg73r131:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r132:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r133:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r134:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r135:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r136:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r137:FQ.R:=.le (.mul (-2) (.k 512)) (.v 15)
private noncomputable def fg73r138:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r139:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def fg73r140:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r141:FQ.R:=.le (.mul (2) (.v 5)) (.v 11)
private noncomputable def fg73r142:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r143:FQ.R:=.le (.v 11) (.k 0)
private noncomputable def fg73r144:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r145:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r146:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (512) (.neg (.k 3)))
private noncomputable def fg73r147:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r148:FQ.R:=.le (.mul (2) (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r149:FQ.R:=.le (.mul (512) (.add (.neg (.k 3)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r150:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r151:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r152:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 512))
private noncomputable def fg73r153:FQ.R:=.le (.mul (2) (.add (.k 128) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r154:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-3) (.k 512))
private noncomputable def fg73r155:FQ.R:=.le (.mul (-4) (.k 512)) (.v 15)
private noncomputable def fg73r156:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 11))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r157:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r158:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def fg73r159:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def fg73r160:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fg73r161:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r162:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def fg73r163:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r164:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fg73r165:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r166:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r167:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r168:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def fg73r169:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r170:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r171:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r172:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r173:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r174:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r175:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r176:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r177:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def fg73r178:FQ.R:=.le (.v 16) (.mul (2) (.v 4))
private noncomputable def fg73r179:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r180:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def fg73r181:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r182:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fg73r183:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r184:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r185:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def fg73r186:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r187:FQ.R:=.le (.mul (-8) (.k 512)) (.v 14)
private noncomputable def fg73r188:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 512))
private noncomputable def fg73r189:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 11))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r190:FQ.R:=.le (.k 1) (.add (.v 3) (.v 0))
private noncomputable def fg73r191:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (421072896) (.sub (.v 0) (.v 1))) (.mul (421072896) (.v 1))) (.mul (-802616320) (.v 2))) (.mul (123302204) (.v 3))) (.mul (278005956) (.sub (.v 4) (.v 5)))) (.mul (-401308160) (.v 6))) (.mul (-71578820) (.sub (.v 7) (.v 5)))) (.mul (333092710) (.v 8))) (.mul (802616320) (.v 6))) (.mul (7296512) (.add (.v 9) (.mul (25) (.v 10))))) (.mul (-91206400) (.v 11))) (.mul (-166546355) (.v 12))) (.mul (9010505) (.v 13))) (.mul (16253618) (.v 14))) (.mul (648483) (.v 15))) (.mul (15949256) (.v 16))) (.k 0)
private noncomputable def fg73r192:FQ.R:=.le (.sub (.mul (2) (.v 12)) (.v 0)) (.v 4)
private noncomputable def fg73r193:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r194:FQ.R:=.le (.neg (.k 512)) (.v 14)
private noncomputable def fg73r195:FQ.R:=.le (.add (.mul (-12) (.k 512)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r196:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fg73r197:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r198:FQ.R:=.le (.mul (-6) (.k 512)) (.v 16)
private noncomputable def fg73r199:FQ.R:=.le (.mul (-12) (.k 512)) (.v 15)
private noncomputable def fg73r200:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 512))) (.v 15)
private noncomputable def fg73r201:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r202:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r203:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r204:FQ.R:=.le (.mul (6) (.k 512)) (.v 16)
private noncomputable def fg73r205:FQ.R:=.le (.mul (4) (.k 512)) (.v 14)
private noncomputable def fg73r206:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r207:FQ.R:=.le (.sub (.v 12) (.k 512)) (.v 8)
private noncomputable def fg73r208:FQ.R:=.le (.mul (9) (.k 512)) (.v 15)
private noncomputable def fg73r209:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r210:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 179))
private noncomputable def fg73r211:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def fg73r212:FQ.R:=.le (.mul (0) (.k 512)) (.v 16)
private noncomputable def fg73r213:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 512))
private noncomputable def fg73r214:FQ.R:=.le (.v 3) (.k 333)
private noncomputable def fg73r215:FQ.R:=.le (.mul (2) (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r216:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 3)
private noncomputable def fg73r217:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fg73r218:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r219:FQ.R:=.le (.add (.mul (2) (.v 12)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def fg73r220:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fg73r221:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def fg73r222:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r223:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def fg73r224:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def fg73r225:FQ.R:=.le (.mul (5) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r226:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r227:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r228:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def fg73r229:FQ.R:=.le (.mul (-5) (.k 512)) (.v 15)
private noncomputable def fg73r230:FQ.R:=.le (.mul (-4) (.k 512)) (.v 16)
private noncomputable def fg73r231:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 14)
private noncomputable def fg73r232:FQ.R:=.le (.mul (4) (.v 12)) (.v 14)
private noncomputable def fg73r233:FQ.R:=.le (.mul (2) (.k 512)) (.v 15)
private noncomputable def fg73r234:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 12)) (.k 512))
private noncomputable def fg73r235:FQ.R:=.le (.v 17) (.mul (2) (.k 512))
private noncomputable def fg73r236:FQ.R:=.le (.v 17) (.mul (3) (.k 512))
private noncomputable def fg73r237:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r238:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 12)) (.v 17)) (.v 4))
private noncomputable def fg73r239:FQ.R:=.le (.mul (-9) (.k 512)) (.v 15)
private noncomputable def fg73r240:FQ.R:=.le (.mul (-3) (.k 512)) (.v 16)
private noncomputable def fg73r241:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 512))
private noncomputable def fg73r242:FQ.R:=.le (.mul (-2) (.k 512)) (.v 16)
private noncomputable def fg73r243:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 512))
private noncomputable def fg73r244:FQ.R:=.eq (.v 12) (.k 512)
private noncomputable def fg73r245:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def fg73r246:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (18) (.v 11))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r247:FQ.R:=.le (.add (.k 360) (.k 1)) (.v 4)
private noncomputable def fg73r248:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 180))
private noncomputable def fg73r249:FQ.R:=.le (.mul (2) (.add (.k 180) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r250:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fg73r251:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def fg73r252:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r253:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def fg73r254:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def fg73r255:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def fg73r256:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def fg73r257:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 170))
private noncomputable def fg73r258:FQ.R:=.le (.v 9) (.k 1679)
private noncomputable def fg73r259:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r260:FQ.R:=.le (.add (.k 1679) (.k 1)) (.v 9)
private noncomputable def fg73r261:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r262:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r263:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r264:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def fg73r265:FQ.R:=.le (.mul (-8) (.k 512)) (.v 15)
private noncomputable def fg73r266:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r267:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r268:FQ.R:=.eq (.v 8) (.v 12)
private noncomputable def fg73r269:FQ.R:=.eq (.v 12) (.mul (2) (.k 512))
private noncomputable def fg73r270:FQ.R:=.le (.mul (2) (.v 12)) (.mul (3) (.v 8))
private noncomputable def fg73r271:FQ.R:=.eq (.v 12) (.mul (3) (.k 512))
private noncomputable def fg73r272:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def fg73r273:FQ.R:=.le (.mul (4) (.k 512)) (.v 12)
private noncomputable def fg73r274:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r275:FQ.R:=.le (.v 18) (.k 512)
private noncomputable def fg73r276:FQ.R:=.le (.sub (.v 18) (.k 512)) (.v 14)
private noncomputable def fg73r277:FQ.R:=.le (.v 18) (.mul (2) (.k 512))
private noncomputable def fg73r278:FQ.R:=.le (.mul (2) (.k 512)) (.v 14)
private noncomputable def fg73r279:FQ.R:=.le (.v 18) (.mul (3) (.k 512))
private noncomputable def fg73r280:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def fg73r281:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) (.v 18))) (.v 15)
private noncomputable def fg73r282:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fg73r283:FQ.R:=.le (.mul (2) (.k 512)) (.v 12)
private noncomputable def fg73r284:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def fg73r285:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) (.v 19))) (.v 15)
private noncomputable def fg73r286:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r287:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fg73r288:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r289:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) (.v 17))) (.v 15)
private noncomputable def fg73r290:FQ.R:=.le (.sub (.v 19) (.k 512)) (.v 14)
private noncomputable def fg73r291:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) (.v 19))) (.v 16)
private noncomputable def fg73r292:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 18)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r0,fg73r2,fg73r3],[1,2,1]⟩,⟨[fg73r4,fg73r5,fg73r1],[1,2,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r6,fg73r7],[1,1]⟩,⟨[fg73r8,fg73r9],[-1,1]⟩,⟨[fg73r10,fg73r9],[1,1]⟩,⟨[fg73r11,fg73r12],[1,-1]⟩,⟨[fg73r11,fg73r13],[1,1]⟩,⟨[fg73r14,fg73r11],[-1,1]⟩,⟨[fg73r14,fg73r12],[1,-1]⟩,⟨[fg73r14,fg73r13],[1,1]⟩,⟨[fg73r11,fg73r15],[1,1]⟩,⟨[fg73r16,fg73r15],[1,1]⟩,⟨[fg73r11,fg73r17],[1,1]⟩,⟨[fg73r16,fg73r17],[1,1]⟩,⟨[fg73r12,fg73r17],[1,1]⟩,⟨[fg73r11,fg73r18],[1,1]⟩,⟨[fg73r16,fg73r18],[1,1]⟩,⟨[fg73r12,fg73r18],[1,1]⟩,⟨[fg73r19,fg73r20],[1,-1]⟩,⟨[fg73r20,fg73r21],[1,1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r22,fg73r23,fg73r24,fg73r25,fg73r26],[-4,4,4,4,1]⟩,⟨[fg73r27,fg73r28,fg73r29,fg73r30,fg73r31,fg73r32],[4,8,-4,4,8,1]⟩]
private theorem fg73k3:WidePrice73.allOkay73 5 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r33,fg73r34,fg73r35,fg73r36,fg73r37],[4,4,4,4,1]⟩,⟨[fg73r33,fg73r38,fg73r39,fg73r40,fg73r41],[4,4,4,4,1]⟩,⟨[fg73r33,fg73r38,fg73r42,fg73r43,fg73r44],[4,4,4,4,1]⟩,⟨[fg73r45,fg73r46,fg73r47,fg73r48,fg73r49,fg73r50,fg73r51],[10,-6,-6,10,2,12,1]⟩,⟨[fg73r52,fg73r53,fg73r54,fg73r55,fg73r56,fg73r57],[1,1,1,2,-3,1]⟩]
private theorem fg73k4:WidePrice73.allOkay73 6 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r1,fg73r58,fg73r59,fg73r60,fg73r47,fg73r35,fg73r61,fg73r62],[22,17,62,1,-62,2,2,-4]⟩]
private theorem fg73k5:WidePrice73.allOkay73 7 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r63,fg73r64,fg73r65,fg73r66,fg73r67,fg73r68,fg73r69,fg73r52,fg73r70],[2,4,1,1,43,2,1,51,-1]⟩,⟨[fg73r71,fg73r72,fg73r73,fg73r74,fg73r65,fg73r75,fg73r38,fg73r76,fg73r50],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r52,fg73r5,fg73r77,fg73r78,fg73r65,fg73r79,fg73r80,fg73r81,fg73r82],[14,1,6,1,2,5,2,-1,2]⟩]
private theorem fg73k6:WidePrice73.allOkay73 8 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r83,fg73r5,fg73r84,fg73r85,fg73r65,fg73r86,fg73r68,fg73r82,fg73r87,fg73r88],[6,14,2,10,6,-6,2,12,10,1]⟩,⟨[fg73r52,fg73r46,fg73r89,fg73r50,fg73r38,fg73r90,fg73r91,fg73r92,fg73r93,fg73r94],[14,-6,6,12,6,2,16,6,2,1]⟩,⟨[fg73r95,fg73r96,fg73r35,fg73r97,fg73r98,fg73r99,fg73r100,fg73r101,fg73r102,fg73r103],[-4,24,56,20,8,8,4,24,8,-1]⟩,⟨[fg73r95,fg73r104,fg73r35,fg73r105,fg73r65,fg73r106,fg73r100,fg73r107,fg73r102,fg73r108],[-6,10,2,10,14,2,6,6,12,1]⟩,⟨[fg73r83,fg73r84,fg73r85,fg73r65,fg73r86,fg73r68,fg73r82,fg73r87,fg73r5,fg73r88],[6,2,10,6,-6,2,12,10,14,1]⟩,⟨[fg73r52,fg73r46,fg73r89,fg73r50,fg73r38,fg73r91,fg73r92,fg73r93,fg73r90,fg73r94],[14,-6,6,12,6,16,6,2,2,1]⟩]
private theorem fg73k7:WidePrice73.allOkay73 9 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r109,fg73r110,fg73r111,fg73r112,fg73r99,fg73r52,fg73r113,fg73r114,fg73r35,fg73r115,fg73r116,fg73r117,fg73r118,fg73r119],[1,-123302204,194881024,206427136,333092710,226191872,7296512,91206400,24014336,9010505,16253618,648483,15949256,182412800]⟩,⟨[fg73r109,fg73r110,fg73r111,fg73r112,fg73r99,fg73r52,fg73r113,fg73r120,fg73r35,fg73r115,fg73r116,fg73r117,fg73r118,fg73r121],[1,-123302204,194881024,206427136,333092710,226191872,7296512,182412800,388839936,9010505,16253618,648483,15949256,91206400]⟩,⟨[fg73r109,fg73r110,fg73r111,fg73r112,fg73r99,fg73r52,fg73r113,fg73r120,fg73r35,fg73r116,fg73r117,fg73r122,fg73r119,fg73r123],[1,-123302204,194881024,206427136,333092710,226191872,7296512,91206400,206427136,16253618,648483,15949256,91206400,9010505]⟩,⟨[fg73r109,fg73r123,fg73r112,fg73r99,fg73r111,fg73r124,fg73r85,fg73r120,fg73r125,fg73r126,fg73r127,fg73r122,fg73r68,fg73r119,fg73r128],[3,27031515,181490688,999278130,1022433792,890174464,343858176,448735488,7296512,48760854,1945449,47847768,890174464,98502912,-165441773]⟩,⟨[fg73r109,fg73r125,fg73r112,fg73r99,fg73r111,fg73r124,fg73r85,fg73r120,fg73r115,fg73r126,fg73r129,fg73r130,fg73r68,fg73r119,fg73r131],[3,7296512,181490688,999278130,1022433792,890174464,343858176,448735488,27031515,48760854,1945449,47847768,890174464,98502912,165441773]⟩,⟨[fg73r109,fg73r132,fg73r133,fg73r99,fg73r52,fg73r134,fg73r113,fg73r135,fg73r120,fg73r115,fg73r126,fg73r136,fg73r137,fg73r138,fg73r119,fg73r139],[3,1203924480,619281408,999278130,1263218688,389762048,21889536,424400384,273619200,27031515,48760854,1945449,47847768,194881024,273619200,202668120]⟩,⟨[fg73r109,fg73r123,fg73r132,fg73r133,fg73r99,fg73r52,fg73r134,fg73r113,fg73r135,fg73r120,fg73r126,fg73r136,fg73r122,fg73r138,fg73r119,fg73r139],[3,27031515,1203924480,619281408,999278130,1263218688,389762048,21889536,424400384,273619200,48760854,1945449,47847768,194881024,273619200,202668120]⟩,⟨[fg73r109,fg73r140,fg73r123,fg73r141,fg73r99,fg73r52,fg73r142,fg73r113,fg73r143,fg73r144,fg73r133,fg73r126,fg73r136,fg73r145,fg73r119,fg73r146],[1,401308160,9010505,103213568,333092710,19764736,194881024,7296512,194419968,802616320,206427136,16253618,648483,15949256,182412800,51606784]⟩,⟨[fg73r109,fg73r143,fg73r123,fg73r144,fg73r99,fg73r5,fg73r147,fg73r52,fg73r113,fg73r141,fg73r148,fg73r126,fg73r136,fg73r145,fg73r140,fg73r119,fg73r149],[3,583259904,27031515,1628324864,999278130,194881024,194881024,678575616,21889536,309640704,814162432,48760854,1945449,47847768,389762048,547238400,48720256]⟩,⟨[fg73r109,fg73r144,fg73r140,fg73r123,fg73r138,fg73r99,fg73r52,fg73r121,fg73r113,fg73r120,fg73r133,fg73r126,fg73r136,fg73r145,fg73r142,fg73r146],[1,802616320,401308160,9010505,24014336,333092710,19764736,91206400,7296512,182412800,206427136,16253618,648483,15949256,170866688,51606784]⟩,⟨[fg73r109,fg73r121,fg73r150,fg73r123,fg73r144,fg73r99,fg73r5,fg73r147,fg73r52,fg73r113,fg73r120,fg73r148,fg73r126,fg73r136,fg73r145,fg73r140,fg73r149],[3,273619200,72043008,27031515,1628324864,999278130,194881024,194881024,678575616,21889536,547238400,814162432,48760854,1945449,47847768,389762048,48720256]⟩,⟨[fg73r109,fg73r93,fg73r141,fg73r132,fg73r123,fg73r52,fg73r99,fg73r5,fg73r147,fg73r113,fg73r151,fg73r143,fg73r126,fg73r136,fg73r145,fg73r119,fg73r152],[1,407081216,103213568,401308160,9010505,220418816,333092710,200654080,200654080,7296512,-401308160,194419968,16253618,648483,15949256,182412800,51606784]⟩,⟨[fg73r109,fg73r132,fg73r141,fg73r123,fg73r52,fg73r99,fg73r151,fg73r113,fg73r143,fg73r153,fg73r126,fg73r136,fg73r145,fg73r119,fg73r134],[1,194881024,103213568,9010505,421072896,333092710,217973248,7296512,194419968,206427136,16253618,648483,15949256,182412800,194881024]⟩,⟨[fg73r109,fg73r132,fg73r133,fg73r99,fg73r52,fg73r134,fg73r113,fg73r135,fg73r120,fg73r115,fg73r126,fg73r136,fg73r145,fg73r138,fg73r119,fg73r154],[3,1203924480,619281408,999278130,1263218688,389762048,21889536,424400384,273619200,27031515,48760854,1945449,47847768,194881024,273619200,154820352]⟩,⟨[fg73r109,fg73r132,fg73r133,fg73r99,fg73r52,fg73r134,fg73r113,fg73r135,fg73r120,fg73r115,fg73r126,fg73r136,fg73r155,fg73r138,fg73r152,fg73r119],[3,1203924480,619281408,999278130,1263218688,389762048,21889536,424400384,273619200,27031515,48760854,1945449,47847768,194881024,202668120,273619200]⟩]
private theorem fg73k8:WidePrice73.allOkay73 16 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r109,fg73r156,fg73r157,fg73r68,fg73r158,fg73r73,fg73r99,fg73r111,fg73r124,fg73r120,fg73r112,fg73r115,fg73r126,fg73r127,fg73r159,fg73r160,fg73r128],[9,45603200,1571957376,1067114880,248081408,660775296,2997834390,2662785920,1563277696,1641715200,700906112,81094545,146282562,5836347,143543304,20065408,-773592775]⟩,⟨[fg73r109,fg73r125,fg73r161,fg73r132,fg73r112,fg73r143,fg73r99,fg73r162,fg73r135,fg73r65,fg73r115,fg73r126,fg73r127,fg73r159,fg73r52,fg73r119,fg73r128],[3,7296512,1022433792,1701009408,181490688,448735488,999278130,1022433792,343858176,678575616,27031515,48760854,1945449,47847768,810834944,547238400,-421050221]⟩,⟨[fg73r109,fg73r163,fg73r112,fg73r65,fg73r111,fg73r99,fg73r157,fg73r143,fg73r35,fg73r115,fg73r126,fg73r127,fg73r159,fg73r164,fg73r119,fg73r128],[1,3648256,133462016,54723840,304328704,333092710,109447680,91206400,60496896,9010505,16253618,648483,15949256,36482560,182412800,-67308111]⟩,⟨[fg73r109,fg73r165,fg73r111,fg73r124,fg73r99,fg73r112,fg73r73,fg73r65,fg73r143,fg73r141,fg73r115,fg73r126,fg73r127,fg73r159,fg73r161,fg73r119,fg73r128],[1,3648256,413776384,36482560,333092710,5773056,54723840,200654080,188646912,97440512,9010505,16253618,648483,15949256,36482560,182412800,-67308111]⟩,⟨[fg73r109,fg73r73,fg73r111,fg73r124,fg73r99,fg73r161,fg73r35,fg73r166,fg73r112,fg73r143,fg73r115,fg73r126,fg73r127,fg73r159,fg73r65,fg73r119,fg73r128],[1,18241280,267846144,36482560,333092710,36482560,24014336,3648256,115220736,91206400,9010505,16253618,648483,15949256,91206400,182412800,-67308111]⟩,⟨[fg73r109,fg73r167,fg73r141,fg73r112,fg73r168,fg73r99,fg73r111,fg73r65,fg73r143,fg73r115,fg73r126,fg73r127,fg73r159,fg73r124,fg73r119,fg73r128],[1,3648256,24475392,78738176,54723840,333092710,304328704,164171520,115681792,9010505,16253618,648483,15949256,36482560,182412800,-67308111]⟩,⟨[fg73r109,fg73r169,fg73r124,fg73r111,fg73r35,fg73r99,fg73r65,fg73r68,fg73r112,fg73r143,fg73r115,fg73r126,fg73r127,fg73r159,fg73r161,fg73r119,fg73r128],[3,1824128,109447680,803538432,181490688,999278130,364825600,109447680,400386048,273619200,27031515,48760854,1945449,47847768,72965120,547238400,-201924333]⟩,⟨[fg73r109,fg73r170,fg73r124,fg73r111,fg73r161,fg73r99,fg73r65,fg73r68,fg73r35,fg73r143,fg73r115,fg73r126,fg73r127,fg73r159,fg73r112,fg73r119,fg73r128],[3,912064,109447680,876503552,36482560,999278130,437790720,255377920,181490688,273619200,27031515,48760854,1945449,47847768,400386048,547238400,-201924333]⟩,⟨[fg73r109,fg73r73,fg73r65,fg73r111,fg73r99,fg73r112,fg73r171,fg73r143,fg73r68,fg73r115,fg73r126,fg73r127,fg73r159,fg73r164,fg73r119,fg73r128],[1,30248448,298094592,413776384,333092710,103213568,3648256,91206400,158398464,9010505,16253618,648483,15949256,36482560,182412800,-67308111]⟩,⟨[fg73r109,fg73r165,fg73r111,fg73r65,fg73r73,fg73r99,fg73r161,fg73r112,fg73r143,fg73r141,fg73r115,fg73r126,fg73r127,fg73r159,fg73r124,fg73r119,fg73r128],[1,3648256,413776384,200654080,54723840,333092710,36482560,5773056,188646912,97440512,9010505,16253618,648483,15949256,36482560,182412800,-67308111]⟩,⟨[fg73r109,fg73r172,fg73r65,fg73r73,fg73r99,fg73r112,fg73r111,fg73r143,fg73r35,fg73r115,fg73r126,fg73r127,fg73r159,fg73r164,fg73r119,fg73r128],[1,3648256,109447680,72965120,333092710,133462016,267846144,91206400,60496896,9010505,16253618,648483,15949256,36482560,182412800,-67308111]⟩,⟨[fg73r109,fg73r161,fg73r166,fg73r111,fg73r99,fg73r112,fg73r124,fg73r65,fg73r143,fg73r35,fg73r115,fg73r126,fg73r127,fg73r159,fg73r73,fg73r119,fg73r128],[1,36482560,3648256,267846144,333092710,115220736,36482560,91206400,91206400,24014336,9010505,16253618,648483,15949256,18241280,182412800,-67308111]⟩,⟨[fg73r109,fg73r173,fg73r174,fg73r111,fg73r99,fg73r112,fg73r73,fg73r65,fg73r143,fg73r35,fg73r115,fg73r126,fg73r127,fg73r159,fg73r119,fg73r128],[1,1824128,1824128,267846144,333092710,133462016,36482560,100327040,91206400,60496896,9010505,16253618,648483,15949256,182412800,-67308111]⟩,⟨[fg73r109,fg73r175,fg73r73,fg73r65,fg73r111,fg73r99,fg73r112,fg73r173,fg73r143,fg73r35,fg73r115,fg73r126,fg73r127,fg73r159,fg73r164,fg73r119,fg73r128],[13,7296512,729651200,1477543680,3336069632,4330205230,1880936448,3648256,1185683200,1078320128,117136565,211297034,8430279,207340328,401308160,2371366400,-875005443]⟩,⟨[fg73r109,fg73r169,fg73r111,fg73r65,fg73r124,fg73r99,fg73r112,fg73r161,fg73r143,fg73r35,fg73r115,fg73r126,fg73r127,fg73r159,fg73r73,fg73r119,fg73r128],[3,1824128,803538432,310101760,109447680,999278130,345662208,72965120,273619200,72043008,27031515,48760854,1945449,47847768,54723840,547238400,-201924333]⟩,⟨[fg73r109,fg73r176,fg73r73,fg73r173,fg73r65,fg73r99,fg73r112,fg73r111,fg73r143,fg73r35,fg73r115,fg73r126,fg73r127,fg73r159,fg73r164,fg73r119,fg73r128],[7,1824128,437790720,3648256,747892480,2331648970,934234112,1874923008,638444800,423478272,63073535,113775326,4539381,111644792,182412800,1276889600,-471156777]⟩,⟨[fg73r109,fg73r170,fg73r111,fg73r161,fg73r65,fg73r99,fg73r112,fg73r124,fg73r143,fg73r141,fg73r115,fg73r126,fg73r127,fg73r159,fg73r73,fg73r119,fg73r128],[3,912064,876503552,36482560,310101760,999278130,272697088,109447680,310562816,36943616,27031515,48760854,1945449,47847768,127688960,547238400,-201924333]⟩,⟨[fg73r109,fg73r177,fg73r65,fg73r112,fg73r99,fg73r178,fg73r171,fg73r143,fg73r141,fg73r115,fg73r126,fg73r127,fg73r159,fg73r111,fg73r119,fg73r128],[3,72965120,620203520,35560448,999278130,182412800,10944768,438251776,164632576,27031515,48760854,1945449,47847768,1241329152,547238400,-201924333]⟩,⟨[fg73r109,fg73r179,fg73r65,fg73r180,fg73r178,fg73r111,fg73r99,fg73r144,fg73r52,fg73r143,fg73r141,fg73r115,fg73r126,fg73r127,fg73r159,fg73r119,fg73r128],[1,206427136,36482560,3648256,109447680,121915904,333092710,558784512,145930240,194419968,103213568,9010505,16253618,648483,15949256,182412800,-67308111]⟩,⟨[fg73r109,fg73r173,fg73r174,fg73r111,fg73r65,fg73r99,fg73r35,fg73r112,fg73r143,fg73r73,fg73r115,fg73r126,fg73r127,fg73r159,fg73r119,fg73r128],[1,1824128,1824128,267846144,100327040,333092710,60496896,133462016,91206400,36482560,9010505,16253618,648483,15949256,182412800,-67308111]⟩,⟨[fg73r109,fg73r175,fg73r178,fg73r111,fg73r73,fg73r179,fg73r99,fg73r144,fg73r173,fg73r143,fg73r141,fg73r115,fg73r126,fg73r127,fg73r159,fg73r119,fg73r128],[13,7296512,401308160,3336069632,1404578560,403392768,4330205230,3761872896,3648256,2527459584,1341776384,117136565,211297034,8430279,207340328,2371366400,-875005443]⟩,⟨[fg73r109,fg73r176,fg73r178,fg73r179,fg73r111,fg73r73,fg73r99,fg73r144,fg73r168,fg73r143,fg73r141,fg73r115,fg73r126,fg73r127,fg73r159,fg73r119,fg73r128],[3,912064,109447680,35560448,803538432,328343040,999278130,800772096,36482560,583259904,309640704,27031515,48760854,1945449,47847768,547238400,-201924333]⟩,⟨[fg73r109,fg73r173,fg73r181,fg73r132,fg73r111,fg73r99,fg73r52,fg73r124,fg73r143,fg73r141,fg73r115,fg73r126,fg73r127,fg73r159,fg73r182,fg73r119,fg73r128],[1,3648256,425322496,261150976,121915904,333092710,704714752,297633536,194419968,103213568,9010505,16253618,648483,15949256,109447680,182412800,-67308111]⟩,⟨[fg73r109,fg73r183,fg73r141,fg73r132,fg73r112,fg73r111,fg73r99,fg73r168,fg73r65,fg73r143,fg73r115,fg73r126,fg73r127,fg73r159,fg73r119,fg73r128],[1,3648256,24475392,36482560,78738176,304328704,333092710,54723840,36482560,115681792,9010505,16253618,648483,15949256,182412800,-67308111]⟩,⟨[fg73r109,fg73r143,fg73r65,fg73r112,fg73r99,fg73r157,fg73r171,fg73r111,fg73r73,fg73r115,fg73r126,fg73r127,fg73r159,fg73r164,fg73r119,fg73r128],[1,91206400,218895360,103213568,333092710,79199232,3648256,334577152,30248448,9010505,16253618,648483,15949256,36482560,182412800,-67308111]⟩,⟨[fg73r109,fg73r161,fg73r165,fg73r73,fg73r112,fg73r99,fg73r65,fg73r124,fg73r143,fg73r141,fg73r115,fg73r126,fg73r127,fg73r159,fg73r111,fg73r119,fg73r128],[1,36482560,3648256,54723840,5773056,333092710,200654080,36482560,188646912,97440512,9010505,16253618,648483,15949256,413776384,182412800,-67308111]⟩,⟨[fg73r109,fg73r172,fg73r111,fg73r65,fg73r99,fg73r73,fg73r112,fg73r143,fg73r35,fg73r115,fg73r126,fg73r127,fg73r159,fg73r164,fg73r119,fg73r128],[1,3648256,267846144,109447680,333092710,72965120,133462016,91206400,60496896,9010505,16253618,648483,15949256,36482560,182412800,-67308111]⟩,⟨[fg73r109,fg73r166,fg73r111,fg73r73,fg73r65,fg73r99,fg73r161,fg73r112,fg73r143,fg73r35,fg73r115,fg73r126,fg73r127,fg73r159,fg73r124,fg73r119,fg73r128],[1,3648256,267846144,18241280,91206400,333092710,36482560,115220736,91206400,24014336,9010505,16253618,648483,15949256,36482560,182412800,-67308111]⟩,⟨[fg73r109,fg73r184,fg73r174,fg73r65,fg73r124,fg73r99,fg73r111,fg73r73,fg73r144,fg73r143,fg73r141,fg73r115,fg73r126,fg73r127,fg73r159,fg73r119,fg73r128],[11,10944768,29186048,337804544,291860480,3664019810,3238168064,1468082176,2060582912,2138619648,1135349248,99115555,178789798,7133313,175441816,2006540800,-740389221]⟩,⟨[fg73r109,fg73r175,fg73r73,fg73r65,fg73r111,fg73r99,fg73r112,fg73r184,fg73r143,fg73r35,fg73r115,fg73r126,fg73r127,fg73r159,fg73r164,fg73r119,fg73r128],[25,14593024,1459302400,2936846080,6404293120,8327317750,3628410880,3648256,2280160000,2096143360,225262625,406340450,16212075,398731400,875581440,4560320000,-1682702775]⟩,⟨[fg73r109,fg73r169,fg73r124,fg73r179,fg73r73,fg73r99,fg73r111,fg73r161,fg73r144,fg73r143,fg73r141,fg73r115,fg73r126,fg73r127,fg73r159,fg73r119,fg73r128],[3,1824128,109447680,35560448,364825600,999278130,803538432,72965120,691324416,583259904,309640704,27031515,48760854,1945449,47847768,547238400,-201924333]⟩,⟨[fg73r109,fg73r176,fg73r73,fg73r184,fg73r65,fg73r99,fg73r112,fg73r111,fg73r143,fg73r35,fg73r115,fg73r126,fg73r127,fg73r159,fg73r164,fg73r119,fg73r128],[13,3648256,875581440,3648256,1477543680,4330205230,1735006208,3481999872,1185683200,786459648,117136565,211297034,8430279,207340328,437790720,2371366400,-875005443]⟩]
private theorem fg73k9:WidePrice73.allOkay73 17 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r109,fg73r170,fg73r124,fg73r161,fg73r65,fg73r99,fg73r111,fg73r73,fg73r144,fg73r143,fg73r141,fg73r115,fg73r126,fg73r127,fg73r159,fg73r119,fg73r128],[3,912064,109447680,36482560,37404672,999278130,876503552,400386048,545394176,583259904,309640704,27031515,48760854,1945449,47847768,547238400,-201924333]⟩,⟨[fg73r109,fg73r184,fg73r185,fg73r132,fg73r52,fg73r99,fg73r181,fg73r124,fg73r135,fg73r143,fg73r115,fg73r126,fg73r127,fg73r159,fg73r182,fg73r119,fg73r128],[75,255608448,12007168,28760033920,64442434560,24981953250,50546787840,15954154880,15482035200,6840480000,675787875,1219021350,48636225,1196194200,20268568320,13680960000,-4988072485]⟩,⟨[fg73r109,fg73r171,fg73r65,fg73r111,fg73r141,fg73r99,fg73r73,fg73r112,fg73r143,fg73r115,fg73r126,fg73r127,fg73r159,fg73r164,fg73r119,fg73r128],[1,3648256,218895360,413776384,79199232,333092710,109447680,24014336,170405632,9010505,16253618,648483,15949256,36482560,182412800,-67308111]⟩,⟨[fg73r109,fg73r161,fg73r165,fg73r65,fg73r99,fg73r73,fg73r124,fg73r112,fg73r143,fg73r141,fg73r115,fg73r126,fg73r127,fg73r159,fg73r111,fg73r119,fg73r128],[1,36482560,3648256,200654080,333092710,54723840,36482560,5773056,188646912,97440512,9010505,16253618,648483,15949256,413776384,182412800,-67308111]⟩,⟨[fg73r109,fg73r166,fg73r65,fg73r73,fg73r161,fg73r99,fg73r112,fg73r111,fg73r143,fg73r35,fg73r115,fg73r126,fg73r127,fg73r159,fg73r124,fg73r119,fg73r128],[1,3648256,91206400,18241280,36482560,333092710,115220736,267846144,91206400,24014336,9010505,16253618,648483,15949256,36482560,182412800,-67308111]⟩,⟨[fg73r109,fg73r186,fg73r174,fg73r144,fg73r124,fg73r99,fg73r111,fg73r73,fg73r143,fg73r141,fg73r115,fg73r126,fg73r127,fg73r159,fg73r65,fg73r119,fg73r128],[5,5472384,12768896,787381760,182412800,1665463550,1521643520,667310080,972099840,516067840,45052525,81268090,3242415,79746280,180909440,912064000,-336540555]⟩,⟨[fg73r109,fg73r175,fg73r111,fg73r65,fg73r73,fg73r99,fg73r112,fg73r186,fg73r143,fg73r35,fg73r115,fg73r126,fg73r127,fg73r159,fg73r164,fg73r119,fg73r128],[19,10944768,4870181376,2207194880,1167441920,6328761490,2754673664,3648256,1732921600,1587231744,171199595,308818742,12321177,303035864,693168640,3465843200,-1278854109]⟩,⟨[fg73r109,fg73r169,fg73r73,fg73r144,fg73r124,fg73r99,fg73r111,fg73r161,fg73r143,fg73r141,fg73r115,fg73r126,fg73r127,fg73r159,fg73r179,fg73r119,fg73r128],[3,1824128,364825600,691324416,109447680,999278130,803538432,72965120,583259904,309640704,27031515,48760854,1945449,47847768,35560448,547238400,-201924333]⟩,⟨[fg73r109,fg73r176,fg73r65,fg73r186,fg73r73,fg73r99,fg73r112,fg73r111,fg73r143,fg73r35,fg73r115,fg73r126,fg73r127,fg73r159,fg73r164,fg73r119,fg73r128],[5,1368096,556359040,1824128,364825600,1665463550,667310080,1339230720,456032000,302484480,45052525,81268090,3242415,79746280,182412800,912064000,-336540555]⟩,⟨[fg73r109,fg73r170,fg73r144,fg73r161,fg73r124,fg73r99,fg73r111,fg73r73,fg73r143,fg73r141,fg73r115,fg73r126,fg73r127,fg73r159,fg73r65,fg73r119,fg73r128],[3,912064,545394176,36482560,109447680,999278130,876503552,400386048,583259904,309640704,27031515,48760854,1945449,47847768,37404672,547238400,-201924333]⟩,⟨[fg73r109,fg73r186,fg73r111,fg73r141,fg73r181,fg73r124,fg73r99,fg73r52,fg73r143,fg73r132,fg73r115,fg73r126,fg73r127,fg73r159,fg73r182,fg73r119,fg73r128],[1,3648256,48950784,103213568,644217856,370598656,333092710,923610112,194419968,334116096,9010505,16253618,648483,15949256,255377920,182412800,-67308111]⟩,⟨[fg73r109,fg73r156,fg73r157,fg73r68,fg73r158,fg73r73,fg73r99,fg73r111,fg73r124,fg73r120,fg73r112,fg73r115,fg73r126,fg73r187,fg73r130,fg73r160,fg73r188],[9,45603200,1571957376,1067114880,248081408,660775296,2997834390,2662785920,1563277696,1641715200,700906112,81094545,146282562,5836347,143543304,20065408,-773592775]⟩,⟨[fg73r109,fg73r125,fg73r161,fg73r132,fg73r112,fg73r143,fg73r99,fg73r162,fg73r135,fg73r65,fg73r115,fg73r126,fg73r187,fg73r130,fg73r52,fg73r119,fg73r188],[3,7296512,1022433792,1701009408,181490688,448735488,999278130,1022433792,343858176,678575616,27031515,48760854,1945449,47847768,810834944,547238400,-421050221]⟩,⟨[fg73r109,fg73r163,fg73r111,fg73r65,fg73r124,fg73r99,fg73r112,fg73r73,fg73r143,fg73r141,fg73r115,fg73r126,fg73r187,fg73r130,fg73r161,fg73r119,fg73r188],[1,3648256,413776384,36482560,36482560,333092710,5773056,54723840,188646912,97440512,9010505,16253618,648483,15949256,36482560,182412800,-67308111]⟩,⟨[fg73r109,fg73r173,fg73r112,fg73r132,fg73r111,fg73r99,fg73r52,fg73r143,fg73r35,fg73r65,fg73r115,fg73r126,fg73r187,fg73r130,fg73r161,fg73r119,fg73r188],[1,3648256,206427136,145930240,121915904,333092710,182412800,91206400,206427136,91206400,9010505,16253618,648483,15949256,109447680,182412800,-67308111]⟩,⟨[fg73r109,fg73r183,fg73r141,fg73r132,fg73r112,fg73r111,fg73r99,fg73r168,fg73r65,fg73r143,fg73r115,fg73r126,fg73r187,fg73r130,fg73r119,fg73r188],[1,3648256,24475392,36482560,78738176,304328704,333092710,54723840,36482560,115681792,9010505,16253618,648483,15949256,182412800,-67308111]⟩,⟨[fg73r109,fg73r184,fg73r125,fg73r132,fg73r112,fg73r124,fg73r99,fg73r161,fg73r35,fg73r143,fg73r115,fg73r126,fg73r187,fg73r130,fg73r52,fg73r119,fg73r188],[75,255608448,12007168,19170633600,9649436160,21726718080,24981953250,20448675840,3672751104,7128652032,675787875,1219021350,48636225,1196194200,39432477184,13680960000,-4988072485]⟩,⟨[fg73r109,fg73r186,fg73r111,fg73r132,fg73r112,fg73r124,fg73r99,fg73r161,fg73r35,fg73r143,fg73r115,fg73r126,fg73r187,fg73r130,fg73r52,fg73r119,fg73r188],[1,3648256,48950784,200654080,133462016,237136640,333092710,255377920,60496896,91206400,9010505,16253618,648483,15949256,401308160,182412800,-67308111]⟩,⟨[fg73r109,fg73r140,fg73r189,fg73r148,fg73r123,fg73r52,fg73r99,fg73r190,fg73r120,fg73r177,fg73r144,fg73r126,fg73r136,fg73r145,fg73r85,fg73r119,fg73r152],[1,304328704,7296512,60496896,9010505,138633728,333092710,632671744,120392448,36482560,766133760,16253618,648483,15949256,24014336,62020352,36482560]⟩,⟨[fg73r191,fg73r52,fg73r192,fg73r193,fg73r140,fg73r99,fg73r138,fg73r113,fg73r120,fg73r116,fg73r194,fg73r195,fg73r196,fg73r135,fg73r119,fg73r123],[1,810834944,206427136,791070208,389762048,333092710,194881024,7296512,91206400,9010505,16253618,648483,15949256,11546112,91206400,246307917]⟩,⟨[fg73r191,fg73r147,fg73r197,fg73r193,fg73r52,fg73r99,fg73r5,fg73r192,fg73r113,fg73r135,fg73r120,fg73r116,fg73r194,fg73r195,fg73r198,fg73r65,fg73r119,fg73r123],[3,194881024,872488,1009043456,873456640,999278130,194881024,814162432,21889536,619281408,273619200,27031515,48760854,1945449,47847768,194881024,273619200,1128685799]⟩,⟨[fg73r191,fg73r147,fg73r128,fg73r52,fg73r99,fg73r5,fg73r193,fg73r192,fg73r113,fg73r135,fg73r120,fg73r116,fg73r194,fg73r199,fg73r198,fg73r65,fg73r119,fg73r123],[3,194881024,4963859,873456640,999278130,194881024,1009043456,814162432,21889536,619281408,273619200,27031515,48760854,1945449,47847768,194881024,273619200,1128685799]⟩,⟨[fg73r191,fg73r113,fg73r147,fg73r192,fg73r193,fg73r52,fg73r99,fg73r5,fg73r123,fg73r135,fg73r120,fg73r116,fg73r117,fg73r200,fg73r198,fg73r65,fg73r119,fg73r201],[3,21889536,194881024,814162432,1009043456,873456640,999278130,194881024,1128685799,619281408,273619200,27031515,48760854,1945449,47847768,194881024,273619200,872488]⟩,⟨[fg73r191,fg73r147,fg73r202,fg73r52,fg73r99,fg73r5,fg73r65,fg73r193,fg73r113,fg73r203,fg73r114,fg73r116,fg73r204,fg73r205,fg73r206,fg73r207,fg73r119,fg73r208],[3,194881024,19855436,1261835520,499639065,194881024,37404672,1166519808,21889536,583259904,273619200,27031515,47847768,48760854,230902528,499639065,547238400,1945449]⟩,⟨[fg73r191,fg73r202,fg73r209,fg73r65,fg73r121,fg73r52,fg73r99,fg73r193,fg73r113,fg73r120,fg73r203,fg73r116,fg73r204,fg73r205,fg73r206,fg73r207,fg73r208],[3,19855436,97440512,157476352,273619200,1689002240,499639065,1046448128,21889536,547238400,36021504,27031515,47847768,48760854,680700416,499639065,1945449]⟩,⟨[fg73r191,fg73r52,fg73r113,fg73r147,fg73r207,fg73r99,fg73r5,fg73r144,fg73r210,fg73r211,fg73r150,fg73r114,fg73r116,fg73r194,fg73r122,fg73r212,fg73r119,fg73r213],[3,678575616,21889536,194881024,499639065,499639065,194881024,1628324864,1203924480,2018086912,1166519808,273619200,27031515,48760854,1945449,47847768,547238400,4963859]⟩,⟨[fg73r191,fg73r214,fg73r207,fg73r150,fg73r113,fg73r99,fg73r5,fg73r215,fg73r147,fg73r193,fg73r114,fg73r116,fg73r194,fg73r122,fg73r212,fg73r68,fg73r119,fg73r213],[1,1348331264,166546355,388839936,7296512,166546355,514404096,720831232,514404096,1122139392,91206400,9010505,16253618,648483,15949256,2377139456,182412800,-110706319]⟩,⟨[fg73r191,fg73r207,fg73r215,fg73r113,fg73r52,fg73r99,fg73r144,fg73r65,fg73r150,fg73r114,fg73r116,fg73r194,fg73r122,fg73r212,fg73r216,fg73r119,fg73r213],[1,166546355,206427136,7296512,421072896,166546355,802616320,607735296,388839936,91206400,9010505,16253618,648483,15949256,194881024,182412800,17894705]⟩,⟨[fg73r191,fg73r214,fg73r207,fg73r68,fg73r217,fg73r99,fg73r147,fg73r5,fg73r215,fg73r135,fg73r113,fg73r114,fg73r116,fg73r194,fg73r122,fg73r212,fg73r119,fg73r213],[1,226191872,166546355,147654144,748092928,166546355,140357632,140357632,346784768,388839936,7296512,91206400,9010505,16253618,648483,15949256,182412800,-17194703]⟩,⟨[fg73r191,fg73r52,fg73r113,fg73r147,fg73r120,fg73r99,fg73r5,fg73r144,fg73r210,fg73r121,fg73r150,fg73r211,fg73r116,fg73r194,fg73r122,fg73r212,fg73r207,fg73r213],[3,678575616,21889536,194881024,547238400,499639065,194881024,1628324864,1203924480,273619200,72043008,2018086912,27031515,48760854,1945449,47847768,499639065,4963859]⟩,⟨[fg73r191,fg73r214,fg73r120,fg73r150,fg73r113,fg73r99,fg73r5,fg73r215,fg73r147,fg73r121,fg73r193,fg73r116,fg73r194,fg73r122,fg73r212,fg73r68,fg73r207,fg73r213],[1,1348331264,182412800,24014336,7296512,166546355,514404096,720831232,514404096,91206400,1122139392,9010505,16253618,648483,15949256,2377139456,166546355,-110706319]⟩,⟨[fg73r191,fg73r207,fg73r215,fg73r150,fg73r113,fg73r52,fg73r99,fg73r144,fg73r120,fg73r121,fg73r65,fg73r116,fg73r194,fg73r122,fg73r212,fg73r216,fg73r213],[1,166546355,206427136,24014336,7296512,421072896,166546355,802616320,182412800,91206400,607735296,9010505,16253618,648483,15949256,194881024,17894705]⟩]
private theorem fg73k10:WidePrice73.allOkay73 17 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r191,fg73r218,fg73r219,fg73r193,fg73r147,fg73r220,fg73r99,fg73r5,fg73r65,fg73r52,fg73r113,fg73r221,fg73r120,fg73r116,fg73r194,fg73r195,fg73r196,fg73r119,fg73r123],[15,163479936,2442487296,3852838912,1788567552,1410351616,4996390650,1788567552,2166783488,4803229696,109447680,1032135680,1368096000,135157575,243804270,9727245,239238840,1368096000,2386779267]⟩,⟨[fg73r191,fg73r147,fg73r218,fg73r193,fg73r65,fg73r52,fg73r99,fg73r5,fg73r221,fg73r219,fg73r113,fg73r120,fg73r35,fg73r116,fg73r194,fg73r195,fg73r198,fg73r119,fg73r123],[5,596189184,134239592,814162432,1192378368,1130959360,1665463550,596189184,814162432,814162432,36482560,456032000,1410351616,45052525,81268090,3242415,79746280,456032000,795593089]⟩,⟨[fg73r191,fg73r147,fg73r128,fg73r193,fg73r65,fg73r52,fg73r99,fg73r5,fg73r221,fg73r219,fg73r113,fg73r120,fg73r35,fg73r116,fg73r194,fg73r199,fg73r198,fg73r119,fg73r123],[5,596189184,143966837,814162432,1192378368,1130959360,1665463550,596189184,814162432,814162432,36482560,456032000,1410351616,45052525,81268090,3242415,79746280,456032000,795593089]⟩,⟨[fg73r191,fg73r113,fg73r147,fg73r219,fg73r221,fg73r193,fg73r52,fg73r99,fg73r5,fg73r65,fg73r123,fg73r114,fg73r35,fg73r116,fg73r117,fg73r200,fg73r198,fg73r119,fg73r188],[5,36482560,596189184,814162432,814162432,814162432,1130959360,1665463550,596189184,1192378368,795593089,456032000,498287616,45052525,81268090,3242415,79746280,912064000,134239592]⟩,⟨[fg73r191,fg73r121,fg73r147,fg73r219,fg73r120,fg73r193,fg73r52,fg73r99,fg73r5,fg73r65,fg73r123,fg73r35,fg73r113,fg73r116,fg73r117,fg73r200,fg73r198,fg73r221,fg73r188],[5,456032000,596189184,814162432,912064000,814162432,1130959360,1665463550,596189184,1192378368,795593089,2322415616,36482560,45052525,81268090,3242415,79746280,814162432,134239592]⟩,⟨[fg73r191,fg73r222,fg73r223,fg73r193,fg73r224,fg73r99,fg73r221,fg73r207,fg73r52,fg73r135,fg73r120,fg73r116,fg73r194,fg73r200,fg73r198,fg73r140,fg73r119,fg73r131],[1,282439168,7296512,610782208,177241088,166546355,7296512,166546355,805663232,184537600,91206400,9010505,16253618,648483,15949256,24936448,91206400,47364024]⟩,⟨[fg73r191,fg73r222,fg73r223,fg73r193,fg73r221,fg73r224,fg73r99,fg73r120,fg73r207,fg73r135,fg73r52,fg73r116,fg73r194,fg73r155,fg73r198,fg73r140,fg73r119,fg73r225],[1,282439168,7296512,610782208,7296512,177241088,166546355,91206400,166546355,184537600,805663232,9010505,16253618,648483,15949256,24936448,91206400,45418575]⟩,⟨[fg73r191,fg73r222,fg73r223,fg73r193,fg73r221,fg73r224,fg73r99,fg73r135,fg73r207,fg73r52,fg73r120,fg73r116,fg73r194,fg73r199,fg73r198,fg73r140,fg73r119,fg73r226],[1,282439168,7296512,610782208,7296512,177241088,166546355,184537600,166546355,805663232,91206400,9010505,16253618,648483,15949256,24936448,91206400,45418575]⟩,⟨[fg73r191,fg73r147,fg73r202,fg73r52,fg73r227,fg73r99,fg73r5,fg73r193,fg73r113,fg73r135,fg73r120,fg73r116,fg73r228,fg73r229,fg73r230,fg73r231,fg73r65,fg73r119,fg73r123],[3,194881024,19855436,873456640,407081216,999278130,194881024,1009043456,21889536,619281408,273619200,27031515,358320362,1945449,47847768,48760854,194881024,273619200,1128685799]⟩,⟨[fg73r191,fg73r147,fg73r232,fg73r52,fg73r202,fg73r99,fg73r5,fg73r113,fg73r135,fg73r120,fg73r116,fg73r193,fg73r229,fg73r230,fg73r228,fg73r65,fg73r227,fg73r119,fg73r123],[3,194881024,48760854,873456640,19855436,999278130,194881024,21889536,619281408,273619200,27031515,1009043456,1945449,47847768,407081216,194881024,407081216,273619200,1323729215]⟩,⟨[fg73r191,fg73r147,fg73r202,fg73r52,fg73r227,fg73r99,fg73r5,fg73r193,fg73r113,fg73r135,fg73r120,fg73r116,fg73r233,fg73r231,fg73r207,fg73r212,fg73r65,fg73r119,fg73r234],[3,194881024,19855436,873456640,407081216,694682481,194881024,1009043456,21889536,619281408,273619200,27031515,1945449,48760854,304595649,47847768,194881024,273619200,358320362]⟩,⟨[fg73r191,fg73r147,fg73r52,fg73r202,fg73r99,fg73r5,fg73r193,fg73r113,fg73r135,fg73r120,fg73r116,fg73r233,fg73r235,fg73r123,fg73r212,fg73r232,fg73r65,fg73r227,fg73r119],[3,194881024,873456640,19855436,999278130,194881024,1009043456,21889536,619281408,273619200,27031515,1945449,407081216,1323729215,47847768,48760854,194881024,407081216,273619200]⟩,⟨[fg73r191,fg73r147,fg73r202,fg73r52,fg73r234,fg73r99,fg73r5,fg73r193,fg73r113,fg73r135,fg73r120,fg73r116,fg73r207,fg73r227,fg73r212,fg73r65,fg73r231,fg73r119,fg73r208],[3,194881024,19855436,873456640,358320362,694682481,194881024,1009043456,21889536,619281408,273619200,27031515,304595649,407081216,47847768,194881024,48760854,273619200,1945449]⟩,⟨[fg73r191,fg73r147,fg73r52,fg73r236,fg73r99,fg73r5,fg73r193,fg73r113,fg73r135,fg73r120,fg73r116,fg73r123,fg73r202,fg73r212,fg73r232,fg73r65,fg73r227,fg73r119,fg73r208],[3,194881024,873456640,407081216,999278130,194881024,1009043456,21889536,619281408,273619200,27031515,1323729215,19855436,47847768,48760854,194881024,407081216,273619200,1945449]⟩,⟨[fg73r191,fg73r237,fg73r68,fg73r120,fg73r221,fg73r193,fg73r147,fg73r99,fg73r5,fg73r220,fg73r123,fg73r238,fg73r113,fg73r116,fg73r117,fg73r239,fg73r198,fg73r119,fg73r188],[3,1161668864,2292026880,273619200,206427136,1203924480,822381056,999278130,822381056,514404096,942023399,-720831232,21889536,27031515,48760854,1945449,47847768,273619200,318713875]⟩,⟨[fg73r191,fg73r193,fg73r238,fg73r221,fg73r147,fg73r65,fg73r52,fg73r99,fg73r5,fg73r113,fg73r123,fg73r120,fg73r35,fg73r116,fg73r194,fg73r130,fg73r240,fg73r119,fg73r241],[5,814162432,-814162432,814162432,596189184,1192378368,1130959360,1665463550,596189184,36482560,795593089,456032000,1410351616,45052525,81268090,3242415,79746280,456032000,143966837]⟩,⟨[fg73r191,fg73r5,fg73r238,fg73r147,fg73r65,fg73r52,fg73r99,fg73r193,fg73r113,fg73r123,fg73r221,fg73r120,fg73r35,fg73r116,fg73r117,fg73r159,fg73r242,fg73r119,fg73r243],[5,596189184,-814162432,596189184,1192378368,1130959360,1665463550,814162432,36482560,795593089,814162432,456032000,1410351616,45052525,81268090,3242415,79746280,456032000,143966837]⟩,⟨[fg73r191,fg73r238,fg73r223,fg73r135,fg73r215,fg73r52,fg73r244,fg73r151,fg73r193,fg73r207,fg73r114,fg73r116,fg73r194,fg73r122,fg73r212,fg73r245,fg73r119,fg73r213],[1,282439168,7296512,388839936,742119424,1345605120,398331981,-736947712,1150724096,333092710,91206400,9010505,16253618,648483,15949256,275142656,182412800,-45418575]⟩,⟨[fg73r191,fg73r246,fg73r247,fg73r216,fg73r238,fg73r52,fg73r207,fg73r99,fg73r248,fg73r144,fg73r135,fg73r213,fg73r116,fg73r194,fg73r122,fg73r212,fg73r120,fg73r114],[1,7296512,571252736,596189184,36482560,421072896,239511475,93581235,437790720,588892672,213723648,45256625,9010505,16253618,648483,15949256,182412800,40130816]⟩,⟨[fg73r191,fg73r246,fg73r52,fg73r238,fg73r249,fg73r193,fg73r99,fg73r250,fg73r207,fg73r135,fg73r120,fg73r116,fg73r194,fg73r122,fg73r212,fg73r216,fg73r114,fg73r213],[1,7296512,992325632,36482560,133462016,571252736,93581235,17639936,239511475,231363584,182412800,9010505,16253618,648483,15949256,596189184,40130816,45256625]⟩,⟨[fg73r191,fg73r238,fg73r193,fg73r121,fg73r5,fg73r68,fg73r214,fg73r99,fg73r147,fg73r251,fg73r85,fg73r113,fg73r116,fg73r194,fg73r122,fg73r212,fg73r120,fg73r123,fg73r213],[3,-720831232,1203924480,273619200,822381056,2085599744,1161668864,999278130,822381056,720831232,72043008,21889536,27031515,48760854,1945449,47847768,547238400,942023399,28296659]⟩,⟨[fg73r191,fg73r238,fg73r121,fg73r216,fg73r251,fg73r99,fg73r144,fg73r52,fg73r123,fg73r85,fg73r113,fg73r116,fg73r194,fg73r122,fg73r212,fg73r120,fg73r65,fg73r213],[1,-103213568,91206400,298094592,103213568,333092710,802616320,421072896,39880781,24014336,7296512,9010505,16253618,648483,15949256,182412800,401308160,43698097]⟩,⟨[fg73r191,fg73r246,fg73r221,fg73r65,fg73r252,fg73r253,fg73r244,fg73r193,fg73r207,fg73r238,fg73r120,fg73r52,fg73r116,fg73r117,fg73r155,fg73r240,fg73r223,fg73r254],[27,136809600,1401812224,959370752,1281419776,4522955520,3234023455,15143149312,8993503170,12911298560,4925145600,9795748224,243283635,438847686,17509041,430629912,60196224,-2320778325]⟩,⟨[fg73r191,fg73r255,fg73r221,fg73r124,fg73r256,fg73r253,fg73r99,fg73r123,fg73r140,fg73r143,fg73r35,fg73r116,fg73r117,fg73r155,fg73r240,fg73r257,fg73r119,fg73r254],[3,10944768,2171634432,236214528,1022433792,346584320,999278130,886698215,2392374016,273619200,5895621888,27031515,48760854,1945449,47847768,2920449024,547238400,-201924333]⟩,⟨[fg73r191,fg73r255,fg73r193,fg73r144,fg73r258,fg73r238,fg73r244,fg73r256,fg73r207,fg73r143,fg73r141,fg73r116,fg73r117,fg73r155,fg73r240,fg73r259,fg73r119,fg73r254],[31,514404096,8551712256,16329393664,802616320,15880758272,26598579539,10736717312,10325874010,6027019008,3199620608,279325655,503862158,20102973,494426936,6847876608,5654796800,-6099633041]⟩,⟨[fg73r191,fg73r238,fg73r65,fg73r144,fg73r259,fg73r244,fg73r207,fg73r260,fg73r52,fg73r143,fg73r141,fg73r116,fg73r117,fg73r155,fg73r240,fg73r256,fg73r119,fg73r254],[1,97440512,607735296,802616320,303867648,28334669,333092710,7296512,421072896,194419968,103213568,9010505,16253618,648483,15949256,97440512,182412800,-30825551]⟩,⟨[fg73r191,fg73r255,fg73r52,fg73r252,fg73r151,fg73r238,fg73r244,fg73r193,fg73r207,fg73r135,fg73r143,fg73r116,fg73r117,fg73r155,fg73r240,fg73r245,fg73r119,fg73r254],[3,10944768,1265343488,742119424,-2383834624,280314368,60989671,1203924480,999278130,619281408,273619200,27031515,48760854,1945449,47847768,170866688,547238400,-201924333]⟩,⟨[fg73r191,fg73r261,fg73r207,fg73r220,fg73r253,fg73r244,fg73r52,fg73r262,fg73r144,fg73r143,fg73r141,fg73r116,fg73r117,fg73r155,fg73r240,fg73r238,fg73r119,fg73r254],[9,32834304,2997834390,272236032,1441522176,182969013,1892703232,1246641152,9126874112,1749779712,928922112,81094545,146282562,5836347,143543304,3723987456,1641715200,-605772999]⟩,⟨[fg73r191,fg73r263,fg73r52,fg73r65,fg73r238,fg73r253,fg73r244,fg73r264,fg73r207,fg73r143,fg73r141,fg73r116,fg73r117,fg73r155,fg73r240,fg73r193,fg73r119,fg73r254],[3,21889536,622047744,935156224,2298401280,863113216,644710631,400386048,999278130,583259904,309640704,27031515,48760854,1945449,47847768,2407848960,547238400,-311372013]⟩,⟨[fg73r191,fg73r263,fg73r65,fg73r207,fg73r264,fg73r238,fg73r244,fg73r52,fg73r253,fg73r143,fg73r141,fg73r116,fg73r117,fg73r155,fg73r240,fg73r193,fg73r119,fg73r254],[3,21889536,935156224,999278130,400386048,2298401280,644710631,622047744,863113216,583259904,309640704,27031515,48760854,1945449,47847768,2407848960,547238400,-311372013]⟩,⟨[fg73r191,fg73r246,fg73r221,fg73r65,fg73r252,fg73r193,fg73r244,fg73r253,fg73r207,fg73r238,fg73r120,fg73r52,fg73r116,fg73r194,fg73r265,fg73r198,fg73r223,fg73r226],[27,136809600,1401812224,959370752,1281419776,15143149312,3234023455,4522955520,8993503170,12911298560,4925145600,9795748224,243283635,438847686,17509041,430629912,60196224,2320778325]⟩,⟨[fg73r191,fg73r255,fg73r238,fg73r52,fg73r256,fg73r65,fg73r244,fg73r207,fg73r193,fg73r143,fg73r141,fg73r116,fg73r194,fg73r265,fg73r198,fg73r252,fg73r119,fg73r226],[3,10944768,280314368,355123712,170866688,910219776,60989671,999278130,122838016,583259904,309640704,27031515,48760854,1945449,47847768,571252736,547238400,201924333]⟩]
private theorem fg73k11:WidePrice73.allOkay73 18 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r191,fg73r261,fg73r52,fg73r207,fg73r266,fg73r252,fg73r244,fg73r193,fg73r253,fg73r143,fg73r141,fg73r116,fg73r194,fg73r265,fg73r198,fg73r238,fg73r119,fg73r226],[3,10944768,1046448128,999278130,186221440,367712128,60989671,1155895808,17319168,583259904,309640704,27031515,48760854,1945449,47847768,-57490176,547238400,201924333]⟩,⟨[fg73r191,fg73r263,fg73r52,fg73r65,fg73r238,fg73r253,fg73r244,fg73r264,fg73r207,fg73r143,fg73r141,fg73r116,fg73r194,fg73r265,fg73r198,fg73r193,fg73r119,fg73r226],[3,21889536,622047744,935156224,2298401280,863113216,644710631,400386048,999278130,583259904,309640704,27031515,48760854,1945449,47847768,2407848960,547238400,311372013]⟩,⟨[fg73r191,fg73r263,fg73r52,fg73r207,fg73r264,fg73r65,fg73r244,fg73r238,fg73r253,fg73r143,fg73r141,fg73r116,fg73r194,fg73r265,fg73r198,fg73r193,fg73r119,fg73r226],[3,21889536,622047744,999278130,400386048,935156224,644710631,2298401280,863113216,583259904,309640704,27031515,48760854,1945449,47847768,2407848960,547238400,311372013]⟩,⟨[fg73r191,fg73r267,fg73r223,fg73r253,fg73r120,fg73r52,fg73r221,fg73r99,fg73r193,fg73r207,fg73r252,fg73r238,fg73r116,fg73r194,fg73r199,fg73r198,fg73r135,fg73r119],[27,1226301525,197005824,2572341248,2462572800,9615038976,1822564352,2603186145,13604667392,6390317025,1534392320,6091465216,243283635,438847686,17509041,430629912,105839616,2462572800]⟩,⟨[fg73r191,fg73r221,fg73r238,fg73r65,fg73r268,fg73r52,fg73r253,fg73r5,fg73r193,fg73r147,fg73r113,fg73r120,fg73r35,fg73r116,fg73r194,fg73r159,fg73r242,fg73r119,fg73r269],[3,402117357,29783154,81972938,-999278130,1542376638,143966837,184953306,1265918379,184953306,21889536,273619200,587070663,27031515,48760854,1945449,47847768,273619200,-1015940105]⟩,⟨[fg73r191,fg73r221,fg73r270,fg73r65,fg73r52,fg73r253,fg73r238,fg73r5,fg73r193,fg73r147,fg73r113,fg73r120,fg73r35,fg73r116,fg73r194,fg73r159,fg73r242,fg73r119,fg73r271],[3,402117357,333092710,81972938,1542376638,143966837,29783154,184953306,1265918379,184953306,21889536,273619200,587070663,27031515,48760854,1945449,47847768,273619200,-682847395]⟩,⟨[fg73r191,fg73r221,fg73r238,fg73r65,fg73r52,fg73r272,fg73r253,fg73r5,fg73r193,fg73r147,fg73r113,fg73r120,fg73r35,fg73r116,fg73r194,fg73r159,fg73r242,fg73r119,fg73r273],[3,402117357,29783154,81972938,1542376638,999278130,143966837,184953306,1265918379,184953306,21889536,273619200,587070663,27031515,48760854,1945449,47847768,273619200,16661975]⟩]
private theorem fg73k12:WidePrice73.allOkay73 18 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r191,fg73r202,fg73r65,fg73r147,fg73r220,fg73r274,fg73r99,fg73r5,fg73r193,fg73r52,fg73r113,fg73r221,fg73r120,fg73r116,fg73r275,fg73r229,fg73r230,fg73r276,fg73r119,fg73r123],[15,1727602044,2166783488,1788567552,1410351616,610621824,4996390650,1788567552,3852838912,4803229696,109447680,1032135680,1368096000,135157575,366817554,9727245,239238840,243804270,1368096000,2386779267]⟩,⟨[fg73r191,fg73r202,fg73r65,fg73r147,fg73r220,fg73r99,fg73r5,fg73r193,fg73r52,fg73r113,fg73r221,fg73r120,fg73r116,fg73r233,fg73r277,fg73r123,fg73r212,fg73r274,fg73r119,fg73r278],[15,1727602044,2166783488,1788567552,1410351616,4996390650,1788567552,3852838912,4803229696,109447680,1032135680,1368096000,135157575,9727245,610621824,2386779267,239238840,610621824,1368096000,243804270]⟩,⟨[fg73r191,fg73r202,fg73r65,fg73r147,fg73r220,fg73r279,fg73r99,fg73r5,fg73r193,fg73r52,fg73r113,fg73r221,fg73r120,fg73r116,fg73r123,fg73r274,fg73r212,fg73r276,fg73r119,fg73r208],[15,1727602044,2166783488,1788567552,1410351616,366817554,4996390650,1788567552,3852838912,4803229696,109447680,1032135680,1368096000,135157575,2386779267,610621824,239238840,243804270,1368096000,9727245]⟩,⟨[fg73r191,fg73r202,fg73r179,fg73r147,fg73r138,fg73r274,fg73r99,fg73r5,fg73r193,fg73r52,fg73r113,fg73r221,fg73r120,fg73r116,fg73r73,fg73r207,fg73r204,fg73r276,fg73r119,fg73r208],[3,161268100,14833960,248511776,34151160,48760854,889725897,248511776,1218758440,1702290640,21889536,195043416,273619200,27031515,462872392,109552233,47847768,48760854,273619200,1945449]⟩,⟨[fg73r191,fg73r147,fg73r202,fg73r52,fg73r227,fg73r193,fg73r5,fg73r207,fg73r113,fg73r135,fg73r120,fg73r116,fg73r280,fg73r206,fg73r281,fg73r231,fg73r282,fg73r203,fg73r119,fg73r283],[3,194881024,19855436,1276405887,144456390,1203924480,194881024,999278130,21889536,8263938,273619200,27031515,47847768,208068223,1945449,48760854,5836347,305508735,273619200,1100810013]⟩]
private theorem fg73k13:WidePrice73.allOkay73 19 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r191,fg73r202,fg73r65,fg73r147,fg73r220,fg73r274,fg73r52,fg73r5,fg73r193,fg73r207,fg73r113,fg73r221,fg73r120,fg73r116,fg73r284,fg73r285,fg73r117,fg73r276,fg73r286,fg73r119,fg73r283],[15,1727602044,2166783488,1788567552,1410351616,581440089,4803229696,1788567552,3852838912,4996390650,109447680,1032135680,1368096000,135157575,239238840,9727245,140841861,102962409,29181735,1368096000,7383169917]⟩,⟨[fg73r191,fg73r207,fg73r202,fg73r227,fg73r287,fg73r288,fg73r147,fg73r5,fg73r65,fg73r193,fg73r52,fg73r120,fg73r116,fg73r289,fg73r113,fg73r290,fg73r231,fg73r291,fg73r292,fg73r119,fg73r283],[21,6994946910,2193295884,281683722,1636471796,770365437,2391321084,2391321084,2582802928,5844668432,6949868552,1915334400,189220605,13618143,153226752,100496685,240829293,334934376,1444989952,1915334400,10787131839]⟩,⟨[fg73r191,fg73r207,fg73r202,fg73r227,fg73r287,fg73r288,fg73r147,fg73r5,fg73r65,fg73r193,fg73r52,fg73r120,fg73r116,fg73r280,fg73r113,fg73r290,fg73r73,fg73r285,fg73r292,fg73r119,fg73r283],[3,999278130,165447972,95695536,11961668,54597201,267677292,267677292,73211824,1130712656,1399508396,273619200,27031515,47847768,21889536,48760854,258790020,1945449,206427136,273619200,1319198817]⟩]
private theorem fg73k14:WidePrice73.allOkay73 20 fg73c14=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G512Psi73psidx1153a0n0R:JRulesB72 .d .psi 512 ⟨421072896,421072896,-802616320,123302204,278005956,-401308160,-71578820,0,333092710,802616320,7296512,-91206400,-166546355,9010505,16253618,0,648483⟩ 15949256 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 512≤z ∨ 4*(k-r+w)≤ -3*512 ∨ (4*(k-r+w)= -2*512 ∧ 4*512≤yJ ∧ -4*512≤yW) ∨ (4*(k-r+w)= -512 ∧ 2*512≤yJ) ∨ 0≤4*(k-r+w):=by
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 0 ζ z0x0 erz ezr h.q.hc h.q.hi h.pay.pos d1x0 un h.cz z0x1 z0x3 d0x3 bzero
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 1 ζ z0x0 erz ezr h.q.hc h.q.hi h.pay.pos bone un h.cz z0x1 z0x3 d0x3 d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 2 ζ z0x0 erz ezr h.q.hc h.q.hi h.pay.pos bone un z0x1 z0x3 d0x4 bzero d0x3
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 0 ζ d1x1 hz.hw h.q.hv.1 az h.q.hr h.q.hc erz h.q.hv.2 bone ezr h.cz h.q.hL z0x1 d0x1 h.pay.floor z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 1 ζ rb h.limit ez ezr d1x0 h.q.hc d1x1 uv h.q.he.1 h.cz h.q.hL z0x1 d0x1 h.q.hi bzero z0x0
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d2x0 d1x0)
     ·exact False.elim (WidePrice73.f3 fg73k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 2 ζ d1x3 ezr h.q.he.1 erz h.q.hc hz.hw d1x0 un h.cz h.q.hL z0x1 d0x1 d2x0 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 3 ζ d2x0 erz h.q.hv.2 h.q.hc ezr h.q.hr h.q.he.1 d1x0 ut h.cz h.q.hL z0x1 d0x1 h.limit bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 4 ζ h.q.hr erz h.q.hv.2 h.q.hc h.limit un d2x1 ezr d1x0 h.cz h.q.hL z0x1 d0x1 h.q.he.1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 5 ζ d2x0 ut ezr d1x2 h.q.hc erz h.q.he.1 d1x0 h.cz h.q.hL z0x1 d0x1 h.q.hv.2 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 6 ζ d2x0 h.q.hv.2 erz un h.q.hc h.q.he.1 h.q.hv.1 ezr d1x0 h.cz h.q.hL z0x1 d0x1 h.limit bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 7 ζ d2x0 h.q.hv.2 erz h.limit h.q.hc h.q.he.1 h.q.hv.1 un d1x0 h.cz h.q.hL z0x1 d0x1 ezr bzero z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d1x0)
      ·exact False.elim (WidePrice73.f3 fg73k2 0 d1x1 d3x0)
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 8 ζ h.q.hr h.q.he.1 erz h.q.hc ezr d4x0 d1x0 h.q.hv.1 h.cz h.q.hL z0x1 d0x1 d5x0 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 9 ζ d5x0 erz h.q.he.1 h.q.hr h.q.hc h.limit ezr d1x0 ut h.cz h.q.hL z0x1 d0x1 h.q.hv.2 bzero z0x0
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 10 ζ d4x1 h.q.he.1 h.q.hr h.q.hc ezr erz d1x0 un h.cz h.q.hL z0x1 d0x1 d5x0 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 11 ζ h.limit d5x1 erz h.q.hc ezr h.q.hv.2 h.q.he.1 d1x0 un h.cz h.q.hL z0x1 d0x1 h.q.hr bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 12 ζ d1x3 d4x0 erz h.q.hc ezr h.q.hr h.q.he.1 d1x0 un h.cz h.q.hL z0x1 d0x1 bzero z0x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 13 ζ d4x0 h.q.hr h.q.he.1 erz h.q.hc ezr d1x3 d1x0 un h.cz h.q.hL z0x1 d0x1 d5x0 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 14 ζ d5x0 erz h.q.he.1 h.q.hv.2 h.q.hc ezr h.limit d1x0 un h.cz h.q.hL z0x1 d0x1 h.q.hr bzero z0x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 15 ζ d4x0 h.q.hr d1x3 h.q.he.1 h.q.hc ezr erz d1x0 un h.cz h.q.hL z0x1 d0x1 d5x0 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 16 ζ d5x0 erz h.limit h.q.he.1 h.q.hc ezr h.q.hv.2 d1x0 ut h.cz h.q.hL z0x1 d0x1 h.q.hr bzero z0x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d1x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 17 ζ av h.q.he.1 ezr h.q.hc d3x0 d4x0 d1x0 ut h.cz h.q.hL z0x1 d0x1 erz bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 18 ζ re h.q.he.1 d4x0 d3x0 erz h.q.hc d2x0 h.q.hi d1x0 ut h.cz h.q.hL z0x1 d0x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 19 ζ d1x3 d4x0 erz h.q.he.1 h.q.hc un ezr d1x0 h.q.hr h.cz h.q.hL z0x1 d0x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 20 ζ d4x0 d3x0 erz h.q.hr re h.q.hc d2x0 d1x3 d1x0 ut h.cz h.q.hL z0x1 d0x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 21 ζ d4x0 d3x0 re erz h.q.hr h.q.hc d2x0 d1x2 d1x0 ut h.cz h.q.hL z0x1 d0x1 bzero z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 22 ζ d1x3 vr ez erz h.q.hc h.q.hi h.q.hv.2 d1x0 ut h.cz h.q.hL z0x1 d0x1 d2x1 bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 23 ζ d1x3 ut ez ezr erz h.q.hc d1x2 h.q.he.1 d1x0 h.cz h.q.hL z0x1 d0x1 bzero z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact False.elim (WidePrice73.f8 fg73k6 0 h.so hz.hw h.q.he.1 d3x0 h.q.hv.2 h.b0 az h.q.hv.1 z0x0)
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d1x0)
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 24 ζ d1x0 h.q.he.1 ezr h.q.hc hz.hw d4x0 erz h.q.hr h.cz h.q.hL z0x1 d0x1 d5x0 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 25 ζ h.limit d5x0 h.q.hr ezr h.q.hc h.q.he.1 h.q.hv.2 d1x0 ut h.cz h.q.hL z0x1 d0x1 erz bzero z0x0
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 26 ζ d4x1 erz h.q.he.1 h.q.hc h.q.hr ezr d1x0 un h.cz h.q.hL z0x1 d0x1 d5x0 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 27 ζ d5x1 erz h.q.hr h.q.he.1 h.q.hc h.limit ezr d1x0 un h.cz h.q.hL z0x1 d0x1 h.q.hv.2 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 28 ζ d1x3 d4x0 h.q.he.1 h.q.hv.2 h.q.hc erz h.q.hr d2x0 d1x0 ut h.cz h.q.hL z0x1 d0x1 bzero z0x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 29 ζ d4x0 h.q.hr h.q.he.1 erz h.q.hc ezr d1x3 d1x0 un h.cz h.q.hL z0x1 d0x1 d5x0 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 30 ζ d5x0 h.q.hv.2 re h.q.hr h.q.hc erz h.limit d2x0 d1x0 ut h.cz h.q.hL z0x1 d0x1 bzero z0x0
       ·rcases alignedPay with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 31 ζ d4x0 h.q.hr d1x3 h.q.he.1 h.q.hc ezr erz d1x0 un h.cz h.q.hL z0x1 d0x1 d5x0 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 0 ζ d5x0 h.q.hv.2 h.limit h.q.he.1 h.q.hc erz h.q.hr d2x0 d1x0 ut h.cz h.q.hL z0x1 d0x1 bzero z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact False.elim (WidePrice73.f7 fg73k5 0 vw vr h.q.hv.2 d1x2 d2x0 h.q.he.1 d3x0 z0x0)
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d1x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 1 ζ d1x3 d3x0 ez h.q.hi h.q.hc vr h.q.hv.2 uv d1x0 h.cz h.q.hL z0x1 d0x1 d2x1 bzero z0x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d3x0,alignedPay⟩|⟨⟨d3x0,d3x1⟩,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩|⟨d3x0,alignedPay⟩
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 2 ζ d3x0 h.q.he.1 erz ut h.q.hc h.q.hr ezr d1x0 h.cz h.q.hL z0x1 d0x1 d4x0 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 3 ζ h.limit d4x0 h.q.he.1 h.q.hc h.q.hr h.q.hv.2 ezr d1x0 ut h.cz h.q.hL z0x1 d0x1 erz bzero z0x0
      ·rcases alignedPay with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 10 ζ d3x1 h.q.he.1 h.q.hr h.q.hc ezr erz d1x0 un h.cz h.q.hL z0x1 d0x1 d4x0 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 4 ζ d4x1 h.q.he.1 h.q.hr h.limit h.q.hc ezr erz d1x0 un h.cz h.q.hL z0x1 d0x1 h.q.hv.2 bzero z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 5 ζ d1x3 d3x0 d2x0 h.q.hv.2 h.q.hc erz h.q.hr d1x0 ut h.cz h.q.hL z0x1 d0x1 h.q.he.1 bzero z0x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 6 ζ d3x0 erz h.q.he.1 h.q.hr h.q.hc ezr d1x3 d1x0 un h.cz h.q.hL z0x1 d0x1 d4x0 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 7 ζ d4x0 h.q.hr d2x0 h.q.hv.2 h.q.hc erz h.limit d1x0 ut h.cz h.q.hL z0x1 d0x1 re bzero z0x0
      ·rcases alignedPay with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 8 ζ d3x0 h.q.he.1 d1x3 h.q.hr h.q.hc ezr erz d1x0 un h.cz h.q.hL z0x1 d0x1 d4x0 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 9 ζ d4x0 d2x0 h.limit h.q.hv.2 h.q.hc erz h.q.hr d1x0 ut h.cz h.q.hL z0x1 d0x1 h.q.he.1 bzero z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 10 ζ d1x3 erz ut vr h.q.hv.2 h.q.hc h.q.hi d1x0 ez h.cz h.q.hL z0x1 d0x1 d2x1 bzero z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 3 ζ d0x1 ezr h.q.hc erz h.q.hv.2 um bone rb h.q.hL z0x1 d0x2 h.q.hv.1 bzero z0x0
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 11 ζ d1x1 hz.hw h.q.hv.1 az h.q.hr h.q.hc erz h.q.hv.2 bone ezr h.cz h.q.hL z0x1 d0x1 h.pay.floor z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 12 ζ rb h.limit ez ezr d1x0 h.q.hc d1x1 uv h.q.he.1 h.cz h.q.hL z0x1 d0x1 h.q.hi bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 13 ζ d1x3 erz h.q.he.1 h.q.hv.2 h.q.hc ezr h.q.hr d1x0 ut h.cz h.q.hL z0x1 d0x1 h.limit bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 14 ζ d1x3 ezr ez erz h.q.hc h.q.hi d1x0 un h.q.he.1 h.cz h.q.hL z0x1 d0x1 h.limit bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 15 ζ d1x3 ut ez ezr erz h.q.hc d1x2 h.q.he.1 d1x0 h.cz h.q.hL z0x1 d0x1 bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 16 ζ d1x3 rb ez ezr h.q.hv.2 h.q.hc h.limit un d1x0 h.cz h.q.hL z0x1 d0x1 h.q.hi bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 17 ζ d1x3 erz ez ezr h.q.hv.2 h.q.hc h.limit un d1x0 h.cz h.q.hL z0x1 d0x1 h.q.hi bzero z0x0
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 4 ζ rb ezr h.q.hc erz h.q.hv.2 um bone h.cz h.q.hL z0x1 d0x1 h.q.hv.1 bzero z0x0
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 5 ζ ez kwz h.q.hc h.q.hi kz h.pay.pos uv bone h.cz h.q.hL z0x1 d0x2 uk bzero z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 6 ζ d0x1 ez kwz h.q.hc h.q.hi kz h.pay.pos uv bone h.q.hL z0x1 d0x2 uk bzero z0x0
   ·rcases cashZ with d1x0|d1x0|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f6 fg73k4 0 kwz d4x0 h.q.hv.1 ez d0x0)
       ·rcases splitMultiple53 hb0 (by decide) (-3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 7 ζ h.q.he.2 d1x0 ut h.q.hc h.q.hi h.q.hK h.pay.pos d3x0 d2x0 kwz h.q.hL z0x1 d0x1 bzero d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 8 ζ d3x0 d1x0 d2x0 h.q.hc h.b0 h.so h.q.hi h.pay.pos ut d4x0 h.q.hL z0x1 d0x1 h.q.he.2 bzero d5x0
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (127) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f6 fg73k4 1 kwz h.q.hv.1 d5x0 ez d0x0)
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f2 fg73k1 0 d3x0 d4x0 d6x0)
         ·rcases splitMultiple53 hb0 (by decide) (-3) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 9 ζ d2x0 h.q.he.2 d1x0 uk h.q.hc h.q.hi d6x0 h.pay.pos bone kwz h.q.hL z0x1 d0x1 h.q.hK d7x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 10 ζ d6x0 d4x0 d1x0 d2x0 h.q.hc h.b0 h.so h.q.hi h.pay.pos bone d5x0 h.q.hL z0x1 d0x1 h.q.he.2 d7x0
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d5x0)
        ·rcases splitGap53 h.q.hp (by decide) (127) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f6 fg73k4 2 kwz h.q.hv.1 ez d6x0 d0x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 18 ζ h.q.he.2 d5x1 d6x0 d1x0 h.q.hi h.q.hc d4x4 bone av d2x0 h.q.hL z0x1 d0x1 um bzero d0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 11 ζ d3x0 ut ez d1x0 h.q.hi h.q.hc h.b0 h.so h.pay.pos d2x0 d2x4 h.q.hL z0x1 d0x1 bzero d0x0
      ·rcases splitGap53 h.q.hp (by decide) (128) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f5 fg73k3 0 d2x0 d3x1 ve d4x0 d0x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 12 ζ ez ut d1x0 h.q.hi h.q.hc d2x0 h.pay.pos d2x4 d4x0 h.q.hL z0x1 d0x1 bzero kz
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 13 ζ ez kwz h.q.hc h.q.hi kz h.pay.pos uv bone h.cz h.q.hL z0x1 d0x1 uk bzero d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 14 ζ ez kwz h.q.hc h.q.hi kz h.pay.pos uv bone h.cz h.q.hL z0x1 d1x2 uk d0x0 bzero
    ·exact False.elim (WidePrice73.f3 fg73k2 1 d1x0 d0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 d0x0)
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
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 19 ζ h.q.hi d1x0 ie h.q.he.2 h.q.hc uk h.pay.pos bone h.cz h.q.hL z0x1 d0x1 uv bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 0 ζ z0x0 d1x0 ie h.so h.q.ha h.q.hc h.b0 h.q.he.1 h.q.hi h.pay.pos av bone h.cz h.q.hL z0x1 d0x1 bzero hg
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 20 ζ h.so d0x0 ie h.q.hi h.q.hc h.b0 d1x0 h.pay.pos uv bone h.cz h.q.hL z0x1 d0x2 h.q.he.1 bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 1 ζ h.so z0x0 ie h.q.he.1 h.q.hi h.q.hc h.b0 av d1x0 h.pay.pos bone un h.cz h.q.hL z0x1 d0x2 bzero hg
   ·exact False.elim (WidePrice73.f3 fg73k2 3 z0x0 d0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 4 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 5 z0x0 d0x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 21 ζ h.so z0x0 h.q.hi h.q.hc h.b0 ie d1x0 h.pay.pos uv bone h.cz h.q.hL z0x1 d0x2 h.q.he.1 bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 2 ζ h.so z0x0 ie h.q.he.1 h.q.hi h.q.hc h.b0 av d1x0 h.pay.pos bone un h.cz h.q.hL z0x1 d0x2 bzero hg
   ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 7 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 8 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 9 d0x1 z0x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 22 ζ h.pay.pos h.so d1x0 ie h.q.hi h.q.hc h.b0 hg uv bone h.cz d0x1 z0x2 d0x2 h.q.he.1 bzero z0x0
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 3 ζ h.pay.pos h.so d1x0 av ie h.q.hi h.q.hc h.b0 h.q.he.1 hg d2x0 un h.cz d0x1 z0x2 d0x2 bzero d0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 4 ζ d2x0 h.so d1x0 bone ie h.q.hi h.q.hc h.b0 h.q.he.1 hg un h.pay.pos h.cz d0x1 z0x2 d0x2 av d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 5 ζ hw h.pay.floor ie her h.q.hc av cm h.q.hi uv bone h.cz h.q.hL z0x2 d0x1 h.q.he.2 bzero d0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 10 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 11 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 12 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 6 ζ hw h.pay.floor ie av her h.q.hc bone cm uv h.q.hi h.cz h.q.hL z0x2 d0x1 h.q.he.2 bzero z0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 13 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 14 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 15 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 7 ζ hw h.pay.floor ie av her h.q.hc uv cm h.q.hi bone h.cz h.q.hL z0x1 d0x1 h.q.he.2 bzero z0x0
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
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 0 ζ hk h.q.he.1 h.so h.q.ha d1x0 h.q.hc h.b0 ie h.q.hi h.pay.pos av bone h.cz d0x0 wax1 d0x1 lmu bzero hg
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 8 ζ h.so hk h.q.hi d1x0 h.q.hc h.b0 ie h.pay.pos uv bone h.cz d0x0 wax1 d0x1 lmu h.q.he.1 bzero hg
     ·have d3x0:=d1x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 9 ζ h.so d2x0 h.q.hi hk h.q.hc h.b0 h.pay.pos uv bone h.cz ie wax1 d0x1 d0x0 h.q.he.1 d3x0 bzero hg
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 1 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pos av bone h.cz wax3 d0x0 hg d0x3 d2x0 bzero wax1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 10 ζ h.so hk h.q.hi d1x0 h.q.hc h.b0 ie h.pay.pos uv bone h.cz wax3 lmu cm d0x3 h.q.he.1 bzero d2x0
     ·have d3x0:=d1x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 11 ζ h.so h.q.hi hk h.q.hc h.b0 ie h.pay.pos uv bone h.cz wax3 d0x0 hg d0x3 d2x0 h.q.he.1 d3x0 bzero
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 2 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi h.pay.pos av bone h.cz hg d1x0 d0x3 lmu bzero wax3
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 12 ζ h.so hk h.q.hi d2x0 h.q.hc h.b0 ie h.pay.pos uv bone h.cz cm d1x0 d0x3 h.q.he.1 lmu bzero wax3
     ·have d3x0:=d1x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 13 ζ h.so h.q.hi d0x0 h.q.hc h.b0 ie h.pay.pos uv bone h.cz hg hk d0x3 d2x0 h.q.he.1 d3x0 bzero wax3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 3 ζ hk re h.so uk d1x0 h.q.hc h.b0 ie h.q.hi h.pay.pos av bone h.cz h.q.hr cm d0x2 lmu bzero wax2
    ·have d2x0:=d1x0
     have d3x0:=d1x0
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 23 ζ h.so hk h.q.hi h.q.hc h.b0 h.q.he.1 ie h.pay.pos ur d5x0 h.cz d0x2 wax0 rv cm bzero wax2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 24 ζ hk h.q.hs h.q.he.1 d5x0 h.q.hi h.q.hc ie h.pay.pos bone ur h.cz d0x2 wax0 rv cm wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 0 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hi h.b0 ie cm h.pay.pos av bone h.cz y2 y hL lmu2 d1x0 bzero g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 1 ζ cm hk d1x0 h.q.ha d0x0 h.so h.b0 h.q.he.1 ie h.q.hi bone h.cz y h.pay.pos lmu2 lmu y2 av bzero g0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k14 2 ζ cm hk d0x0 h.q.ha d1x0 h.so h.b0 h.q.he.1 ie h.q.hi bone h.cz y2 h.pay.pos lmu h.q.hr y av bzero g0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k13 4 ζ h.so hk h.q.hi d0x0 ie h.b0 cm h.pay.pos uv bone h.cz y2 rv y lmu2 d1x0 ur bzero g0x0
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
  ·have fresh73:4*(k-r+w)≤2*512 ∨ 4*(k-r+w)=3*512 ∧ -3*512≤yW ∨ 4*512≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (WidePrice73.f8 fg73k6 1 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k6 2 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 14 ζ hw h.q.hv.1 bone av ie h.so h.q.hc h.b0 h.q.ha hg high.eq h.pay.pos h.cz wax1 wax2 d0x2 bzero wax0
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases fresh73 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (WidePrice73.f3 fg73k2 16 d1x0 wax0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 15 ζ ie high.eq av h.so h.q.he.1 h.q.hi h.q.hc h.b0 h.pay.pos hg bone un h.cz h.q.hL wax1 d1x1 bzero wax0
    ·exact False.elim (WidePrice73.f3 fg73k2 17 wax0 d1x0)
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 16 ζ h.b0 high.eq h.so h.q.he.1 h.q.hi h.q.hc ie h.pay.pos hg av bone un h.cz wax1 wax3 d0x3 bzero wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases step53 r (358) with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f9 fg73k7 0 h.q.hv.2 h.q.hv.1 h.so h.q.he.2 h.q.ha high.eq h.b0 hg d3x0 wax0)
      ·exact False.elim (WidePrice73.f9 fg73k7 1 h.q.hv.1 high.eq d3x0 hg h.q.ha h.so d2x0 ie h.b0 wax0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 25 ζ h.q.hi h.pay.pos h.so cm h.q.hc h.b0 d4x0 d5x0 d2x0 d3x0 d1x0 h.cz h.q.hL wax2 d0x2 bzero wax0
        ·rcases step53 k (333) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 26 ζ d6x0 cm d3x0 h.pay.pos h.q.hc h.b0 d5x0 h.so ie d1x0 h.cz h.q.hL wax2 d0x2 h.q.hv.1 bzero wax0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 27 ζ cm d5x0 h.pay.pos h.q.hi h.q.hc d4x0 h.q.he.1 d3x0 d1x0 h.cz h.q.hL wax2 d0x2 d6x0 bzero wax0
       ·rcases splitGap53 h.q.hp (by decide) (179) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f6 fg73k4 3 h.q.he.2 high.eq d4x1 d5x0 d4x3 hg wax0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 17 ζ high.eq h.pay.floor uv d5x0 h.q.hi g0x0 d4x0 ie cm d1x0 h.cz h.q.hL wax2 d0x2 d4x1 bzero wax0
      ·rcases step53 k (333) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f9 fg73k7 2 high.eq d5x0 h.q.hv.1 d4x0 h.so h.b0 d3x2 ie hg wax0)
        ·rcases splitGap53 h.q.hp (by decide) (179) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f9 fg73k7 3 high.eq h.q.he.2 h.b0 d6x0 h.q.hv.1 h.so d3x2 h.q.hv.2 hg wax0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 28 ζ d4x0 cm h.q.hv.1 d5x0 h.q.hc h.so h.b0 d6x0 uv h.pay.pos d1x0 h.cz h.q.hL wax2 d0x2 bzero wax0
       ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
        ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x1 d5x0)
        ·rcases step53 r (360) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f5 fg73k3 1 d3x2 d6x0 high.eq d4x0 hg wax0)
         ·rcases splitGap53 h.q.hp (by decide) (180) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 18 ζ d5x2 d6x0 d4x0 high.eq h.q.hi cm h.q.hc d7x0 d5x1 uv wax0 h.cz h.q.hL wax2 d0x2 bone d1x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 19 ζ d5x2 h.q.hi high.eq d7x0 ie h.q.hc d3x0 cm uv bone h.cz h.q.hL wax2 d0x2 d4x0 d1x0 wax0
    ·rcases step53 r (358) with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f9 fg73k7 4 h.q.hv.2 h.so h.q.he.2 h.q.ha high.eq h.b0 hg d3x0 h.q.hv.1 wax0)
      ·exact False.elim (WidePrice73.f9 fg73k7 5 h.q.hv.1 high.eq d3x0 hg h.q.ha d2x0 ie h.b0 h.so wax0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 29 ζ h.q.hi h.pay.pos h.so bone h.q.hc h.b0 d3x0 d5x0 d1x0 d4x0 d2x0 h.cz h.q.hL wax2 d0x2 cm wax0
        ·rcases step53 k (333) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 30 ζ d6x0 bone d4x0 h.pay.pos h.q.hc h.b0 d5x0 h.so d1x0 ie h.cz h.q.hL wax2 d0x2 h.q.hv.1 cm wax0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 31 ζ cm d5x0 d4x0 h.pay.pos h.q.hi h.q.hc d3x0 bone d1x0 h.q.he.1 h.cz h.q.hL wax2 d0x2 d6x0 wax0
       ·rcases step53 k (333) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 20 ζ high.eq ie d1x0 h.b0 h.q.hv.1 d5x0 h.q.hc h.so d4x2 um h.pay.pos h.cz h.q.hL wax2 d0x2 bone hg wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 21 ζ high.eq d1x0 d5x0 d4x2 h.q.hc d3x0 h.q.hi hg um h.pay.pos h.cz h.q.hL wax2 d0x2 bone h.q.he.1 wax0
      ·exact False.elim (WidePrice73.f2 fg73k1 1 d1x0 un d3x4)
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 22 ζ d1x1 av h.q.he.1 high.w2 lm g0x0 ie cm high.eq bone h.q.hi h.cz wax1 wax2 d0x2 h.pay.floor wax0
    ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 23 ζ d1x3 av h.q.hv.2 d1x1 lm h.q.hc hg h.q.he.2 d1x0 un h.cz wax1 wax2 d0x2 d2x0 bzero wax0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (1679) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 24 ζ d1x3 ie d3x0 d4x0 high.eq g0x0 d1x1 cm d1x0 ut h.cz wax1 wax2 d0x2 d2x0 bzero wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 25 ζ high.eq h.q.he.1 d3x0 d2x0 g0x0 cm d4x0 h.q.hi d1x0 ut h.cz wax1 wax2 d0x2 d1x1 bzero wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 26 ζ d1x3 h.q.hi high.w2 d3x0 high.eq g0x0 ie cm uv d1x0 h.cz wax1 wax2 d0x2 d3x1 bzero wax0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 27 ζ d1x3 cm h.q.ha lm g0x0 h.q.hi d1x1 d2x0 d1x0 ut h.cz wax1 wax2 d0x2 high.eq bzero wax0
     ·exact False.elim (WidePrice73.f6 fg73k4 4 h.q.hi d1x2 high.w2 h.q.he.2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 28 ζ d1x3 h.q.hi h.q.he.1 high.eq lm g0x0 d1x1 cm d1x0 ut h.cz wax1 wax2 d0x2 ie bzero wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 29 ζ d1x3 h.q.he.1 cm d1x1 high.eq g0x0 h.q.hi lm d1x0 ut h.cz wax1 wax2 d0x2 ie bzero wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 30 ζ d1x1 av h.q.he.1 high.w2 ie g0x0 lm cm high.eq bone h.q.hi h.cz h.q.hL y7 d0x1 h.pay.floor wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 31 ζ d1x3 high.eq h.q.hi d1x1 h.q.he.1 g0x0 cm ie d1x0 ut h.cz h.q.hL y7 d0x1 high.w2 bzero wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 0 ζ d1x3 h.q.hi cm high.w5 high.w2 g0x0 ie lm d1x0 ut h.cz h.q.hL y7 d0x1 high.eq bzero wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 1 ζ d1x3 h.q.hi h.q.he.1 high.eq lm g0x0 d1x1 cm d1x0 ut h.cz h.q.hL y7 d0x1 ie bzero wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 2 ζ d1x3 h.q.hi cm d1x1 h.q.he.1 g0x0 high.eq lm d1x0 ut h.cz h.q.hL y7 d0x1 ie bzero wax0
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 3 ζ ge8 h.pay.floor lm bone h.q.hi av h.q.hc ie cm high.w2 high.eq h.cz h.q.hL wax1 d0x1 uv bzero
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 4 ζ av high.eq h.q.he.1 g0x1 h.q.hi lm h.b0 ie h.so h.pay.pos bone un h.cz h.q.hL y y2 bzero g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 5 ζ av g0x1 h.q.he.1 h.q.hi lm high.eq h.b0 ie h.so h.pay.pos bone un h.cz h.q.hL y y2 bzero g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k12 6 ζ av high.eq h.q.he.1 h.q.hi g0x1 lm h.b0 ie h.so h.pay.pos bone un h.cz h.q.hL y y2 bzero g0x0
