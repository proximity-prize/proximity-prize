import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay72PriceProofE6463x524tr3
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp130ad728a3r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp130ad728a3r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp130ad728a3r2:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def lp130ad728a3r3:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp130ad728a3r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp130ad728a3r5:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp130ad728a3r6:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp130ad728a3r7:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def lp130ad728a3r8:FQ.R:=.le (.add (.k 685) (.k 1)) (.v 1)
private noncomputable def lp130ad728a3r9:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 171))
private noncomputable def lp130ad728a3r10:FQ.R:=.le (.add (.k 680) (.k 1)) (.v 1)
private noncomputable def lp130ad728a3r11:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 170))
private noncomputable def lp130ad728a3r12:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp130ad728a3r13:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 0)
private noncomputable def lp130ad728a3r14:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 2))
private noncomputable def lp130ad728a3r15:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp130ad728a3r16:FQ.R:=.le (.add (.k 421) (.k 1)) (.v 1)
private noncomputable def lp130ad728a3r17:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 210))
private noncomputable def lp130ad728a3r18:FQ.R:=.le (.add (.k 121) (.k 1)) (.v 0)
private noncomputable def lp130ad728a3r19:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 60))
private noncomputable def lp130ad728a3r20:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp130ad728a3r21:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp130ad728a3r22:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp130ad728a3r23:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 1)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp130ad728a3r24:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp130ad728a3r25:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp130ad728a3r26:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp130ad728a3r27:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp130ad728a3r28:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp130ad728a3r29:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lp130ad728a3r30:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 4) (.v 0))
private noncomputable def lp130ad728a3r31:FQ.R:=.eq (.v 2) (.k 512)
private noncomputable def lp130ad728a3r32:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def lp130ad728a3r33:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 0)) (.v 3)) (.k 0)
private noncomputable def lp130ad728a3r34:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp130ad728a3r35:FQ.R:=.eq (.v 1) (.k 512)
private noncomputable def lp130ad728a3r36:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 0)))
private noncomputable def lp130ad728a3r37:FQ.R:=.le (.v 4) (.k 441)
private noncomputable def lp130ad728a3r38:FQ.R:=.le (.v 2) (.k 128)
private noncomputable def lp130ad728a3r39:FQ.R:=.le (.add (.k 412) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r40:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 3))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp130ad728a3r41:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 208))
private noncomputable def lp130ad728a3r42:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lp130ad728a3r43:FQ.R:=.le (.add (.k 743) (.k 1)) (.v 1)
private noncomputable def lp130ad728a3r44:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lp130ad728a3r45:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp130ad728a3r46:FQ.R:=.le (.add (.k 746) (.k 1)) (.v 1)
private noncomputable def lp130ad728a3r47:FQ.R:=.le (.v 3) (.k 421)
private noncomputable def lp130ad728a3r48:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lp130ad728a3r49:FQ.R:=.le (.v 5) (.k 663)
private noncomputable def lp130ad728a3r50:FQ.R:=.le (.add (.k 442) (.k 1)) (.v 0)
private noncomputable def lp130ad728a3r51:FQ.R:=.le (.add (.k 146) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r52:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def lp130ad728a3r53:FQ.R:=.le (.v 1) (.k 748)
private noncomputable def lp130ad728a3r54:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 1) (.v 2)) (.v 3)))
private noncomputable def lp130ad728a3r55:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp130ad728a3r56:FQ.R:=.le (.v 1) (.k 440)
private noncomputable def lp130ad728a3r57:FQ.R:=.le (.v 3) (.k 736)
private noncomputable def lp130ad728a3r58:FQ.R:=.le (.mul (2) (.add (.k 203) (.k 1))) (.sub (.v 2) (.v 4))
private noncomputable def lp130ad728a3r59:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def lp130ad728a3r60:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp130ad728a3r61:FQ.R:=.le (.k 3) (.v 3)
private noncomputable def lp130ad728a3r62:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 171))
private noncomputable def lp130ad728a3r63:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 5)
private noncomputable def lp130ad728a3r64:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (512) (.k 2))
private noncomputable def lp130ad728a3r65:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp130ad728a3r66:FQ.R:=.le (.k 512) (.v 2)
private noncomputable def lp130ad728a3r67:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lp130ad728a3r68:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 1)) (.v 3))
private noncomputable def lp130ad728a3r69:FQ.R:=.le (.v 5) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.mul (4) (.v 6)))
private noncomputable def lp130ad728a3r70:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 170))
private noncomputable def lp130ad728a3r71:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def lp130ad728a3r72:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp130ad728a3r73:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def lp130ad728a3r74:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 3))
private noncomputable def lp130ad728a3r75:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 2)) (.v 5)) (.v 4))
private noncomputable def lp130ad728a3r76:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 170))
private noncomputable def lp130ad728a3r77:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def lp130ad728a3r78:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp130ad728a3r79:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lp130ad728a3r80:FQ.R:=.eq (.v 4) (.k 512)
private noncomputable def lp130ad728a3r81:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 3)))
private noncomputable def lp130ad728a3r82:FQ.R:=.le (.mul (2) (.add (.k 171) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lp130ad728a3r83:FQ.R:=.le (.v 6) (.k 426)
private noncomputable def lp130ad728a3r84:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lp130ad728a3r85:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 1)) (.v 5)) (.v 6))
private noncomputable def lp130ad728a3r86:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 6))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp130ad728a3r87:FQ.R:=.le (.mul (2) (.add (.k 171) (.k 1))) (.sub (.v 6) (.v 3))
private noncomputable def lp130ad728a3r88:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 5)
private noncomputable def lp130ad728a3r89:FQ.R:=.le (.v 6) (.k 344)
private noncomputable def lp130ad728a3r90:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lp130ad728a3r91:FQ.R:=.le (.v 6) (.k 341)
private noncomputable def lp130ad728a3r92:FQ.R:=.le (.v 1) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def lp130ad728a3r93:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp130ad728a3r94:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp130ad728a3r95:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 6)) (.v 3)) (.sub (.add (.mul (3) (.v 6)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp130ad728a3r96:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 5) (.v 3)) (.v 1)))
private noncomputable def lp130ad728a3r97:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp130ad728a3r98:FQ.R:=.le (.mul (2) (.add (.k 209) (.k 1))) (.sub (.v 3) (.v 0))
private noncomputable def lp130ad728a3r99:FQ.R:=.le (.v 5) (.k 442)
private noncomputable def lp130ad728a3r100:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp130ad728a3r101:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def lp130ad728a3r102:FQ.R:=.le (.v 3) (.k 121)
private noncomputable def lp130ad728a3r103:FQ.R:=.le (.add (.k 736) (.k 1)) (.v 1)
private noncomputable def lp130ad728a3r104:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 2))) (.mul (2) (.v 3))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp130ad728a3r105:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 5) (.v 2)) (.v 0)))
private noncomputable def lp130ad728a3r106:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 3)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def lp130ad728a3r107:FQ.R:=.le (.v 5) (.k 441)
private noncomputable def lp130ad728a3r108:FQ.R:=.le (.mul (2) (.add (.k 206) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def lp130ad728a3r109:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def lp130ad728a3r110:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 0)) (.v 4))
private noncomputable def lp130ad728a3r111:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp130ad728a3r112:FQ.R:=.le (.mul (2) (.add (.k 69) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp130ad728a3r113:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 5)
private noncomputable def lp130ad728a3r114:FQ.R:=.le (.v 4) (.k 419)
private noncomputable def lp130ad728a3r115:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp130ad728a3r116:FQ.R:=.le (.add (.k 140) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r117:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 209))
private noncomputable def lp130ad728a3r118:FQ.R:=.le (.mul (2) (.add (.k 172) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lp130ad728a3r119:FQ.R:=.le (.v 6) (.k 340)
private noncomputable def lp130ad728a3r120:FQ.R:=.le (.mul (2) (.add (.k 173) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lp130ad728a3r121:FQ.R:=.le (.v 6) (.k 339)
private noncomputable def lp130ad728a3r122:FQ.R:=.le (.mul (2) (.add (.k 174) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lp130ad728a3r123:FQ.R:=.le (.v 6) (.k 338)
private noncomputable def lp130ad728a3r124:FQ.R:=.le (.mul (2) (.add (.k 175) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lp130ad728a3r125:FQ.R:=.le (.v 6) (.k 342)
private noncomputable def lp130ad728a3r126:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lp130ad728a3r127:FQ.R:=.le (.k 512) (.v 3)
private noncomputable def lp130ad728a3r128:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def lp130ad728a3r129:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 7))
private noncomputable def lp130ad728a3r130:FQ.R:=.le (.mul (5) (.v 6)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 7))) (.mul (2) (.v 5))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp130ad728a3r131:FQ.R:=.le (.mul (2) (.add (.k 171) (.k 1))) (.sub (.v 7) (.v 5))
private noncomputable def lp130ad728a3r132:FQ.R:=.le (.mul (2) (.add (.k 2) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp130ad728a3r133:FQ.R:=.le (.v 7) (.k 344)
private noncomputable def lp130ad728a3r134:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lp130ad728a3r135:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp130ad728a3r136:FQ.R:=.eq (.v 6) (.k 512)
private noncomputable def lp130ad728a3r137:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 0) (.v 7)) (.v 1)))
private noncomputable def lp130ad728a3r138:FQ.R:=.le (.add (.k 748) (.k 1)) (.v 1)
private noncomputable def lp130ad728a3r139:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 5))
private noncomputable def lp130ad728a3r140:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp130ad728a3r141:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 6)))
private noncomputable def lp130ad728a3r142:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp130ad728a3r143:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp130ad728a3r144:FQ.R:=.le (.v 5) (.k 412)
private noncomputable def lp130ad728a3r145:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 4)) (.v 1)))
private noncomputable def lp130ad728a3r146:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 5)))
private noncomputable def lp130ad728a3r147:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r148:FQ.R:=.le (.v 6) (.k 440)
private noncomputable def lp130ad728a3r149:FQ.R:=.le (.mul (2) (.add (.k 67) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp130ad728a3r150:FQ.R:=.le (.v 5) (.k 416)
private noncomputable def lp130ad728a3r151:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lp130ad728a3r152:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 5))
private noncomputable def lp130ad728a3r153:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp130ad728a3r154:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 69))
private noncomputable def lp130ad728a3r155:FQ.R:=.le (.add (.k 744) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r156:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 4))
private noncomputable def lp130ad728a3r157:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp130ad728a3r158:FQ.R:=.eq (.v 3) (.k 512)
private noncomputable def lp130ad728a3r159:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 4)) (.v 2)))
private noncomputable def lp130ad728a3r160:FQ.R:=.le (.v 7) (.k 442)
private noncomputable def lp130ad728a3r161:FQ.R:=.le (.mul (2) (.add (.k 71) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp130ad728a3r162:FQ.R:=.le (.v 5) (.k 421)
private noncomputable def lp130ad728a3r163:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp130ad728a3r164:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp130ad728a3r165:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp130ad728a3r166:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp130ad728a3r167:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def lp130ad728a3r168:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp130ad728a3r169:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 170))
private noncomputable def lp130ad728a3r170:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (512) (.k 2))
private noncomputable def lp130ad728a3r171:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lp130ad728a3r172:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lp130ad728a3r173:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lp130ad728a3r174:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lp130ad728a3r175:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 8) (.v 5)) (.v 7)))
private noncomputable def lp130ad728a3r176:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lp130ad728a3r177:FQ.R:=.le (.v 8) (.k 426)
private noncomputable def lp130ad728a3r178:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 1)) (.mul (4) (.v 2))) (.k 34)) (.mul (31) (.v 3))) (.v 4)) (.v 0)) (.v 5)
private noncomputable def lp130ad728a3r179:FQ.R:=.le (.sub (.v 4) (.v 6)) (.v 4)
private noncomputable def lp130ad728a3r180:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 7)) (.v 4)) (.v 8))
private noncomputable def lp130ad728a3r181:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 7)) (.mul (4) (.v 8))) (.mul (2) (.v 0))) (.mul (5) (.v 3))) (.k 2))
private noncomputable def lp130ad728a3r182:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 1) (.v 8)) (.v 2)))
private noncomputable def lp130ad728a3r183:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 209))
private noncomputable def lp130ad728a3r184:FQ.R:=.le (.mul (2) (.add (.k 69) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp130ad728a3r185:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 8)) (.mul (2) (.v 2)))
private noncomputable def lp130ad728a3r186:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lp130ad728a3r187:FQ.R:=.le (.mul (2) (.add (.k 209) (.k 1))) (.sub (.v 7) (.v 4))
private noncomputable def lp130ad728a3r188:FQ.R:=.le (.v 1) (.k 746)
private noncomputable def lp130ad728a3r189:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 7)) (.v 8)) (.mul (2) (.v 0)))
private noncomputable def lp130ad728a3r190:FQ.R:=.le (.v 6) (.k 441)
private noncomputable def lp130ad728a3r191:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 63))
private noncomputable def lp130ad728a3r192:FQ.R:=.le (.mul (2) (.add (.k 205) (.k 1))) (.sub (.v 5) (.v 7))
private noncomputable def lp130ad728a3r193:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 3))) (.mul (2) (.v 4))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp130ad728a3r194:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 0))) (.v 2)) (.v 4))) (.mul (15) (.v 4))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 2))) (.mul (20) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 5))))) (.mul (2) (.v 8))
private noncomputable def lp130ad728a3r195:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 3)) (.v 0)))
private noncomputable def lp130ad728a3r196:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 5)))
private noncomputable def lp130ad728a3r197:FQ.R:=.le (.v 8) (.k 708)
private noncomputable def lp130ad728a3r198:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 5)) (.v 3)))
private noncomputable def lp130ad728a3r199:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def lp130ad728a3r200:FQ.R:=.le (.v 7) (.k 441)
private noncomputable def lp130ad728a3r201:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 5))))) (.mul (2) (.v 8))
private noncomputable def lp130ad728a3r202:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 208))
private noncomputable def lp130ad728a3r203:FQ.R:=.le (.add (.k 441) (.k 1)) (.v 6)
private noncomputable def lp130ad728a3r204:FQ.R:=.le (.v 8) (.k 696)
private noncomputable def lp130ad728a3r205:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 5)) (.mul (4) (.v 2))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 6))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 6))))) (.mul (2) (.v 8))
private noncomputable def lp130ad728a3r206:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 5) (.v 4)) (.v 2)))
private noncomputable def lp130ad728a3r207:FQ.R:=.le (.add (.k 441) (.k 1)) (.v 5)
private noncomputable def lp130ad728a3r208:FQ.R:=.le (.v 2) (.k 743)
private noncomputable def lp130ad728a3r209:FQ.R:=.le (.v 8) (.k 699)
private noncomputable def lp130ad728a3r210:FQ.R:=.le (.v 3) (.k 140)
private noncomputable def lp130ad728a3r211:FQ.R:=.le (.add (.k 442) (.k 1)) (.v 6)
private noncomputable def lp130ad728a3r212:FQ.R:=.le (.v 8) (.k 680)
private noncomputable def lp130ad728a3r213:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 6)))
private noncomputable def lp130ad728a3r214:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp130ad728a3r215:FQ.R:=.eq (.v 7) (.k 512)
private noncomputable def lp130ad728a3r216:FQ.R:=.le (.mul (2) (.add (.k 209) (.k 1))) (.sub (.v 8) (.v 4))
private noncomputable def lp130ad728a3r217:FQ.R:=.le (.v 5) (.k 668)
private noncomputable def lp130ad728a3r218:FQ.R:=.le (.sub (.v 3) (.v 6)) (.mul (2) (.k 71))
private noncomputable def lp130ad728a3r219:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp130ad728a3r220:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def lp130ad728a3r221:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lp130ad728a3r222:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp130ad728a3r223:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 171))
private noncomputable def lp130ad728a3r224:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (512) (.k 2))
private noncomputable def lp130ad728a3r225:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 172))
private noncomputable def lp130ad728a3r226:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 173))
private noncomputable def lp130ad728a3r227:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 174))
private noncomputable def lp130ad728a3r228:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 175))
private noncomputable def lp130ad728a3r229:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 1)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 6))) (.k 21)) (.mul (15) (.v 1))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 8)) (.mul (2) (.v 6))))) (.mul (2) (.v 9))
private noncomputable def lp130ad728a3r230:FQ.R:=.le (.v 9) (.k 663)
private noncomputable def lp130ad728a3r231:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 4))) (.v 1)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 7))) (.k 21)) (.mul (15) (.v 1))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 8)) (.mul (2) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp130ad728a3r232:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 4)))
private noncomputable def lp130ad728a3r233:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 8)) (.mul (2) (.v 7)))
private noncomputable def lp130ad728a3r234:FQ.R:=.le (.v 9) (.k 668)
private noncomputable def lp130ad728a3r235:FQ.R:=.le (.v 4) (.k 746)
private noncomputable def lp130ad728a3r236:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (5366206415) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-6332539600) (.v 2))) (.mul (1392582201) (.v 3))) (.mul (3482726670) (.sub (.v 4) (.v 5)))) (.mul (-4875308471) (.v 6))) (.mul (-3024158158) (.sub (.v 7) (.v 5)))) (.mul (1173007845) (.v 8))) (.mul (205723773) (.v 9))) (.mul (213138988) (.v 10))) (.k 0)
private noncomputable def lp130ad728a3r237:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp130ad728a3r238:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp130ad728a3r239:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp130ad728a3r240:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp130ad728a3r241:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp130ad728a3r242:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp130ad728a3r243:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp130ad728a3r244:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp130ad728a3r245:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp130ad728a3r246:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp130ad728a3r247:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lp130ad728a3r248:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp130ad728a3r249:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp130ad728a3r250:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lp130ad728a3r251:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp130ad728a3r252:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp130ad728a3r253:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r254:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp130ad728a3r255:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp130ad728a3r256:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp130ad728a3r257:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp130ad728a3r258:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp130ad728a3r259:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp130ad728a3r260:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp130ad728a3r261:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp130ad728a3r262:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp130ad728a3r263:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp130ad728a3r264:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp130ad728a3r265:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp130ad728a3r266:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lp130ad728a3r267:FQ.R:=.le (.add (.v 3) (.v 1)) (.v 0)
private noncomputable def lp130ad728a3r268:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 3))) (.v 0))
private noncomputable def lp130ad728a3r269:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def lp130ad728a3r270:FQ.R:=.eq (.v 5) (.k 512)
private noncomputable def lp130ad728a3r271:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 8) (.v 4)) (.v 7)))
private noncomputable def lp130ad728a3r272:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 0))) (.mul (4) (.v 9))) (.mul (10) (.v 2))) (.mul (48) (.v 3))) (.k 28)) (.v 10)
private noncomputable def lp130ad728a3r273:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 2))) (.mul (4) (.k 170))
private noncomputable def lp130ad728a3r274:FQ.R:=.le (.v 10) (.k 658)
private noncomputable def lp130ad728a3r275:FQ.R:=.le (.add (.sub (.v 11) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r276:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 11))
private noncomputable def lp130ad728a3r277:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r278:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 11)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 11))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 11)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp130ad728a3r279:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 11)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 11))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 11)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp130ad728a3r280:FQ.R:=.le (.v 11) (.k 2)
private noncomputable def lp130ad728a3r281:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 11)
private noncomputable def lp130ad728a3r282:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 11)) (.v 6)) (.v 9)
private noncomputable def lp130ad728a3r283:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp130ad728a3r284:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp130ad728a3r285:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 11)
private noncomputable def lp130ad728a3r286:FQ.R:=.le (.k 512) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp130ad728a3r287:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (5366206415) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-6332539600) (.v 2))) (.mul (1392582201) (.v 3))) (.mul (3482726670) (.sub (.v 4) (.v 5)))) (.mul (-4875308471) (.v 6))) (.mul (-3024158158) (.sub (.v 7) (.v 5)))) (.mul (1173007845) (.v 8))) (.mul (40000000120) (.v 6))) (.mul (205723773) (.v 9))) (.mul (213138988) (.v 10))) (.mul (200) (.v 11))) (.k 0)
private noncomputable def lp130ad728a3r288:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp130ad728a3r289:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp130ad728a3r290:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def lp130ad728a3r291:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp130ad728a3r292:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp130ad728a3r293:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (512) (.k 2))
private noncomputable def lp130ad728a3r294:FQ.R:=.le (.add (.k 614) (.k 1)) (.v 7)
private noncomputable def lp130ad728a3r295:FQ.R:=.le (.v 3) (.k 307)
private noncomputable def lp130ad728a3r296:FQ.R:=.le (.add (.k 307) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r297:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp130ad728a3r298:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def lp130ad728a3r299:FQ.R:=.le (.mul (4) (.add (.k 170) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp130ad728a3r300:FQ.R:=.le (.add (.k 644) (.k 1)) (.v 9)
private noncomputable def lp130ad728a3r301:FQ.R:=.le (.add (.k 426) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r302:FQ.R:=.le (.add (.k 344) (.k 1)) (.v 4)
private noncomputable def lp130ad728a3r303:FQ.R:=.le (.mul (2) (.add (.k 171) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp130ad728a3r304:FQ.R:=.le (.add (.k 646) (.k 1)) (.v 9)
private noncomputable def lp130ad728a3r305:FQ.R:=.le (.v 7) (.k 685)
private noncomputable def lp130ad728a3r306:FQ.R:=.le (.add (.k 685) (.k 1)) (.v 7)
private noncomputable def lp130ad728a3r307:FQ.R:=.le (.mul (2) (.add (.k 205) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp130ad728a3r308:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 208))
private noncomputable def lp130ad728a3r309:FQ.R:=.le (.add (.k 441) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r310:FQ.R:=.le (.add (.k 416) (.k 1)) (.v 4)
private noncomputable def lp130ad728a3r311:FQ.R:=.le (.v 7) (.k 743)
private noncomputable def lp130ad728a3r312:FQ.R:=.le (.add (.k 699) (.k 1)) (.v 9)
private noncomputable def lp130ad728a3r313:FQ.R:=.le (.add (.k 442) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r314:FQ.R:=.le (.add (.k 668) (.k 1)) (.v 9)
private noncomputable def lp130ad728a3r315:FQ.R:=.le (.mul (2) (.add (.k 210) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp130ad728a3r316:FQ.R:=.le (.v 11) (.add (.k 1) (.sub (.v 11) (.v 12)))
private noncomputable def lp130ad728a3r317:FQ.R:=.le (.v 3) (.sub (.v 11) (.mul (2) (.v 7)))
private noncomputable def lp130ad728a3r318:FQ.R:=.le (.sub (.v 11) (.v 12)) (.mul (2) (.k 0))
private noncomputable def lp130ad728a3r319:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp130ad728a3r320:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 12)) (.v 6)) (.v 9)
private noncomputable def lp130ad728a3r321:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def lp130ad728a3r322:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 12) (.v 0))) (.v 6))
private noncomputable def lp130ad728a3r323:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp130ad728a3r324:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 170))
private noncomputable def lp130ad728a3r325:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp130ad728a3r326:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp130ad728a3r327:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 12)) (.v 4))
private noncomputable def lp130ad728a3r328:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12))
private noncomputable def lp130ad728a3r329:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 12))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)))) (.mul (2) (.v 9))
private noncomputable def lp130ad728a3r330:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 12)) (.v 0))
private noncomputable def lp130ad728a3r331:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp130ad728a3r332:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (512) (.k 1))
private noncomputable def lp130ad728a3r333:FQ.R:=.le (.v 7) (.k 614)
private noncomputable def lp130ad728a3r334:FQ.R:=.le (.mul (512) (.add (.k 1) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp130ad728a3r335:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 171))
private noncomputable def lp130ad728a3r336:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 170))
private noncomputable def lp130ad728a3r337:FQ.R:=.le (.v 10) (.k 685)
private noncomputable def lp130ad728a3r338:FQ.R:=.le (.v 7) (.k 683)
private noncomputable def lp130ad728a3r339:FQ.R:=.le (.add (.k 683) (.k 1)) (.v 7)
private noncomputable def lp130ad728a3r340:FQ.R:=.le (.mul (4) (.add (.k 171) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp130ad728a3r341:FQ.R:=.le (.v 10) (.k 680)
private noncomputable def lp130ad728a3r342:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 172))
private noncomputable def lp130ad728a3r343:FQ.R:=.le (.mul (2) (.add (.k 172) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp130ad728a3r344:FQ.R:=.le (.v 9) (.k 644)
private noncomputable def lp130ad728a3r345:FQ.R:=.le (.v 12) (.k 5)
private noncomputable def lp130ad728a3r346:FQ.R:=.le (.v 12) (.k 1)
private noncomputable def lp130ad728a3r347:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r348:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 12))
private noncomputable def lp130ad728a3r349:FQ.R:=.le (.k 2) (.v 12)
private noncomputable def lp130ad728a3r350:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 205))
private noncomputable def lp130ad728a3r351:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 12))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)))) (.mul (2) (.v 9))
private noncomputable def lp130ad728a3r352:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp130ad728a3r353:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 12))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp130ad728a3r354:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp130ad728a3r355:FQ.R:=.le (.v 12) (.k 146)
private noncomputable def lp130ad728a3r356:FQ.R:=.le (.v 3) (.k 440)
private noncomputable def lp130ad728a3r357:FQ.R:=.le (.add (.k 440) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r358:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 206))
private noncomputable def lp130ad728a3r359:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 12)
private noncomputable def lp130ad728a3r360:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 207))
private noncomputable def lp130ad728a3r361:FQ.R:=.le (.v 7) (.k 744)
private noncomputable def lp130ad728a3r362:FQ.R:=.le (.mul (2) (.add (.k 208) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp130ad728a3r363:FQ.R:=.le (.v 12) (.k 140)
private noncomputable def lp130ad728a3r364:FQ.R:=.le (.add (.k 419) (.k 1)) (.v 4)
private noncomputable def lp130ad728a3r365:FQ.R:=.le (.add (.k 663) (.k 1)) (.v 9)
private noncomputable def lp130ad728a3r366:FQ.R:=.le (.v 12) (.k 147)
private noncomputable def lp130ad728a3r367:FQ.R:=.le (.add (.k 147) (.k 1)) (.v 12)
private noncomputable def lp130ad728a3r368:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp130ad728a3r369:FQ.R:=.le (.k 3) (.v 12)
private noncomputable def lp130ad728a3r370:FQ.R:=.le (.v 4) (.k 411)
private noncomputable def lp130ad728a3r371:FQ.R:=.le (.add (.k 342) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r372:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 12)
private noncomputable def lp130ad728a3r373:FQ.R:=.eq (.v 11) (.mul (2) (.k 512))
private noncomputable def lp130ad728a3r374:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp130ad728a3r375:FQ.R:=.eq (.v 11) (.mul (3) (.k 512))
private noncomputable def lp130ad728a3r376:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp130ad728a3r377:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def lp130ad728a3r378:FQ.R:=.le (.v 12) (.add (.k 1) (.sub (.v 12) (.v 13)))
private noncomputable def lp130ad728a3r379:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 1))
private noncomputable def lp130ad728a3r380:FQ.R:=.le (.sub (.v 12) (.v 13)) (.v 12)
private noncomputable def lp130ad728a3r381:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def lp130ad728a3r382:FQ.R:=.le (.v 9) (.k 646)
private noncomputable def lp130ad728a3r383:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 2))
private noncomputable def lp130ad728a3r384:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 58))
private noncomputable def lp130ad728a3r385:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 203))
private noncomputable def lp130ad728a3r386:FQ.R:=.le (.mul (2) (.add (.k 58) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def lp130ad728a3r387:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 67))
private noncomputable def lp130ad728a3r388:FQ.R:=.le (.mul (2) (.add (.k 207) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp130ad728a3r389:FQ.R:=.le (.mul (2) (.add (.k 209) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp130ad728a3r390:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 71))
private noncomputable def lp130ad728a3r391:FQ.R:=.le (.add (.k 411) (.k 1)) (.v 4)
private noncomputable def lp130ad728a3r392:FQ.R:=.le (.add (.k 338) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r393:FQ.R:=.le (.add (.k 339) (.k 1)) (.v 3)
private noncomputable def lp130ad728a3r394:FQ.R:=.le (.add (.k 340) (.k 1)) (.v 3)
@[reducible] private noncomputable def lp130ad728a3c0:List FQ.C:=[⟨[lp130ad728a3r0,lp130ad728a3r1],[1,1]⟩,⟨[lp130ad728a3r1,lp130ad728a3r0],[1,1]⟩,⟨[lp130ad728a3r0,lp130ad728a3r2],[1,1]⟩]
private theorem lp130ad728a3k0:FQ.allOk 1 lp130ad728a3c0=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c1:List FQ.C:=[⟨[lp130ad728a3r3,lp130ad728a3r4,lp130ad728a3r5],[1,1,1]⟩,⟨[lp130ad728a3r1,lp130ad728a3r6,lp130ad728a3r7],[2,1,1]⟩,⟨[lp130ad728a3r1,lp130ad728a3r8,lp130ad728a3r9],[2,1,1]⟩,⟨[lp130ad728a3r1,lp130ad728a3r10,lp130ad728a3r11],[2,1,1]⟩,⟨[lp130ad728a3r12,lp130ad728a3r13,lp130ad728a3r14],[1,1,1]⟩,⟨[lp130ad728a3r12,lp130ad728a3r0,lp130ad728a3r5],[1,1,1]⟩,⟨[lp130ad728a3r15,lp130ad728a3r16,lp130ad728a3r17],[1,1,1]⟩,⟨[lp130ad728a3r12,lp130ad728a3r18,lp130ad728a3r19],[1,1,1]⟩]
private theorem lp130ad728a3k1:FQ.allOk 2 lp130ad728a3c1=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c2:List FQ.C:=[⟨[lp130ad728a3r15,lp130ad728a3r20,lp130ad728a3r4,lp130ad728a3r21],[3,1,1,2]⟩,⟨[lp130ad728a3r22,lp130ad728a3r23,lp130ad728a3r24,lp130ad728a3r4],[2,1,1,3]⟩]
private theorem lp130ad728a3k2:FQ.allOk 3 lp130ad728a3c2=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c3:List FQ.C:=[⟨[lp130ad728a3r15,lp130ad728a3r25,lp130ad728a3r26,lp130ad728a3r27,lp130ad728a3r28],[3,2,1,1,2]⟩]
private theorem lp130ad728a3k3:FQ.allOk 4 lp130ad728a3c3=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c4:List FQ.C:=[⟨[lp130ad728a3r22,lp130ad728a3r29,lp130ad728a3r30,lp130ad728a3r31,lp130ad728a3r32,lp130ad728a3r33],[4,1,3,2,2,1]⟩,⟨[lp130ad728a3r34,lp130ad728a3r35,lp130ad728a3r36,lp130ad728a3r37,lp130ad728a3r38,lp130ad728a3r39],[2,4,1,2,2,4]⟩,⟨[lp130ad728a3r15,lp130ad728a3r40,lp130ad728a3r31,lp130ad728a3r41,lp130ad728a3r42,lp130ad728a3r43],[2,1,4,4,5,5]⟩]
private theorem lp130ad728a3k4:FQ.allOk 5 lp130ad728a3c4=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c5:List FQ.C:=[⟨[lp130ad728a3r15,lp130ad728a3r40,lp130ad728a3r31,lp130ad728a3r44,lp130ad728a3r45,lp130ad728a3r46,lp130ad728a3r47],[11,2,8,5,5,10,8]⟩,⟨[lp130ad728a3r48,lp130ad728a3r49,lp130ad728a3r50,lp130ad728a3r51,lp130ad728a3r52,lp130ad728a3r53,lp130ad728a3r24],[1,1,8,1,1,4,31]⟩,⟨[lp130ad728a3r22,lp130ad728a3r54,lp130ad728a3r55,lp130ad728a3r45,lp130ad728a3r56,lp130ad728a3r57,lp130ad728a3r58],[4,3,2,2,6,6,6]⟩,⟨[lp130ad728a3r15,lp130ad728a3r59,lp130ad728a3r60,lp130ad728a3r61,lp130ad728a3r62,lp130ad728a3r63,lp130ad728a3r64],[4,4,-2,2,4,2,1]⟩]
private theorem lp130ad728a3k5:FQ.allOk 6 lp130ad728a3c5=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c6:List FQ.C:=[⟨[lp130ad728a3r15,lp130ad728a3r65,lp130ad728a3r66,lp130ad728a3r67,lp130ad728a3r68,lp130ad728a3r69,lp130ad728a3r70,lp130ad728a3r71],[80,24,34,7,-3,3,51,12]⟩,⟨[lp130ad728a3r22,lp130ad728a3r72,lp130ad728a3r66,lp130ad728a3r73,lp130ad728a3r74,lp130ad728a3r75,lp130ad728a3r76,lp130ad728a3r77],[6,4,2,2,2,3,3,3]⟩,⟨[lp130ad728a3r22,lp130ad728a3r72,lp130ad728a3r78,lp130ad728a3r79,lp130ad728a3r80,lp130ad728a3r81,lp130ad728a3r82,lp130ad728a3r83],[10,4,6,2,8,5,2,10]⟩,⟨[lp130ad728a3r22,lp130ad728a3r59,lp130ad728a3r84,lp130ad728a3r85,lp130ad728a3r86,lp130ad728a3r87,lp130ad728a3r88,lp130ad728a3r89],[5,6,5,-5,1,3,5,12]⟩,⟨[lp130ad728a3r22,lp130ad728a3r72,lp130ad728a3r78,lp130ad728a3r79,lp130ad728a3r90,lp130ad728a3r80,lp130ad728a3r91,lp130ad728a3r81],[10,4,6,2,2,8,10,5]⟩,⟨[lp130ad728a3r22,lp130ad728a3r29,lp130ad728a3r92,lp130ad728a3r93,lp130ad728a3r31,lp130ad728a3r32,lp130ad728a3r94,lp130ad728a3r95],[28,11,4,33,22,26,1,15]⟩,⟨[lp130ad728a3r15,lp130ad728a3r40,lp130ad728a3r31,lp130ad728a3r96,lp130ad728a3r71,lp130ad728a3r97,lp130ad728a3r98,lp130ad728a3r99],[9,2,8,5,5,5,2,10]⟩,⟨[lp130ad728a3r15,lp130ad728a3r29,lp130ad728a3r100,lp130ad728a3r31,lp130ad728a3r101,lp130ad728a3r97,lp130ad728a3r102,lp130ad728a3r103],[11,8,2,24,5,5,8,18]⟩,⟨[lp130ad728a3r104,lp130ad728a3r35,lp130ad728a3r105,lp130ad728a3r106,lp130ad728a3r97,lp130ad728a3r107,lp130ad728a3r108,lp130ad728a3r42],[2,8,5,2,2,10,2,6]⟩,⟨[lp130ad728a3r109,lp130ad728a3r66,lp130ad728a3r110,lp130ad728a3r111,lp130ad728a3r112,lp130ad728a3r113,lp130ad728a3r114,lp130ad728a3r97],[5,6,-5,1,5,2,9,5]⟩,⟨[lp130ad728a3r15,lp130ad728a3r59,lp130ad728a3r60,lp130ad728a3r115,lp130ad728a3r101,lp130ad728a3r97,lp130ad728a3r116,lp130ad728a3r117],[29,12,-10,2,5,5,10,18]⟩,⟨[lp130ad728a3r22,lp130ad728a3r72,lp130ad728a3r78,lp130ad728a3r79,lp130ad728a3r80,lp130ad728a3r82,lp130ad728a3r91,lp130ad728a3r81],[10,4,6,2,8,2,10,5]⟩,⟨[lp130ad728a3r22,lp130ad728a3r72,lp130ad728a3r78,lp130ad728a3r79,lp130ad728a3r80,lp130ad728a3r118,lp130ad728a3r119,lp130ad728a3r81],[10,4,6,2,8,2,10,5]⟩,⟨[lp130ad728a3r22,lp130ad728a3r72,lp130ad728a3r78,lp130ad728a3r79,lp130ad728a3r80,lp130ad728a3r120,lp130ad728a3r121,lp130ad728a3r81],[10,4,6,2,8,2,10,5]⟩,⟨[lp130ad728a3r22,lp130ad728a3r72,lp130ad728a3r78,lp130ad728a3r79,lp130ad728a3r80,lp130ad728a3r122,lp130ad728a3r123,lp130ad728a3r81],[10,4,6,2,8,2,10,5]⟩,⟨[lp130ad728a3r22,lp130ad728a3r72,lp130ad728a3r78,lp130ad728a3r79,lp130ad728a3r80,lp130ad728a3r123,lp130ad728a3r124,lp130ad728a3r81],[10,4,6,2,8,10,2,5]⟩]
private theorem lp130ad728a3k6:FQ.allOk 7 lp130ad728a3c6=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c7:List FQ.C:=[⟨[lp130ad728a3r22,lp130ad728a3r72,lp130ad728a3r78,lp130ad728a3r79,lp130ad728a3r80,lp130ad728a3r121,lp130ad728a3r122,lp130ad728a3r81],[10,4,6,2,8,10,2,5]⟩,⟨[lp130ad728a3r22,lp130ad728a3r72,lp130ad728a3r78,lp130ad728a3r79,lp130ad728a3r80,lp130ad728a3r119,lp130ad728a3r120,lp130ad728a3r81],[10,4,6,2,8,10,2,5]⟩,⟨[lp130ad728a3r22,lp130ad728a3r72,lp130ad728a3r78,lp130ad728a3r79,lp130ad728a3r80,lp130ad728a3r91,lp130ad728a3r118,lp130ad728a3r81],[10,4,6,2,8,10,2,5]⟩,⟨[lp130ad728a3r22,lp130ad728a3r72,lp130ad728a3r78,lp130ad728a3r79,lp130ad728a3r80,lp130ad728a3r82,lp130ad728a3r125,lp130ad728a3r81],[10,4,6,2,8,2,10,5]⟩,⟨[lp130ad728a3r22,lp130ad728a3r72,lp130ad728a3r78,lp130ad728a3r79,lp130ad728a3r80,lp130ad728a3r82,lp130ad728a3r81,lp130ad728a3r83],[10,4,6,2,8,2,5,10]⟩]
private theorem lp130ad728a3k7:FQ.allOk 7 lp130ad728a3c7=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c8:List FQ.C:=[⟨[lp130ad728a3r22,lp130ad728a3r126,lp130ad728a3r127,lp130ad728a3r128,lp130ad728a3r129,lp130ad728a3r130,lp130ad728a3r131,lp130ad728a3r132,lp130ad728a3r133],[5,5,6,5,-5,1,3,5,12]⟩,⟨[lp130ad728a3r48,lp130ad728a3r134,lp130ad728a3r135,lp130ad728a3r136,lp130ad728a3r137,lp130ad728a3r49,lp130ad728a3r52,lp130ad728a3r138,lp130ad728a3r24],[4,4,9,44,16,4,22,1,169]⟩,⟨[lp130ad728a3r15,lp130ad728a3r126,lp130ad728a3r127,lp130ad728a3r139,lp130ad728a3r140,lp130ad728a3r141,lp130ad728a3r142,lp130ad728a3r143,lp130ad728a3r144],[11,10,12,-10,2,5,5,10,18]⟩,⟨[lp130ad728a3r15,lp130ad728a3r29,lp130ad728a3r100,lp130ad728a3r31,lp130ad728a3r145,lp130ad728a3r146,lp130ad728a3r142,lp130ad728a3r147,lp130ad728a3r148],[22,-2,4,12,9,10,10,2,18]⟩,⟨[lp130ad728a3r15,lp130ad728a3r126,lp130ad728a3r127,lp130ad728a3r139,lp130ad728a3r140,lp130ad728a3r141,lp130ad728a3r142,lp130ad728a3r149,lp130ad728a3r150],[11,10,12,-10,2,5,5,10,18]⟩,⟨[lp130ad728a3r15,lp130ad728a3r151,lp130ad728a3r152,lp130ad728a3r153,lp130ad728a3r80,lp130ad728a3r141,lp130ad728a3r142,lp130ad728a3r154,lp130ad728a3r155],[11,8,8,2,24,5,5,8,18]⟩,⟨[lp130ad728a3r109,lp130ad728a3r156,lp130ad728a3r157,lp130ad728a3r158,lp130ad728a3r159,lp130ad728a3r112,lp130ad728a3r113,lp130ad728a3r160,lp130ad728a3r97],[2,-2,4,12,9,2,8,18,20]⟩,⟨[lp130ad728a3r15,lp130ad728a3r126,lp130ad728a3r127,lp130ad728a3r139,lp130ad728a3r140,lp130ad728a3r141,lp130ad728a3r142,lp130ad728a3r161,lp130ad728a3r162],[11,10,12,-10,2,5,5,10,18]⟩]
private theorem lp130ad728a3k8:FQ.allOk 8 lp130ad728a3c8=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c9:List FQ.C:=[⟨[lp130ad728a3r15,lp130ad728a3r65,lp130ad728a3r163,lp130ad728a3r164,lp130ad728a3r165,lp130ad728a3r166,lp130ad728a3r167,lp130ad728a3r168,lp130ad728a3r169,lp130ad728a3r170],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[lp130ad728a3r22,lp130ad728a3r151,lp130ad728a3r171,lp130ad728a3r172,lp130ad728a3r173,lp130ad728a3r174,lp130ad728a3r136,lp130ad728a3r175,lp130ad728a3r176,lp130ad728a3r177],[3,1,3,1,4,2,4,2,1,4]⟩,⟨[lp130ad728a3r15,lp130ad728a3r178,lp130ad728a3r179,lp130ad728a3r180,lp130ad728a3r181,lp130ad728a3r182,lp130ad728a3r49,lp130ad728a3r183,lp130ad728a3r184,lp130ad728a3r27],[7,1,9,-8,4,4,1,16,9,51]⟩,⟨[lp130ad728a3r48,lp130ad728a3r134,lp130ad728a3r136,lp130ad728a3r185,lp130ad728a3r186,lp130ad728a3r49,lp130ad728a3r187,lp130ad728a3r50,lp130ad728a3r188,lp130ad728a3r24],[3,3,6,2,2,3,3,24,9,89]⟩,⟨[lp130ad728a3r22,lp130ad728a3r151,lp130ad728a3r152,lp130ad728a3r80,lp130ad728a3r81,lp130ad728a3r189,lp130ad728a3r186,lp130ad728a3r190,lp130ad728a3r191,lp130ad728a3r192],[8,6,6,12,3,4,4,6,6,12]⟩,⟨[lp130ad728a3r34,lp130ad728a3r193,lp130ad728a3r35,lp130ad728a3r194,lp130ad728a3r195,lp130ad728a3r196,lp130ad728a3r142,lp130ad728a3r190,lp130ad728a3r197,lp130ad728a3r45],[-30,120,420,3,255,40,100,390,6,526]⟩,⟨[lp130ad728a3r15,lp130ad728a3r126,lp130ad728a3r152,lp130ad728a3r153,lp130ad728a3r80,lp130ad728a3r198,lp130ad728a3r199,lp130ad728a3r186,lp130ad728a3r149,lp130ad728a3r200],[22,2,-2,4,12,9,10,10,2,18]⟩,⟨[lp130ad728a3r15,lp130ad728a3r29,lp130ad728a3r100,lp130ad728a3r31,lp130ad728a3r201,lp130ad728a3r142,lp130ad728a3r202,lp130ad728a3r203,lp130ad728a3r45,lp130ad728a3r204],[62,-10,6,4,1,20,34,40,32,2]⟩,⟨[lp130ad728a3r15,lp130ad728a3r59,lp130ad728a3r60,lp130ad728a3r205,lp130ad728a3r206,lp130ad728a3r142,lp130ad728a3r207,lp130ad728a3r97,lp130ad728a3r208,lp130ad728a3r209],[40,20,-10,1,5,20,30,2,40,2]⟩,⟨[lp130ad728a3r15,lp130ad728a3r29,lp130ad728a3r100,lp130ad728a3r31,lp130ad728a3r201,lp130ad728a3r142,lp130ad728a3r210,lp130ad728a3r211,lp130ad728a3r212,lp130ad728a3r45],[320,80,20,240,9,180,170,360,18,118]⟩,⟨[lp130ad728a3r48,lp130ad728a3r213,lp130ad728a3r214,lp130ad728a3r215,lp130ad728a3r216,lp130ad728a3r50,lp130ad728a3r217,lp130ad728a3r52,lp130ad728a3r218,lp130ad728a3r24],[1,3,4,8,4,8,1,5,3,31]⟩,⟨[lp130ad728a3r15,lp130ad728a3r65,lp130ad728a3r163,lp130ad728a3r164,lp130ad728a3r219,lp130ad728a3r220,lp130ad728a3r221,lp130ad728a3r222,lp130ad728a3r223,lp130ad728a3r224],[5,7,3,1,1,6,-3,3,5,1]⟩,⟨[lp130ad728a3r15,lp130ad728a3r65,lp130ad728a3r163,lp130ad728a3r164,lp130ad728a3r219,lp130ad728a3r220,lp130ad728a3r221,lp130ad728a3r222,lp130ad728a3r225,lp130ad728a3r224],[5,7,3,1,1,6,-3,3,5,1]⟩,⟨[lp130ad728a3r15,lp130ad728a3r65,lp130ad728a3r163,lp130ad728a3r164,lp130ad728a3r219,lp130ad728a3r220,lp130ad728a3r221,lp130ad728a3r222,lp130ad728a3r226,lp130ad728a3r224],[5,7,3,1,1,6,-3,3,5,1]⟩,⟨[lp130ad728a3r15,lp130ad728a3r65,lp130ad728a3r163,lp130ad728a3r164,lp130ad728a3r219,lp130ad728a3r220,lp130ad728a3r221,lp130ad728a3r222,lp130ad728a3r227,lp130ad728a3r224],[5,7,3,1,1,6,-3,3,5,1]⟩,⟨[lp130ad728a3r15,lp130ad728a3r65,lp130ad728a3r163,lp130ad728a3r164,lp130ad728a3r219,lp130ad728a3r220,lp130ad728a3r221,lp130ad728a3r222,lp130ad728a3r228,lp130ad728a3r224],[5,7,3,1,1,6,-3,3,5,1]⟩]
private theorem lp130ad728a3k9:FQ.allOk 9 lp130ad728a3c9=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c10:List FQ.C:=[⟨[lp130ad728a3r15,lp130ad728a3r151,lp130ad728a3r152,lp130ad728a3r153,lp130ad728a3r80,lp130ad728a3r229,lp130ad728a3r198,lp130ad728a3r186,lp130ad728a3r230,lp130ad728a3r154,lp130ad728a3r97],[160,130,40,100,480,9,180,180,18,130,518]⟩,⟨[lp130ad728a3r15,lp130ad728a3r126,lp130ad728a3r127,lp130ad728a3r139,lp130ad728a3r231,lp130ad728a3r232,lp130ad728a3r233,lp130ad728a3r186,lp130ad728a3r234,lp130ad728a3r161,lp130ad728a3r235],[43,30,80,-40,1,20,1,21,2,30,100]⟩]
private theorem lp130ad728a3k10:FQ.allOk 10 lp130ad728a3c10=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c11:List FQ.C:=[⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r238,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r243,lp130ad728a3r244,lp130ad728a3r245,lp130ad728a3r246,lp130ad728a3r247],[3,3519023535,7800,19087706144,11681869886,4416740359,617171319,8833471718,5792445895,4655734115,5744010091,5104593127]⟩,⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r239,lp130ad728a3r165,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r243,lp130ad728a3r244,lp130ad728a3r245,lp130ad728a3r249,lp130ad728a3r250],[1,1173007845,5873240627,25896968426,5808626659,5366203415,205723773,10732403830,16145268,-2342045257,213138988,11681869886]⟩,⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r242,lp130ad728a3r251,lp130ad728a3r252,lp130ad728a3r244,lp130ad728a3r245,lp130ad728a3r249,lp130ad728a3r42,lp130ad728a3r253],[1,1173007845,3000,5366203415,205723773,1709038671,6300249064,3166269800,3024158158,213138988,4416739959,4416740359]⟩,⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r254,lp130ad728a3r240,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r245,lp130ad728a3r249,lp130ad728a3r45,lp130ad728a3r97,lp130ad728a3r255],[3,3519023535,7502814354,8833471718,11681869886,4416740359,617171319,4655734115,639416964,96871608,8833479518,5792445895]⟩,⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r242,lp130ad728a3r243,lp130ad728a3r256,lp130ad728a3r245,lp130ad728a3r249,lp130ad728a3r52,lp130ad728a3r45,lp130ad728a3r257],[1,1173007845,6917678477,5366203415,205723773,4416737359,4416740359,-1392582201,213138988,458568512,32290536,3958169247]⟩,⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r240,lp130ad728a3r242,lp130ad728a3r258,lp130ad728a3r259,lp130ad728a3r243,lp130ad728a3r244,lp130ad728a3r256,lp130ad728a3r245,lp130ad728a3r249,lp130ad728a3r260],[1,1173007845,5366203415,205723773,998660017,4416737759,4416737359,458568512,2600,3024155558,213138988,6300244264]⟩,⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r239,lp130ad728a3r165,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r261,lp130ad728a3r243,lp130ad728a3r245,lp130ad728a3r262,lp130ad728a3r250],[1,1173007845,5857095359,25864677890,5824771927,5366203415,205723773,229284256,10732403830,-2342045257,16145268,11681869886]⟩,⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r242,lp130ad728a3r263,lp130ad728a3r251,lp130ad728a3r252,lp130ad728a3r244,lp130ad728a3r245,lp130ad728a3r42,lp130ad728a3r253],[1,1173007845,3000,5366203415,205723773,213138988,1709038671,5873971088,3166269800,3024158158,4416739959,4416740359]⟩,⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r254,lp130ad728a3r240,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r261,lp130ad728a3r245,lp130ad728a3r262,lp130ad728a3r97,lp130ad728a3r255],[3,3519023535,7502814354,8833471718,11681869886,4416740359,617171319,687852768,4655734115,48435804,8833479518,5792445895]⟩,⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r242,lp130ad728a3r261,lp130ad728a3r243,lp130ad728a3r256,lp130ad728a3r245,lp130ad728a3r262,lp130ad728a3r52,lp130ad728a3r257],[1,1173007845,6917678477,5366203415,205723773,229284256,4416737359,4416740359,-1392582201,16145268,458568512,3958169247]⟩,⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r238,lp130ad728a3r240,lp130ad728a3r242,lp130ad728a3r263,lp130ad728a3r252,lp130ad728a3r259,lp130ad728a3r243,lp130ad728a3r264,lp130ad728a3r265,lp130ad728a3r266],[2,2346015690,5200,10732406830,411447546,426277976,6459109965,7376246989,9750611742,1457233729,917137024,3482726670]⟩,⟨[lp130ad728a3r22,lp130ad728a3r65,lp130ad728a3r239,lp130ad728a3r267,lp130ad728a3r268,lp130ad728a3r269,lp130ad728a3r270,lp130ad728a3r271,lp130ad728a3r272,lp130ad728a3r62,lp130ad728a3r273,lp130ad728a3r274],[19,21,6,21,55,180,140,60,3,30,12,3]⟩]
private theorem lp130ad728a3k11:FQ.allOk 11 lp130ad728a3c11=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c12:List FQ.C:=[⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r261,lp130ad728a3r243,lp130ad728a3r245,lp130ad728a3r262,lp130ad728a3r275,lp130ad728a3r276,lp130ad728a3r27],[2,2346015690,16586783626,5857095359,4875311471,411447546,458568512,9750616942,12757901835,32290536,11584896990,5792448495,5792453695]⟩,⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r238,lp130ad728a3r240,lp130ad728a3r242,lp130ad728a3r261,lp130ad728a3r243,lp130ad728a3r256,lp130ad728a3r245,lp130ad728a3r262,lp130ad728a3r275,lp130ad728a3r276,lp130ad728a3r277],[3,3519023535,1960849213,16098610245,617171319,687852768,6332533600,6332542600,5491342946,48435804,2751411072,1375705536,6917678477]⟩,⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r242,lp130ad728a3r261,lp130ad728a3r243,lp130ad728a3r256,lp130ad728a3r245,lp130ad728a3r262,lp130ad728a3r275,lp130ad728a3r276,lp130ad728a3r277],[2,2346015690,1960849213,10732406830,411447546,458568512,4875305471,4875311471,3007278893,32290536,1834274048,917137024,3958169247]⟩,⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r242,lp130ad728a3r261,lp130ad728a3r243,lp130ad728a3r256,lp130ad728a3r245,lp130ad728a3r262,lp130ad728a3r275,lp130ad728a3r278,lp130ad728a3r277],[10,11730078450,3269644769,53662034150,1598669218,2292842560,28618286091,18988377339,25010259601,161452680,18342740480,229284256,29764711371]⟩,⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r254,lp130ad728a3r240,lp130ad728a3r241,lp130ad728a3r261,lp130ad728a3r243,lp130ad728a3r245,lp130ad728a3r262,lp130ad728a3r275,lp130ad728a3r276,lp130ad728a3r279,lp130ad728a3r280],[6,7038047070,3779869901,30184877123,2012343367,1375705536,26165994231,115960644085,96871608,144978303317,70377431305,617171319,38978551623]⟩,⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r261,lp130ad728a3r243,lp130ad728a3r245,lp130ad728a3r262,lp130ad728a3r275,lp130ad728a3r279,lp130ad728a3r281],[63,73899494235,407792998098,211723060615,126347754530,10643614141,14444908128,301351974778,265751451370,1017151884,147128292133,1158491779,66033867603]⟩,⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r239,lp130ad728a3r254,lp130ad728a3r240,lp130ad728a3r282,lp130ad728a3r283,lp130ad728a3r261,lp130ad728a3r284,lp130ad728a3r256,lp130ad728a3r285,lp130ad728a3r286],[54,63342423630,98709509196,1080306574540,720246821368,289774984410,10967720844,4570946904,10378602168,47120966,351008445786,10967720844,82413022123]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r165,lp130ad728a3r288,lp130ad728a3r240,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r263,lp130ad728a3r289,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r292],[12,14076094140,372490112348,10302193645,804710633,57648369040,6746071940,2468685276,2557667856,2751411072,2400,49006187440,27934404690]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r65,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r45,lp130ad728a3r249,lp130ad728a3r293,lp130ad728a3r294,lp130ad728a3r295],[3,3519023535,248340048403,24392287819,40490898064,617171319,600,105374074947,96871608,639416964,5224090005,41866603600,66355869515]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r242,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r45,lp130ad728a3r249,lp130ad728a3r293,lp130ad728a3r294,lp130ad728a3r296],[1,1173007845,28792152049,6332542600,5366203415,205723773,200,6332539600,32290536,213138988,1741363335,458568512,4875308871]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r291,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r299,lp130ad728a3r300,lp130ad728a3r301,lp130ad728a3r302],[5,5865039225,150009076561,16541922210,26831017075,31662698000,3024158158,12096631632,161452680,1065694940,1028618865,6962911005,5317000718]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r45,lp130ad728a3r303,lp130ad728a3r299,lp130ad728a3r301,lp130ad728a3r304,lp130ad728a3r305],[1,1173007845,32274878719,6332542600,5366203415,200,6332539600,32290536,3482726670,213138988,1392582201,205723773,3024158158]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r291,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r299,lp130ad728a3r301,lp130ad728a3r304,lp130ad728a3r306],[2,2346015690,61067030768,3958268525,10732406830,12665079200,1741363335,6965452940,64581072,426277976,2785164402,411447546,2658500359]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r263,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r45,lp130ad728a3r293,lp130ad728a3r307],[6,7038047070,204666098248,15005628708,23363739772,8833480718,1234342638,1278833928,1200,17666943436,2751411072,4655734115,11584891790]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r22,lp130ad728a3r263,lp130ad728a3r290,lp130ad728a3r45,lp130ad728a3r24,lp130ad728a3r308,lp130ad728a3r309,lp130ad728a3r310,lp130ad728a3r4,lp130ad728a3r311,lp130ad728a3r312],[1,1173007845,5366206415,213138988,200,458568512,6332539600,35124691649,1392582201,38607418319,5366203415,3024158158,205723773]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r22,lp130ad728a3r263,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r24,lp130ad728a3r313,lp130ad728a3r314,lp130ad728a3r257,lp130ad728a3r4,lp130ad728a3r315],[5,5865039225,11710241285,1065694940,3024158158,12096631632,2292842560,31662698000,6962911005,1028618865,186988775279,26831017075,5317000718]⟩]
private theorem lp130ad728a3k12:FQ.allOk 12 lp130ad728a3c12=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c13:List FQ.C:=[⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r240,lp130ad728a3r283,lp130ad728a3r291,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r24,lp130ad728a3r299,lp130ad728a3r300,lp130ad728a3r301,lp130ad728a3r302],[5,5865039225,166550998771,26831017075,161452680,15120775790,3024158158,12096631632,16541922210,1065694940,1028618865,6962911005,5317000718]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r283,lp130ad728a3r290,lp130ad728a3r303,lp130ad728a3r24,lp130ad728a3r299,lp130ad728a3r301,lp130ad728a3r304,lp130ad728a3r305],[1,1173007845,38607418319,3000,5366203415,32290536,200,3482726670,6332539600,213138988,1392582201,205723773,3024158158]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r240,lp130ad728a3r283,lp130ad728a3r291,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r24,lp130ad728a3r299,lp130ad728a3r301,lp130ad728a3r304,lp130ad728a3r306],[2,2346015690,65025299293,10732406830,64581072,8706810675,1741363335,6965452940,3958268525,426277976,2785164402,411447546,2658500359]⟩]
private theorem lp130ad728a3k13:FQ.allOk 12 lp130ad728a3c13=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c14:List FQ.C:=[⟨[lp130ad728a3r236,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r242,lp130ad728a3r261,lp130ad728a3r316,lp130ad728a3r243,lp130ad728a3r256,lp130ad728a3r245,lp130ad728a3r262,lp130ad728a3r317,lp130ad728a3r52,lp130ad728a3r318],[2,2346015690,1960849213,10732406830,411447546,458568512,3958169247,4875305471,4875311471,-6743333649,32290536,3958169247,8833475518,3958169247]⟩,⟨[lp130ad728a3r287,lp130ad728a3r239,lp130ad728a3r319,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r252,lp130ad728a3r321,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r322,lp130ad728a3r323,lp130ad728a3r324,lp130ad728a3r325,lp130ad728a3r326],[4,192112286139,21584269963,21464813660,609756104,297115832,4692031380,31237124072,66352948683,6636272973,37772373964,82457541930,9486968578,213138988]⟩,⟨[lp130ad728a3r287,lp130ad728a3r239,lp130ad728a3r319,lp130ad728a3r240,lp130ad728a3r261,lp130ad728a3r321,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r324,lp130ad728a3r325,lp130ad728a3r262,lp130ad728a3r328,lp130ad728a3r329],[2,84397353478,43942832900,10732406830,458568512,2346015690,27169179622,67588419274,-12411581766,61608990832,5507057661,32290536,29474013404,205723773]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r65,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r330,lp130ad728a3r331,lp130ad728a3r327,lp130ad728a3r45,lp130ad728a3r249,lp130ad728a3r332],[6,7038047070,538546700406,90651179238,39115192528,1234342638,83733208400,252614753494,41866603600,174578342630,-41866603600,193743216,1278833928,76804049525]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r319,lp130ad728a3r240,lp130ad728a3r242,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r45,lp130ad728a3r249,lp130ad728a3r333,lp130ad728a3r334],[2,2346015690,57584304098,12665085200,9750617742,10732406830,411447546,19501235884,12665079200,-9750617742,64581072,426277976,18584098460,1392582201]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r252,lp130ad728a3r291,lp130ad728a3r322,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r326,lp130ad728a3r335,lp130ad728a3r336,lp130ad728a3r301],[3,3519023535,90776319841,30291806853,16098610245,1137471030,18997618800,6110014753,21415900854,18391742096,617171319,4796007654,1829268312,28864599363]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r252,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r93,lp130ad728a3r298,lp130ad728a3r326,lp130ad728a3r301,lp130ad728a3r337,lp130ad728a3r338],[1,1173007845,34332116449,16207283704,5366203415,1598669218,6332539600,1028618865,4511345535,2057237530,205723773,9621533121,609756104,6110014753]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r252,lp130ad728a3r291,lp130ad728a3r322,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r326,lp130ad728a3r335,lp130ad728a3r301,lp130ad728a3r337,lp130ad728a3r339],[5,5865039225,70581781939,26831017075,7993346090,102244479939,50539400153,156761294784,111364987956,1028618865,129061472784,48107665605,3048780520,121068126694]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r93,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r301,lp130ad728a3r340,lp130ad728a3r338],[1,1173007845,32641431902,44894363,5366203415,205723773,6377433963,205723773,3688450443,411447346,32290536,3038372385,213138988,3641329477]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r252,lp130ad728a3r291,lp130ad728a3r322,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r326,lp130ad728a3r335,lp130ad728a3r301,lp130ad728a3r339],[5,5865039225,91008611423,26831017075,762195130,371394790,122671309423,37277204891,113925928478,78743036392,266423735,92323667518,23717421445,90427882468]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r252,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r326,lp130ad728a3r341,lp130ad728a3r301,lp130ad728a3r342],[5,5865039225,159440552739,50486344755,26831017075,7993346090,31662698000,5143094325,6110014753,34726246662,1028618865,3048780520,48107665605,1883331337]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r252,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r325,lp130ad728a3r326,lp130ad728a3r341,lp130ad728a3r343],[10,11730078450,376610304204,4757358300,53662034150,15986692180,63325396000,10286188650,31463095748,146424758292,48107665605,2057237730,6097561040,15476403568]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r252,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r325,lp130ad728a3r326,lp130ad728a3r303,lp130ad728a3r344,lp130ad728a3r345],[2,2346015690,308149302142,10732406830,10513862034,148557916,320814381342,141393994766,282787989132,45579420217,106569494,239518288540,10208983982,130347285262]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r325,lp130ad728a3r299,lp130ad728a3r344,lp130ad728a3r302],[366,429320871270,12938169561906,1964030449890,324746504336,15255879055506,324746504336,1037747703818,4800483750744,11818336176,1553828560127,78008869608,249451603418,556090770538]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r65,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r263,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r330,lp130ad728a3r331,lp130ad728a3r327,lp130ad728a3r45,lp130ad728a3r332],[6,7038047070,538546700406,90651179238,39115192528,1234342638,1278833928,83733208400,252614753494,41866603600,174578342630,-41866603600,2751411072,76804049525]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r319,lp130ad728a3r240,lp130ad728a3r242,lp130ad728a3r263,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r45,lp130ad728a3r333,lp130ad728a3r334],[2,2346015690,57584304098,12665085200,9750617742,10732406830,411447546,426277976,19501235884,12665079200,-9750617742,917137024,18584098460,1392582201]⟩]
private theorem lp130ad728a3k14:FQ.allOk 13 lp130ad728a3c14=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c15:List FQ.C:=[⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r65,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r263,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r346,lp130ad728a3r293,lp130ad728a3r294],[6,7038047070,496680096806,48784575638,80981796128,1234342638,1278833928,210748149894,132711739030,265423476860,2751411072,132711739030,76804049525,349156685260]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r239,lp130ad728a3r319,lp130ad728a3r240,lp130ad728a3r263,lp130ad728a3r320,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r347,lp130ad728a3r293],[1,1173007845,28952981459,44894363,23560483,5366203415,213138988,205723773,6377433963,182163290,364326380,458568512,6703262345,1832444980]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r252,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r93,lp130ad728a3r298,lp130ad728a3r346,lp130ad728a3r325,lp130ad728a3r326],[2,2346015690,93760638520,8329201300,10732406830,304878052,148557916,12665079200,18886186982,35338608900,37772373564,18048461460,4743484289,106569494]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r263,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r93,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r325,lp130ad728a3r348,lp130ad728a3r329],[2,2346015690,54386965662,4024686734,10732406830,426277976,12665079200,9559834684,4305258518,19119668968,917137024,5507057661,7502596954,205723773]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r65,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r263,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r45,lp130ad728a3r349,lp130ad728a3r293,lp130ad728a3r350],[4,4692031380,127445331469,3426659987,24891473647,822895092,852555952,114014919810,53209595281,-57007459505,1834274048,57007459505,22106309245,87289171315]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r263,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r349,lp130ad728a3r328,lp130ad728a3r351,lp130ad728a3r325],[6,7038047070,184826972496,68365087938,32197220490,1278833928,79547276158,24374245534,48748489868,2751411072,8610517036,26813049380,617171319,16521172983]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r65,lp130ad728a3r241,lp130ad728a3r263,lp130ad728a3r320,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r331,lp130ad728a3r327,lp130ad728a3r45,lp130ad728a3r352,lp130ad728a3r293],[6,7038047070,241777447292,36441149258,68638369748,1278833928,1234342638,135373507012,74140301444,27994706984,-67686752906,2751411072,68921095544,59523252593]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r263,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r349,lp130ad728a3r352,lp130ad728a3r353,lp130ad728a3r325,lp130ad728a3r348],[12,14076094140,243057914775,64394440980,2557667856,148960406657,48748491068,97496979736,5502822144,17221034072,48283078697,1234342638,33042345966,126596030217]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r240,lp130ad728a3r263,lp130ad728a3r320,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r325,lp130ad728a3r354,lp130ad728a3r24,lp130ad728a3r230,lp130ad728a3r315,lp130ad728a3r355],[34,39882266730,182450916110,7246725592,59222327172,860837098270,1721674189740,15591329408,260563206105,917946020166,1133252366566,52227718890,1500376217260,801614771098]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r240,lp130ad728a3r263,lp130ad728a3r327,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r353,lp130ad728a3r325,lp130ad728a3r354,lp130ad728a3r24,lp130ad728a3r356,lp130ad728a3r257],[2,2346015690,10732406830,426277976,-2057237730,7311813896,25132779724,917137024,205723773,12169519987,18485255513,35264810173,13324924652,21188293631]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r240,lp130ad728a3r263,lp130ad728a3r327,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r353,lp130ad728a3r354,lp130ad728a3r24,lp130ad728a3r350,lp130ad728a3r357,lp130ad728a3r257],[10,11730078450,53662034150,2131389880,-10286188650,12220029506,28307738724,4585685120,1028618865,31578677630,115476450930,24339039974,55070576610,215467148038]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r263,lp130ad728a3r290,lp130ad728a3r327,lp130ad728a3r297,lp130ad728a3r45,lp130ad728a3r353,lp130ad728a3r24,lp130ad728a3r358,lp130ad728a3r359,lp130ad728a3r357,lp130ad728a3r4,lp130ad728a3r1],[14,16422109830,2983945832,332612982900,-324603845038,79148677494,6419959168,1440066411,117456882620,592440381634,310203180928,77098807254,75126847810,323496630482]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r240,lp130ad728a3r263,lp130ad728a3r327,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r353,lp130ad728a3r354,lp130ad728a3r24,lp130ad728a3r309,lp130ad728a3r257,lp130ad728a3r360],[10,11730078450,53662034150,2131389880,-10286188650,12220029506,28307738724,4585685120,1028618865,31578677630,115476450930,55070576610,215467148038,24339039974]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r240,lp130ad728a3r263,lp130ad728a3r290,lp130ad728a3r327,lp130ad728a3r45,lp130ad728a3r353,lp130ad728a3r325,lp130ad728a3r354,lp130ad728a3r24,lp130ad728a3r361,lp130ad728a3r362,lp130ad728a3r257],[2,2346015690,10732406830,426277976,4114475860,-2057237730,917137024,205723773,5507057661,205720773,16985275433,23234144828,15922330932,77325600991]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r22,lp130ad728a3r263,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r353,lp130ad728a3r325,lp130ad728a3r24,lp130ad728a3r363,lp130ad728a3r257,lp130ad728a3r4,lp130ad728a3r364],[2,2346015690,10320965284,426277976,21176907098,42353813796,917137024,205723773,5507057661,16779554660,23234144828,62020432378,10732406830,39156475760]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r263,lp130ad728a3r320,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r24,lp130ad728a3r365,lp130ad728a3r313,lp130ad728a3r257,lp130ad728a3r4,lp130ad728a3r315,lp130ad728a3r366],[31,36363243195,6607308628,5366206415,115213728558,230427450916,14215623872,196308727600,1011230548,86099699551,1317409902862,166352305865,223178255328,109847522143]⟩]
private theorem lp130ad728a3k15:FQ.allOk 13 lp130ad728a3c15=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c16:List FQ.C:=[⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r263,lp130ad728a3r320,lp130ad728a3r327,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r325,lp130ad728a3r24,lp130ad728a3r365,lp130ad728a3r257,lp130ad728a3r4,lp130ad728a3r367],[758,889139946510,161559352904,3671223170,-561832674138,790755308860,2039355735564,347594932096,542473546859,4800065016800,152267396764,28209698110832,4067582188570,565503897308]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r263,lp130ad728a3r291,lp130ad728a3r322,lp130ad728a3r327,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r325,lp130ad728a3r368],[6,7038047070,174471824956,82315227042,32197220490,1278833928,120310464642,15476403568,52600923894,9592015308,81664293548,2751411072,28864599363,1234342638]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r322,lp130ad728a3r327,lp130ad728a3r260,lp130ad728a3r369,lp130ad728a3r335,lp130ad728a3r326,lp130ad728a3r325],[4,4692031380,59908977265,21464813660,609756104,26545092692,85239135665,25522459955,37772373964,297115832,40470456945,82457541930,213138988,9486968578]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r65,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r283,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r246,lp130ad728a3r369,lp130ad728a3r293,lp130ad728a3r370],[6,7038047070,496680096806,48784575638,80981796128,1234342638,2751411072,432889893660,210748149894,-216444946230,1278833928,216444946230,76804049525,349156685260]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r240,lp130ad728a3r241,lp130ad728a3r320,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r260,lp130ad728a3r371,lp130ad728a3r24,lp130ad728a3r326,lp130ad728a3r293],[2,2346015690,65234602880,9974092810,758314020,304878052,5852505940,837725522,1675450644,148557916,15773519400,3779317180,106569494,3901589431]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r327,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r260,lp130ad728a3r24,lp130ad728a3r326,lp130ad728a3r325,lp130ad728a3r336,lp130ad728a3r301],[2,2346015690,78701297900,3762796028,10732406830,2057237730,3197338436,16903828804,758314020,12665079200,411447546,1883331337,1219512208,15476403568]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r260,lp130ad728a3r303,lp130ad728a3r326,lp130ad728a3r325,lp130ad728a3r344,lp130ad728a3r345],[2,2346015690,308149302142,10732406830,10513862034,320814381342,141393994766,282787989132,148557916,239518288540,106569494,45579420217,10208983982,130347285262]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r283,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r325,lp130ad728a3r299,lp130ad728a3r344,lp130ad728a3r302],[366,429320871270,12938169561906,1964030449890,324746504336,11818336176,15255879055506,324746504336,1037747703818,4800483750744,1553828560127,78008869608,249451603418,556090770538]⟩,⟨[lp130ad728a3r287,lp130ad728a3r248,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r263,lp130ad728a3r372,lp130ad728a3r291,lp130ad728a3r322,lp130ad728a3r327,lp130ad728a3r323,lp130ad728a3r373,lp130ad728a3r374],[6,190771487233,23252234919,28019473887,4177746603,1234342638,1278833928,917137024,23239814575,3263151914,8872318718,5094883627,-2346018490,-7038047070]⟩,⟨[lp130ad728a3r287,lp130ad728a3r248,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r263,lp130ad728a3r372,lp130ad728a3r291,lp130ad728a3r322,lp130ad728a3r327,lp130ad728a3r323,lp130ad728a3r375,lp130ad728a3r376],[6,190771487233,23252234919,28019473887,4177746603,1234342638,1278833928,917137024,23239814575,3263151914,8872318718,5094883627,-2800,2346015690]⟩,⟨[lp130ad728a3r287,lp130ad728a3r248,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r261,lp130ad728a3r372,lp130ad728a3r321,lp130ad728a3r291,lp130ad728a3r322,lp130ad728a3r327,lp130ad728a3r323,lp130ad728a3r377],[6,190771487233,28367570631,28019473887,4177746603,1234342638,1278833928,64581072,4692028580,22387258623,2410595962,7167206814,6799995531,2346018490]⟩]
private theorem lp130ad728a3k16:FQ.allOk 13 lp130ad728a3c16=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c17:List FQ.C:=[⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r252,lp130ad728a3r378,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r325,lp130ad728a3r326,lp130ad728a3r379,lp130ad728a3r303],[2,2346015690,93760638520,8329201300,10732406830,304878052,148557916,18048461460,12665079200,18886186982,37772373564,4743484289,106569494,18048461460,35338608900]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r252,lp130ad728a3r380,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r297,lp130ad728a3r325,lp130ad728a3r326,lp130ad728a3r381,lp130ad728a3r335],[6,7038047070,102624695875,32197220490,914634156,445673748,73466915395,39817639038,140619933475,-70953738829,25522459955,14230452867,319708482,73466915395,123686312895]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r252,lp130ad728a3r378,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r325,lp130ad728a3r326,lp130ad728a3r303,lp130ad728a3r382,lp130ad728a3r383],[2,2346015690,308149302142,10732406830,10513862034,148557916,130347285262,320814381342,141393994766,282787989132,45579420217,106569494,239518288540,10208983982,130347285262]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r263,lp130ad728a3r378,lp130ad728a3r327,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r353,lp130ad728a3r325,lp130ad728a3r354,lp130ad728a3r24,lp130ad728a3r384],[54,63342423630,674537627702,289774984410,11509505352,39974773956,-15570644754,117469427280,438736408812,24762699648,5554541871,148690556847,636496842922,1089544818742,39974773956]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r240,lp130ad728a3r263,lp130ad728a3r380,lp130ad728a3r327,lp130ad728a3r297,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r353,lp130ad728a3r325,lp130ad728a3r354,lp130ad728a3r24,lp130ad728a3r385,lp130ad728a3r386],[58,68034455010,311239798070,12362061304,331807258178,-391467152348,201119491638,21543650256,26596973696,5965989417,159704672169,508764631512,995371716652,674537627702,331807258178]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r240,lp130ad728a3r263,lp130ad728a3r378,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r353,lp130ad728a3r325,lp130ad728a3r354,lp130ad728a3r24,lp130ad728a3r387,lp130ad728a3r257,lp130ad728a3r388],[2,2346015690,10732406830,426277976,23234144828,21176907098,42353813796,917137024,205723773,5507057661,205720773,16985275433,23234144828,100559745819,39156475760]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r263,lp130ad728a3r320,lp130ad728a3r378,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r45,lp130ad728a3r24,lp130ad728a3r389,lp130ad728a3r313,lp130ad728a3r314,lp130ad728a3r257,lp130ad728a3r390,lp130ad728a3r4],[31,36363243195,6607308628,5366206415,109847522143,115213728558,230427450916,14215623872,196308727600,223178255328,86099699551,1011230548,1317409902862,109847522143,166352305865]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r240,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r258,lp130ad728a3r378,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r260,lp130ad728a3r246,lp130ad728a3r379,lp130ad728a3r391],[2,2346015690,67464224896,9339824629,1392582201,411447546,4309591994,4655734115,2785158402,4655734115,9311467830,3392454970,426277976,4655734115,11621187455]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r378,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r260,lp130ad728a3r379,lp130ad728a3r392,lp130ad728a3r24,lp130ad728a3r326,lp130ad728a3r247,lp130ad728a3r293],[1,1173007845,36153310514,9874744104,5366203415,799334609,1827953474,3655906748,379157010,799334609,14932213265,6332539600,205723773,609756104,2655340072]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r378,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r260,lp130ad728a3r379,lp130ad728a3r392,lp130ad728a3r24,lp130ad728a3r326,lp130ad728a3r293],[1,1173007845,33375615460,5366203415,152439026,189578505,2167938950,608441266,1216882332,74278958,189578505,8834652225,4164600650,53284747,2045583968]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r378,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r260,lp130ad728a3r379,lp130ad728a3r393,lp130ad728a3r24,lp130ad728a3r326,lp130ad728a3r247,lp130ad728a3r293],[1,1173007845,36153310514,9874744104,5366203415,799334609,1827953474,3655906748,379157010,799334609,14932213265,6332539600,205723773,609756104,2655340072]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r378,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r260,lp130ad728a3r379,lp130ad728a3r393,lp130ad728a3r24,lp130ad728a3r326,lp130ad728a3r293],[1,1173007845,33375615460,5366203415,152439026,189578505,2167938950,608441266,1216882332,74278958,189578505,8834652225,4164600650,53284747,2045583968]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r378,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r260,lp130ad728a3r379,lp130ad728a3r394,lp130ad728a3r24,lp130ad728a3r326,lp130ad728a3r247,lp130ad728a3r293],[1,1173007845,36153310514,9874744104,5366203415,799334609,1827953474,3655906748,379157010,799334609,14932213265,6332539600,205723773,609756104,2655340072]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r378,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r260,lp130ad728a3r379,lp130ad728a3r394,lp130ad728a3r24,lp130ad728a3r326,lp130ad728a3r293],[1,1173007845,33375615460,5366203415,152439026,189578505,2167938950,608441266,1216882332,74278958,189578505,8834652225,4164600650,53284747,2045583968]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r22,lp130ad728a3r240,lp130ad728a3r378,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r260,lp130ad728a3r379,lp130ad728a3r347,lp130ad728a3r24,lp130ad728a3r326,lp130ad728a3r247,lp130ad728a3r293],[1,1173007845,36153310514,9874744104,5366203415,799334609,1827953474,3655906748,379157010,799334609,14932213265,6332539600,205723773,609756104,2655340072]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r378,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r260,lp130ad728a3r379,lp130ad728a3r347,lp130ad728a3r24,lp130ad728a3r326,lp130ad728a3r293],[1,1173007845,33375615460,5366203415,152439026,189578505,2167938950,608441266,1216882332,74278958,189578505,8834652225,4164600650,53284747,2045583968]⟩]
private theorem lp130ad728a3k17:FQ.allOk 14 lp130ad728a3c17=true:=by decide +kernel
@[reducible] private noncomputable def lp130ad728a3c18:List FQ.C:=[⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r248,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r241,lp130ad728a3r242,lp130ad728a3r283,lp130ad728a3r380,lp130ad728a3r290,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r246,lp130ad728a3r381,lp130ad728a3r293],[2,2346015690,62815749914,9635832952,7015587138,3716819692,411447546,917137024,2316978358,4633957116,7433633384,-2316978358,426277976,2316978358,2324237491]⟩,⟨[lp130ad728a3r287,lp130ad728a3r237,lp130ad728a3r239,lp130ad728a3r240,lp130ad728a3r320,lp130ad728a3r378,lp130ad728a3r291,lp130ad728a3r327,lp130ad728a3r298,lp130ad728a3r260,lp130ad728a3r303,lp130ad728a3r326,lp130ad728a3r325,lp130ad728a3r382,lp130ad728a3r383],[2,2346015690,308149302142,10732406830,10513862034,130347285262,320814381342,141393994766,282787989132,148557916,239518288540,106569494,45579420217,10208983982,130347285262]⟩]
private theorem lp130ad728a3k18:FQ.allOk 14 lp130ad728a3c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE6463x524tr3:EvenRules53 512 ⟨5366206415,3000,-6332539600,1392582201,3482726670,-4875308471,-3024158158,0,1173007845,40000000120,205723773,213138988,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp130ad728a3k11 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pos ez ezr d0x0 d1x0 d2x0
    ·rcases step53 r (0) with d3x0|d3x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp130ad728a3k11 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.pay.pos ez ezr d0x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp130ad728a3k11 2 ζ h.q.hc h.q.hi h.bi h.pay.pos re un ezr d0x0 d2x0 d3x0 d4x0
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases step53 e (0) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
        ·exact False.elim (FQ.f2 lp130ad728a3k1 0 d3x0 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp130ad728a3k11 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos d0x0 d2x0 d4x0 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp130ad728a3k11 4 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos ez erz d0x0 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp130ad728a3k11 5 ζ h.q.hc h.bi h.pay.pos uv uk ez ezr erz d0x0 d2x0 d4x0
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp130ad728a3k11 6 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.pay.pos ut ez d0x0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp130ad728a3k11 7 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 re un ezr d0x0 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k14 0 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos ut ay ez erz d0x0 d1x0 d1x1 d2x0 d3x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 lp130ad728a3k1 0 d2x0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp130ad728a3k11 8 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos ut d0x0 d1x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp130ad728a3k11 9 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos ut ez erz d0x0 d1x0 d2x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos ut ez d0x0 d1x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 1 ζ h.q.hc h.q.he.2 h.bi h.pay.pos ut ez erz d0x0 d1x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos ut ez d0x0 d1x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 2 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos ut ez erz d0x0 d1x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos ut ez d0x0 d1x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 2 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos ut ez erz d0x0 d1x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos ut ez d0x0 d1x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 3 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos ut ez erz d0x0 d1x0 d1x1 d1x3 d2x0
   ·rcases step53 a (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 4 ζ h.q.hc h.q.hv.2 h.bi h.so ut ez d0x0 d1x0 d1x1 d1x2 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 5 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos ut ez d0x0 d1x0 d1x1 d1x3 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 6 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.pay.floor um ut rb erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp130ad728a3k11 10 ζ h.q.hc h.q.he.2 h.bi h.pay.pos h.pay.pole.1 un uk ez kz kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 7 ζ h.q.hc h.q.he.1 h.q.hr h.q.hs h.bi h.so h.pay.pos h.pay.pole.1 ur hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (170) with d0x0|d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact False.elim (FQ.f9 lp130ad728a3k9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d1x0)
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
     ·exact False.elim (FQ.f1 lp130ad728a3k0 0 d2x0 d3x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k14 1 ζ h.q.hv.1 h.q.ha h.bi h.pay.floor un cm hg ie lm high.w2 d0x0 d1x0 d3x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k14 2 ζ h.q.hv.1 h.q.ha h.bi ut cm hg ie high.eq d0x0 d1x0 d2x0 d2x2 d2x3
    ·exact False.elim (FQ.f7 lp130ad728a3k6 0 h.q.he.2 h.q.ha hg lm high.eq high.w2 d0x0 d2x1)
    ·exact False.elim (FQ.f7 lp130ad728a3k6 1 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d2x1)
    ·exact False.elim (FQ.f7 lp130ad728a3k6 1 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d2x1)
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f2 lp130ad728a3k1 1 d2x0 d3x0 d4x0)
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·rcases step53 w (614) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k14 3 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos hg ie la hw high.eq d2x0 d4x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k14 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.pay.pos hg ie high.eq d2x0 d4x0 d6x0 d7x0
        ·rcases step53 k (307) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 8 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos hg ie d2x0 d4x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos hg ie d2x0 d4x0 d5x0 d6x0 d7x0
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact False.elim (FQ.f1 lp130ad728a3k0 0 d3x0 d6x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (171) with d8x0|d8x0
          ·rcases splitGap53 h.modT (by decide) (170) with d9x0|d9x0
           ·rcases step53 p (658) with d10x0|d10x0
            ·exact False.elim (FQ.f11 lp130ad728a3k11 11 h.q.he.1 h.q.hv.1 un ie lm high.eq d1x0 d5x0 d6x1 d8x0 d9x0 d10x0)
            ·rcases step53 k (426) with d11x0|d11x0
             ·exact False.elim (FQ.f9 lp130ad728a3k9 1 h.q.hv.1 ay ie lm high.eq d0x0 d1x0 d5x0 d7x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k14 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ie lm high.eq d1x0 d6x1 d8x0 d9x0 d11x0
           ·rcases step53 k (426) with d10x0|d10x0
            ·exact False.elim (FQ.f9 lp130ad728a3k9 1 h.q.hv.1 ay ie lm high.eq d0x0 d1x0 d5x0 d7x0 d10x0)
            ·rcases step53 T (685) with d11x0|d11x0
             ·rcases step53 w (683) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k14 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ie high.eq d0x0 d1x0 d6x1 d10x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k14 7 ζ h.q.hc h.q.hv.1 h.bi un ie lm high.eq d1x0 d6x1 d8x0 d10x0 d11x0 d12x0
             ·rcases splitGap53 h.modT (by decide) (171) with d12x0|d12x0
              ·exact False.elim (FQ.f2 lp130ad728a3k1 2 d2x0 d11x0 d12x0)
              ·rcases step53 w (683) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k14 8 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.floor ie high.eq d0x0 d1x0 d2x0 d10x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k14 9 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ie lm high.eq d1x0 d6x1 d8x0 d10x0 d13x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k17 0 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ay ie high.eq d1x0 d5x0 d6x1 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (171) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k17 1 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ya hg ie high.eq high.w5 d5x0 d6x1 d7x0 d8x0
          ·rcases step53 T (680) with d9x0|d9x0
           ·rcases step53 k (426) with d10x0|d10x0
            ·exact False.elim (FQ.f7 lp130ad728a3k6 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d5x0 d8x0 d10x0)
            ·rcases splitGap53 h.q.hp (by decide) (172) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k14 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ie high.eq high.w5 d1x0 d6x1 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k14 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ie high.eq high.w5 d1x0 d5x0 d6x1 d9x0 d11x0
           ·rcases splitGap53 h.modT (by decide) (170) with d10x0|d10x0
            ·exact False.elim (FQ.f2 lp130ad728a3k1 3 d2x0 d9x0 d10x0)
            ·rcases step53 p (644) with d11x0|d11x0
             ·rcases step53 a (5) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k14 12 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ie high.eq d1x0 d5x0 d6x1 d8x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d13x0|d13x0
               ·exact False.elim (FQ.f2 lp130ad728a3k1 4 ay d12x0 d13x0)
               ·rcases step53 r (344) with d14x0|d14x0
                ·exact False.elim (FQ.f7 lp130ad728a3k6 3 h.q.hv.1 hg ie high.eq high.w5 d8x0 d12x0 d14x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k14 13 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor ie high.eq high.w5 d1x0 d2x0 d5x0 d10x0 d11x0 d14x0
             ·rcases step53 k (426) with d12x0|d12x0
              ·exact False.elim (FQ.f7 lp130ad728a3k6 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d5x0 d8x0 d12x0)
              ·rcases step53 p (646) with d13x0|d13x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k17 2 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ay ie high.eq d1x0 d5x0 d6x1 d8x0 d13x0 d14x0
                ·rcases step53 r (344) with d15x0|d15x0
                 ·exact False.elim (FQ.f8 lp130ad728a3k8 0 h.q.hv.1 ya hg ie high.eq high.w5 d8x0 d14x0 d15x0)
                 ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi ie high.w5 d1x0 d2x0 d10x0 d11x0 d12x0 d15x0
               ·rcases step53 w (685) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi hg ie d2x0 d8x0 d10x0 d12x0 d13x0 d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi ie high.w5 d1x0 d2x0 d10x0 d12x0 d13x0 d14x0
     ·rcases step53 k (341) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·rcases step53 w (614) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k14 14 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 hg ie la hw high.eq d2x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k14 15 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.pay.pos h.pay.pole.1 hg ie high.eq d2x0 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k15 0 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ie high.eq d1x0 d2x0 d3x0 d5x0 d6x0
       ·exact False.elim (FQ.f7 lp130ad728a3k6 4 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d5x0)
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k15 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.pay.pole.1 h.pay.floor ie high.eq d1x0 d2x0 d4x0 d5x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·exact False.elim (FQ.f1 lp130ad728a3k0 0 d6x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k15 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ie high.eq d0x0 d1x0 d3x0 d5x0 d7x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k15 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ie high.eq d0x0 d1x0 d2x0 d5x0 d6x1 d6x3
        ·exact False.elim (FQ.f7 lp130ad728a3k6 5 h.q.hi high.eq high.w2 d0x0 d1x0 d3x0 d6x1 d6x2)
        ·exact False.elim (FQ.f5 lp130ad728a3k4 0 h.q.he.1 high.eq d0x0 d1x0 d3x0 d6x1)
        ·exact False.elim (FQ.f5 lp130ad728a3k4 0 h.q.he.1 high.eq d0x0 d1x0 d3x0 d6x1)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f2 lp130ad728a3k1 5 ay d3x1 d4x0)
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (205) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k15 4 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 hg ie high.eq d2x0 d3x1 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 13 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 hg ie d2x0 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k15 5 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ie high.eq d1x0 d2x0 d3x1 d3x2 d3x3 d5x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f2 lp130ad728a3k1 5 ay d3x1 d4x0)
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k15 6 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 h.pay.floor hg ie hw high.eq d2x0 d3x2 d5x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact False.elim (FQ.f1 lp130ad728a3k0 1 d3x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k15 7 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ie high.eq d1x0 d2x0 d3x1 d3x2 d3x3 d5x0 d6x1
        ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
         ·rcases step53 p (663) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (209) with d9x0|d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (69) with d10x0|d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 i (0) with d12x0|d12x0
              ·exact False.elim (FQ.f10 lp130ad728a3k10 0 h.q.he.2 ay high.eq high.w5 d1x0 d3x3 d5x0 d7x0 d8x0 d10x0 d12x0)
              ·exact False.elim (FQ.f3 lp130ad728a3k2 0 h.q.he.2 d6x1 d7x0 d12x0)
             ·exact False.elim (FQ.f4 lp130ad728a3k3 0 h.q.he.2 h.bi d6x1 d7x0 d11x0)
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 i (0) with d12x0|d12x0
              ·exact False.elim (FQ.f9 lp130ad728a3k9 2 h.q.he.2 h.pay.floor ya high.eq high.w5 d5x0 d8x0 d9x0 d10x0 d12x0)
              ·exact False.elim (FQ.f3 lp130ad728a3k2 0 h.q.he.2 d6x1 d7x0 d12x0)
             ·exact False.elim (FQ.f4 lp130ad728a3k3 0 h.q.he.2 h.bi d6x1 d7x0 d11x0)
           ·rcases step53 k (442) with d10x0|d10x0
            ·exact False.elim (FQ.f7 lp130ad728a3k6 6 h.q.he.2 high.w5 d1x0 d5x0 d6x1 d7x0 d9x0 d10x0)
            ·rcases step53 w (746) with d11x0|d11x0
             ·rcases step53 b (0) with d12x0|d12x0
              ·rcases step53 i (0) with d13x0|d13x0
               ·exact False.elim (FQ.f9 lp130ad728a3k9 3 h.pay.floor high.eq d1x0 d6x1 d7x0 d8x0 d9x0 d10x0 d11x0 d13x0)
               ·exact False.elim (FQ.f3 lp130ad728a3k2 0 h.q.he.2 d6x1 d7x0 d13x0)
              ·exact False.elim (FQ.f4 lp130ad728a3k3 0 h.q.he.2 h.bi d6x1 d7x0 d12x0)
             ·rcases step53 r (421) with d12x0|d12x0
              ·exact False.elim (FQ.f6 lp130ad728a3k5 0 h.q.he.2 high.w5 d1x0 d6x1 d7x0 d11x0 d12x0)
              ·rcases splitGap53 h.q.hp (by decide) (210) with d13x0|d13x0
               ·exact False.elim (FQ.f2 lp130ad728a3k1 6 h.q.he.2 d12x0 d13x0)
               ·rcases step53 a (146) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k15 8 ζ h.q.hc h.bi h.pay.pole.1 h.pay.floor high.eq d1x0 d2x0 d5x0 d6x1 d7x0 d8x0 d13x0 d14x0
                ·rcases step53 e (0) with d15x0|d15x0
                 ·exact False.elim (FQ.f3 lp130ad728a3k2 1 h.q.hi d6x1 d7x0 d15x0)
                 ·rcases step53 w (748) with d16x0|d16x0
                  ·rcases step53 b (0) with d17x0|d17x0
                   ·rcases step53 i (0) with d18x0|d18x0
                    ·exact False.elim (FQ.f6 lp130ad728a3k5 1 h.pay.floor d8x0 d10x0 d14x0 d15x0 d16x0 d18x0)
                    ·exact False.elim (FQ.f3 lp130ad728a3k2 0 h.q.he.2 d6x1 d7x0 d18x0)
                   ·exact False.elim (FQ.f4 lp130ad728a3k3 0 h.q.he.2 h.bi d6x1 d7x0 d17x0)
                  ·rcases step53 b (0) with d17x0|d17x0
                   ·rcases step53 i (0) with d18x0|d18x0
                    ·exact False.elim (FQ.f8 lp130ad728a3k8 1 h.pay.floor high.eq high.w5 d1x0 d5x0 d8x0 d15x0 d16x0 d18x0)
                    ·exact False.elim (FQ.f3 lp130ad728a3k2 0 h.q.he.2 d6x1 d7x0 d18x0)
                   ·exact False.elim (FQ.f4 lp130ad728a3k3 0 h.q.he.2 h.bi d6x1 d7x0 d17x0)
          ·rcases step53 a (140) with d9x0|d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (69) with d10x0|d10x0
            ·rcases step53 w (744) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (208) with d12x0|d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (67) with d13x0|d13x0
               ·rcases step53 k (441) with d14x0|d14x0
                ·rcases splitGap53 h.q.hp (by decide) (206) with d15x0|d15x0
                 ·rcases step53 a (128) with d16x0|d16x0
                  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (63) with d17x0|d17x0
                   ·rcases splitGap53 h.q.hp (by decide) (205) with d18x0|d18x0
                    ·rcases step53 k (440) with d19x0|d19x0
                     ·rcases step53 a (121) with d20x0|d20x0
                      ·rcases step53 w (736) with d21x0|d21x0
                       ·rcases splitGap53 h.q.hp (by decide) (203) with d22x0|d22x0
                        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (58) with d23x0|d23x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k17 3 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ay high.eq high.w5 d1x0 d2x0 d3x3 d5x0 d6x1 d7x0 d23x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k17 4 ζ h.q.hc h.bi h.pay.pole.1 ya high.eq high.w5 d1x0 d2x0 d3x3 d5x0 d6x1 d7x0 d22x0 d23x0
                        ·exact False.elim (FQ.f6 lp130ad728a3k5 2 h.q.hi d5x0 d6x1 d7x0 d19x0 d21x0 d22x0)
                       ·exact False.elim (FQ.f7 lp130ad728a3k6 7 h.q.he.2 high.eq high.w5 d1x0 d6x1 d7x0 d20x0 d21x0)
                      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (60) with d21x0|d21x0
                       ·exact False.elim (FQ.f2 lp130ad728a3k1 7 ay d20x0 d21x0)
                       ·rcases step53 e (0) with d22x0|d22x0
                        ·exact False.elim (FQ.f3 lp130ad728a3k2 1 h.q.hi d6x1 d7x0 d22x0)
                        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k15 9 ζ h.q.hc h.bi h.pay.pole.1 high.eq high.w5 d1x0 d2x0 d3x3 d5x0 d6x1 d7x0 d19x0 d22x0
                     ·rcases step53 e (0) with d20x0|d20x0
                      ·exact False.elim (FQ.f3 lp130ad728a3k2 1 h.q.hi d6x1 d7x0 d20x0)
                      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k15 10 ζ h.q.hc h.bi h.pay.pole.1 high.eq high.w5 d1x0 d2x0 d3x3 d6x1 d7x0 d18x0 d19x0 d20x0
                    ·exact False.elim (FQ.f9 lp130ad728a3k9 4 h.q.hi ay high.eq d1x0 d5x0 d6x1 d7x0 d14x0 d17x0 d18x0)
                   ·rcases step53 r (412) with d18x0|d18x0
                    ·exact False.elim (FQ.f8 lp130ad728a3k8 2 h.q.he.2 ya hg high.eq high.w5 d6x1 d7x0 d17x0 d18x0)
                    ·exact False.elim (FQ.f5 lp130ad728a3k4 1 high.eq d1x0 d5x0 d14x0 d16x0 d18x0)
                  ·rcases step53 k (440) with d17x0|d17x0
                   ·exact False.elim (FQ.f8 lp130ad728a3k8 3 h.q.he.2 high.eq high.w5 d1x0 d5x0 d6x1 d7x0 d16x0 d17x0)
                   ·rcases step53 b (0) with d18x0|d18x0
                    ·rcases step53 i (0) with d19x0|d19x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k15 11 ζ h.q.hc h.pay.pole.1 hg high.eq high.w5 d2x0 d3x3 d7x0 d15x0 d16x0 d17x0 d18x0 d19x0
                     ·exact False.elim (FQ.f3 lp130ad728a3k2 0 h.q.he.2 d6x1 d7x0 d19x0)
                    ·exact False.elim (FQ.f4 lp130ad728a3k3 0 h.q.he.2 h.bi d6x1 d7x0 d18x0)
                 ·rcases step53 p (708) with d16x0|d16x0
                  ·rcases step53 b (0) with d17x0|d17x0
                   ·rcases step53 i (0) with d18x0|d18x0
                    ·exact False.elim (FQ.f9 lp130ad728a3k9 5 high.eq high.w5 d1x0 d3x3 d5x0 d6x1 d7x0 d14x0 d16x0 d18x0)
                    ·exact False.elim (FQ.f3 lp130ad728a3k2 0 h.q.he.2 d6x1 d7x0 d18x0)
                   ·exact False.elim (FQ.f4 lp130ad728a3k3 0 h.q.he.2 h.bi d6x1 d7x0 d17x0)
                  ·rcases step53 b (0) with d17x0|d17x0
                   ·rcases step53 i (0) with d18x0|d18x0
                    ·exact False.elim (FQ.f7 lp130ad728a3k6 8 high.w5 d1x0 d5x0 d6x1 d7x0 d14x0 d15x0 d18x0)
                    ·exact False.elim (FQ.f3 lp130ad728a3k2 0 h.q.he.2 d6x1 d7x0 d18x0)
                   ·exact False.elim (FQ.f4 lp130ad728a3k3 0 h.q.he.2 h.bi d6x1 d7x0 d17x0)
                ·rcases step53 e (0) with d15x0|d15x0
                 ·exact False.elim (FQ.f3 lp130ad728a3k2 1 h.q.hi d6x1 d7x0 d15x0)
                 ·rcases splitGap53 h.q.hp (by decide) (207) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k15 12 ζ h.q.hc h.bi h.pay.pole.1 high.eq high.w5 d1x0 d2x0 d3x3 d6x1 d7x0 d14x0 d15x0 d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k17 5 ζ h.q.hc h.bi h.pay.pole.1 ay high.eq d1x0 d2x0 d3x3 d5x0 d6x1 d7x0 d13x0 d15x0 d16x0
               ·rcases step53 k (441) with d14x0|d14x0
                ·exact False.elim (FQ.f9 lp130ad728a3k9 6 h.q.he.2 ya high.eq high.w5 d1x0 d5x0 d6x1 d7x0 d13x0 d14x0)
                ·rcases step53 r (416) with d15x0|d15x0
                 ·exact False.elim (FQ.f8 lp130ad728a3k8 4 h.q.he.2 ya hg high.eq high.w5 d6x1 d7x0 d13x0 d15x0)
                 ·rcases step53 b (0) with d16x0|d16x0
                  ·rcases step53 i (0) with d17x0|d17x0
                   ·rcases step53 p (696) with d18x0|d18x0
                    ·exact False.elim (FQ.f9 lp130ad728a3k9 7 h.q.he.2 high.eq high.w5 d1x0 d3x3 d7x0 d12x0 d14x0 d17x0 d18x0)
                    ·rcases step53 w (743) with d19x0|d19x0
                     ·rcases step53 p (699) with d20x0|d20x0
                      ·exact False.elim (FQ.f9 lp130ad728a3k9 8 h.q.he.2 hg high.eq d3x3 d5x0 d7x0 d14x0 d17x0 d19x0 d20x0)
                      ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 14 ζ h.q.hc h.q.hi h.pay.pole.1 hg d2x0 d7x0 d12x0 d14x0 d15x0 d16x0 d19x0 d20x0
                     ·exact False.elim (FQ.f5 lp130ad728a3k4 2 h.q.he.2 high.w5 d1x0 d12x0 d17x0 d19x0)
                   ·exact False.elim (FQ.f3 lp130ad728a3k2 0 h.q.he.2 d6x1 d7x0 d17x0)
                  ·exact False.elim (FQ.f4 lp130ad728a3k3 0 h.q.he.2 h.bi d6x1 d7x0 d16x0)
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact False.elim (FQ.f3 lp130ad728a3k2 1 h.q.hi d6x1 d7x0 d13x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k15 13 ζ h.q.hc h.bi h.pay.pole.1 hg high.eq d2x0 d3x3 d5x0 d6x1 d7x0 d11x0 d12x0 d13x0
             ·exact False.elim (FQ.f8 lp130ad728a3k8 5 h.q.he.2 ay high.eq high.w5 d1x0 d6x1 d7x0 d10x0 d11x0)
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact False.elim (FQ.f3 lp130ad728a3k2 1 h.q.hi d6x1 d7x0 d11x0)
             ·rcases step53 b (0) with d12x0|d12x0
              ·rcases step53 k (442) with d13x0|d13x0
               ·rcases step53 i (0) with d14x0|d14x0
                ·exact False.elim (FQ.f8 lp130ad728a3k8 6 ya high.eq high.w5 d1x0 d5x0 d10x0 d11x0 d13x0 d14x0)
                ·exact False.elim (FQ.f3 lp130ad728a3k2 0 h.q.he.2 d6x1 d7x0 d14x0)
               ·rcases step53 p (680) with d14x0|d14x0
                ·rcases step53 i (0) with d15x0|d15x0
                 ·exact False.elim (FQ.f9 lp130ad728a3k9 9 h.q.he.2 high.eq high.w5 d1x0 d3x3 d7x0 d9x0 d13x0 d14x0 d15x0)
                 ·exact False.elim (FQ.f3 lp130ad728a3k2 0 h.q.he.2 d6x1 d7x0 d15x0)
                ·rcases step53 r (419) with d15x0|d15x0
                 ·rcases step53 i (0) with d16x0|d16x0
                  ·exact False.elim (FQ.f7 lp130ad728a3k6 9 ya hg high.eq high.w5 d10x0 d11x0 d15x0 d16x0)
                  ·exact False.elim (FQ.f3 lp130ad728a3k2 0 h.q.he.2 d6x1 d7x0 d16x0)
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k15 14 ζ h.q.hc h.q.hi h.pay.pole.1 high.eq d1x0 d2x0 d3x3 d5x0 d7x0 d9x0 d11x0 d12x0 d15x0
              ·exact False.elim (FQ.f4 lp130ad728a3k3 0 h.q.he.2 h.bi d6x1 d7x0 d12x0)
           ·rcases splitGap53 h.q.hp (by decide) (209) with d10x0|d10x0
            ·exact False.elim (FQ.f7 lp130ad728a3k6 10 h.q.he.2 hg high.eq high.w5 d6x1 d7x0 d9x0 d10x0)
            ·rcases step53 k (442) with d11x0|d11x0
             ·exact False.elim (FQ.f7 lp130ad728a3k6 6 h.q.he.2 high.w5 d1x0 d5x0 d6x1 d7x0 d10x0 d11x0)
             ·rcases step53 p (668) with d12x0|d12x0
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact False.elim (FQ.f3 lp130ad728a3k2 1 h.q.hi d6x1 d7x0 d13x0)
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (71) with d14x0|d14x0
                ·rcases step53 b (0) with d15x0|d15x0
                 ·rcases step53 i (0) with d16x0|d16x0
                  ·exact False.elim (FQ.f9 lp130ad728a3k9 10 h.pay.floor ay high.eq d1x0 d10x0 d11x0 d12x0 d13x0 d14x0 d16x0)
                  ·exact False.elim (FQ.f3 lp130ad728a3k2 0 h.q.he.2 d6x1 d7x0 d16x0)
                 ·exact False.elim (FQ.f4 lp130ad728a3k3 0 h.q.he.2 h.bi d6x1 d7x0 d15x0)
                ·rcases step53 b (0) with d15x0|d15x0
                 ·rcases step53 w (746) with d16x0|d16x0
                  ·exact False.elim (FQ.f10 lp130ad728a3k10 1 h.q.he.2 ya hg high.eq d3x3 d5x0 d6x1 d7x0 d12x0 d14x0 d16x0)
                  ·rcases step53 r (421) with d17x0|d17x0
                   ·exact False.elim (FQ.f6 lp130ad728a3k5 0 h.q.he.2 high.w5 d1x0 d6x1 d7x0 d16x0 d17x0)
                   ·rcases splitGap53 h.q.hp (by decide) (210) with d18x0|d18x0
                    ·exact False.elim (FQ.f2 lp130ad728a3k1 6 h.q.he.2 d17x0 d18x0)
                    ·rcases step53 a (147) with d19x0|d19x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k15 15 ζ h.q.hc h.pay.pole.1 h.pay.floor high.eq d1x0 d2x0 d7x0 d8x0 d11x0 d13x0 d15x0 d18x0 d19x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k16 0 ζ h.q.hc h.pay.pole.1 h.pay.floor high.eq high.w5 d1x0 d2x0 d5x0 d7x0 d8x0 d13x0 d15x0 d19x0
                 ·exact False.elim (FQ.f4 lp130ad728a3k3 0 h.q.he.2 h.bi d6x1 d7x0 d15x0)
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact False.elim (FQ.f3 lp130ad728a3k2 1 h.q.hi d6x1 d7x0 d13x0)
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (71) with d14x0|d14x0
                ·rcases step53 b (0) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k17 6 ζ h.q.hc h.pay.pole.1 h.pay.floor ay high.eq d1x0 d2x0 d7x0 d10x0 d11x0 d12x0 d13x0 d14x0 d15x0
                 ·exact False.elim (FQ.f4 lp130ad728a3k3 0 h.q.he.2 h.bi d6x1 d7x0 d15x0)
                ·rcases step53 b (0) with d15x0|d15x0
                 ·rcases step53 r (421) with d16x0|d16x0
                  ·exact False.elim (FQ.f8 lp130ad728a3k8 7 h.q.he.2 ya hg high.eq high.w5 d6x1 d7x0 d14x0 d16x0)
                  ·rcases splitGap53 h.q.hp (by decide) (210) with d17x0|d17x0
                   ·exact False.elim (FQ.f2 lp130ad728a3k1 6 h.q.he.2 d16x0 d17x0)
                   ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k12 15 ζ h.q.hc h.q.hi h.pay.pole.1 high.w5 d1x0 d2x0 d7x0 d11x0 d12x0 d13x0 d15x0 d17x0
                 ·exact False.elim (FQ.f4 lp130ad728a3k3 0 h.q.he.2 h.bi d6x1 d7x0 d15x0)
         ·exact False.elim (FQ.f1 lp130ad728a3k0 2 d3x1 d7x1)
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k16 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ie lm high.eq high.w5 d1x0 d2x0 d5x0 d6x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k16 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ie lm high.eq high.w5 d1x0 d2x0 d5x0 d6x3
    ·rcases splitGap53 h.q.hp (by decide) (171) with d3x0|d3x0
     ·rcases step53 k (341) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact False.elim (FQ.f9 lp130ad728a3k9 11 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d2x2 d3x0 d5x0)
       ·exact False.elim (FQ.f7 lp130ad728a3k6 4 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d5x0)
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact False.elim (FQ.f1 lp130ad728a3k0 0 d2x1 d5x0)
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact False.elim (FQ.f6 lp130ad728a3k5 3 h.q.he.2 hg high.eq d2x2 d3x0 d4x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k16 2 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor hg ie lm high.eq d2x0 d2x2 d3x0 d5x1 d6x0
     ·rcases step53 k (342) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 k (341) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (172) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact False.elim (FQ.f9 lp130ad728a3k9 12 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d2x2 d7x0 d8x0)
          ·exact False.elim (FQ.f7 lp130ad728a3k6 11 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d3x0 d6x0 d8x0)
         ·rcases step53 k (340) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (173) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact False.elim (FQ.f9 lp130ad728a3k9 13 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d2x2 d9x0 d10x0)
            ·exact False.elim (FQ.f7 lp130ad728a3k6 12 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d7x0 d8x0 d10x0)
           ·rcases step53 k (339) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (174) with d11x0|d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·exact False.elim (FQ.f9 lp130ad728a3k9 14 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d2x2 d11x0 d12x0)
              ·exact False.elim (FQ.f7 lp130ad728a3k6 13 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d9x0 d10x0 d12x0)
             ·rcases step53 k (338) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (175) with d13x0|d13x0
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·exact False.elim (FQ.f9 lp130ad728a3k9 15 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d2x2 d13x0 d14x0)
                ·exact False.elim (FQ.f7 lp130ad728a3k6 14 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d11x0 d12x0 d14x0)
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·rcases step53 r (411) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k16 3 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos um hg ie high.eq d2x1 d2x2 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k17 7 ζ h.q.hc h.q.he.1 h.bi h.so h.pay.pos uv ay ie high.eq d1x0 d2x0 d2x1 d5x0 d15x0
                ·exact False.elim (FQ.f7 lp130ad728a3k6 15 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d12x0 d13x0 d14x0)
              ·rcases h.fix with d13x0|⟨d13x0,d13x1,d13x2⟩
               ·exact False.elim (FQ.f1 lp130ad728a3k0 0 d2x1 d13x0)
               ·rcases h.cash67 with d14x0|⟨d14x0,d14x1⟩
                ·exact False.elim (FQ.f1 lp130ad728a3k0 0 d2x1 d14x0)
                ·rcases splitGap53 h.modT (by decide) (0) with d15x0|d15x0
                 ·rcases splitMultiple53 hb0 (by decide) (2) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k17 8 ζ h.q.hc h.q.he.1 h.q.hi h.bi ay high.eq d1x0 d2x0 d5x0 d12x0 d13x1 d14x1 d15x0 d16x0
                  ·exact False.elim (FQ.f7 lp130ad728a3k7 0 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d10x0 d11x0 d16x0)
                 ·rcases splitMultiple53 hb0 (by decide) (2) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k17 9 ζ h.q.hc h.q.he.1 h.bi h.pay.floor ay ie high.eq d1x0 d2x0 d5x0 d12x0 d13x1 d14x1 d16x0
                  ·exact False.elim (FQ.f7 lp130ad728a3k7 0 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d10x0 d11x0 d16x0)
            ·rcases h.fix with d11x0|⟨d11x0,d11x1,d11x2⟩
             ·exact False.elim (FQ.f1 lp130ad728a3k0 0 d2x1 d11x0)
             ·rcases h.cash67 with d12x0|⟨d12x0,d12x1⟩
              ·exact False.elim (FQ.f1 lp130ad728a3k0 0 d2x1 d12x0)
              ·rcases splitGap53 h.modT (by decide) (0) with d13x0|d13x0
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k17 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi ay high.eq d1x0 d2x0 d5x0 d10x0 d11x1 d12x1 d13x0 d14x0
                ·exact False.elim (FQ.f7 lp130ad728a3k7 1 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d8x0 d9x0 d14x0)
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k17 11 ζ h.q.hc h.q.he.1 h.bi h.pay.floor ay ie high.eq d1x0 d2x0 d5x0 d10x0 d11x1 d12x1 d14x0
                ·exact False.elim (FQ.f7 lp130ad728a3k7 1 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d8x0 d9x0 d14x0)
          ·rcases h.fix with d9x0|⟨d9x0,d9x1,d9x2⟩
           ·exact False.elim (FQ.f1 lp130ad728a3k0 0 d2x1 d9x0)
           ·rcases h.cash67 with d10x0|⟨d10x0,d10x1⟩
            ·exact False.elim (FQ.f1 lp130ad728a3k0 0 d2x1 d10x0)
            ·rcases splitGap53 h.modT (by decide) (0) with d11x0|d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k17 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi ay high.eq d1x0 d2x0 d5x0 d8x0 d9x1 d10x1 d11x0 d12x0
              ·exact False.elim (FQ.f7 lp130ad728a3k7 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d6x0 d7x0 d12x0)
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k17 13 ζ h.q.hc h.q.he.1 h.bi h.pay.floor ay ie high.eq d1x0 d2x0 d5x0 d8x0 d9x1 d10x1 d12x0
              ·exact False.elim (FQ.f7 lp130ad728a3k7 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d6x0 d7x0 d12x0)
        ·rcases h.fix with d7x0|⟨d7x0,d7x1,d7x2⟩
         ·exact False.elim (FQ.f1 lp130ad728a3k0 0 d2x1 d7x0)
         ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
          ·exact False.elim (FQ.f1 lp130ad728a3k0 0 d2x1 d8x0)
          ·rcases splitGap53 h.modT (by decide) (0) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k17 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi ay high.eq d1x0 d2x0 d5x0 d6x0 d7x1 d8x1 d9x0 d10x0
            ·exact False.elim (FQ.f7 lp130ad728a3k7 3 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d3x0 d4x0 d10x0)
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k17 15 ζ h.q.hc h.q.he.1 h.bi h.pay.floor ay ie high.eq d1x0 d2x0 d5x0 d6x0 d7x1 d8x1 d10x0
            ·exact False.elim (FQ.f7 lp130ad728a3k7 3 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d3x0 d4x0 d10x0)
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k18 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.so h.pay.pos um ya hg ie high.eq d2x1 d5x0 d6x0
        ·exact False.elim (FQ.f7 lp130ad728a3k7 3 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d3x0 d4x0 d6x0)
      ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
       ·exact False.elim (FQ.f1 lp130ad728a3k0 0 d2x1 d5x0)
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact False.elim (FQ.f1 lp130ad728a3k0 0 d2x1 d6x0)
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k16 4 ζ h.q.hc h.q.he.1 h.bi h.so h.pay.floor ie high.eq d1x0 d2x0 d4x0 d5x1 d6x1 d7x0
         ·rcases splitGap53 h.modT (by decide) (170) with d8x0|d8x0
          ·rcases step53 k (426) with d9x0|d9x0
           ·exact False.elim (FQ.f7 lp130ad728a3k7 4 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d3x0 d7x0 d9x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k16 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi high.eq high.w5 d1x0 d2x0 d5x1 d6x1 d7x0 d8x0 d9x0
          ·rcases step53 p (644) with d9x0|d9x0
           ·rcases step53 a (5) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k16 6 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor ie high.eq d1x0 d2x0 d3x0 d6x1 d7x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·exact False.elim (FQ.f2 lp130ad728a3k1 4 ay d10x0 d11x0)
             ·rcases step53 r (344) with d12x0|d12x0
              ·exact False.elim (FQ.f7 lp130ad728a3k6 3 h.q.hv.1 hg ie high.eq high.w5 d3x0 d10x0 d12x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k16 7 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor um ie high.eq high.w5 d1x0 d7x0 d8x0 d9x0 d12x0
           ·rcases step53 k (426) with d10x0|d10x0
            ·exact False.elim (FQ.f7 lp130ad728a3k7 4 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d3x0 d7x0 d10x0)
            ·rcases step53 p (646) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp130ad728a3k18 1 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor ay ie high.eq d1x0 d2x0 d3x0 d6x1 d7x0 d11x0 d12x0
              ·rcases step53 r (344) with d13x0|d13x0
               ·exact False.elim (FQ.f8 lp130ad728a3k8 0 h.q.hv.1 ya hg ie high.eq high.w5 d3x0 d12x0 d13x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k13 0 ζ h.q.hc h.q.he.1 h.bi um ie high.w5 d1x0 d5x1 d8x0 d9x0 d10x0 d13x0
             ·rcases step53 w (685) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k13 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi um hg d3x0 d5x1 d8x0 d10x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp130ad728a3k13 2 ζ h.q.hc h.q.he.1 h.bi um ie high.w5 d1x0 d5x1 d8x0 d10x0 d11x0 d12x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k16 8 ζ h.q.he.1 h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 av ie lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k16 9 ζ h.q.he.1 h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 av ie lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp130ad728a3k16 10 ζ h.q.he.1 h.q.hv.1 h.bi h.so h.pay.pos ut av cm ie lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE6463x524tr3

section ProofsLocalPay71PriceProofE6463x443p0r11
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp8bcc288117r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp8bcc288117r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp8bcc288117r2:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 0)
private noncomputable def lp8bcc288117r3:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp8bcc288117r4:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp8bcc288117r5:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp8bcc288117r6:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp8bcc288117r7:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 1)
private noncomputable def lp8bcc288117r8:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def lp8bcc288117r9:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp8bcc288117r10:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 1)
private noncomputable def lp8bcc288117r11:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 170))
private noncomputable def lp8bcc288117r12:FQ.R:=.le (.add (.k 342) (.k 1)) (.v 0)
private noncomputable def lp8bcc288117r13:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 171))
private noncomputable def lp8bcc288117r14:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp8bcc288117r15:FQ.R:=.le (.v 1) (.k 347)
private noncomputable def lp8bcc288117r16:FQ.R:=.le (.mul (2) (.add (.k 173) (.k 1))) (.sub (.v 1) (.v 0))
private noncomputable def lp8bcc288117r17:FQ.R:=.le (.v 1) (.k 349)
private noncomputable def lp8bcc288117r18:FQ.R:=.le (.mul (2) (.add (.k 174) (.k 1))) (.sub (.v 1) (.v 0))
private noncomputable def lp8bcc288117r19:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 1)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp8bcc288117r20:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp8bcc288117r21:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp8bcc288117r22:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp8bcc288117r23:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp8bcc288117r24:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp8bcc288117r25:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp8bcc288117r26:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp8bcc288117r27:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 3))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp8bcc288117r28:FQ.R:=.eq (.v 2) (.k 512)
private noncomputable def lp8bcc288117r29:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lp8bcc288117r30:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 208))
private noncomputable def lp8bcc288117r31:FQ.R:=.le (.add (.k 743) (.k 1)) (.v 1)
private noncomputable def lp8bcc288117r32:FQ.R:=.le (.add (.k 746) (.k 1)) (.v 1)
private noncomputable def lp8bcc288117r33:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 210))
private noncomputable def lp8bcc288117r34:FQ.R:=.le (.k 512) (.v 0)
private noncomputable def lp8bcc288117r35:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def lp8bcc288117r36:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def lp8bcc288117r37:FQ.R:=.le (.add (.k 343) (.k 1)) (.v 4)
private noncomputable def lp8bcc288117r38:FQ.R:=.le (.v 3) (.k 347)
private noncomputable def lp8bcc288117r39:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (512) (.k 2))
private noncomputable def lp8bcc288117r40:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp8bcc288117r41:FQ.R:=.le (.k 512) (.v 2)
private noncomputable def lp8bcc288117r42:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lp8bcc288117r43:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lp8bcc288117r44:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp8bcc288117r45:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 170))
private noncomputable def lp8bcc288117r46:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def lp8bcc288117r47:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp8bcc288117r48:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp8bcc288117r49:FQ.R:=.le (.add (.k 140) (.k 1)) (.v 3)
private noncomputable def lp8bcc288117r50:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 209))
private noncomputable def lp8bcc288117r51:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp8bcc288117r52:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp8bcc288117r53:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp8bcc288117r54:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp8bcc288117r55:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def lp8bcc288117r56:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 1)))
private noncomputable def lp8bcc288117r57:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 3)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def lp8bcc288117r58:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def lp8bcc288117r59:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp8bcc288117r60:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def lp8bcc288117r61:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 3))
private noncomputable def lp8bcc288117r62:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp8bcc288117r63:FQ.R:=.le (.v 4) (.k 342)
private noncomputable def lp8bcc288117r64:FQ.R:=.le (.add (.k 342) (.k 1)) (.v 5)
private noncomputable def lp8bcc288117r65:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 172))
private noncomputable def lp8bcc288117r66:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 3)) (.v 1))) (.mul (512) (.k 2))
private noncomputable def lp8bcc288117r67:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp8bcc288117r68:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 5)
private noncomputable def lp8bcc288117r69:FQ.R:=.le (.add (.k 688) (.k 1)) (.v 4)
private noncomputable def lp8bcc288117r70:FQ.R:=.le (.v 3) (.k 344)
private noncomputable def lp8bcc288117r71:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp8bcc288117r72:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lp8bcc288117r73:FQ.R:=.eq (.v 4) (.k 512)
private noncomputable def lp8bcc288117r74:FQ.R:=.le (.add (.k 688) (.k 1)) (.v 3)
private noncomputable def lp8bcc288117r75:FQ.R:=.le (.sub (.v 5) (.v 2)) (.mul (2) (.k 174))
private noncomputable def lp8bcc288117r76:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp8bcc288117r77:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 4))
private noncomputable def lp8bcc288117r78:FQ.R:=.eq (.v 3) (.k 512)
private noncomputable def lp8bcc288117r79:FQ.R:=.le (.add (.k 688) (.k 1)) (.v 2)
private noncomputable def lp8bcc288117r80:FQ.R:=.le (.add (.k 344) (.k 1)) (.v 5)
private noncomputable def lp8bcc288117r81:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 7))
private noncomputable def lp8bcc288117r82:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (512) (.k 2))
private noncomputable def lp8bcc288117r83:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def lp8bcc288117r84:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 0)) (.v 4))
private noncomputable def lp8bcc288117r85:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp8bcc288117r86:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp8bcc288117r87:FQ.R:=.le (.mul (2) (.add (.k 69) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp8bcc288117r88:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 5)
private noncomputable def lp8bcc288117r89:FQ.R:=.le (.v 4) (.k 419)
private noncomputable def lp8bcc288117r90:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 2))) (.mul (2) (.v 3))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp8bcc288117r91:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lp8bcc288117r92:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 2)) (.v 0)))
private noncomputable def lp8bcc288117r93:FQ.R:=.eq (.v 1) (.k 512)
private noncomputable def lp8bcc288117r94:FQ.R:=.le (.mul (2) (.add (.k 209) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def lp8bcc288117r95:FQ.R:=.le (.v 6) (.k 442)
private noncomputable def lp8bcc288117r96:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 2)) (.v 5)) (.v 4))
private noncomputable def lp8bcc288117r97:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def lp8bcc288117r98:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 170))
private noncomputable def lp8bcc288117r99:FQ.R:=.le (.mul (2) (.add (.k 172) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lp8bcc288117r100:FQ.R:=.le (.v 6) (.k 343)
private noncomputable def lp8bcc288117r101:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 3)))
private noncomputable def lp8bcc288117r102:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp8bcc288117r103:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp8bcc288117r104:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp8bcc288117r105:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def lp8bcc288117r106:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp8bcc288117r107:FQ.R:=.le (.v 7) (.k 341)
private noncomputable def lp8bcc288117r108:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (512) (.k 2))
private noncomputable def lp8bcc288117r109:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lp8bcc288117r110:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 5))
private noncomputable def lp8bcc288117r111:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 7)) (.mul (2) (.v 0)))
private noncomputable def lp8bcc288117r112:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 3)) (.k 1)) (.v 6)) (.v 1)) (.sub (.add (.mul (3) (.v 6)) (.v 7)) (.mul (2) (.v 0)))
private noncomputable def lp8bcc288117r113:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp8bcc288117r114:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def lp8bcc288117r115:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 0))
private noncomputable def lp8bcc288117r116:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp8bcc288117r117:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 7)) (.mul (2) (.v 6)))
private noncomputable def lp8bcc288117r118:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 69))
private noncomputable def lp8bcc288117r119:FQ.R:=.le (.add (.k 744) (.k 1)) (.v 2)
private noncomputable def lp8bcc288117r120:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 4)) (.v 2)))
private noncomputable def lp8bcc288117r121:FQ.R:=.le (.v 7) (.k 442)
private noncomputable def lp8bcc288117r122:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lp8bcc288117r123:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lp8bcc288117r124:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lp8bcc288117r125:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 7)) (.k 1)) (.v 4)) (.v 1)) (.k 0)
private noncomputable def lp8bcc288117r126:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 7))
private noncomputable def lp8bcc288117r127:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 3))) (.k 2))
private noncomputable def lp8bcc288117r128:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 7) (.v 4))
private noncomputable def lp8bcc288117r129:FQ.R:=.le (.add (.k 684) (.k 1)) (.v 5)
private noncomputable def lp8bcc288117r130:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lp8bcc288117r131:FQ.R:=.eq (.v 6) (.k 512)
private noncomputable def lp8bcc288117r132:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp8bcc288117r133:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lp8bcc288117r134:FQ.R:=.le (.mul (5) (.v 6)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 3))) (.mul (2) (.v 0))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp8bcc288117r135:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 171))
private noncomputable def lp8bcc288117r136:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 3)) (.v 6)))
private noncomputable def lp8bcc288117r137:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp8bcc288117r138:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lp8bcc288117r139:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 2)) (.mul (2) (.v 1)))
private noncomputable def lp8bcc288117r140:FQ.R:=.le (.v 7) (.k 2)
private noncomputable def lp8bcc288117r141:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (512) (.k 2))
private noncomputable def lp8bcc288117r142:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lp8bcc288117r143:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lp8bcc288117r144:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp8bcc288117r145:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 8)) (.mul (2) (.v 2)))
private noncomputable def lp8bcc288117r146:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lp8bcc288117r147:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 0) (.v 7)) (.v 1)))
private noncomputable def lp8bcc288117r148:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.v 3)) (.v 4))) (.mul (15) (.v 4))) (.mul (42) (.v 2))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 4)) (.v 8)) (.mul (2) (.v 2))))) (.mul (2) (.v 5))
private noncomputable def lp8bcc288117r149:FQ.R:=.le (.v 5) (.k 663)
private noncomputable def lp8bcc288117r150:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 8) (.v 4)) (.v 2)))
private noncomputable def lp8bcc288117r151:FQ.R:=.le (.mul (2) (.add (.k 67) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp8bcc288117r152:FQ.R:=.le (.v 8) (.k 441)
private noncomputable def lp8bcc288117r153:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lp8bcc288117r154:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp8bcc288117r155:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5))))) (.mul (2) (.v 8))
private noncomputable def lp8bcc288117r156:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 208))
private noncomputable def lp8bcc288117r157:FQ.R:=.le (.add (.k 441) (.k 1)) (.v 7)
private noncomputable def lp8bcc288117r158:FQ.R:=.le (.v 8) (.k 696)
private noncomputable def lp8bcc288117r159:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 4)) (.v 2)))
private noncomputable def lp8bcc288117r160:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 2))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 7))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 7))))) (.mul (2) (.v 8))
private noncomputable def lp8bcc288117r161:FQ.R:=.le (.add (.k 441) (.k 1)) (.v 6)
private noncomputable def lp8bcc288117r162:FQ.R:=.le (.v 2) (.k 743)
private noncomputable def lp8bcc288117r163:FQ.R:=.le (.v 8) (.k 699)
private noncomputable def lp8bcc288117r164:FQ.R:=.le (.v 3) (.k 140)
private noncomputable def lp8bcc288117r165:FQ.R:=.le (.add (.k 442) (.k 1)) (.v 7)
private noncomputable def lp8bcc288117r166:FQ.R:=.le (.v 8) (.k 680)
private noncomputable def lp8bcc288117r167:FQ.R:=.le (.mul (2) (.add (.k 209) (.k 1))) (.sub (.v 7) (.v 4))
private noncomputable def lp8bcc288117r168:FQ.R:=.le (.add (.k 442) (.k 1)) (.v 0)
private noncomputable def lp8bcc288117r169:FQ.R:=.le (.v 5) (.k 668)
private noncomputable def lp8bcc288117r170:FQ.R:=.le (.v 1) (.k 746)
private noncomputable def lp8bcc288117r171:FQ.R:=.le (.mul (2) (.add (.k 210) (.k 1))) (.sub (.v 7) (.v 4))
private noncomputable def lp8bcc288117r172:FQ.R:=.le (.v 3) (.k 146)
private noncomputable def lp8bcc288117r173:FQ.R:=.le (.k 512) (.v 5)
private noncomputable def lp8bcc288117r174:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def lp8bcc288117r175:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def lp8bcc288117r176:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 4)) (.k 1)) (.v 6)) (.v 7)) (.k 0)
private noncomputable def lp8bcc288117r177:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def lp8bcc288117r178:FQ.R:=.le (.v 3) (.k 341)
private noncomputable def lp8bcc288117r179:FQ.R:=.le (.v 4) (.k 684)
private noncomputable def lp8bcc288117r180:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 6)
private noncomputable def lp8bcc288117r181:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def lp8bcc288117r182:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 6)) (.v 2)) (.k 0)
private noncomputable def lp8bcc288117r183:FQ.R:=.le (.v 4) (.k 341)
private noncomputable def lp8bcc288117r184:FQ.R:=.eq (.v 7) (.mul (2) (.k 512))
private noncomputable def lp8bcc288117r185:FQ.R:=.eq (.v 7) (.mul (3) (.k 512))
private noncomputable def lp8bcc288117r186:FQ.R:=.le (.mul (4) (.k 512)) (.v 7)
private noncomputable def lp8bcc288117r187:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp8bcc288117r188:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (512) (.k 2))
private noncomputable def lp8bcc288117r189:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 7)) (.mul (2) (.v 8)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 6))
private noncomputable def lp8bcc288117r190:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 8)) (.mul (4) (.v 7))) (.mul (2) (.v 6))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lp8bcc288117r191:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp8bcc288117r192:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp8bcc288117r193:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp8bcc288117r194:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 171))
private noncomputable def lp8bcc288117r195:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def lp8bcc288117r196:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 7)))) (.add (.mul (3) (.sub (.v 8) (.v 1))) (.v 5))
private noncomputable def lp8bcc288117r197:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 7)) (.mul (4) (.v 6))) (.mul (2) (.v 5))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lp8bcc288117r198:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def lp8bcc288117r199:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 6)) (.v 4)))
private noncomputable def lp8bcc288117r200:FQ.R:=.le (.v 3) (.k 342)
private noncomputable def lp8bcc288117r201:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp8bcc288117r202:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 6))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lp8bcc288117r203:FQ.R:=.le (.k 1) (.v 7)
private noncomputable def lp8bcc288117r204:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 3))) (.v 5)) (.v 2))) (.mul (4) (.v 9))) (.mul (10) (.v 7))) (.mul (48) (.v 1))) (.k 28)) (.v 10)
private noncomputable def lp8bcc288117r205:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 7))) (.mul (4) (.k 0))
private noncomputable def lp8bcc288117r206:FQ.R:=.le (.v 10) (.k 1)
private noncomputable def lp8bcc288117r207:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 8) (.v 6)) (.v 3)))
private noncomputable def lp8bcc288117r208:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (20000003000) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-19999997000) (.v 2))) (.mul (4598155032) (.v 3))) (.mul (10551917396) (.sub (.v 4) (.v 5)))) (.mul (-15150072028) (.v 6))) (.mul (-9341250206) (.sub (.v 7) (.v 5)))) (.mul (444348993) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (20000000000) (.v 11))) (.mul (632476585) (.v 12))) (.mul (200) (.v 10))) (.k 0)
private noncomputable def lp8bcc288117r209:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp8bcc288117r210:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp8bcc288117r211:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp8bcc288117r212:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp8bcc288117r213:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def lp8bcc288117r214:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def lp8bcc288117r215:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp8bcc288117r216:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp8bcc288117r217:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def lp8bcc288117r218:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp8bcc288117r219:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp8bcc288117r220:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lp8bcc288117r221:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp8bcc288117r222:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp8bcc288117r223:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def lp8bcc288117r224:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp8bcc288117r225:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lp8bcc288117r226:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp8bcc288117r227:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp8bcc288117r228:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lp8bcc288117r229:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp8bcc288117r230:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def lp8bcc288117r231:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp8bcc288117r232:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp8bcc288117r233:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp8bcc288117r234:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp8bcc288117r235:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp8bcc288117r236:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp8bcc288117r237:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp8bcc288117r238:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def lp8bcc288117r239:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp8bcc288117r240:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 0))
private noncomputable def lp8bcc288117r241:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp8bcc288117r242:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp8bcc288117r243:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp8bcc288117r244:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 8))
private noncomputable def lp8bcc288117r245:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp8bcc288117r246:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def lp8bcc288117r247:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 8)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 12))
private noncomputable def lp8bcc288117r248:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 8)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 12))
private noncomputable def lp8bcc288117r249:FQ.R:=.le (.v 8) (.k 2)
private noncomputable def lp8bcc288117r250:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 8)
private noncomputable def lp8bcc288117r251:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def lp8bcc288117r252:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp8bcc288117r253:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 12) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp8bcc288117r254:FQ.R:=.le (.k 512) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp8bcc288117r255:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp8bcc288117r256:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lp8bcc288117r257:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (20000003000) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-19999997000) (.v 2))) (.mul (4598155032) (.v 3))) (.mul (10551917396) (.sub (.v 4) (.v 5)))) (.mul (-15150072028) (.v 6))) (.mul (-9341250206) (.sub (.v 7) (.v 5)))) (.mul (444348993) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (20000000000) (.v 11))) (.mul (20000000120) (.v 6))) (.mul (632476585) (.v 12))) (.mul (200) (.v 10))) (.mul (200) (.v 13))) (.k 0)
private noncomputable def lp8bcc288117r258:FQ.R:=.le (.k 512) (.v 13)
private noncomputable def lp8bcc288117r259:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp8bcc288117r260:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp8bcc288117r261:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (512) (.k 0))
private noncomputable def lp8bcc288117r262:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp8bcc288117r263:FQ.R:=.le (.mul (512) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp8bcc288117r264:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 12)
private noncomputable def lp8bcc288117r265:FQ.R:=.le (.v 10) (.k 2)
private noncomputable def lp8bcc288117r266:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp8bcc288117r267:FQ.R:=.le (.sub (.v 13) (.k 512)) (.v 11)
private noncomputable def lp8bcc288117r268:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 4))
private noncomputable def lp8bcc288117r269:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp8bcc288117r270:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp8bcc288117r271:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def lp8bcc288117r272:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (512) (.k 2))
private noncomputable def lp8bcc288117r273:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 204))
private noncomputable def lp8bcc288117r274:FQ.R:=.le (.mul (2) (.add (.k 204) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp8bcc288117r275:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 13)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp8bcc288117r276:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp8bcc288117r277:FQ.R:=.eq (.v 13) (.k 512)
private noncomputable def lp8bcc288117r278:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def lp8bcc288117r279:FQ.R:=.eq (.v 13) (.mul (2) (.k 512))
private noncomputable def lp8bcc288117r280:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def lp8bcc288117r281:FQ.R:=.eq (.v 13) (.mul (3) (.k 512))
private noncomputable def lp8bcc288117r282:FQ.R:=.le (.mul (2) (.v 13)) (.mul (3) (.v 11))
private noncomputable def lp8bcc288117r283:FQ.R:=.le (.mul (4) (.k 512)) (.v 11)
private noncomputable def lp8bcc288117r284:FQ.R:=.le (.v 3) (.k 307)
private noncomputable def lp8bcc288117r285:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 8)
private noncomputable def lp8bcc288117r286:FQ.R:=.le (.add (.k 307) (.k 1)) (.v 3)
private noncomputable def lp8bcc288117r287:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def lp8bcc288117r288:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def lp8bcc288117r289:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp8bcc288117r290:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp8bcc288117r291:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp8bcc288117r292:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def lp8bcc288117r293:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp8bcc288117r294:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp8bcc288117r295:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp8bcc288117r296:FQ.R:=.le (.v 3) (.k 441)
private noncomputable def lp8bcc288117r297:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 67))
private noncomputable def lp8bcc288117r298:FQ.R:=.le (.add (.k 441) (.k 1)) (.v 3)
private noncomputable def lp8bcc288117r299:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 208))
private noncomputable def lp8bcc288117r300:FQ.R:=.le (.mul (2) (.add (.k 67) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp8bcc288117r301:FQ.R:=.le (.v 7) (.k 743)
private noncomputable def lp8bcc288117r302:FQ.R:=.le (.add (.k 699) (.k 1)) (.v 12)
private noncomputable def lp8bcc288117r303:FQ.R:=.le (.v 7) (.k 744)
private noncomputable def lp8bcc288117r304:FQ.R:=.le (.mul (2) (.add (.k 208) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp8bcc288117r305:FQ.R:=.le (.v 8) (.k 140)
private noncomputable def lp8bcc288117r306:FQ.R:=.le (.mul (2) (.add (.k 69) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp8bcc288117r307:FQ.R:=.le (.add (.k 419) (.k 1)) (.v 4)
private noncomputable def lp8bcc288117r308:FQ.R:=.le (.add (.k 442) (.k 1)) (.v 3)
private noncomputable def lp8bcc288117r309:FQ.R:=.le (.add (.k 146) (.k 1)) (.v 8)
private noncomputable def lp8bcc288117r310:FQ.R:=.le (.mul (2) (.add (.k 209) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp8bcc288117r311:FQ.R:=.le (.v 7) (.k 746)
private noncomputable def lp8bcc288117r312:FQ.R:=.le (.add (.k 668) (.k 1)) (.v 12)
private noncomputable def lp8bcc288117r313:FQ.R:=.le (.add (.k 746) (.k 1)) (.v 7)
private noncomputable def lp8bcc288117r314:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def lp8bcc288117r315:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 12)
private noncomputable def lp8bcc288117r316:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 171))
private noncomputable def lp8bcc288117r317:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 1))
private noncomputable def lp8bcc288117r318:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 3)
private noncomputable def lp8bcc288117r319:FQ.R:=.le (.mul (2) (.add (.k 171) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp8bcc288117r320:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp8bcc288117r321:FQ.R:=.le (.add (.k 342) (.k 1)) (.v 3)
private noncomputable def lp8bcc288117r322:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 3))
private noncomputable def lp8bcc288117r323:FQ.R:=.le (.mul (2) (.add (.k 172) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp8bcc288117r324:FQ.R:=.le (.add (.k 343) (.k 1)) (.v 3)
private noncomputable def lp8bcc288117r325:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 5))
private noncomputable def lp8bcc288117r326:FQ.R:=.le (.add (.k 347) (.k 1)) (.v 4)
private noncomputable def lp8bcc288117r327:FQ.R:=.le (.v 7) (.k 688)
private noncomputable def lp8bcc288117r328:FQ.R:=.le (.mul (2) (.add (.k 5) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp8bcc288117r329:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 7))
private noncomputable def lp8bcc288117r330:FQ.R:=.le (.add (.k 349) (.k 1)) (.v 4)
private noncomputable def lp8bcc288117r331:FQ.R:=.le (.add (.k 344) (.k 1)) (.v 3)
private noncomputable def lp8bcc288117r332:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp8bcc288117r333:FQ.R:=.le (.v 12) (.k 1)
private noncomputable def lp8bcc288117r334:FQ.R:=.le (.add (.k 342) (.k 1)) (.v 4)
@[reducible] private noncomputable def lp8bcc288117c0:List FQ.C:=[⟨[lp8bcc288117r0,lp8bcc288117r1],[1,1]⟩,⟨[lp8bcc288117r1,lp8bcc288117r0],[1,1]⟩,⟨[lp8bcc288117r2,lp8bcc288117r3],[1,1]⟩]
private theorem lp8bcc288117k0:FQ.allOk 1 lp8bcc288117c0=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c1:List FQ.C:=[⟨[lp8bcc288117r4,lp8bcc288117r5,lp8bcc288117r6],[1,1,1]⟩,⟨[lp8bcc288117r3,lp8bcc288117r7,lp8bcc288117r8],[2,1,1]⟩,⟨[lp8bcc288117r1,lp8bcc288117r9,lp8bcc288117r8],[2,1,1]⟩,⟨[lp8bcc288117r3,lp8bcc288117r10,lp8bcc288117r11],[1,1,1]⟩,⟨[lp8bcc288117r12,lp8bcc288117r5,lp8bcc288117r13],[1,1,1]⟩,⟨[lp8bcc288117r14,lp8bcc288117r15,lp8bcc288117r16],[1,1,1]⟩,⟨[lp8bcc288117r14,lp8bcc288117r17,lp8bcc288117r18],[1,1,1]⟩]
private theorem lp8bcc288117k1:FQ.allOk 2 lp8bcc288117c1=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c2:List FQ.C:=[⟨[lp8bcc288117r14,lp8bcc288117r19,lp8bcc288117r20,lp8bcc288117r5],[2,1,1,3]⟩,⟨[lp8bcc288117r3,lp8bcc288117r21,lp8bcc288117r5,lp8bcc288117r22],[3,1,1,2]⟩]
private theorem lp8bcc288117k2:FQ.allOk 3 lp8bcc288117c2=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c3:List FQ.C:=[⟨[lp8bcc288117r3,lp8bcc288117r23,lp8bcc288117r24,lp8bcc288117r25,lp8bcc288117r26],[3,2,1,1,2]⟩]
private theorem lp8bcc288117k3:FQ.allOk 4 lp8bcc288117c3=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c4:List FQ.C:=[⟨[lp8bcc288117r3,lp8bcc288117r27,lp8bcc288117r28,lp8bcc288117r29,lp8bcc288117r30,lp8bcc288117r31],[2,1,4,5,4,5]⟩,⟨[lp8bcc288117r3,lp8bcc288117r27,lp8bcc288117r28,lp8bcc288117r29,lp8bcc288117r32,lp8bcc288117r33],[2,1,4,5,5,4]⟩,⟨[lp8bcc288117r34,lp8bcc288117r35,lp8bcc288117r36,lp8bcc288117r37,lp8bcc288117r38,lp8bcc288117r39],[4,-2,2,2,4,1]⟩]
private theorem lp8bcc288117k4:FQ.allOk 5 lp8bcc288117c4=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c5:List FQ.C:=[⟨[lp8bcc288117r3,lp8bcc288117r40,lp8bcc288117r41,lp8bcc288117r42,lp8bcc288117r43,lp8bcc288117r44,lp8bcc288117r45],[19,6,8,2,3,3,12]⟩,⟨[lp8bcc288117r3,lp8bcc288117r46,lp8bcc288117r47,lp8bcc288117r48,lp8bcc288117r44,lp8bcc288117r49,lp8bcc288117r50],[7,6,-5,1,5,5,9]⟩,⟨[lp8bcc288117r3,lp8bcc288117r40,lp8bcc288117r51,lp8bcc288117r52,lp8bcc288117r53,lp8bcc288117r54],[2,1,1,1,-3,1]⟩,⟨[lp8bcc288117r55,lp8bcc288117r56,lp8bcc288117r57,lp8bcc288117r58,lp8bcc288117r54],[1,1,1,-5,1]⟩,⟨[lp8bcc288117r14,lp8bcc288117r59,lp8bcc288117r41,lp8bcc288117r60,lp8bcc288117r61,lp8bcc288117r62,lp8bcc288117r63],[3,2,4,1,1,3,6]⟩,⟨[lp8bcc288117r34,lp8bcc288117r35,lp8bcc288117r36,lp8bcc288117r29,lp8bcc288117r64,lp8bcc288117r65,lp8bcc288117r66],[4,-2,2,4,2,4,1]⟩,⟨[lp8bcc288117r14,lp8bcc288117r40,lp8bcc288117r67,lp8bcc288117r68,lp8bcc288117r44,lp8bcc288117r69,lp8bcc288117r70],[7,1,1,3,3,1,2]⟩,⟨[lp8bcc288117r14,lp8bcc288117r71,lp8bcc288117r72,lp8bcc288117r20,lp8bcc288117r73,lp8bcc288117r74,lp8bcc288117r75],[5,5,1,7,4,5,4]⟩,⟨[lp8bcc288117r76,lp8bcc288117r77,lp8bcc288117r78,lp8bcc288117r79,lp8bcc288117r80,lp8bcc288117r81,lp8bcc288117r82],[2,2,4,4,2,2,1]⟩]
private theorem lp8bcc288117k5:FQ.allOk 6 lp8bcc288117c5=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c6:List FQ.C:=[⟨[lp8bcc288117r83,lp8bcc288117r41,lp8bcc288117r84,lp8bcc288117r85,lp8bcc288117r86,lp8bcc288117r87,lp8bcc288117r88,lp8bcc288117r89],[5,6,-5,1,5,5,2,9]⟩,⟨[lp8bcc288117r90,lp8bcc288117r91,lp8bcc288117r44,lp8bcc288117r92,lp8bcc288117r93,lp8bcc288117r29,lp8bcc288117r94,lp8bcc288117r95],[2,2,2,5,8,6,2,10]⟩,⟨[lp8bcc288117r14,lp8bcc288117r59,lp8bcc288117r41,lp8bcc288117r60,lp8bcc288117r61,lp8bcc288117r96,lp8bcc288117r97,lp8bcc288117r98],[6,4,2,2,2,3,3,3]⟩,⟨[lp8bcc288117r14,lp8bcc288117r59,lp8bcc288117r71,lp8bcc288117r72,lp8bcc288117r73,lp8bcc288117r99,lp8bcc288117r100,lp8bcc288117r101],[10,4,6,2,8,2,10,5]⟩]
private theorem lp8bcc288117k6:FQ.allOk 7 lp8bcc288117c6=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c7:List FQ.C:=[⟨[lp8bcc288117r14,lp8bcc288117r59,lp8bcc288117r102,lp8bcc288117r103,lp8bcc288117r104,lp8bcc288117r105,lp8bcc288117r106,lp8bcc288117r107,lp8bcc288117r108],[7,3,3,1,1,6,-3,5,1]⟩,⟨[lp8bcc288117r14,lp8bcc288117r109,lp8bcc288117r110,lp8bcc288117r111,lp8bcc288117r112,lp8bcc288117r113,lp8bcc288117r114,lp8bcc288117r115,lp8bcc288117r73],[8,6,3,1,3,4,9,6,6]⟩,⟨[lp8bcc288117r76,lp8bcc288117r77,lp8bcc288117r116,lp8bcc288117r117,lp8bcc288117r113,lp8bcc288117r78,lp8bcc288117r86,lp8bcc288117r118,lp8bcc288117r119],[12,12,3,2,2,36,11,12,27]⟩,⟨[lp8bcc288117r83,lp8bcc288117r77,lp8bcc288117r116,lp8bcc288117r120,lp8bcc288117r78,lp8bcc288117r86,lp8bcc288117r87,lp8bcc288117r88,lp8bcc288117r121],[2,-2,4,9,12,20,2,8,18]⟩,⟨[lp8bcc288117r14,lp8bcc288117r109,lp8bcc288117r122,lp8bcc288117r123,lp8bcc288117r124,lp8bcc288117r125,lp8bcc288117r115],[3,1,3,1,2,2,1]⟩,⟨[lp8bcc288117r14,lp8bcc288117r109,lp8bcc288117r122,lp8bcc288117r126,lp8bcc288117r127,lp8bcc288117r128,lp8bcc288117r129,lp8bcc288117r130,lp8bcc288117r131],[5,7,5,7,1,3,12,7,18]⟩,⟨[lp8bcc288117r3,lp8bcc288117r40,lp8bcc288117r132,lp8bcc288117r133,lp8bcc288117r134,lp8bcc288117r62,lp8bcc288117r107,lp8bcc288117r135,lp8bcc288117r136],[4,16,16,2,2,6,10,10,5]⟩]
private theorem lp8bcc288117k7:FQ.allOk 8 lp8bcc288117c7=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c8:List FQ.C:=[⟨[lp8bcc288117r3,lp8bcc288117r40,lp8bcc288117r102,lp8bcc288117r103,lp8bcc288117r137,lp8bcc288117r105,lp8bcc288117r138,lp8bcc288117r139,lp8bcc288117r140,lp8bcc288117r141],[10,1,7,3,3,8,-4,5,1,3]⟩,⟨[lp8bcc288117r142,lp8bcc288117r143,lp8bcc288117r144,lp8bcc288117r145,lp8bcc288117r146,lp8bcc288117r147,lp8bcc288117r131,lp8bcc288117r148,lp8bcc288117r20,lp8bcc288117r149],[130,120,300,230,250,540,1440,1,5072,132]⟩,⟨[lp8bcc288117r83,lp8bcc288117r77,lp8bcc288117r116,lp8bcc288117r117,lp8bcc288117r113,lp8bcc288117r150,lp8bcc288117r78,lp8bcc288117r86,lp8bcc288117r151,lp8bcc288117r152],[6,-6,12,8,8,27,36,44,6,54]⟩,⟨[lp8bcc288117r3,lp8bcc288117r153,lp8bcc288117r154,lp8bcc288117r86,lp8bcc288117r28,lp8bcc288117r155,lp8bcc288117r44,lp8bcc288117r156,lp8bcc288117r157,lp8bcc288117r158],[62,-10,6,20,4,1,32,34,40,2]⟩,⟨[lp8bcc288117r3,lp8bcc288117r46,lp8bcc288117r47,lp8bcc288117r44,lp8bcc288117r159,lp8bcc288117r160,lp8bcc288117r113,lp8bcc288117r161,lp8bcc288117r162,lp8bcc288117r163],[40,20,-10,20,5,1,2,30,40,2]⟩,⟨[lp8bcc288117r3,lp8bcc288117r153,lp8bcc288117r154,lp8bcc288117r86,lp8bcc288117r28,lp8bcc288117r155,lp8bcc288117r44,lp8bcc288117r164,lp8bcc288117r165,lp8bcc288117r166],[320,80,20,180,240,9,118,170,360,18]⟩,⟨[lp8bcc288117r142,lp8bcc288117r143,lp8bcc288117r145,lp8bcc288117r146,lp8bcc288117r131,lp8bcc288117r20,lp8bcc288117r167,lp8bcc288117r168,lp8bcc288117r169,lp8bcc288117r170],[3,3,2,2,6,89,3,24,3,9]⟩,⟨[lp8bcc288117r142,lp8bcc288117r143,lp8bcc288117r145,lp8bcc288117r146,lp8bcc288117r147,lp8bcc288117r131,lp8bcc288117r20,lp8bcc288117r169,lp8bcc288117r171,lp8bcc288117r172],[1,12,7,7,4,24,17,1,20,11]⟩,⟨[lp8bcc288117r14,lp8bcc288117r40,lp8bcc288117r67,lp8bcc288117r173,lp8bcc288117r174,lp8bcc288117r175,lp8bcc288117r176,lp8bcc288117r177,lp8bcc288117r178,lp8bcc288117r179],[14,2,2,6,6,-3,3,3,4,4]⟩,⟨[lp8bcc288117r14,lp8bcc288117r59,lp8bcc288117r102,lp8bcc288117r103,lp8bcc288117r104,lp8bcc288117r180,lp8bcc288117r181,lp8bcc288117r182,lp8bcc288117r183,lp8bcc288117r184],[21,8,1,3,3,1,-2,1,6,-4]⟩,⟨[lp8bcc288117r14,lp8bcc288117r59,lp8bcc288117r102,lp8bcc288117r103,lp8bcc288117r104,lp8bcc288117r180,lp8bcc288117r181,lp8bcc288117r182,lp8bcc288117r183,lp8bcc288117r185],[21,8,1,3,3,1,-2,1,6,-4]⟩,⟨[lp8bcc288117r14,lp8bcc288117r59,lp8bcc288117r102,lp8bcc288117r103,lp8bcc288117r104,lp8bcc288117r180,lp8bcc288117r181,lp8bcc288117r182,lp8bcc288117r183,lp8bcc288117r186],[21,8,1,3,3,1,-2,1,6,4]⟩,⟨[lp8bcc288117r14,lp8bcc288117r59,lp8bcc288117r102,lp8bcc288117r187,lp8bcc288117r173,lp8bcc288117r180,lp8bcc288117r175,lp8bcc288117r176,lp8bcc288117r178,lp8bcc288117r188],[14,4,2,2,4,2,-2,2,2,1]⟩,⟨[lp8bcc288117r14,lp8bcc288117r59,lp8bcc288117r102,lp8bcc288117r103,lp8bcc288117r104,lp8bcc288117r180,lp8bcc288117r189,lp8bcc288117r190,lp8bcc288117r183,lp8bcc288117r191],[43,20,3,5,5,3,1,1,20,5]⟩,⟨[lp8bcc288117r3,lp8bcc288117r40,lp8bcc288117r132,lp8bcc288117r103,lp8bcc288117r192,lp8bcc288117r105,lp8bcc288117r138,lp8bcc288117r193,lp8bcc288117r194,lp8bcc288117r141],[5,7,3,1,1,6,-3,3,5,1]⟩,⟨[lp8bcc288117r14,lp8bcc288117r59,lp8bcc288117r102,lp8bcc288117r187,lp8bcc288117r195,lp8bcc288117r196,lp8bcc288117r197,lp8bcc288117r198,lp8bcc288117r178,lp8bcc288117r199],[43,20,5,5,3,1,1,3,20,5]⟩]
private theorem lp8bcc288117k8:FQ.allOk 9 lp8bcc288117c8=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c9:List FQ.C:=[⟨[lp8bcc288117r14,lp8bcc288117r59,lp8bcc288117r102,lp8bcc288117r187,lp8bcc288117r195,lp8bcc288117r196,lp8bcc288117r197,lp8bcc288117r198,lp8bcc288117r200,lp8bcc288117r199],[43,20,5,5,3,1,1,3,20,5]⟩]
private theorem lp8bcc288117k9:FQ.allOk 9 lp8bcc288117c9=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c10:List FQ.C:=[⟨[lp8bcc288117r14,lp8bcc288117r71,lp8bcc288117r201,lp8bcc288117r202,lp8bcc288117r203,lp8bcc288117r62,lp8bcc288117r204,lp8bcc288117r205,lp8bcc288117r22,lp8bcc288117r206,lp8bcc288117r207,lp8bcc288117r73],[68,68,40,100,18,5,9,36,177,9,180,480]⟩]
private theorem lp8bcc288117k10:FQ.allOk 11 lp8bcc288117c10=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c11:List FQ.C:=[⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r213,lp8bcc288117r214,lp8bcc288117r215,lp8bcc288117r216,lp8bcc288117r217,lp8bcc288117r218,lp8bcc288117r219,lp8bcc288117r220],[2,40000000000,40074860482,30707064908,9292935092,1264953170,888695386,888697986,18585869384,11714274672,2600,9389560120,12725348947,10947952575]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r102,lp8bcc288117r222,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r223,lp8bcc288117r215,lp8bcc288117r216,lp8bcc288117r218,lp8bcc288117r224,lp8bcc288117r225],[1,20000000000,25010909374,100321968804,21049682788,20000000000,632476585,444348993,39999997000,160984402,-10658749794,888698186,46060594762]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r14,lp8bcc288117r210,lp8bcc288117r212,lp8bcc288117r226,lp8bcc288117r227,lp8bcc288117r223,lp8bcc288117r216,lp8bcc288117r218,lp8bcc288117r224,lp8bcc288117r29,lp8bcc288117r228],[1,20000000000,3000,20000000000,632476585,5150073528,19678028196,444348993,9999998500,9341250206,888698186,13939404838,13939405238]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r223,lp8bcc288117r218,lp8bcc288117r224,lp8bcc288117r230,lp8bcc288117r44,lp8bcc288117r86],[3,60000000000,23636431428,27878801476,46060594762,13939405238,1897429755,1333046979,14084345380,2666094558,17571406808,965906412,45450216084]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r212,lp8bcc288117r223,lp8bcc288117r215,lp8bcc288117r231,lp8bcc288117r218,lp8bcc288117r224,lp8bcc288117r230,lp8bcc288117r44,lp8bcc288117r232],[1,20000000000,21818215714,20000000000,632476585,444348993,13939402238,13939405238,-4598155032,888698186,1210667190,321968804,12728735448]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r210,lp8bcc288117r212,lp8bcc288117r233,lp8bcc288117r234,lp8bcc288117r214,lp8bcc288117r215,lp8bcc288117r216,lp8bcc288117r217,lp8bcc288117r218,lp8bcc288117r224,lp8bcc288117r235,lp8bcc288117r198],[1,20000000000,20000000000,632476585,3639255182,13939402638,444348993,13939402238,1210669790,1300,9341247606,888698186,19678028596,444347693]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r102,lp8bcc288117r222,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r236,lp8bcc288117r214,lp8bcc288117r215,lp8bcc288117r218,lp8bcc288117r237,lp8bcc288117r238,lp8bcc288117r225],[1,20000000000,24849924972,100000000000,22099365176,20000000000,632476585,1049682588,444348993,39999997000,-11547447780,160984402,444348993,46504943755]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r14,lp8bcc288117r210,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r226,lp8bcc288117r227,lp8bcc288117r223,lp8bcc288117r216,lp8bcc288117r218,lp8bcc288117r29,lp8bcc288117r228],[1,20000000000,3000,20000000000,632476585,888698186,5150073528,17900631824,444348993,9999998500,9341250206,13939404838,13939405238]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r212,lp8bcc288117r236,lp8bcc288117r214,lp8bcc288117r215,lp8bcc288117r231,lp8bcc288117r218,lp8bcc288117r237,lp8bcc288117r238,lp8bcc288117r230,lp8bcc288117r240],[1,20000000000,2725112542,20000000000,632476585,1049682588,6364367724,7575034514,7575037514,-10962522756,160984402,6364367724,13939402638,5920018731]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r236,lp8bcc288117r214,lp8bcc288117r218,lp8bcc288117r237,lp8bcc288117r238,lp8bcc288117r86,lp8bcc288117r241],[3,60000000000,20970337470,26990103490,46504943755,13495056245,1897429755,3149047764,1333046979,11862600415,482953206,1333046979,25657064311,19793151773]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r212,lp8bcc288117r236,lp8bcc288117r215,lp8bcc288117r231,lp8bcc288117r218,lp8bcc288117r237,lp8bcc288117r230,lp8bcc288117r242,lp8bcc288117r232],[1,20000000000,21818215714,20000000000,632476585,1049682588,13939402238,13939405238,-4598155032,160984402,1210667190,444348993,12728735448]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r236,lp8bcc288117r214,lp8bcc288117r215,lp8bcc288117r218,lp8bcc288117r237,lp8bcc288117r243,lp8bcc288117r244,lp8bcc288117r25],[1,20000000000,25450225084,12424962486,7575037514,632476585,1049682588,444348993,15150072028,20226320086,160984402,18904456387,9674402690,9230056297]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r245,lp8bcc288117r210,lp8bcc288117r212,lp8bcc288117r236,lp8bcc288117r214,lp8bcc288117r215,lp8bcc288117r231,lp8bcc288117r218,lp8bcc288117r237,lp8bcc288117r243,lp8bcc288117r244,lp8bcc288117r246],[3,60000000000,5450225084,60000000000,1897429755,3149047764,1333046979,19999991000,20000000000,17953847716,482953206,11263144077,6298095528,20485168735]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r212,lp8bcc288117r236,lp8bcc288117r214,lp8bcc288117r215,lp8bcc288117r231,lp8bcc288117r218,lp8bcc288117r237,lp8bcc288117r243,lp8bcc288117r244,lp8bcc288117r246],[1,20000000000,2725112542,20000000000,632476585,1049682588,444348993,7575034514,7575037514,5076245058,160984402,3754381359,2099365176,5920018731]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r236,lp8bcc288117r214,lp8bcc288117r215,lp8bcc288117r231,lp8bcc288117r218,lp8bcc288117r237,lp8bcc288117r243,lp8bcc288117r247,lp8bcc288117r246],[63,1260000000000,1249340686648,10659313352,25554092911,66130003044,27993986559,620086858216,298637849688,651971585140,10142017326,543683291201,7145965972,662492073131]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r236,lp8bcc288117r214,lp8bcc288117r215,lp8bcc288117r218,lp8bcc288117r237,lp8bcc288117r243,lp8bcc288117r244,lp8bcc288117r248,lp8bcc288117r249],[6,120000000000,11714731747,113282008285,6717991715,6298095528,2666093958,81413283393,356052792197,965906412,446102929159,216844097621,1897429755,117739254975]⟩]
private theorem lp8bcc288117k11:FQ.allOk 13 lp8bcc288117c11=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c12:List FQ.C:=[⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r236,lp8bcc288117r214,lp8bcc288117r215,lp8bcc288117r218,lp8bcc288117r237,lp8bcc288117r243,lp8bcc288117r248,lp8bcc288117r250],[105,2100000000000,2092416780156,1442263849526,657736150474,54695761553,110216671740,46656644265,1561471863260,1342236924020,16903362210,743856498872,5857139936,380513347617]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r251,lp8bcc288117r252,lp8bcc288117r236,lp8bcc288117r214,lp8bcc288117r253,lp8bcc288117r215,lp8bcc288117r231,lp8bcc288117r217,lp8bcc288117r254],[27,540000000000,1288976150743,1677856880557,540000000000,15825249786,33725517888,13981906950,11997422811,417206003,1146548891869,535653953844,27822672597,133720212136]⟩,⟨[lp8bcc288117r208,lp8bcc288117r209,lp8bcc288117r245,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r234,lp8bcc288117r223,lp8bcc288117r215,lp8bcc288117r255,lp8bcc288117r256],[3,60000000000,7800,32810377532,48159959938,11840040062,1897429755,2666094558,6298095528,1333046979,45450208284,15472041632,15827876094]⟩]
private theorem lp8bcc288117k12:FQ.allOk 13 lp8bcc288117c12=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c13:List FQ.C:=[⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r226,lp8bcc288117r223,lp8bcc288117r258,lp8bcc288117r259,lp8bcc288117r260,lp8bcc288117r44,lp8bcc288117r261],[1,20000000000,5757615672,16060596522,3939403478,632476585,888698186,5150070668,444348993,200,9999998760,2121194804,2099365176,1640325962]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r262,lp8bcc288117r210,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r251,lp8bcc288117r223,lp8bcc288117r258,lp8bcc288117r259,lp8bcc288117r260,lp8bcc288117r44,lp8bcc288117r263],[2,40000000000,13908155061,43602959282,605333595,40000000000,659619575,1777396372,605333595,888697986,400,10305189779,35142813616,4198730352,7019489412]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r234,lp8bcc288117r214,lp8bcc288117r258,lp8bcc288117r259,lp8bcc288117r235,lp8bcc288117r198,lp8bcc288117r264,lp8bcc288117r265,lp8bcc288117r261],[1,20000000000,35845717788,2077945731,8561135490,11438864510,17571406808,444348993,200,8012311017,21796807482,3606731918,632476585,1641208154,5275958698]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r214,lp8bcc288117r258,lp8bcc288117r259,lp8bcc288117r260,lp8bcc288117r235,lp8bcc288117r198,lp8bcc288117r264,lp8bcc288117r265,lp8bcc288117r263],[1,20000000000,35845717788,2077945731,8561135490,11438864510,444348993,200,8012311017,17571406808,4225400674,3606731918,632476585,1641208154,3509744706]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r266,lp8bcc288117r214,lp8bcc288117r258,lp8bcc288117r259,lp8bcc288117r260,lp8bcc288117r235,lp8bcc288117r198,lp8bcc288117r224],[1,20000000000,4346382492,10300141336,17700922484,2299077516,632476585,3509744706,444348993,200,4849928092,7042172690,6697520608,444348993,888698186]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r251,lp8bcc288117r227,lp8bcc288117r223,lp8bcc288117r267,lp8bcc288117r258,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r269,lp8bcc288117r183,lp8bcc288117r270,lp8bcc288117r264],[2,270833247113,52712413635,40000000000,820604077,244760578,888697986,40000000000,33915301316,12742205726,3042349542,61344655438,65008020142,16767553200,444349093]⟩,⟨[lp8bcc288117r257,lp8bcc288117r245,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r262,lp8bcc288117r212,lp8bcc288117r223,lp8bcc288117r267,lp8bcc288117r258,lp8bcc288117r271,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r224,lp8bcc288117r272,lp8bcc288117r273],[1,6060594242,40000000000,19999997000,6060594762,632476585,444348993,20000000000,52121189724,10000000000,-16060594762,321968804,888698186,7700922484,20910522334]⟩,⟨[lp8bcc288117r257,lp8bcc288117r221,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r223,lp8bcc288117r267,lp8bcc288117r258,lp8bcc288117r259,lp8bcc288117r44,lp8bcc288117r224,lp8bcc288117r272,lp8bcc288117r274],[3,4242389608,23636431428,46060594762,13939405238,1897429755,1333046979,60000000000,60000000600,27878801476,965906412,2666094558,7042172690,17571406808]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r251,lp8bcc288117r227,lp8bcc288117r214,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r276,lp8bcc288117r270,lp8bcc288117r264,lp8bcc288117r277],[10,200000000000,122829636875,87180549549,200000000000,4103020385,1223802890,4443489930,235649057326,19655237640,60455957452,51026113792,83837766000,2221745465,281134303088]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r223,lp8bcc288117r259,lp8bcc288117r278,lp8bcc288117r271,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r224,lp8bcc288117r279,lp8bcc288117r280],[3,7774530417,11574144847,47838150393,1632615489,1897429755,1333046979,28611446378,8797045043,5264617059,21126518070,965906412,2666094558,-52935144632,-60000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r223,lp8bcc288117r259,lp8bcc288117r278,lp8bcc288117r271,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r224,lp8bcc288117r281,lp8bcc288117r282],[3,7774530417,11574144847,47838150393,1632615489,1897429755,1333046979,28611446378,8797045043,5264617059,21126518070,965906412,2666094558,-32935144632,20000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r214,lp8bcc288117r267,lp8bcc288117r259,lp8bcc288117r278,lp8bcc288117r271,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r224,lp8bcc288117r283],[3,7774530417,10241097868,46505103414,299568510,1897429755,1333046979,7064855368,29944493357,8797045043,6597664038,21126518070,965906412,2666094558,52935144632]⟩,⟨[lp8bcc288117r257,lp8bcc288117r245,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r262,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r223,lp8bcc288117r267,lp8bcc288117r258,lp8bcc288117r271,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r272,lp8bcc288117r273],[1,6060594242,40000000000,19999997000,6060594762,632476585,888698186,444348993,20000000000,52121189724,10000000000,-16060594762,2099365176,7700922484,20910522334]⟩,⟨[lp8bcc288117r257,lp8bcc288117r14,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r223,lp8bcc288117r267,lp8bcc288117r258,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r274,lp8bcc288117r146],[1,17845866146,11640331242,17700922484,2299077516,632476585,888698186,444348993,20000000000,5915654820,22444018178,7042172690,2099365176,17594090086,7042172690]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r214,lp8bcc288117r267,lp8bcc288117r258,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r272,lp8bcc288117r274,lp8bcc288117r284],[2,43391555216,26101407464,13898592536,1264953170,1777396372,888697986,40000000000,38222604428,27797179072,888697986,4198730352,1947604945,18097322888,14705665118]⟩,⟨[lp8bcc288117r257,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r223,lp8bcc288117r267,lp8bcc288117r258,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r272,lp8bcc288117r274,lp8bcc288117r285,lp8bcc288117r286],[6,100000000000,20000000000,3794859510,5332189116,2666093958,120000000000,136363590892,39999982000,-8181794846,12596191056,22114648041,10900413448,8181794846,31818226274]⟩]
private theorem lp8bcc288117k13:FQ.allOk 14 lp8bcc288117c13=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c14:List FQ.C:=[⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r245,lp8bcc288117r229,lp8bcc288117r262,lp8bcc288117r210,lp8bcc288117r239,lp8bcc288117r223,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r287,lp8bcc288117r288,lp8bcc288117r289,lp8bcc288117r270,lp8bcc288117r277],[6,120000000000,14070499890,106563998570,26396713386,120000000000,5332189116,2666093958,76055602896,12596191056,70042035302,13435983430,1897429755,51743060196,152111204592]⟩,⟨[lp8bcc288117r257,lp8bcc288117r229,lp8bcc288117r262,lp8bcc288117r210,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r223,lp8bcc288117r259,lp8bcc288117r271,lp8bcc288117r268,lp8bcc288117r269,lp8bcc288117r44,lp8bcc288117r287,lp8bcc288117r279,lp8bcc288117r280],[15,49707646790,17205543058,231027674520,9487148775,13330472790,6665234895,37881238402,34486162740,17662139920,18616604712,31490477640,69353845718,-264675723160,-300000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r229,lp8bcc288117r262,lp8bcc288117r210,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r223,lp8bcc288117r259,lp8bcc288117r271,lp8bcc288117r268,lp8bcc288117r269,lp8bcc288117r44,lp8bcc288117r287,lp8bcc288117r281,lp8bcc288117r282],[15,49707646790,17205543058,231027674520,9487148775,13330472790,6665234895,37881238402,34486162740,17662139920,18616604712,31490477640,69353845718,-164675723160,100000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r223,lp8bcc288117r267,lp8bcc288117r259,lp8bcc288117r271,lp8bcc288117r268,lp8bcc288117r269,lp8bcc288117r44,lp8bcc288117r287,lp8bcc288117r288,lp8bcc288117r283],[3,47030131132,46205534904,1897429755,2666094558,1333046979,7064855368,40841944366,6897232548,3532427984,7164429554,6298095528,488131174,9941529358,52935144632]⟩,⟨[lp8bcc288117r257,lp8bcc288117r14,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r223,lp8bcc288117r278,lp8bcc288117r271,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r290,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r279,lp8bcc288117r280],[9,80180570260,4897846467,5692289265,7998283674,3999140937,26391135129,15793851177,63379554210,18894286584,28611446378,125844628802,143514451179,-158805433896,-180000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r14,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r223,lp8bcc288117r278,lp8bcc288117r271,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r290,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r281,lp8bcc288117r282],[9,80180570260,4897846467,5692289265,7998283674,3999140937,26391135129,15793851177,63379554210,18894286584,28611446378,125844628802,143514451179,-98805433896,60000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r14,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r223,lp8bcc288117r267,lp8bcc288117r278,lp8bcc288117r271,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r290,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r283],[9,80180570260,4897846467,5692289265,7998283674,3999140937,21194566104,26391135129,15793851177,63379554210,18894286584,28611446378,125844628802,143514451179,158805433896]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r14,lp8bcc288117r239,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r290,lp8bcc288117r291,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r276,lp8bcc288117r249,lp8bcc288117r242,lp8bcc288117r270,lp8bcc288117r277],[6,120000000000,327859971722,5332189116,197482216728,12596191056,105827406616,1897429755,263775983716,120000000000,364279841496,216456514278,2666093958,51743060196,394964432256]⟩,⟨[lp8bcc288117r257,lp8bcc288117r14,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r292,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r290,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r242,lp8bcc288117r279,lp8bcc288117r280],[9,85445187319,20691697644,5692289265,7998283674,15793851177,26391135129,63379554210,18894286584,23346829319,120580011743,159308302356,19792992114,-158805433896,-180000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r14,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r292,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r290,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r242,lp8bcc288117r281,lp8bcc288117r282],[9,85445187319,20691697644,5692289265,7998283674,15793851177,26391135129,63379554210,18894286584,23346829319,120580011743,159308302356,19792992114,-98805433896,60000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r14,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r292,lp8bcc288117r267,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r290,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r242,lp8bcc288117r283],[9,85445187319,20691697644,5692289265,7998283674,15793851177,21194566104,26391135129,63379554210,18894286584,23346829319,120580011743,159308302356,19792992114,158805433896]⟩,⟨[lp8bcc288117r257,lp8bcc288117r245,lp8bcc288117r102,lp8bcc288117r40,lp8bcc288117r211,lp8bcc288117r239,lp8bcc288117r251,lp8bcc288117r214,lp8bcc288117r267,lp8bcc288117r258,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r290,lp8bcc288117r293,lp8bcc288117r272],[2,141034538883,70998848325,4242245384,44242245384,1777396372,1264953170,888697986,40000000000,127514836880,-43757418240,4198730352,20059069815,45911069396,34584277672]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r14,lp8bcc288117r239,lp8bcc288117r214,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r290,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r250,lp8bcc288117r270,lp8bcc288117r277,lp8bcc288117r288,lp8bcc288117r294],[2,40000000000,1351889390,1777396372,888697986,25351867632,4198730352,21783956224,33957943980,40000000000,9687602448,17247686732,50703734864,27826006244,632476585]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r239,lp8bcc288117r214,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r44,lp8bcc288117r290,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r270,lp8bcc288117r277,lp8bcc288117r295,lp8bcc288117r1,lp8bcc288117r296],[2,40000000000,1777396372,888697986,-5436067864,21100333048,4198730352,8867152960,61516678660,40000000000,34366782632,73529196064,632476585,49032306490,34238191800]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r245,lp8bcc288117r14,lp8bcc288117r239,lp8bcc288117r214,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r44,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r277,lp8bcc288117r295,lp8bcc288117r297,lp8bcc288117r298],[18,360000000000,35521131136,86436140950,15996567348,76731847138,19808954488,52435866904,37788573168,473845731300,360000000000,249361372992,5692289265,68733565264,310458361176]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r14,lp8bcc288117r239,lp8bcc288117r292,lp8bcc288117r258,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r299,lp8bcc288117r300,lp8bcc288117r298,lp8bcc288117r301,lp8bcc288117r302],[1,20000000000,20000003000,888698186,15401845488,30803691176,-15401845488,2099365176,19999997000,20000000000,4849928092,15846194481,4598155032,24743095694,632476585]⟩]
private theorem lp8bcc288117k14:FQ.allOk 14 lp8bcc288117c14=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c15:List FQ.C:=[⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r14,lp8bcc288117r239,lp8bcc288117r214,lp8bcc288117r258,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r290,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r270,lp8bcc288117r295,lp8bcc288117r303,lp8bcc288117r304],[6,120000000000,185333024842,5332189116,2666093958,32616408384,-16308203592,12596191056,34563933176,192512510276,120000000000,51743060196,1897429755,213790420320,150489421176]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r245,lp8bcc288117r14,lp8bcc288117r239,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r270,lp8bcc288117r277,lp8bcc288117r295,lp8bcc288117r305,lp8bcc288117r306,lp8bcc288117r307],[2,40000000000,15599207216,38735052830,1777396372,65827405576,4198730352,52649525700,40000000000,17247686732,131654810752,632476585,72152171426,888697986,121426613832]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r239,lp8bcc288117r251,lp8bcc288117r214,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r44,lp8bcc288117r290,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r277,lp8bcc288117r1,lp8bcc288117r308,lp8bcc288117r309],[27,540000000000,23994851022,17076867795,11997422811,-15824882388,67269221826,56682859752,94187789977,634187708977,540000000000,237427117128,137353349821,260765128224,44899172994]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r14,lp8bcc288117r239,lp8bcc288117r251,lp8bcc288117r214,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r277,lp8bcc288117r310,lp8bcc288117r308,lp8bcc288117r232,lp8bcc288117r311],[1,20000000000,393228865,888698186,632476585,444348993,1076825578,2099365176,19999997000,20000000000,2153650956,11628742974,9657967712,17111147651,10794330968]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r14,lp8bcc288117r239,lp8bcc288117r214,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r44,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r277,lp8bcc288117r308,lp8bcc288117r312,lp8bcc288117r232,lp8bcc288117r313],[4,80000000000,25018680055,3554792744,1777395972,1777395972,10996266389,8397460704,79999988000,80000000000,47539856700,18392620128,2529906340,41392245146,19393727093]⟩,⟨[lp8bcc288117r257,lp8bcc288117r14,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r214,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r290,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r250,lp8bcc288117r279,lp8bcc288117r280],[9,85445187319,20691697644,5692289265,7998283674,3999140937,26391135129,63379554210,18894286584,23346829319,120580011743,159308302356,19792992114,-158805433896,-180000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r14,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r214,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r290,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r250,lp8bcc288117r281,lp8bcc288117r282],[9,85445187319,20691697644,5692289265,7998283674,3999140937,26391135129,63379554210,18894286584,23346829319,120580011743,159308302356,19792992114,-98805433896,60000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r14,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r214,lp8bcc288117r267,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r290,lp8bcc288117r20,lp8bcc288117r5,lp8bcc288117r250,lp8bcc288117r283],[9,85445187319,20691697644,5692289265,7998283674,3999140937,21194566104,26391135129,63379554210,18894286584,23346829319,120580011743,159308302356,19792992114,158805433896]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r40,lp8bcc288117r211,lp8bcc288117r239,lp8bcc288117r214,lp8bcc288117r267,lp8bcc288117r258,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r314,lp8bcc288117r315,lp8bcc288117r272],[1,252095277789,47019348611,19830467072,39830467072,888698186,444348993,20000000000,83996669160,65754057890,-31998334480,2099365176,35605066398,632476585,24881857856]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r239,lp8bcc288117r214,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r44,lp8bcc288117r315,lp8bcc288117r276,lp8bcc288117r270,lp8bcc288117r277],[1,20000000000,41563276705,6670921835,20000000000,888698186,444348993,54892351870,3606731918,9656253684,2099365176,632476585,5430853010,14948609216,45838478372]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r292,lp8bcc288117r259,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r242,lp8bcc288117r279,lp8bcc288117r280],[3,7774530417,16838761906,53102767452,6897232548,1897429755,2666094558,5264617059,23346829319,8797045043,21126518070,6298095528,6597664038,-52935144632,-60000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r292,lp8bcc288117r259,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r242,lp8bcc288117r281,lp8bcc288117r282],[3,7774530417,16838761906,53102767452,6897232548,1897429755,2666094558,5264617059,23346829319,8797045043,21126518070,6298095528,6597664038,-32935144632,20000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r239,lp8bcc288117r292,lp8bcc288117r267,lp8bcc288117r259,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r44,lp8bcc288117r242,lp8bcc288117r283],[3,7774530417,16838761906,53102767452,6897232548,1897429755,2666094558,5264617059,7064855368,23346829319,8797045043,21126518070,6298095528,6597664038,52935144632]⟩,⟨[lp8bcc288117r257,lp8bcc288117r245,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r214,lp8bcc288117r267,lp8bcc288117r259,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r198,lp8bcc288117r264,lp8bcc288117r316,lp8bcc288117r265,lp8bcc288117r270],[1,36843674689,12473124277,20000000000,444348993,20000000000,32473121277,20944000119,51888000338,4225400674,14550731937,632476585,33326864548,1641208154,14948609216]⟩,⟨[lp8bcc288117r257,lp8bcc288117r245,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r251,lp8bcc288117r214,lp8bcc288117r267,lp8bcc288117r259,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r198,lp8bcc288117r264,lp8bcc288117r316,lp8bcc288117r270],[2,49889831145,30690477093,40000000000,820604077,888697986,40000000000,70690471093,22193502390,64387004980,244760578,6124549718,444349093,14135068168,16767553200]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r214,lp8bcc288117r267,lp8bcc288117r258,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r198,lp8bcc288117r264,lp8bcc288117r272],[10,309039405472,38975908699,97386135368,102613864632,4103020385,4443489930,200000000000,270285629232,59608008245,-35142813616,1223802890,50695030871,2221745465,35188180172]⟩]
private theorem lp8bcc288117k15:FQ.allOk 14 lp8bcc288117c15=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c16:List FQ.C:=[⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r14,lp8bcc288117r210,lp8bcc288117r233,lp8bcc288117r214,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r317,lp8bcc288117r318,lp8bcc288117r277,lp8bcc288117r220,lp8bcc288117r272],[2,40000000000,16024622034,60717758160,40000000000,39999994000,5114098660,11438864510,41885962732,1264953170,4225400674,92337136166,22877728620,3282416308,16271349651]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r14,lp8bcc288117r210,lp8bcc288117r233,lp8bcc288117r214,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r317,lp8bcc288117r319,lp8bcc288117r277,lp8bcc288117r220,lp8bcc288117r270],[1,20000000000,100349447183,30358879080,20000000000,19999997000,48725617413,51888000338,20942981366,632476585,48281268420,92337136166,103776000476,1641208154,14948609216]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r210,lp8bcc288117r251,lp8bcc288117r233,lp8bcc288117r214,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r317,lp8bcc288117r318,lp8bcc288117r277,lp8bcc288117r272],[2,40000000000,8632241803,40000000000,820604077,35890030077,1831682352,4109963923,4874031894,36134790655,444349093,942984366,59512973086,9748063388,12988933343]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r210,lp8bcc288117r251,lp8bcc288117r233,lp8bcc288117r214,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r317,lp8bcc288117r319,lp8bcc288117r277,lp8bcc288117r270],[2,40000000000,127658187975,40000000000,820604077,35890030077,61344655438,4109963923,64387004980,36134790655,444349093,60455957452,119025946172,128774009560,16767553200]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r214,lp8bcc288117r259,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r198,lp8bcc288117r264,lp8bcc288117r279,lp8bcc288117r280],[6,111528464922,16347909185,79544589324,40455410676,2461812231,2666093958,53358895033,17594090086,42253036140,734281734,19860564471,1333047279,-105870289264,-120000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r214,lp8bcc288117r259,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r198,lp8bcc288117r264,lp8bcc288117r281,lp8bcc288117r282],[6,111528464922,16347909185,79544589324,40455410676,2461812231,2666093958,53358895033,17594090086,42253036140,734281734,19860564471,1333047279,-65870289264,40000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r214,lp8bcc288117r267,lp8bcc288117r259,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r198,lp8bcc288117r264,lp8bcc288117r283],[6,111528464922,16347909185,79544589324,40455410676,2461812231,2666093958,14129710736,53358895033,17594090086,42253036140,734281734,19860564471,1333047279,105870289264]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r252,lp8bcc288117r292,lp8bcc288117r267,lp8bcc288117r258,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r219,lp8bcc288117r320,lp8bcc288117r86,lp8bcc288117r272],[5,74536865996,70910522334,29089477666,3162382925,10496825880,17571406808,100000000000,135142814616,58178940332,-17571406808,4443490930,19793151773,33929299872,17594090086]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r210,lp8bcc288117r233,lp8bcc288117r214,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r220,lp8bcc288117r319,lp8bcc288117r277,lp8bcc288117r270],[1,20000000000,14833282055,20000000000,2077607660,444348993,17922389340,3606731918,9656253684,3020592026,632476585,1641208154,5430853010,45838478372,14948609216]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r14,lp8bcc288117r210,lp8bcc288117r233,lp8bcc288117r214,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r220,lp8bcc288117r321,lp8bcc288117r277,lp8bcc288117r322,lp8bcc288117r272],[2,40000000000,16024622034,60717758160,40000000000,39999994000,5114098660,11438864510,41885962732,1264953170,3282416308,92337136166,22877728620,4225400674,16271349651]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r14,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r233,lp8bcc288117r214,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r220,lp8bcc288117r321,lp8bcc288117r277,lp8bcc288117r272],[1,20000000000,8012311017,21908077732,15774599326,4225400674,3098394304,444348993,3606731918,4041378670,632476585,1641208154,35605066398,7213463636,7079324657]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r210,lp8bcc288117r233,lp8bcc288117r214,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r220,lp8bcc288117r277,lp8bcc288117r323,lp8bcc288117r270],[1,20000000000,14833282055,20000000000,2077607660,444348993,17922389340,3606731918,9656253684,3020592026,632476585,1641208154,45838478372,5430853010,14948609216]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r14,lp8bcc288117r210,lp8bcc288117r233,lp8bcc288117r214,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r220,lp8bcc288117r277,lp8bcc288117r324,lp8bcc288117r325,lp8bcc288117r272],[2,40000000000,16024622034,60717758160,40000000000,39999994000,5114098660,11438864510,41885962732,1264953170,3282416308,22877728620,92337136166,4225400674,16271349651]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r14,lp8bcc288117r210,lp8bcc288117r233,lp8bcc288117r214,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r220,lp8bcc288117r277,lp8bcc288117r326,lp8bcc288117r325,lp8bcc288117r270],[1,20000000000,8012311017,30358879080,20000000000,19999997000,48725617413,51888000338,20942981366,632476585,1641208154,103776000476,92337136166,48281268420,14948609216]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r14,lp8bcc288117r210,lp8bcc288117r233,lp8bcc288117r214,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r220,lp8bcc288117r277,lp8bcc288117r324,lp8bcc288117r327,lp8bcc288117r272],[1,20000000000,8012311017,30358879080,20000000000,19999997000,444348993,3606731918,20942981366,632476585,1641208154,7213463636,44055867746,4225400674,7079324657]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r14,lp8bcc288117r210,lp8bcc288117r233,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r220,lp8bcc288117r277,lp8bcc288117r326,lp8bcc288117r327,lp8bcc288117r328,lp8bcc288117r270],[1,20000000000,8012311017,30358879080,20000000000,19999997000,3162382925,20942981366,632476585,1641208154,6324765650,43611518753,48725617413,444348993,14948609216]⟩]
private theorem lp8bcc288117k16:FQ.allOk 14 lp8bcc288117c16=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c17:List FQ.C:=[⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r14,lp8bcc288117r210,lp8bcc288117r233,lp8bcc288117r214,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r220,lp8bcc288117r277,lp8bcc288117r329,lp8bcc288117r330,lp8bcc288117r270],[1,20000000000,8012311017,30358879080,20000000000,19999997000,48725617413,51888000338,20942981366,632476585,1641208154,103776000476,48281268420,92337136166,14948609216]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r14,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r233,lp8bcc288117r214,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r220,lp8bcc288117r277,lp8bcc288117r331,lp8bcc288117r272],[1,20000000000,8012311017,21908077732,15774599326,4225400674,3098394304,444348993,3606731918,4041378670,632476585,1641208154,7213463636,35605066398,7079324657]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r221,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r292,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r220,lp8bcc288117r277,lp8bcc288117r332,lp8bcc288117r270],[9,180000000000,68329302375,8455796110,180000000000,23155124113,188455769110,5306322212,92337136166,8486859294,5692289265,14770873386,379961187288,27154265050,134537482944]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r252,lp8bcc288117r292,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r219,lp8bcc288117r320,lp8bcc288117r86,lp8bcc288117r279,lp8bcc288117r280],[9,32120636294,159308302356,20691697644,5692289265,18894286584,24590896220,129353818718,-24590896220,17594090086,7998283674,28590037157,50516285718,-158805433896,-180000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r252,lp8bcc288117r292,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r219,lp8bcc288117r320,lp8bcc288117r86,lp8bcc288117r281,lp8bcc288117r282],[9,32120636294,159308302356,20691697644,5692289265,18894286584,24590896220,129353818718,-24590896220,17594090086,7998283674,28590037157,50516285718,-98805433896,60000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r252,lp8bcc288117r292,lp8bcc288117r267,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r219,lp8bcc288117r320,lp8bcc288117r86,lp8bcc288117r283],[9,32120636294,159308302356,20691697644,5692289265,18894286584,24590896220,21194566104,129353818718,-24590896220,17594090086,7998283674,28590037157,50516285718,158805433896]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r292,lp8bcc288117r267,lp8bcc288117r258,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r320,lp8bcc288117r220,lp8bcc288117r232,lp8bcc288117r272],[5,302228436596,7662863834,92337136166,33383321433,100000000000,135142814616,32879876932,-17571406808,4714921830,3162382925,35605066398,8206040770,7181678153,17594090086]⟩,⟨[lp8bcc288117r257,lp8bcc288117r14,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r267,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r320,lp8bcc288117r220,lp8bcc288117r232,lp8bcc288117r318,lp8bcc288117r333,lp8bcc288117r272],[1,58421337940,55157335040,1210666990,18789333010,20000000000,10000000100,3678031236,2000000020,444348993,7111301894,14849928192,67571407308,1367523435,10275958748]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r211,lp8bcc288117r292,lp8bcc288117r259,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r320,lp8bcc288117r220,lp8bcc288117r232,lp8bcc288117r333,lp8bcc288117r279,lp8bcc288117r280],[15,994722466221,300000000000,92701544610,94722421221,43985225215,105632590350,21721851666,13275691863,99366779505,39772294662,88390184689,3788543088,-264675723160,-300000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r211,lp8bcc288117r292,lp8bcc288117r259,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r320,lp8bcc288117r220,lp8bcc288117r232,lp8bcc288117r333,lp8bcc288117r281,lp8bcc288117r282],[15,994722466221,300000000000,92701544610,94722421221,43985225215,105632590350,21721851666,13275691863,99366779505,39772294662,88390184689,3788543088,-164675723160,100000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r211,lp8bcc288117r292,lp8bcc288117r267,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r320,lp8bcc288117r220,lp8bcc288117r232,lp8bcc288117r333,lp8bcc288117r283],[45,3028152623878,900000000000,322089859045,105972830520,328152488878,-122954481100,87970450430,65165554998,39827075589,342085563730,119316883986,265170554067,11365629264,794027169480]⟩,⟨[lp8bcc288117r257,lp8bcc288117r14,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r233,lp8bcc288117r214,lp8bcc288117r267,lp8bcc288117r258,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r220,lp8bcc288117r232,lp8bcc288117r318,lp8bcc288117r272],[1,21908077732,15774599326,4225400674,3098394304,444348993,20000000000,12786536364,3606731918,4041378670,632476585,1641208154,8012311017,35605066398,7079324657]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r210,lp8bcc288117r233,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r334,lp8bcc288117r320,lp8bcc288117r220,lp8bcc288117r232,lp8bcc288117r270,lp8bcc288117r277],[5,100000000000,100000000000,8166293335,91833691665,15811914625,48725617413,12881215165,3162382925,23155124113,2221744965,8206040770,45679098246,74743046080,226526297902]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r292,lp8bcc288117r259,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r320,lp8bcc288117r220,lp8bcc288117r232,lp8bcc288117r279,lp8bcc288117r280],[3,144389472777,15154172352,44845827648,14751765834,25006153185,8797045043,21126518070,2828953098,1897429755,16084812813,4923624462,7827824909,-52935144632,-60000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r292,lp8bcc288117r259,lp8bcc288117r278,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r320,lp8bcc288117r220,lp8bcc288117r232,lp8bcc288117r281,lp8bcc288117r282],[3,144389472777,15154172352,44845827648,14751765834,25006153185,8797045043,21126518070,2828953098,1897429755,16084812813,4923624462,7827824909,-32935144632,20000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r292,lp8bcc288117r267,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r320,lp8bcc288117r220,lp8bcc288117r232,lp8bcc288117r283],[9,441965463374,45462517056,134537482944,53052342545,21194566104,83815504598,-24590896220,17594090086,8486859294,5692289265,57051483482,14770873386,23483474727,158805433896]⟩]
private theorem lp8bcc288117k17:FQ.allOk 14 lp8bcc288117c17=true:=by decide +kernel
@[reducible] private noncomputable def lp8bcc288117c18:List FQ.C:=[⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r252,lp8bcc288117r292,lp8bcc288117r267,lp8bcc288117r258,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r320,lp8bcc288117r224,lp8bcc288117r272],[5,74536865996,33929299872,70910522334,29089477666,3162382925,1609844020,17571406808,100000000000,135142814616,24249640460,-17571406808,19793151773,4443490930,17594090086]⟩,⟨[lp8bcc288117r257,lp8bcc288117r221,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r251,lp8bcc288117r233,lp8bcc288117r214,lp8bcc288117r267,lp8bcc288117r258,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r318,lp8bcc288117r272],[2,4860304339,38114031268,1885968732,820604077,24574217685,888697986,40000000000,32137905344,7881901387,3931047528,24818978263,444349093,54798051256,12517441160]⟩,⟨[lp8bcc288117r257,lp8bcc288117r209,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r251,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r235,lp8bcc288117r264,lp8bcc288117r334,lp8bcc288117r320,lp8bcc288117r270,lp8bcc288117r277],[10,200000000000,127273126805,140872757299,200000000000,4103020385,186400339506,15211747710,61344655438,1223802890,2221745465,43027831918,4443489930,83837766000,275802115172]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r252,lp8bcc288117r292,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r320,lp8bcc288117r224,lp8bcc288117r279,lp8bcc288117r280],[9,32120636294,50516285718,159308302356,20691697644,5692289265,2897719236,24590896220,78837533000,-24590896220,17594090086,28590037157,7998283674,-158805433896,-180000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r252,lp8bcc288117r292,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r320,lp8bcc288117r224,lp8bcc288117r281,lp8bcc288117r282],[9,32120636294,50516285718,159308302356,20691697644,5692289265,2897719236,24590896220,78837533000,-24590896220,17594090086,28590037157,7998283674,-98805433896,60000000000]⟩,⟨[lp8bcc288117r257,lp8bcc288117r102,lp8bcc288117r229,lp8bcc288117r210,lp8bcc288117r211,lp8bcc288117r212,lp8bcc288117r252,lp8bcc288117r292,lp8bcc288117r267,lp8bcc288117r259,lp8bcc288117r268,lp8bcc288117r275,lp8bcc288117r320,lp8bcc288117r224,lp8bcc288117r283],[9,32120636294,50516285718,159308302356,20691697644,5692289265,2897719236,24590896220,21194566104,78837533000,-24590896220,17594090086,28590037157,7998283674,158805433896]⟩]
private theorem lp8bcc288117k18:FQ.allOk 14 lp8bcc288117c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x443p0r11:EvenRules53 512 ⟨20000003000,3000,-19999997000,4598155032,10551917396,-15150072028,-9341250206,444348993,20000000000,20000000120,632476585,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos av ay ez ezr az d0x0 d1x0 d2x0
    ·rcases step53 r (0) with d3x0|d3x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.pay.pos yn ez ezr d0x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 2 ζ h.q.hc h.q.hi h.bi h.pay.pos re un yn ezr d0x0 d2x0 d3x0 d4x0
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases step53 e (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos yn d0x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 4 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos yn ez erz d0x0 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 5 ζ h.q.hc h.bi h.pay.pos uv uk ay ez ezr az d0x0 d2x0 d4x0 d4x2
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 6 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.pay.pos ut ay ez d0x0 d1x0 d1x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 7 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 re un yn ezr d0x0 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 8 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos ut ay ez erz d0x0 d1x0 d1x1 d2x0 d3x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 lp8bcc288117k1 0 d2x0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 9 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos ut ay d0x0 d1x0 d1x1 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 10 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos ut ez erz d0x0 d1x0 d2x0 d3x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 11 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos ut ay ez d0x0 d1x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 12 ζ h.q.hc h.q.he.2 h.bi h.pay.pos ut ay ez erz d0x0 d1x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 11 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos ut ay ez d0x0 d1x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 13 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos ut ay ez erz d0x0 d1x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 11 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos ut ay ez d0x0 d1x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 12 ζ h.q.hc h.q.he.2 h.bi h.pay.pos ut ay ez erz d0x0 d1x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 11 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos ut ay ez d0x0 d1x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 14 ζ h.q.hc h.bi h.so h.pay.pos ut ay ez erz d0x0 d1x0 d1x1 d1x3 d2x0
   ·rcases step53 a (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k11 15 ζ h.q.hc h.q.hv.2 h.bi h.so ut ay ez d0x0 d1x0 d1x1 d1x2 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k12 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos ut ay ez d0x0 d1x0 d1x1 d1x3 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k12 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.floor um ut ay rb ez erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8bcc288117k12 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 uk yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases splitMultiple53 hb0 (by decide) (0) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k13 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 re yn hg ie hw d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k13 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.pay.pos h.pay.pole.1 h.pay.floor yn hg ie hw d0x0 d1x0
  ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
   ·exact False.elim (FQ.f1 lp8bcc288117k0 0 d0x1 d1x0)
   ·rcases step53 T (2) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k13 2 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so uk ay hg ie d0x0 d0x2 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k13 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so ay hg ie hw d0x0 d0x2 d1x1 d2x0 d3x0
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·exact False.elim (FQ.f2 lp8bcc288117k1 1 um d2x0 d3x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k13 4 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos ur ay hg ie hw d0x0 d0x2 d3x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases h.mains60 high.toHigh53 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·exact False.elim (FQ.f2 lp8bcc288117k1 2 d0x0 d1x0 d2x0)
    ·rcases step53 r (341) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact False.elim (FQ.f8 lp8bcc288117k7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d3x0 d4x0)
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact False.elim (FQ.f1 lp8bcc288117k0 0 d1x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k13 5 ζ h.q.hv.1 h.q.hv.2 h.bi h.pay.floor un yn cm hg ie high.eq high.w2 d3x0 d4x0 d5x1
     ·rcases splitGap53 h.q.hp (by decide) (170) with d4x0|d4x0
      ·exact False.elim (FQ.f2 lp8bcc288117k1 3 h.q.he.2 d3x0 d4x0)
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (204) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k13 6 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.pay.pos yn cm hg la high.eq d0x0 d2x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k13 7 ζ h.q.he.1 h.q.hv.1 h.bi h.so h.pay.pos yn cm hg ie d0x0 d2x0 d5x0 d6x0
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact False.elim (FQ.f1 lp8bcc288117k0 0 d1x0 d6x0)
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k13 8 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.floor un ay ie high.eq high.w5 d4x0 d5x0 d6x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k13 9 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos yn ie lm la high.eq d0x0 d2x0 d7x0 d7x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k13 10 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos yn ie lm la high.eq d0x0 d2x0 d7x0 d7x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k13 11 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos ay cm ie lm la high.eq d0x0 d2x0 d7x1
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (204) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k13 12 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.pay.pos h.pay.pole.1 yn cm hg la high.eq d0x0 d2x0 d3x0
     ·rcases step53 a (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k13 13 ζ h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 yn cm hg ie high.eq d0x0 d3x0 d4x0
      ·rcases step53 k (307) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k13 14 ζ h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ay cm hg ie high.eq d0x0 d2x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k13 15 ζ h.bi h.so h.pay.pos h.pay.pole.1 yn cm hg ie high.eq d0x0 d2x0 d3x0 d4x0 d5x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k14 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.pay.pole.1 yn high.eq d0x0 d1x1 d1x2 d1x3 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k14 1 ζ h.q.hv.2 h.q.ha h.bi h.pay.pos h.pay.pole.1 yn ie la high.eq high.w2 d0x0 d1x1 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k14 2 ζ h.q.hv.2 h.q.ha h.bi h.pay.pos h.pay.pole.1 yn ie la high.eq high.w2 d0x0 d1x1 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k14 3 ζ h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 yn cm ie la high.eq high.w2 d0x0 d1x1 d1x2 d3x1
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases step53 b (0) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (170) with d4x0|d4x0
      ·exact False.elim (FQ.f6 lp8bcc288117k5 0 h.q.he.2 h.q.ha hg lm d1x1 d2x0 d4x0)
      ·rcases step53 a (2) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·exact False.elim (FQ.f8 lp8bcc288117k7 1 h.q.hi ay high.eq d1x1 d1x2 d2x0 d4x0 d6x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k14 4 ζ h.q.hi h.so h.pay.pos h.pay.pole.1 yn lm la high.eq d0x0 d1x1 d2x0 d3x0 d7x0 d7x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k14 5 ζ h.q.hi h.so h.pay.pos h.pay.pole.1 yn lm la high.eq d0x0 d1x1 d2x0 d3x0 d7x0 d7x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k14 6 ζ h.q.hi h.so h.pay.pos h.pay.pole.1 yn cm lm la high.eq d0x0 d1x1 d2x0 d3x0 d7x1
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f9 lp8bcc288117k8 0 h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so hg high.eq d1x2 d5x0 d7x0)
         ·rcases h.bucket hg with d8x0|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k14 7 ζ h.q.hc h.q.hi h.pay.pole.1 high.eq d0x0 d1x1 d1x3 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k14 8 ζ h.q.hi h.so h.pay.pos h.pay.pole.1 ya lm high.eq d0x0 d1x1 d2x0 d3x0 d6x0 d8x0 d8x1
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k14 9 ζ h.q.hi h.so h.pay.pos h.pay.pole.1 ya lm high.eq d0x0 d1x1 d2x0 d3x0 d6x0 d8x0 d8x1
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k14 10 ζ h.q.hi h.so h.pay.pos h.pay.pole.1 ya cm lm high.eq d0x0 d1x1 d2x0 d3x0 d6x0 d8x1
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k14 11 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 h.pay.floor ay cm hg high.eq d0x0 d1x1 d1x2 d6x0
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·rcases h.highCash64 high.toHigh53 with ⟨d8x0,d8x1⟩|d8x0|⟨d8x0,d8x1,d8x2,d8x3⟩|⟨d8x0,d8x1,d8x2,d8x3⟩
          ·exact False.elim (FQ.f1 lp8bcc288117k0 1 d1x0 d8x0)
          ·exact False.elim (FQ.f1 lp8bcc288117k0 2 d5x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k14 12 ζ h.q.hc h.q.hi h.pay.pole.1 ay high.eq d0x0 d1x1 d2x0 d3x0 d5x0 d6x0 d7x0 d8x2 d8x3
          ·rcases step53 i (0) with d9x0|d9x0
           ·rcases step53 p (663) with d10x0|d10x0
            ·exact False.elim (FQ.f9 lp8bcc288117k8 1 h.pay.floor high.eq high.w5 d1x1 d2x0 d6x0 d7x0 d8x3 d9x0 d10x0)
            ·rcases step53 a (140) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (69) with d12x0|d12x0
              ·rcases step53 w (744) with d13x0|d13x0
               ·rcases splitGap53 h.q.hp (by decide) (208) with d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (67) with d15x0|d15x0
                 ·rcases step53 k (441) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k14 13 ζ h.q.hc h.pay.pole.1 ay high.eq high.w5 d0x0 d1x1 d2x0 d3x0 d6x0 d7x0 d8x3 d9x0 d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k14 14 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 ay high.eq high.w5 d0x0 d2x0 d3x0 d7x0 d8x3 d15x0 d16x0
                 ·rcases step53 k (441) with d16x0|d16x0
                  ·exact False.elim (FQ.f9 lp8bcc288117k8 2 ya high.eq high.w5 d1x1 d2x0 d6x0 d7x0 d9x0 d15x0 d16x0)
                  ·rcases step53 p (696) with d17x0|d17x0
                   ·exact False.elim (FQ.f9 lp8bcc288117k8 3 h.q.he.2 high.eq high.w5 d2x0 d7x0 d8x3 d9x0 d14x0 d16x0 d17x0)
                   ·rcases step53 w (743) with d18x0|d18x0
                    ·rcases step53 p (699) with d19x0|d19x0
                     ·exact False.elim (FQ.f9 lp8bcc288117k8 4 h.q.he.2 hg high.eq d2x0 d6x0 d8x3 d9x0 d16x0 d18x0 d19x0)
                     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k14 15 ζ h.q.hc h.q.hi h.pay.pole.1 ya hg high.eq d0x0 d2x0 d3x0 d14x0 d15x0 d16x0 d18x0 d19x0
                    ·exact False.elim (FQ.f5 lp8bcc288117k4 0 h.q.he.2 high.w5 d7x0 d9x0 d14x0 d18x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 0 ζ h.q.hc h.q.hi h.pay.pole.1 ay hg high.eq d0x0 d1x1 d2x0 d3x0 d6x0 d8x3 d13x0 d14x0
               ·exact False.elim (FQ.f8 lp8bcc288117k7 2 ay high.eq high.w5 d1x1 d2x0 d7x0 d9x0 d12x0 d13x0)
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact False.elim (FQ.f3 lp8bcc288117k2 0 h.q.hi d1x1 d2x0 d13x0)
               ·rcases step53 k (442) with d14x0|d14x0
                ·exact False.elim (FQ.f8 lp8bcc288117k7 3 ya high.eq high.w5 d6x0 d7x0 d9x0 d12x0 d13x0 d14x0)
                ·rcases step53 p (680) with d15x0|d15x0
                 ·exact False.elim (FQ.f9 lp8bcc288117k8 5 h.q.he.2 high.eq high.w5 d2x0 d7x0 d8x3 d9x0 d11x0 d14x0 d15x0)
                 ·rcases step53 r (419) with d16x0|d16x0
                  ·exact False.elim (FQ.f7 lp8bcc288117k6 0 ya hg high.eq high.w5 d9x0 d12x0 d13x0 d16x0)
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 1 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 high.eq d0x0 d2x0 d3x0 d6x0 d7x0 d8x3 d11x0 d12x0 d16x0
             ·rcases splitGap53 h.q.hp (by decide) (209) with d12x0|d12x0
              ·exact False.elim (FQ.f6 lp8bcc288117k5 1 h.q.he.2 hg high.eq high.w5 d9x0 d11x0 d12x0)
              ·rcases step53 k (442) with d13x0|d13x0
               ·exact False.elim (FQ.f7 lp8bcc288117k6 1 high.w5 d1x1 d2x0 d6x0 d7x0 d9x0 d12x0 d13x0)
               ·rcases step53 p (668) with d14x0|d14x0
                ·rcases step53 w (746) with d15x0|d15x0
                 ·exact False.elim (FQ.f9 lp8bcc288117k8 6 h.pay.floor high.eq d1x1 d2x0 d7x0 d9x0 d12x0 d13x0 d14x0 d15x0)
                 ·rcases splitGap53 h.q.hp (by decide) (210) with d16x0|d16x0
                  ·exact False.elim (FQ.f5 lp8bcc288117k4 1 h.q.he.2 high.w5 d7x0 d9x0 d15x0 d16x0)
                  ·rcases step53 a (146) with d17x0|d17x0
                   ·exact False.elim (FQ.f9 lp8bcc288117k8 7 h.pay.floor high.eq d1x1 d2x0 d6x0 d7x0 d9x0 d14x0 d16x0 d17x0)
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 2 ζ h.q.hc h.pay.pole.1 h.pay.floor ay high.eq high.w5 d0x0 d1x1 d2x0 d3x0 d7x0 d9x0 d13x0 d17x0
                ·rcases step53 e (0) with d15x0|d15x0
                 ·exact False.elim (FQ.f3 lp8bcc288117k2 0 h.q.hi d1x1 d2x0 d15x0)
                 ·rcases step53 w (746) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 3 ζ h.q.hc h.q.hi h.pay.pole.1 h.pay.floor ay high.eq d0x0 d2x0 d3x0 d7x0 d12x0 d13x0 d15x0 d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 4 ζ h.q.hc h.q.hi h.pay.pole.1 ay high.eq high.w5 d0x0 d2x0 d3x0 d7x0 d13x0 d14x0 d15x0 d16x0
           ·exact False.elim (FQ.f3 lp8bcc288117k2 1 h.q.he.2 d1x1 d2x0 d9x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 5 ζ h.q.hi h.so h.pay.pos h.pay.pole.1 ay lm high.eq d0x0 d1x1 d2x0 d3x0 d5x0 d7x0 d7x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 6 ζ h.q.hi h.so h.pay.pos h.pay.pole.1 ay lm high.eq d0x0 d1x1 d2x0 d3x0 d5x0 d7x0 d7x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 7 ζ h.q.hi h.so h.pay.pos h.pay.pole.1 ay cm lm high.eq d0x0 d1x1 d2x0 d3x0 d5x0 d7x1
     ·exact False.elim (FQ.f4 lp8bcc288117k3 0 h.q.he.2 h.bi d1x1 d2x0 d3x0)
    ·exact False.elim (FQ.f6 lp8bcc288117k5 2 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
   ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
    ·exact False.elim (FQ.f7 lp8bcc288117k6 2 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d1x1 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact False.elim (FQ.f8 lp8bcc288117k7 4 h.q.hv.1 ay ie lm high.eq d1x1 d3x0)
     ·rcases step53 k (341) with d4x0|d4x0
      ·rcases step53 w (684) with d5x0|d5x0
       ·exact False.elim (FQ.f9 lp8bcc288117k8 8 h.q.hv.1 h.b0 h.so hg ie high.eq d1x1 d2x0 d4x0 d5x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·exact False.elim (FQ.f8 lp8bcc288117k7 5 h.q.hv.1 ay ie high.eq high.w5 d2x0 d5x0 d6x0 d7x0)
         ·exact False.elim (FQ.f9 lp8bcc288117k8 9 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so ie high.eq d1x1 d4x0 d7x0)
         ·exact False.elim (FQ.f9 lp8bcc288117k8 10 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so ie high.eq d1x1 d4x0 d7x0)
         ·exact False.elim (FQ.f9 lp8bcc288117k8 11 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so ie high.eq d1x1 d4x0 d7x0)
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f9 lp8bcc288117k8 12 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d1x1 d4x0 d7x0)
         ·exact False.elim (FQ.f9 lp8bcc288117k8 13 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so ie lm high.w5 d4x0 d7x0)
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 8 ζ h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 ay cm hg ie high.eq d0x0 d1x1 d1x3 d6x0
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 9 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 ay ie high.eq high.w5 d0x0 d1x3 d2x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 10 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ya ie lm high.eq d0x0 d3x0 d7x0 d7x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 11 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ya ie lm high.eq d0x0 d3x0 d7x0 d7x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 12 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ya cm ie lm high.eq d0x0 d3x0 d7x1
       ·exact False.elim (FQ.f6 lp8bcc288117k5 3 ie high.w2 d1x1 d5x0 d5x1)
   ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
    ·exact False.elim (FQ.f7 lp8bcc288117k6 2 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d1x1 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact False.elim (FQ.f8 lp8bcc288117k7 4 h.q.hv.1 ay ie lm high.eq d1x1 d3x0)
     ·rcases step53 k (341) with d4x0|d4x0
      ·rcases step53 w (684) with d5x0|d5x0
       ·exact False.elim (FQ.f9 lp8bcc288117k8 8 h.q.hv.1 h.b0 h.so hg ie high.eq d1x1 d2x0 d4x0 d5x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·exact False.elim (FQ.f8 lp8bcc288117k7 5 h.q.hv.1 ay ie high.eq high.w5 d2x0 d5x0 d6x0 d7x0)
         ·exact False.elim (FQ.f9 lp8bcc288117k8 9 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so ie high.eq d1x1 d4x0 d7x0)
         ·exact False.elim (FQ.f9 lp8bcc288117k8 10 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so ie high.eq d1x1 d4x0 d7x0)
         ·exact False.elim (FQ.f9 lp8bcc288117k8 11 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so ie high.eq d1x1 d4x0 d7x0)
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f9 lp8bcc288117k8 12 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d1x1 d4x0 d7x0)
         ·exact False.elim (FQ.f9 lp8bcc288117k8 13 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so ie lm high.w5 d4x0 d7x0)
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 8 ζ h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 ay cm hg ie high.eq d0x0 d1x1 d1x3 d6x0
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 9 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 ay ie high.eq high.w5 d0x0 d1x3 d2x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 10 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ya ie lm high.eq d0x0 d3x0 d7x0 d7x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 11 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ya ie lm high.eq d0x0 d3x0 d7x0 d7x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 12 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ya cm ie lm high.eq d0x0 d3x0 d7x1
       ·exact False.elim (FQ.f6 lp8bcc288117k5 3 ie high.w2 d1x1 d5x0 d5x1)
  ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
   ·exact False.elim (FQ.f1 lp8bcc288117k0 0 d0x1 d1x0)
   ·rcases step53 r (342) with d2x0|d2x0
    ·exact False.elim (FQ.f6 lp8bcc288117k5 4 h.q.hv.1 h.q.hv.2 hg ie lm d0x2 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (171) with d4x0|d4x0
      ·rcases step53 T (2) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact False.elim (FQ.f9 lp8bcc288117k8 14 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d0x2 d4x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 13 ζ h.q.he.2 h.q.hv.1 h.bi ay cm ie lm high.eq d0x0 d0x2 d1x1 d4x0 d5x0 d6x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact False.elim (FQ.f9 lp8bcc288117k8 14 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d0x2 d4x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 14 ζ h.q.he.2 h.q.hv.1 h.bi h.pay.floor ay cm ie lm high.eq d0x0 d0x2 d1x1 d4x0 d6x0
      ·rcases step53 k (341) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k15 15 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos ay cm hg ie high.eq d0x0 d0x2 d1x1 d6x0
        ·exact False.elim (FQ.f9 lp8bcc288117k8 15 h.q.hv.1 h.q.hv.2 h.b0 h.so ie lm high.w5 d0x2 d5x0 d6x0)
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k16 0 ζ h.q.hc h.q.he.1 h.q.hi h.bi uv ay high.eq d0x0 d1x1 d3x0 d5x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k16 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi uv ay high.eq d0x0 d1x1 d3x0 d4x0 d6x0 d7x0 d8x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k16 2 ζ h.q.hc h.q.he.1 h.bi h.pay.floor uv ay ie high.eq d0x0 d1x1 d3x0 d5x0 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k16 3 ζ h.q.hc h.q.he.1 h.bi h.pay.floor uv ay ie high.eq d0x0 d1x1 d3x0 d4x0 d6x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k16 4 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos ay ie lm high.eq d0x0 d0x2 d1x1 d6x0 d6x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k16 5 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos ay ie lm high.eq d0x0 d0x2 d1x1 d6x0 d6x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k16 6 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos ay cm ie lm high.eq d0x0 d0x2 d1x1 d6x1
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·rcases step53 e (0) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (171) with d6x0|d6x0
        ·exact False.elim (FQ.f2 lp8bcc288117k1 4 d2x0 d5x0 d6x0)
        ·rcases step53 k (342) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k16 7 ζ h.q.hv.1 h.bi h.so h.pay.pos um ya cm hg ie high.eq d0x1 d3x0 d5x0 d8x0
          ·exact False.elim (FQ.f9 lp8bcc288117k9 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ie lm high.w5 d0x2 d7x0 d8x0)
         ·rcases h.bucket hg with d8x0|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩
          ·rcases splitGap53 h.q.hp (by decide) (172) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact False.elim (FQ.f6 lp8bcc288117k5 5 hg high.eq d0x2 d5x0 d7x0 d9x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k16 8 ζ h.q.hc h.q.he.1 h.bi uv ay ie high.eq high.w5 d0x0 d1x1 d4x0 d6x0 d8x0 d10x0
           ·rcases step53 k (343) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d11x0|d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k16 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi uv ay high.eq d0x0 d1x1 d4x0 d7x0 d8x0 d11x0 d12x0
              ·exact False.elim (FQ.f7 lp8bcc288117k6 3 h.q.hv.1 h.q.hv.2 ie high.w5 d8x0 d9x0 d10x0 d12x0)
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k16 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so uv ay high.eq d0x0 d1x1 d4x0 d7x0 d8x0 d12x0
              ·exact False.elim (FQ.f7 lp8bcc288117k6 3 h.q.hv.1 h.q.hv.2 ie high.w5 d8x0 d9x0 d10x0 d12x0)
            ·rcases step53 r (347) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (173) with d12x0|d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·exact False.elim (FQ.f5 lp8bcc288117k4 2 hg high.eq d0x2 d10x0 d11x0 d13x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k16 11 ζ h.q.hc h.q.he.1 h.bi uv ay ie high.eq high.w5 d0x0 d1x1 d4x0 d8x0 d9x0 d13x0
              ·exact False.elim (FQ.f2 lp8bcc288117k1 5 h.q.he.1 d11x0 d12x0)
             ·rcases step53 w (688) with d12x0|d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d13x0|d13x0
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k16 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi uv ay high.eq d0x0 d1x1 d4x0 d8x0 d10x0 d13x0 d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k16 13 ζ h.q.hc h.q.he.1 h.q.hi h.bi uv ay high.eq d0x0 d1x1 d4x0 d8x0 d11x0 d13x0 d14x0
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k16 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi uv ay high.eq d0x0 d1x1 d4x0 d8x0 d10x0 d12x0 d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k16 15 ζ h.q.hc h.q.he.1 h.q.hi h.bi uv high.eq d0x0 d1x1 d4x0 d8x0 d11x0 d12x0 d13x0 d14x0
              ·rcases step53 k (344) with d13x0|d13x0
               ·exact False.elim (FQ.f6 lp8bcc288117k5 6 h.q.hv.1 h.b0 h.so ie d5x0 d12x0 d13x0)
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d14x0|d14x0
                ·rcases step53 r (349) with d15x0|d15x0
                 ·rcases splitGap53 h.q.hp (by decide) (174) with d16x0|d16x0
                  ·exact False.elim (FQ.f6 lp8bcc288117k5 7 h.q.hv.1 ie high.w5 d5x0 d8x0 d12x0 d16x0)
                  ·exact False.elim (FQ.f2 lp8bcc288117k1 6 h.q.he.1 d15x0 d16x0)
                 ·rcases splitMultiple53 hb0 (by decide) (2) with d16x0|d16x0
                  ·exact False.elim (FQ.f6 lp8bcc288117k5 8 ay high.eq d8x0 d12x0 d13x0 d14x0 d16x0)
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k17 0 ζ h.q.hc h.q.he.1 h.q.hi h.bi uv ay high.eq d0x0 d1x1 d4x0 d8x0 d14x0 d15x0 d16x0
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k17 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so uv ay high.eq d0x0 d1x1 d4x0 d8x0 d13x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k17 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi ya ie high.eq high.w5 d0x0 d1x1 d4x0 d8x0 d14x0 d15x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k17 3 ζ h.q.hv.1 h.bi h.so h.pay.pos um ya ie high.eq high.w5 d0x1 d3x0 d5x0 d8x0 d8x1
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k17 4 ζ h.q.hv.1 h.bi h.so h.pay.pos um ya ie high.eq high.w5 d0x1 d3x0 d5x0 d8x0 d8x1
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k17 5 ζ h.q.hv.1 h.bi h.so h.pay.pos um ya cm ie high.eq high.w5 d0x1 d3x0 d5x0 d8x1
       ·rcases step53 k (341) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k17 6 ζ h.q.hv.1 h.bi h.so ya cm hg ie high.eq d0x0 d1x1 d3x0 d4x0 d5x0 d7x0
         ·exact False.elim (FQ.f9 lp8bcc288117k8 15 h.q.hv.1 h.q.hv.2 h.b0 h.so ie lm high.w5 d0x2 d6x0 d7x0)
        ·rcases step53 p (1) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k17 7 ζ h.q.hi h.q.hv.1 h.bi h.so cm high.eq d0x0 d1x1 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
          ·rcases h.bucket hg with d9x0|⟨d9x0,d9x1⟩|⟨d9x0,d9x1⟩|⟨d9x0,d9x1⟩
           ·exact False.elim (FQ.f11 lp8bcc288117k10 0 h.q.hv.1 ie high.eq high.w5 d0x0 d0x2 d1x1 d4x0 d5x0 d7x0 d8x0 d9x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k17 8 ζ h.q.hv.1 h.so ya ie lm high.eq d0x0 d1x1 d3x0 d4x0 d5x0 d7x0 d9x0 d9x1
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k17 9 ζ h.q.hv.1 h.so ya ie lm high.eq d0x0 d1x1 d3x0 d4x0 d5x0 d7x0 d9x0 d9x1
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k17 10 ζ h.q.hv.1 h.so ya cm ie high.eq high.w5 d0x0 d1x1 d3x0 d4x0 d5x0 d7x0 d9x1
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k17 11 ζ h.q.hi h.bi h.so uv ay cm hg high.eq d0x0 d1x1 d4x0 d5x0 d6x0 d8x0
          ·rcases h.bucket hg with d9x0|⟨d9x0,d9x1⟩|⟨d9x0,d9x1⟩|⟨d9x0,d9x1⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k17 12 ζ h.q.hc h.bi uv ie high.eq high.w5 d0x0 d1x1 d2x0 d3x0 d4x0 d5x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k17 13 ζ h.q.hv.1 h.bi h.so ya ie lm high.eq d0x0 d1x1 d3x0 d4x0 d5x0 d9x0 d9x1
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k17 14 ζ h.q.hv.1 h.bi h.so ya ie lm high.eq d0x0 d1x1 d3x0 d4x0 d5x0 d9x0 d9x1
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k17 15 ζ h.q.hv.1 h.bi h.so ya cm ie high.eq high.w5 d0x0 d1x1 d3x0 d4x0 d5x0 d9x1
      ·rcases step53 k (341) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (171) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f9 lp8bcc288117k8 14 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d0x2 d6x0 d7x0)
         ·exact False.elim (FQ.f8 lp8bcc288117k7 6 h.q.he.2 h.q.hv.1 h.q.hv.2 lm high.w5 d0x2 d5x0 d6x0 d7x0)
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k18 0 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos um ya cm hg ie high.eq d3x0 d4x0 d7x0
         ·exact False.elim (FQ.f9 lp8bcc288117k8 15 h.q.hv.1 h.q.hv.2 h.b0 h.so ie lm high.w5 d0x2 d5x0 d7x0)
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k18 1 ζ h.q.he.1 h.bi h.so h.pay.floor uv ay cm hg ie high.eq d0x0 d1x1 d5x0 d6x0
        ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k18 2 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.floor ie high.eq high.w5 d0x0 d1x1 d2x0 d3x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k18 3 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos um ya ie high.eq high.w5 d3x0 d4x0 d7x0 d7x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k18 4 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos um ya ie high.eq high.w5 d3x0 d4x0 d7x0 d7x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8bcc288117k18 5 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos um ya cm ie high.eq high.w5 d3x0 d4x0 d7x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x443p0r11

section ProofsLocalPay71PriceProofE6463x328p0r1
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp33fa36e064r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp33fa36e064r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp33fa36e064r2:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 0)
private noncomputable def lp33fa36e064r3:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp33fa36e064r4:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp33fa36e064r5:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp33fa36e064r6:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp33fa36e064r7:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp33fa36e064r8:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 1)
private noncomputable def lp33fa36e064r9:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 42))
private noncomputable def lp33fa36e064r10:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 0)
private noncomputable def lp33fa36e064r11:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 43))
private noncomputable def lp33fa36e064r12:FQ.R:=.le (.add (.k 87) (.k 1)) (.v 1)
private noncomputable def lp33fa36e064r13:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 43))
private noncomputable def lp33fa36e064r14:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp33fa36e064r15:FQ.R:=.le (.add (.k 39) (.k 1)) (.v 0)
private noncomputable def lp33fa36e064r16:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 19))
private noncomputable def lp33fa36e064r17:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp33fa36e064r18:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp33fa36e064r19:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp33fa36e064r20:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 1)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp33fa36e064r21:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp33fa36e064r22:FQ.R:=.le (.v 3) (.k 102)
private noncomputable def lp33fa36e064r23:FQ.R:=.le (.mul (2) (.add (.k 50) (.k 1))) (.sub (.v 3) (.v 1))
private noncomputable def lp33fa36e064r24:FQ.R:=.le (.v 3) (.k 104)
private noncomputable def lp33fa36e064r25:FQ.R:=.le (.mul (2) (.add (.k 51) (.k 1))) (.sub (.v 3) (.v 1))
private noncomputable def lp33fa36e064r26:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp33fa36e064r27:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp33fa36e064r28:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp33fa36e064r29:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp33fa36e064r30:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp33fa36e064r31:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def lp33fa36e064r32:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 1)) (.v 4))
private noncomputable def lp33fa36e064r33:FQ.R:=.le (.v 3) (.k 154)
private noncomputable def lp33fa36e064r34:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 50))
private noncomputable def lp33fa36e064r35:FQ.R:=.le (.k 128) (.v 1)
private noncomputable def lp33fa36e064r36:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lp33fa36e064r37:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 2))) (.mul (128) (.k 2))
private noncomputable def lp33fa36e064r38:FQ.R:=.le (.add (.k 76) (.k 1)) (.v 4)
private noncomputable def lp33fa36e064r39:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 3))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp33fa36e064r40:FQ.R:=.eq (.v 2) (.k 128)
private noncomputable def lp33fa36e064r41:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lp33fa36e064r42:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 50))
private noncomputable def lp33fa36e064r43:FQ.R:=.le (.add (.k 183) (.k 1)) (.v 1)
private noncomputable def lp33fa36e064r44:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp33fa36e064r45:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def lp33fa36e064r46:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 3))
private noncomputable def lp33fa36e064r47:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp33fa36e064r48:FQ.R:=.le (.v 4) (.k 86)
private noncomputable def lp33fa36e064r49:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp33fa36e064r50:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp33fa36e064r51:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp33fa36e064r52:FQ.R:=.eq (.v 5) (.mul (3) (.k 128))
private noncomputable def lp33fa36e064r53:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 127))
private noncomputable def lp33fa36e064r54:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lp33fa36e064r55:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lp33fa36e064r56:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp33fa36e064r57:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 42))
private noncomputable def lp33fa36e064r58:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp33fa36e064r59:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp33fa36e064r60:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 51))
private noncomputable def lp33fa36e064r61:FQ.R:=.le (.add (.k 31) (.k 1)) (.v 3)
private noncomputable def lp33fa36e064r62:FQ.R:=.le (.add (.k 39) (.k 1)) (.v 3)
private noncomputable def lp33fa36e064r63:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 53))
private noncomputable def lp33fa36e064r64:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp33fa36e064r65:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp33fa36e064r66:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp33fa36e064r67:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp33fa36e064r68:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lp33fa36e064r69:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 5))
private noncomputable def lp33fa36e064r70:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 3)) (.k 1)) (.v 0)) (.v 1)) (.k 0)
private noncomputable def lp33fa36e064r71:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 5) (.v 0))
private noncomputable def lp33fa36e064r72:FQ.R:=.eq (.v 4) (.k 128)
private noncomputable def lp33fa36e064r73:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 0))
private noncomputable def lp33fa36e064r74:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def lp33fa36e064r75:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 1)))
private noncomputable def lp33fa36e064r76:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 3)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def lp33fa36e064r77:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def lp33fa36e064r78:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp33fa36e064r79:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lp33fa36e064r80:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lp33fa36e064r81:FQ.R:=.le (.v 6) (.k 85)
private noncomputable def lp33fa36e064r82:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 3)))
private noncomputable def lp33fa36e064r83:FQ.R:=.le (.v 6) (.k 86)
private noncomputable def lp33fa36e064r84:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 5)
private noncomputable def lp33fa36e064r85:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp33fa36e064r86:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 5)
private noncomputable def lp33fa36e064r87:FQ.R:=.le (.v 4) (.k 154)
private noncomputable def lp33fa36e064r88:FQ.R:=.le (.mul (2) (.add (.k 50) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lp33fa36e064r89:FQ.R:=.le (.v 3) (.k 76)
private noncomputable def lp33fa36e064r90:FQ.R:=.le (.mul (128) (.add (.k 1) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 6)) (.v 4)))
private noncomputable def lp33fa36e064r91:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 2))) (.mul (2) (.v 3))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp33fa36e064r92:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lp33fa36e064r93:FQ.R:=.eq (.v 1) (.k 128)
private noncomputable def lp33fa36e064r94:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 2)) (.v 0)))
private noncomputable def lp33fa36e064r95:FQ.R:=.le (.v 6) (.k 109)
private noncomputable def lp33fa36e064r96:FQ.R:=.le (.mul (2) (.add (.k 48) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def lp33fa36e064r97:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lp33fa36e064r98:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def lp33fa36e064r99:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 5))
private noncomputable def lp33fa36e064r100:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp33fa36e064r101:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp33fa36e064r102:FQ.R:=.le (.mul (2) (.add (.k 14) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp33fa36e064r103:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 50))
private noncomputable def lp33fa36e064r104:FQ.R:=.le (.mul (2) (.add (.k 17) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp33fa36e064r105:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 52))
private noncomputable def lp33fa36e064r106:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 2)) (.v 5)) (.v 4))
private noncomputable def lp33fa36e064r107:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def lp33fa36e064r108:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 42))
private noncomputable def lp33fa36e064r109:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lp33fa36e064r110:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp33fa36e064r111:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp33fa36e064r112:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp33fa36e064r113:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp33fa36e064r114:FQ.R:=.le (.v 7) (.k 85)
private noncomputable def lp33fa36e064r115:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (128) (.k 2))
private noncomputable def lp33fa36e064r116:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 7)) (.mul (2) (.v 0)))
private noncomputable def lp33fa36e064r117:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 3)) (.k 1)) (.v 6)) (.v 1)) (.sub (.add (.mul (3) (.v 6)) (.v 7)) (.mul (2) (.v 0)))
private noncomputable def lp33fa36e064r118:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp33fa36e064r119:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def lp33fa36e064r120:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lp33fa36e064r121:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 7))
private noncomputable def lp33fa36e064r122:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 3))) (.k 2))
private noncomputable def lp33fa36e064r123:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 7) (.v 4))
private noncomputable def lp33fa36e064r124:FQ.R:=.eq (.v 6) (.k 128)
private noncomputable def lp33fa36e064r125:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 5)
private noncomputable def lp33fa36e064r126:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lp33fa36e064r127:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lp33fa36e064r128:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lp33fa36e064r129:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 7)) (.k 1)) (.v 4)) (.v 1)) (.k 0)
private noncomputable def lp33fa36e064r130:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp33fa36e064r131:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lp33fa36e064r132:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp33fa36e064r133:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 43))
private noncomputable def lp33fa36e064r134:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (128) (.k 2))
private noncomputable def lp33fa36e064r135:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 51))
private noncomputable def lp33fa36e064r136:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp33fa36e064r137:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 2)) (.mul (2) (.v 1)))
private noncomputable def lp33fa36e064r138:FQ.R:=.le (.v 7) (.k 2)
private noncomputable def lp33fa36e064r139:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def lp33fa36e064r140:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 4))
private noncomputable def lp33fa36e064r141:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp33fa36e064r142:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 7)) (.mul (2) (.v 6)))
private noncomputable def lp33fa36e064r143:FQ.R:=.eq (.v 3) (.k 128)
private noncomputable def lp33fa36e064r144:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 8) (.v 4)) (.v 2)))
private noncomputable def lp33fa36e064r145:FQ.R:=.le (.mul (2) (.add (.k 13) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp33fa36e064r146:FQ.R:=.le (.v 8) (.k 109)
private noncomputable def lp33fa36e064r147:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lp33fa36e064r148:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp33fa36e064r149:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5))))) (.mul (2) (.v 8))
private noncomputable def lp33fa36e064r150:FQ.R:=.le (.add (.k 109) (.k 1)) (.v 7)
private noncomputable def lp33fa36e064r151:FQ.R:=.le (.v 8) (.k 196)
private noncomputable def lp33fa36e064r152:FQ.R:=.le (.mul (2) (.add (.k 17) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp33fa36e064r153:FQ.R:=.le (.v 8) (.k 110)
private noncomputable def lp33fa36e064r154:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lp33fa36e064r155:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lp33fa36e064r156:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp33fa36e064r157:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 8)) (.mul (2) (.v 2)))
private noncomputable def lp33fa36e064r158:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lp33fa36e064r159:FQ.R:=.le (.add (.k 110) (.k 1)) (.v 0)
private noncomputable def lp33fa36e064r160:FQ.R:=.le (.v 5) (.k 141)
private noncomputable def lp33fa36e064r161:FQ.R:=.le (.v 3) (.k 39)
private noncomputable def lp33fa36e064r162:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def lp33fa36e064r163:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def lp33fa36e064r164:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def lp33fa36e064r165:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 4)) (.k 1)) (.v 6)) (.v 7)) (.k 0)
private noncomputable def lp33fa36e064r166:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def lp33fa36e064r167:FQ.R:=.le (.v 3) (.k 85)
private noncomputable def lp33fa36e064r168:FQ.R:=.le (.v 4) (.k 172)
private noncomputable def lp33fa36e064r169:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp33fa36e064r170:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 6)
private noncomputable def lp33fa36e064r171:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (128) (.k 2))
private noncomputable def lp33fa36e064r172:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def lp33fa36e064r173:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 7)
private noncomputable def lp33fa36e064r174:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 8)) (.v 5)) (.v 9))
private noncomputable def lp33fa36e064r175:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 9)) (.v 4)) (.k 1)) (.v 7)) (.v 5)) (.k 0)
private noncomputable def lp33fa36e064r176:FQ.R:=.eq (.v 8) (.mul (3) (.k 128))
private noncomputable def lp33fa36e064r177:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def lp33fa36e064r178:FQ.R:=.le (.v 3) (.k 255)
private noncomputable def lp33fa36e064r179:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 0) (.v 4))) (.v 5))
private noncomputable def lp33fa36e064r180:FQ.R:=.le (.mul (5) (.v 6)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 3))) (.mul (2) (.v 5))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp33fa36e064r181:FQ.R:=.le (.k 1) (.v 7)
private noncomputable def lp33fa36e064r182:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 6))) (.v 0)) (.v 5))) (.mul (4) (.v 9))) (.mul (10) (.v 7))) (.mul (48) (.v 4))) (.k 28)) (.v 10)
private noncomputable def lp33fa36e064r183:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp33fa36e064r184:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 5)
private noncomputable def lp33fa36e064r185:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 7))) (.mul (4) (.k 0))
private noncomputable def lp33fa36e064r186:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 8)
private noncomputable def lp33fa36e064r187:FQ.R:=.le (.v 10) (.k 1)
private noncomputable def lp33fa36e064r188:FQ.R:=.le (.v 3) (.k 87)
private noncomputable def lp33fa36e064r189:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def lp33fa36e064r190:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.v 6)) (.v 8))) (.mul (18) (.v 9))) (.mul (10) (.v 10))) (.v 11)
private noncomputable def lp33fa36e064r191:FQ.R:=.le (.k 1) (.v 10)
private noncomputable def lp33fa36e064r192:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.v 6)) (.v 8))) (.mul (4) (.v 9))) (.mul (10) (.v 10))) (.mul (48) (.v 2))) (.k 28)) (.v 11)
private noncomputable def lp33fa36e064r193:FQ.R:=.eq (.v 5) (.k 128)
private noncomputable def lp33fa36e064r194:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 8)
private noncomputable def lp33fa36e064r195:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 10))) (.mul (4) (.k 0))
private noncomputable def lp33fa36e064r196:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 3)
private noncomputable def lp33fa36e064r197:FQ.R:=.le (.v 11) (.k 1)
private noncomputable def lp33fa36e064r198:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 7) (.v 8))
private noncomputable def lp33fa36e064r199:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (20000003000) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-19999997000) (.v 2))) (.mul (4735982168) (.v 3))) (.mul (10331910945) (.sub (.v 4) (.v 5)))) (.mul (-15067892713) (.v 6))) (.mul (-9310321595) (.sub (.v 7) (.v 5)))) (.mul (937943834) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (3552750476) (.v 11))) (.mul (553225629) (.v 12))) (.mul (200) (.v 10))) (.k 0)
private noncomputable def lp33fa36e064r200:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp33fa36e064r201:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp33fa36e064r202:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp33fa36e064r203:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp33fa36e064r204:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def lp33fa36e064r205:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def lp33fa36e064r206:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp33fa36e064r207:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp33fa36e064r208:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def lp33fa36e064r209:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp33fa36e064r210:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp33fa36e064r211:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lp33fa36e064r212:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp33fa36e064r213:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp33fa36e064r214:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp33fa36e064r215:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def lp33fa36e064r216:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp33fa36e064r217:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lp33fa36e064r218:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp33fa36e064r219:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lp33fa36e064r220:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp33fa36e064r221:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def lp33fa36e064r222:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp33fa36e064r223:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp33fa36e064r224:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def lp33fa36e064r225:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 0))
private noncomputable def lp33fa36e064r226:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp33fa36e064r227:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp33fa36e064r228:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp33fa36e064r229:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp33fa36e064r230:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp33fa36e064r231:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 8))
private noncomputable def lp33fa36e064r232:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp33fa36e064r233:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def lp33fa36e064r234:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 8)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 12))
private noncomputable def lp33fa36e064r235:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 8)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 12))
private noncomputable def lp33fa36e064r236:FQ.R:=.le (.v 8) (.k 2)
private noncomputable def lp33fa36e064r237:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 8)
private noncomputable def lp33fa36e064r238:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def lp33fa36e064r239:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp33fa36e064r240:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 12) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp33fa36e064r241:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp33fa36e064r242:FQ.R:=.le (.k 128) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp33fa36e064r243:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp33fa36e064r244:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp33fa36e064r245:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lp33fa36e064r246:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (20000003000) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-19999997000) (.v 2))) (.mul (4735982168) (.v 3))) (.mul (10331910945) (.sub (.v 4) (.v 5)))) (.mul (-15067892713) (.v 6))) (.mul (-9310321595) (.sub (.v 7) (.v 5)))) (.mul (937943834) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (3552750476) (.v 11))) (.mul (20000000120) (.v 6))) (.mul (553225629) (.v 12))) (.mul (200) (.v 10))) (.mul (200) (.v 13))) (.k 0)
private noncomputable def lp33fa36e064r247:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def lp33fa36e064r248:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp33fa36e064r249:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.k 0))
private noncomputable def lp33fa36e064r250:FQ.R:=.le (.mul (128) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp33fa36e064r251:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp33fa36e064r252:FQ.R:=.le (.sub (.v 13) (.k 128)) (.v 11)
private noncomputable def lp33fa36e064r253:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 4))
private noncomputable def lp33fa36e064r254:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp33fa36e064r255:FQ.R:=.le (.v 4) (.k 85)
private noncomputable def lp33fa36e064r256:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp33fa36e064r257:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 12)
private noncomputable def lp33fa36e064r258:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def lp33fa36e064r259:FQ.R:=.le (.v 7) (.k 154)
private noncomputable def lp33fa36e064r260:FQ.R:=.le (.mul (2) (.add (.k 50) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp33fa36e064r261:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.k 2))
private noncomputable def lp33fa36e064r262:FQ.R:=.le (.add (.k 76) (.k 1)) (.v 3)
private noncomputable def lp33fa36e064r263:FQ.R:=.eq (.v 13) (.k 128)
private noncomputable def lp33fa36e064r264:FQ.R:=.le (.add (.k 154) (.k 1)) (.v 7)
private noncomputable def lp33fa36e064r265:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def lp33fa36e064r266:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 13)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp33fa36e064r267:FQ.R:=.eq (.v 13) (.mul (2) (.k 128))
private noncomputable def lp33fa36e064r268:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def lp33fa36e064r269:FQ.R:=.eq (.v 13) (.mul (3) (.k 128))
private noncomputable def lp33fa36e064r270:FQ.R:=.le (.mul (2) (.v 13)) (.mul (3) (.v 11))
private noncomputable def lp33fa36e064r271:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def lp33fa36e064r272:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp33fa36e064r273:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 12)
private noncomputable def lp33fa36e064r274:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp33fa36e064r275:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 4)
private noncomputable def lp33fa36e064r276:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 1))
private noncomputable def lp33fa36e064r277:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 43))
private noncomputable def lp33fa36e064r278:FQ.R:=.le (.v 10) (.k 2)
private noncomputable def lp33fa36e064r279:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def lp33fa36e064r280:FQ.R:=.le (.mul (2) (.add (.k 51) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp33fa36e064r281:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 10)
private noncomputable def lp33fa36e064r282:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp33fa36e064r283:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def lp33fa36e064r284:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp33fa36e064r285:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 3)
private noncomputable def lp33fa36e064r286:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp33fa36e064r287:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.k 1))
private noncomputable def lp33fa36e064r288:FQ.R:=.le (.add (.k 102) (.k 1)) (.v 4)
private noncomputable def lp33fa36e064r289:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 51))
private noncomputable def lp33fa36e064r290:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp33fa36e064r291:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def lp33fa36e064r292:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def lp33fa36e064r293:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp33fa36e064r294:FQ.R:=.le (.v 12) (.k 373)
private noncomputable def lp33fa36e064r295:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 12)
private noncomputable def lp33fa36e064r296:FQ.R:=.le (.mul (2) (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp33fa36e064r297:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def lp33fa36e064r298:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp33fa36e064r299:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp33fa36e064r300:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp33fa36e064r301:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp33fa36e064r302:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp33fa36e064r303:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp33fa36e064r304:FQ.R:=.le (.v 8) (.k 20)
private noncomputable def lp33fa36e064r305:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 48))
private noncomputable def lp33fa36e064r306:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 8)
private noncomputable def lp33fa36e064r307:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 13))
private noncomputable def lp33fa36e064r308:FQ.R:=.le (.add (.k 109) (.k 1)) (.v 3)
private noncomputable def lp33fa36e064r309:FQ.R:=.le (.mul (2) (.add (.k 13) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp33fa36e064r310:FQ.R:=.le (.v 7) (.k 183)
private noncomputable def lp33fa36e064r311:FQ.R:=.le (.v 8) (.k 31)
private noncomputable def lp33fa36e064r312:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 17))
private noncomputable def lp33fa36e064r313:FQ.R:=.le (.add (.k 104) (.k 1)) (.v 4)
private noncomputable def lp33fa36e064r314:FQ.R:=.le (.mul (2) (.add (.k 52) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp33fa36e064r315:FQ.R:=.le (.v 8) (.k 38)
private noncomputable def lp33fa36e064r316:FQ.R:=.le (.mul (2) (.add (.k 53) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp33fa36e064r317:FQ.R:=.le (.add (.k 110) (.k 1)) (.v 3)
private noncomputable def lp33fa36e064r318:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 12)
private noncomputable def lp33fa36e064r319:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def lp33fa36e064r320:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 12)
private noncomputable def lp33fa36e064r321:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.k 1)
private noncomputable def lp33fa36e064r322:FQ.R:=.le (.add (.k 255) (.k 1)) (.v 3)
@[reducible] private noncomputable def lp33fa36e064c0:List FQ.C:=[⟨[lp33fa36e064r0,lp33fa36e064r1],[1,1]⟩,⟨[lp33fa36e064r1,lp33fa36e064r0],[1,1]⟩,⟨[lp33fa36e064r2,lp33fa36e064r3],[1,1]⟩]
private theorem lp33fa36e064k0:FQ.allOk 1 lp33fa36e064c0=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c1:List FQ.C:=[⟨[lp33fa36e064r4,lp33fa36e064r5,lp33fa36e064r6],[1,1,1]⟩,⟨[lp33fa36e064r0,lp33fa36e064r5,lp33fa36e064r7],[1,2,1]⟩,⟨[lp33fa36e064r3,lp33fa36e064r8,lp33fa36e064r9],[1,1,1]⟩,⟨[lp33fa36e064r10,lp33fa36e064r5,lp33fa36e064r11],[1,1,1]⟩,⟨[lp33fa36e064r3,lp33fa36e064r12,lp33fa36e064r13],[1,1,1]⟩,⟨[lp33fa36e064r14,lp33fa36e064r15,lp33fa36e064r16],[1,1,1]⟩]
private theorem lp33fa36e064k1:FQ.allOk 2 lp33fa36e064c1=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c2:List FQ.C:=[⟨[lp33fa36e064r3,lp33fa36e064r17,lp33fa36e064r5,lp33fa36e064r18],[3,1,1,2]⟩,⟨[lp33fa36e064r19,lp33fa36e064r20,lp33fa36e064r21,lp33fa36e064r5],[2,1,1,3]⟩]
private theorem lp33fa36e064k2:FQ.allOk 3 lp33fa36e064c2=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c3:List FQ.C:=[⟨[lp33fa36e064r19,lp33fa36e064r20,lp33fa36e064r21,lp33fa36e064r22,lp33fa36e064r23],[2,1,1,3,3]⟩,⟨[lp33fa36e064r19,lp33fa36e064r20,lp33fa36e064r21,lp33fa36e064r24,lp33fa36e064r25],[2,1,1,3,3]⟩,⟨[lp33fa36e064r3,lp33fa36e064r26,lp33fa36e064r27,lp33fa36e064r28,lp33fa36e064r29],[3,2,1,1,2]⟩]
private theorem lp33fa36e064k3:FQ.allOk 4 lp33fa36e064c3=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c4:List FQ.C:=[⟨[lp33fa36e064r3,lp33fa36e064r30,lp33fa36e064r31,lp33fa36e064r32,lp33fa36e064r33,lp33fa36e064r34],[1,1,2,-1,1,1]⟩,⟨[lp33fa36e064r19,lp33fa36e064r35,lp33fa36e064r36,lp33fa36e064r37,lp33fa36e064r38,lp33fa36e064r22],[2,4,-2,1,2,4]⟩,⟨[lp33fa36e064r3,lp33fa36e064r39,lp33fa36e064r40,lp33fa36e064r41,lp33fa36e064r42,lp33fa36e064r43],[2,1,4,5,4,5]⟩]
private theorem lp33fa36e064k4:FQ.allOk 5 lp33fa36e064c4=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c5:List FQ.C:=[⟨[lp33fa36e064r19,lp33fa36e064r44,lp33fa36e064r31,lp33fa36e064r45,lp33fa36e064r46,lp33fa36e064r47,lp33fa36e064r48],[3,2,4,1,1,3,6]⟩,⟨[lp33fa36e064r3,lp33fa36e064r30,lp33fa36e064r49,lp33fa36e064r50,lp33fa36e064r51,lp33fa36e064r52,lp33fa36e064r53],[5,3,3,3,1,-4,6]⟩,⟨[lp33fa36e064r3,lp33fa36e064r30,lp33fa36e064r31,lp33fa36e064r54,lp33fa36e064r55,lp33fa36e064r56,lp33fa36e064r57],[19,6,8,2,3,3,12]⟩,⟨[lp33fa36e064r3,lp33fa36e064r35,lp33fa36e064r58,lp33fa36e064r59,lp33fa36e064r60,lp33fa36e064r56,lp33fa36e064r61],[7,6,-5,1,9,5,5]⟩,⟨[lp33fa36e064r3,lp33fa36e064r35,lp33fa36e064r58,lp33fa36e064r59,lp33fa36e064r56,lp33fa36e064r62,lp33fa36e064r63],[7,6,-5,1,5,5,9]⟩,⟨[lp33fa36e064r3,lp33fa36e064r30,lp33fa36e064r64,lp33fa36e064r65,lp33fa36e064r66,lp33fa36e064r67],[2,1,1,1,-3,1]⟩,⟨[lp33fa36e064r19,lp33fa36e064r68,lp33fa36e064r69,lp33fa36e064r70,lp33fa36e064r71,lp33fa36e064r72,lp33fa36e064r73],[4,2,1,1,3,2,2]⟩,⟨[lp33fa36e064r74,lp33fa36e064r75,lp33fa36e064r76,lp33fa36e064r77,lp33fa36e064r67],[1,1,1,-5,1]⟩]
private theorem lp33fa36e064k5:FQ.allOk 6 lp33fa36e064c5=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c6:List FQ.C:=[⟨[lp33fa36e064r19,lp33fa36e064r44,lp33fa36e064r78,lp33fa36e064r79,lp33fa36e064r72,lp33fa36e064r80,lp33fa36e064r81,lp33fa36e064r82],[10,4,6,2,8,2,10,5]⟩,⟨[lp33fa36e064r19,lp33fa36e064r44,lp33fa36e064r78,lp33fa36e064r79,lp33fa36e064r72,lp33fa36e064r80,lp33fa36e064r83,lp33fa36e064r82],[10,4,6,2,8,2,10,5]⟩,⟨[lp33fa36e064r19,lp33fa36e064r44,lp33fa36e064r78,lp33fa36e064r79,lp33fa36e064r84,lp33fa36e064r72,lp33fa36e064r81,lp33fa36e064r82],[10,6,4,2,2,8,10,5]⟩,⟨[lp33fa36e064r19,lp33fa36e064r44,lp33fa36e064r78,lp33fa36e064r79,lp33fa36e064r72,lp33fa36e064r81,lp33fa36e064r80,lp33fa36e064r82],[10,4,6,2,8,10,2,5]⟩,⟨[lp33fa36e064r19,lp33fa36e064r30,lp33fa36e064r85,lp33fa36e064r86,lp33fa36e064r87,lp33fa36e064r88,lp33fa36e064r89,lp33fa36e064r90],[14,2,2,6,4,6,10,3]⟩,⟨[lp33fa36e064r91,lp33fa36e064r92,lp33fa36e064r56,lp33fa36e064r93,lp33fa36e064r94,lp33fa36e064r41,lp33fa36e064r95,lp33fa36e064r96],[2,2,2,8,5,6,10,2]⟩,⟨[lp33fa36e064r3,lp33fa36e064r97,lp33fa36e064r98,lp33fa36e064r99,lp33fa36e064r100,lp33fa36e064r101,lp33fa36e064r102,lp33fa36e064r103],[7,5,6,-5,1,5,5,9]⟩,⟨[lp33fa36e064r3,lp33fa36e064r97,lp33fa36e064r98,lp33fa36e064r99,lp33fa36e064r100,lp33fa36e064r104,lp33fa36e064r101,lp33fa36e064r105],[7,5,6,-5,1,5,5,9]⟩,⟨[lp33fa36e064r19,lp33fa36e064r44,lp33fa36e064r31,lp33fa36e064r45,lp33fa36e064r46,lp33fa36e064r106,lp33fa36e064r107,lp33fa36e064r108],[6,4,2,2,2,3,3,3]⟩,⟨[lp33fa36e064r19,lp33fa36e064r44,lp33fa36e064r78,lp33fa36e064r79,lp33fa36e064r109,lp33fa36e064r72,lp33fa36e064r81,lp33fa36e064r82],[10,4,6,2,2,8,10,5]⟩]
private theorem lp33fa36e064k6:FQ.allOk 7 lp33fa36e064c6=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c7:List FQ.C:=[⟨[lp33fa36e064r19,lp33fa36e064r44,lp33fa36e064r110,lp33fa36e064r50,lp33fa36e064r111,lp33fa36e064r112,lp33fa36e064r113,lp33fa36e064r114,lp33fa36e064r115],[7,3,3,1,1,6,-3,5,1]⟩,⟨[lp33fa36e064r19,lp33fa36e064r68,lp33fa36e064r69,lp33fa36e064r116,lp33fa36e064r117,lp33fa36e064r118,lp33fa36e064r119,lp33fa36e064r72,lp33fa36e064r73],[8,6,3,1,3,4,9,6,6]⟩,⟨[lp33fa36e064r19,lp33fa36e064r68,lp33fa36e064r120,lp33fa36e064r121,lp33fa36e064r122,lp33fa36e064r123,lp33fa36e064r124,lp33fa36e064r125,lp33fa36e064r126],[5,7,5,7,1,3,18,12,7]⟩,⟨[lp33fa36e064r19,lp33fa36e064r68,lp33fa36e064r120,lp33fa36e064r127,lp33fa36e064r128,lp33fa36e064r129,lp33fa36e064r73],[3,1,3,1,2,2,1]⟩]
private theorem lp33fa36e064k7:FQ.allOk 8 lp33fa36e064c7=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c8:List FQ.C:=[⟨[lp33fa36e064r3,lp33fa36e064r30,lp33fa36e064r49,lp33fa36e064r50,lp33fa36e064r130,lp33fa36e064r112,lp33fa36e064r131,lp33fa36e064r132,lp33fa36e064r133,lp33fa36e064r134],[5,7,3,1,1,6,-3,3,5,1]⟩,⟨[lp33fa36e064r3,lp33fa36e064r30,lp33fa36e064r49,lp33fa36e064r50,lp33fa36e064r130,lp33fa36e064r112,lp33fa36e064r131,lp33fa36e064r132,lp33fa36e064r134,lp33fa36e064r135],[5,7,3,1,1,6,-3,3,1,5]⟩,⟨[lp33fa36e064r3,lp33fa36e064r30,lp33fa36e064r110,lp33fa36e064r50,lp33fa36e064r136,lp33fa36e064r112,lp33fa36e064r131,lp33fa36e064r137,lp33fa36e064r138,lp33fa36e064r134],[10,1,7,3,3,8,-4,5,1,3]⟩,⟨[lp33fa36e064r139,lp33fa36e064r140,lp33fa36e064r141,lp33fa36e064r142,lp33fa36e064r118,lp33fa36e064r143,lp33fa36e064r144,lp33fa36e064r101,lp33fa36e064r145,lp33fa36e064r146],[6,-6,12,8,8,36,27,44,6,54]⟩,⟨[lp33fa36e064r3,lp33fa36e064r147,lp33fa36e064r148,lp33fa36e064r101,lp33fa36e064r40,lp33fa36e064r149,lp33fa36e064r56,lp33fa36e064r34,lp33fa36e064r150,lp33fa36e064r151],[62,-10,6,20,4,1,32,34,40,2]⟩,⟨[lp33fa36e064r139,lp33fa36e064r140,lp33fa36e064r141,lp33fa36e064r142,lp33fa36e064r118,lp33fa36e064r143,lp33fa36e064r144,lp33fa36e064r152,lp33fa36e064r101,lp33fa36e064r153],[6,-6,12,8,8,36,27,6,44,54]⟩,⟨[lp33fa36e064r154,lp33fa36e064r155,lp33fa36e064r156,lp33fa36e064r157,lp33fa36e064r158,lp33fa36e064r124,lp33fa36e064r21,lp33fa36e064r159,lp33fa36e064r160,lp33fa36e064r161],[27,48,12,17,17,144,863,216,27,21]⟩,⟨[lp33fa36e064r19,lp33fa36e064r30,lp33fa36e064r85,lp33fa36e064r162,lp33fa36e064r163,lp33fa36e064r164,lp33fa36e064r165,lp33fa36e064r166,lp33fa36e064r167,lp33fa36e064r168],[14,2,2,6,6,-3,3,3,4,4]⟩,⟨[lp33fa36e064r19,lp33fa36e064r44,lp33fa36e064r110,lp33fa36e064r169,lp33fa36e064r162,lp33fa36e064r170,lp33fa36e064r164,lp33fa36e064r165,lp33fa36e064r167,lp33fa36e064r171],[14,4,2,2,4,2,-2,2,2,1]⟩]
private theorem lp33fa36e064k8:FQ.allOk 9 lp33fa36e064c8=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c9:List FQ.C:=[⟨[lp33fa36e064r19,lp33fa36e064r44,lp33fa36e064r110,lp33fa36e064r169,lp33fa36e064r172,lp33fa36e064r173,lp33fa36e064r174,lp33fa36e064r175,lp33fa36e064r176,lp33fa36e064r177,lp33fa36e064r178],[21,8,3,3,1,1,-2,1,-4,1,6]⟩]
private theorem lp33fa36e064k9:FQ.allOk 10 lp33fa36e064c9=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c10:List FQ.C:=[⟨[lp33fa36e064r139,lp33fa36e064r31,lp33fa36e064r179,lp33fa36e064r180,lp33fa36e064r181,lp33fa36e064r182,lp33fa36e064r183,lp33fa36e064r184,lp33fa36e064r185,lp33fa36e064r186,lp33fa36e064r187,lp33fa36e064r188],[99,64,28,12,6,3,99,67,12,120,3,216]⟩]
private theorem lp33fa36e064k10:FQ.allOk 11 lp33fa36e064c10=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c11:List FQ.C:=[⟨[lp33fa36e064r19,lp33fa36e064r30,lp33fa36e064r85,lp33fa36e064r189,lp33fa36e064r190,lp33fa36e064r191,lp33fa36e064r192,lp33fa36e064r193,lp33fa36e064r194,lp33fa36e064r195,lp33fa36e064r196,lp33fa36e064r197,lp33fa36e064r198],[960,240,240,80,1,4,15,160,160,78,160,16,80]⟩]
private theorem lp33fa36e064k11:FQ.allOk 12 lp33fa36e064c11=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c12:List FQ.C:=[⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r204,lp33fa36e064r205,lp33fa36e064r206,lp33fa36e064r207,lp33fa36e064r208,lp33fa36e064r209,lp33fa36e064r210,lp33fa36e064r211],[3,10658251428,61313796406,45953698837,14046301163,1659676887,2813827602,2813831502,28092601126,17111077013,3900,13884655822,22613266493,16985602889]⟩,⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r212,lp33fa36e064r110,lp33fa36e064r213,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r214,lp33fa36e064r215,lp33fa36e064r206,lp33fa36e064r209,lp33fa36e064r216,lp33fa36e064r217],[1,3552750476,24932104287,100000000000,21021589350,20000000000,553225629,854298718,937943834,39999997000,-10689678405,1875887868,45953696237]⟩,⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r19,lp33fa36e064r201,lp33fa36e064r203,lp33fa36e064r218,lp33fa36e064r214,lp33fa36e064r215,lp33fa36e064r207,lp33fa36e064r209,lp33fa36e064r216,lp33fa36e064r41,lp33fa36e064r219],[1,3552750476,3000,20000000000,553225629,5067894213,20854295718,937943834,9999998500,9310321595,1875887868,14046303363,14046303763]⟩,⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r214,lp33fa36e064r215,lp33fa36e064r206,lp33fa36e064r220,lp33fa36e064r209,lp33fa36e064r216,lp33fa36e064r221],[4,14211001904,49481509717,66975288187,13024711813,2212902516,3417194872,3751775336,43160491239,17111079613,7105494954,7503551472,17111069213]⟩,⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r212,lp33fa36e064r110,lp33fa36e064r213,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r206,lp33fa36e064r209,lp33fa36e064r224,lp33fa36e064r217],[1,3552750476,24932104287,100000000000,22897477018,20000000000,553225629,427149359,1448738509,937943834,39999997000,-12565566073,937943834,46891640071]⟩,⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r19,lp33fa36e064r201,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r218,lp33fa36e064r214,lp33fa36e064r215,lp33fa36e064r207,lp33fa36e064r209,lp33fa36e064r41,lp33fa36e064r219],[1,3552750476,3000,20000000000,553225629,1875887868,5067894213,17102519982,937943834,9999998500,9310321595,14046303363,14046303763]⟩,⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r206,lp33fa36e064r220,lp33fa36e064r209,lp33fa36e064r224,lp33fa36e064r221,lp33fa36e064r225],[2,7105500952,5203687139,40000000000,1106451258,854298718,2897477018,13024711813,15067889713,15067895713,-22496676149,13024711813,28092602326,11148824145]⟩,⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r226,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r209,lp33fa36e064r224,lp33fa36e064r101,lp33fa36e064r227],[3,10658251428,18650159574,26216710858,46891640071,13108359929,1659676887,1281448077,4346215527,2813831502,9194941852,2813831502,23402887156,21800790983]⟩,⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r206,lp33fa36e064r220,lp33fa36e064r209,lp33fa36e064r221,lp33fa36e064r228,lp33fa36e064r229],[1,3552750476,22138911289,20000000000,553225629,427149359,1448738509,14046300763,14046303763,-4735982168,1021589350,937943834,13024711813]⟩,⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r206,lp33fa36e064r209,lp33fa36e064r230,lp33fa36e064r231,lp33fa36e064r28],[2,7105500952,50407374278,24932104287,15067895713,1106451258,854298718,2897477018,1875887668,30135785426,41526671639,39849811830,20862849749,18986967281]⟩,⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r232,lp33fa36e064r201,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r206,lp33fa36e064r220,lp33fa36e064r209,lp33fa36e064r230,lp33fa36e064r231,lp33fa36e064r233],[3,10658251428,5203687139,60000000000,1659676887,1281448077,4346215527,2813831502,19999991000,20000000000,19688163889,14571030606,8692431054,19325079787]⟩,⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r206,lp33fa36e064r220,lp33fa36e064r209,lp33fa36e064r230,lp33fa36e064r231,lp33fa36e064r233],[2,7105500952,5203687139,40000000000,1106451258,854298718,2897477018,1875887668,15067889713,15067895713,11390880213,9714020404,5794954036,11148824145]⟩,⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r206,lp33fa36e064r220,lp33fa36e064r209,lp33fa36e064r230,lp33fa36e064r234,lp33fa36e064r233],[63,223823279988,1198917552754,61082447246,10490864689,26910409617,91270526067,59090461542,761072710132,127298655942,1010858732353,915403535978,12181174969,758904177227]⟩,⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r226,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r206,lp33fa36e064r209,lp33fa36e064r230,lp33fa36e064r231,lp33fa36e064r235,lp33fa36e064r236],[6,21316502856,4361962993,111617738209,8382261791,2562896154,8692431054,5627663004,82108971843,327539488931,405577933837,199160947781,1659676887,103293680811]⟩,⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r206,lp33fa36e064r209,lp33fa36e064r230,lp33fa36e064r235,lp33fa36e064r237],[315,1119116399940,6245164052298,4328916918308,1971083081692,140043903509,134552048085,456352630335,295452307710,4660830780530,3938995340195,2173106952251,17111084813,1270783323051]⟩,⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r226,lp33fa36e064r201,lp33fa36e064r238,lp33fa36e064r239,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r240,lp33fa36e064r206,lp33fa36e064r208,lp33fa36e064r241,lp33fa36e064r242],[27,95924262852,558559264550,703976633642,540000000000,12250553343,30664707414,29156663316,25324483518,895512880,394582549908,37575036861,504837540795,130848230240]⟩]
private theorem lp33fa36e064k12:FQ.allOk 13 lp33fa36e064c12=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c13:List FQ.C:=[⟨[lp33fa36e064r199,lp33fa36e064r200,lp33fa36e064r232,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r243,lp33fa36e064r215,lp33fa36e064r206,lp33fa36e064r244,lp33fa36e064r245],[6,21316502856,15600,59597972638,97702346510,22297653490,3319353774,11255327208,17384862108,5627663004,90407340678,28427189590,30995732835]⟩]
private theorem lp33fa36e064k13:FQ.allOk 13 lp33fa36e064c13=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c14:List FQ.C:=[⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r218,lp33fa36e064r223,lp33fa36e064r243,lp33fa36e064r215,lp33fa36e064r247,lp33fa36e064r248,lp33fa36e064r249],[1,3552750476,6185209772,15953697997,4046302003,553225629,1380848236,5067891353,495039632,1907397754,937943834,200,9999998760,2632009796]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r226,lp33fa36e064r201,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r238,lp33fa36e064r223,lp33fa36e064r204,lp33fa36e064r215,lp33fa36e064r247,lp33fa36e064r248,lp33fa36e064r241,lp33fa36e064r250],[4,14211001904,21135146452,79363526124,80000000000,1191313166,3240981461,1021589350,4262570011,1021589350,3751775336,800,20750018978,68444287252,13558321736]⟩,⟨[lp33fa36e064r246,lp33fa36e064r110,lp33fa36e064r226,lp33fa36e064r251,lp33fa36e064r201,lp33fa36e064r238,lp33fa36e064r214,lp33fa36e064r215,lp33fa36e064r252,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r254,lp33fa36e064r255,lp33fa36e064r256,lp33fa36e064r257],[1,167197661051,14159275591,652738159,20000000000,84253662,1792242652,937943834,3552750476,7361220904,1776375338,41419290389,46561404351,12084445072,468971967]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r203,lp33fa36e064r214,lp33fa36e064r215,lp33fa36e064r247,lp33fa36e064r248,lp33fa36e064r258,lp33fa36e064r253,lp33fa36e064r216,lp33fa36e064r259,lp33fa36e064r260,lp33fa36e064r89],[1,3552750476,25792064056,4735978648,553225629,854298718,937943834,15264021552,15264018352,7632010676,-7632010676,1875887868,9310321595,2699900269,10528039184]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r19,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r214,lp33fa36e064r215,lp33fa36e064r247,lp33fa36e064r248,lp33fa36e064r258,lp33fa36e064r253,lp33fa36e064r216,lp33fa36e064r261,lp33fa36e064r262],[9,31974754284,5314860984,131731563171,9959942843,4979030661,7688688462,8441494506,38308495786,63543213656,19154246993,-19154246993,16882990812,36916475756,58228411352]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r226,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r214,lp33fa36e064r205,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r216,lp33fa36e064r263,lp33fa36e064r261,lp33fa36e064r264],[2,7105500952,56035021682,22147453080,23994163053,16005836947,1106451258,1708597436,1875887668,9864214814,1875887668,3751775736,3751774936,11269854779,21800790983]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r212,lp33fa36e064r19,lp33fa36e064r201,lp33fa36e064r238,lp33fa36e064r214,lp33fa36e064r205,lp33fa36e064r248,lp33fa36e064r265,lp33fa36e064r253,lp33fa36e064r266,lp33fa36e064r263,lp33fa36e064r256,lp33fa36e064r257],[1,3552750476,1291010028,70182498,20000000000,84253662,1792242652,937943834,19999997000,10008286172,33391915847,1960749976,34593686710,12084445072,468971967]⟩,⟨[lp33fa36e064r246,lp33fa36e064r110,lp33fa36e064r226,lp33fa36e064r201,lp33fa36e064r203,lp33fa36e064r214,lp33fa36e064r215,lp33fa36e064r205,lp33fa36e064r248,lp33fa36e064r265,lp33fa36e064r258,lp33fa36e064r253,lp33fa36e064r216,lp33fa36e064r267,lp33fa36e064r268],[3,8535201696,9581883487,45792053496,1659676887,2562896154,794228901,2019602601,30537416201,8637120728,7103973252,20826991533,5627663604,-3552751874,-10658251428]⟩,⟨[lp33fa36e064r246,lp33fa36e064r110,lp33fa36e064r226,lp33fa36e064r201,lp33fa36e064r203,lp33fa36e064r214,lp33fa36e064r215,lp33fa36e064r205,lp33fa36e064r248,lp33fa36e064r265,lp33fa36e064r258,lp33fa36e064r253,lp33fa36e064r216,lp33fa36e064r269,lp33fa36e064r270],[3,8535201696,9581883487,45792053496,1659676887,2562896154,794228901,2019602601,30537416201,8637120728,7103973252,20826991533,5627663604,-1398,3552750476]⟩,⟨[lp33fa36e064r246,lp33fa36e064r110,lp33fa36e064r226,lp33fa36e064r201,lp33fa36e064r203,lp33fa36e064r214,lp33fa36e064r215,lp33fa36e064r205,lp33fa36e064r252,lp33fa36e064r248,lp33fa36e064r265,lp33fa36e064r258,lp33fa36e064r253,lp33fa36e064r216,lp33fa36e064r271],[3,8535201696,9581883487,45792053496,1659676887,2562896154,794228901,2019602601,7105499554,30537416201,8637120728,7103973252,20826991533,5627663604,3552751874]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r19,lp33fa36e064r201,lp33fa36e064r272,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r273,lp33fa36e064r274,lp33fa36e064r275,lp33fa36e064r263,lp33fa36e064r276,lp33fa36e064r277,lp33fa36e064r278,lp33fa36e064r256],[1,3552750476,3000,20000000000,19999997000,44473713358,47239841503,553225629,22634776272,92134995328,94479682806,43535769524,7698235552,8082173454,13432503664]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r19,lp33fa36e064r201,lp33fa36e064r238,lp33fa36e064r272,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r274,lp33fa36e064r257,lp33fa36e064r275,lp33fa36e064r263,lp33fa36e064r276,lp33fa36e064r277,lp33fa36e064r256],[1,3552750476,19898793894,20000000000,84253662,19999997000,40766552230,43195665727,21792239652,468971967,85057687720,86391331254,39828608396,7361220904,12084445072]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r239,lp33fa36e064r205,lp33fa36e064r247,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r210,lp33fa36e064r279,lp33fa36e064r261,lp33fa36e064r280],[7,24869253332,64277843698,105953692717,34046307283,3872579403,20282339126,6565606838,7629592416,68092593566,-3814795508,13131215076,10380402346,17470369695,33567841717]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r239,lp33fa36e064r205,lp33fa36e064r247,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r279,lp33fa36e064r261,lp33fa36e064r281,lp33fa36e064r280],[7,24869253332,64277843698,105953692717,34046307283,3872579403,20282339126,6565606838,7629592416,68092593566,-3814795508,10380402346,17470369695,13131215076,33567841717]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r212,lp33fa36e064r19,lp33fa36e064r201,lp33fa36e064r272,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r274,lp33fa36e064r257,lp33fa36e064r263,lp33fa36e064r276,lp33fa36e064r196,lp33fa36e064r211,lp33fa36e064r261],[1,3552750476,7698235552,26554833192,20000000000,19999997000,2255333470,5021461615,21960746976,553225629,10042923030,1317389636,42218379888,337014648,7676686280]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r212,lp33fa36e064r19,lp33fa36e064r201,lp33fa36e064r272,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r274,lp33fa36e064r257,lp33fa36e064r263,lp33fa36e064r276,lp33fa36e064r282,lp33fa36e064r211,lp33fa36e064r256],[1,3552750476,92134995328,26554833192,20000000000,19999997000,44473713358,47239841503,21960746976,553225629,94479682806,43535769524,84436759776,337014648,13432503664]⟩]
private theorem lp33fa36e064k14:FQ.allOk 14 lp33fa36e064c14=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c15:List FQ.C:=[⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r212,lp33fa36e064r19,lp33fa36e064r201,lp33fa36e064r238,lp33fa36e064r272,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r274,lp33fa36e064r257,lp33fa36e064r263,lp33fa36e064r276,lp33fa36e064r196,lp33fa36e064r261],[1,3552750476,7361220904,19898793894,20000000000,84253662,19999997000,1918318822,4347432319,21792239652,468971967,8694864438,980374988,38848233408,7339671632]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r212,lp33fa36e064r19,lp33fa36e064r201,lp33fa36e064r238,lp33fa36e064r272,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r274,lp33fa36e064r257,lp33fa36e064r263,lp33fa36e064r276,lp33fa36e064r282,lp33fa36e064r256],[1,3552750476,85057687720,19898793894,20000000000,84253662,19999997000,40766552230,43195665727,21792239652,468971967,86391331254,39828608396,77696466816,12084445072]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r239,lp33fa36e064r283,lp33fa36e064r247,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r210,lp33fa36e064r284,lp33fa36e064r101,lp33fa36e064r261],[5,17763752380,74685181256,70885803124,29114196876,2766128145,14487385090,17111071813,34222144626,58228378752,-17111071813,9379439340,21800790983,33567841717,17274241456]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r212,lp33fa36e064r19,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r238,lp33fa36e064r272,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r274,lp33fa36e064r257,lp33fa36e064r263,lp33fa36e064r285,lp33fa36e064r261],[1,3552750476,7361220904,15977293942,18039250024,1960749976,84253662,12156997096,937943834,3367057331,13949239748,468971967,6734114462,33946358468,6849484138]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r212,lp33fa36e064r201,lp33fa36e064r238,lp33fa36e064r272,lp33fa36e064r205,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r266,lp33fa36e064r274,lp33fa36e064r257,lp33fa36e064r263,lp33fa36e064r282,lp33fa36e064r256],[5,17763752380,46839107318,100000000000,421268310,350912490,4689719170,99649072510,16835286655,39828608396,9312125750,2344859835,192985005894,30024858516,60422225360]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r283,lp33fa36e064r247,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r274,lp33fa36e064r257,lp33fa36e064r284,lp33fa36e064r229,lp33fa36e064r211,lp33fa36e064r261],[5,17763752380,273846407696,15563240224,84436759776,30941712538,34222144626,36099353592,-17111071813,9803749880,2766128145,35631431708,2391824168,1685073240,17274241456]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r239,lp33fa36e064r272,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r273,lp33fa36e064r257,lp33fa36e064r263,lp33fa36e064r229,lp33fa36e064r211,lp33fa36e064r196,lp33fa36e064r261],[6,21316502856,104191324368,15808675632,5968681940,56765279472,5627663004,22224431874,2660659331,658694443,44448862548,46189413312,39271318522,213788590248,42107948772]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r201,lp33fa36e064r272,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r266,lp33fa36e064r274,lp33fa36e064r257,lp33fa36e064r275,lp33fa36e064r263,lp33fa36e064r284,lp33fa36e064r229,lp33fa36e064r211,lp33fa36e064r256],[5,17763752380,100000000000,10405584170,89594400830,13830640725,44473713358,20209334050,2766128145,21920378658,205556133882,4689719170,37844203646,1685073240,67162518320]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r232,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r283,lp33fa36e064r247,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r274,lp33fa36e064r284,lp33fa36e064r216,lp33fa36e064r261],[5,17763752380,33567841717,74685181256,70885803124,29114196876,2766128145,17111071813,34222144626,58228378752,-17111071813,4271493590,21800790983,9379439340,17274241456]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r19,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r238,lp33fa36e064r272,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r274,lp33fa36e064r257,lp33fa36e064r263,lp33fa36e064r229,lp33fa36e064r196,lp33fa36e064r261],[1,3552750476,15977293942,18039250024,1960749976,84253662,12156997096,937943834,3367057331,13949239748,468971967,6734114462,7361220904,33946358468,6849484138]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r238,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r266,lp33fa36e064r274,lp33fa36e064r257,lp33fa36e064r275,lp33fa36e064r263,lp33fa36e064r284,lp33fa36e064r229,lp33fa36e064r256],[1,3552750476,867761336,20000000000,84253662,20867758336,2429113497,8153310446,1792242652,468971967,4316672802,37471468578,937943834,2800083460,12084445072]⟩,⟨[lp33fa36e064r246,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r205,lp33fa36e064r248,lp33fa36e064r265,lp33fa36e064r253,lp33fa36e064r210,lp33fa36e064r274,lp33fa36e064r279,lp33fa36e064r257,lp33fa36e064r267,lp33fa36e064r268],[39,1312339307256,353931212944,426068787056,4889942792,36579809526,388064042032,112282569464,270750889929,6416199896,53856963688,186105911684,16685856739,-46185774362,-138557268564]⟩,⟨[lp33fa36e064r246,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r205,lp33fa36e064r248,lp33fa36e064r265,lp33fa36e064r253,lp33fa36e064r210,lp33fa36e064r274,lp33fa36e064r279,lp33fa36e064r257,lp33fa36e064r269,lp33fa36e064r270],[39,1312339307256,353931212944,426068787056,4889942792,36579809526,388064042032,112282569464,270750889929,6416199896,53856963688,186105911684,16685856739,-18174,46185756188]⟩,⟨[lp33fa36e064r246,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r205,lp33fa36e064r252,lp33fa36e064r248,lp33fa36e064r265,lp33fa36e064r253,lp33fa36e064r210,lp33fa36e064r274,lp33fa36e064r279,lp33fa36e064r257,lp33fa36e064r271],[39,1312339307256,353931212944,426068787056,4889942792,36579809526,92371494202,388064042032,112282569464,270750889929,6416199896,53856963688,186105911684,16685856739,46185774362]⟩,⟨[lp33fa36e064r246,lp33fa36e064r110,lp33fa36e064r226,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r215,lp33fa36e064r252,lp33fa36e064r247,lp33fa36e064r248,lp33fa36e064r258,lp33fa36e064r286,lp33fa36e064r253,lp33fa36e064r287],[1,57956821300,14046300243,5985607100,553225629,427149359,1448738509,937943834,3552750476,17567143576,11939303857,7007196450,17924910437,-7007196450,10624812466]⟩,⟨[lp33fa36e064r246,lp33fa36e064r19,lp33fa36e064r201,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r215,lp33fa36e064r252,lp33fa36e064r247,lp33fa36e064r259,lp33fa36e064r262,lp33fa36e064r21,lp33fa36e064r288,lp33fa36e064r289],[1,3000,20000000000,553225629,427149359,1448738509,937943834,3552750476,3552750676,9310321595,4735982168,19999997000,15264018352,4932107407]⟩]
private theorem lp33fa36e064k15:FQ.allOk 14 lp33fa36e064c15=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c16:List FQ.C:=[⟨[lp33fa36e064r246,lp33fa36e064r212,lp33fa36e064r19,lp33fa36e064r201,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r252,lp33fa36e064r247,lp33fa36e064r253,lp33fa36e064r259,lp33fa36e064r262,lp33fa36e064r21,lp33fa36e064r280],[1,16201962186,3000,20000000000,553225629,427149359,1448738509,937943834,3552750476,1676863008,937943834,8372377761,4735982168,19999997000,11269854779]⟩,⟨[lp33fa36e064r246,lp33fa36e064r226,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r215,lp33fa36e064r252,lp33fa36e064r247,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r261,lp33fa36e064r290,lp33fa36e064r291,lp33fa36e064r56],[5,33567841717,70885803124,29114196876,2766128145,9379439340,4689719170,17763752380,51985897006,24660537035,-17111071813,17274241456,-74685181256,-17111071813,14487385090]⟩,⟨[lp33fa36e064r246,lp33fa36e064r110,lp33fa36e064r226,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r252,lp33fa36e064r247,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r261,lp33fa36e064r264,lp33fa36e064r89],[2,200000000000,70135779186,40000000000,1106451258,854298718,2897477018,1875887668,7105500952,3353726016,9864214814,1875887668,11269854779,45794954036,47988326106]⟩,⟨[lp33fa36e064r246,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r252,lp33fa36e064r247,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r261,lp33fa36e064r264,lp33fa36e064r262,lp33fa36e064r21],[2,35067889593,4932110407,1106451258,854298718,2897477018,1875887668,7105500952,3353726016,9864214814,1875887668,11269854779,10727064443,22147453080,10407337558]⟩,⟨[lp33fa36e064r246,lp33fa36e064r226,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r215,lp33fa36e064r252,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r261,lp33fa36e064r264,lp33fa36e064r290,lp33fa36e064r291,lp33fa36e064r56],[2,23824316088,23155731549,16844268451,1106451258,3751775736,1875887668,7105500952,9864214814,3552750676,12108286283,25992948503,-61065610706,3552750676,5794954036]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r232,lp33fa36e064r110,lp33fa36e064r226,lp33fa36e064r201,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r215,lp33fa36e064r253,lp33fa36e064r292,lp33fa36e064r293,lp33fa36e064r256,lp33fa36e064r263,lp33fa36e064r294],[10,35527504760,262252681690,475758263446,675758233446,200000000000,4271493590,14487385090,9379438340,472468580390,311573755760,16089482463,345469560100,944937158780,26646708636]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r232,lp33fa36e064r226,lp33fa36e064r251,lp33fa36e064r201,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r215,lp33fa36e064r253,lp33fa36e064r254,lp33fa36e064r292,lp33fa36e064r256,lp33fa36e064r263,lp33fa36e064r295],[1,3552750476,772624885,3999997000,1363160821,20000000000,427149359,1448738509,937943834,4341571471,4000000000,5704732292,2367991084,8683142742,553225629]⟩,⟨[lp33fa36e064r246,lp33fa36e064r226,lp33fa36e064r251,lp33fa36e064r201,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r215,lp33fa36e064r248,lp33fa36e064r258,lp33fa36e064r253,lp33fa36e064r254,lp33fa36e064r292,lp33fa36e064r267,lp33fa36e064r268],[15,47909417435,15711430147,228960267480,8298384435,6407240385,21731077635,14069157510,40506430573,35519866260,17763750385,17376160488,68995046792,-17763759370,-53291257140]⟩,⟨[lp33fa36e064r246,lp33fa36e064r251,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r215,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r254,lp33fa36e064r292,lp33fa36e064r269,lp33fa36e064r270,lp33fa36e064r296],[60,38066618238,1057920534960,142079465040,33193537740,25628961540,86924310540,56276630040,353663392032,154484285235,69504641952,192550903473,166858539430,71055009520,250287851085]⟩,⟨[lp33fa36e064r246,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r215,lp33fa36e064r252,lp33fa36e064r248,lp33fa36e064r258,lp33fa36e064r253,lp33fa36e064r254,lp33fa36e064r292,lp33fa36e064r297,lp33fa36e064r271],[3,44457080608,45792053496,1659676887,1281448077,4346215527,2813831502,7105499554,39989222605,7103973252,3552750077,6617518127,1074839842,9581883487,3552751874]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r19,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r253,lp33fa36e064r298,lp33fa36e064r299,lp33fa36e064r21,lp33fa36e064r5,lp33fa36e064r300,lp33fa36e064r263,lp33fa36e064r236,lp33fa36e064r228,lp33fa36e064r256],[6,21316502856,319252956838,2562896154,8692431054,183858435798,101286146306,1659676887,254479666046,120000000000,340652869956,367716870396,200455204668,5627663004,47401484244]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r232,lp33fa36e064r110,lp33fa36e064r30,lp33fa36e064r202,lp33fa36e064r222,lp33fa36e064r238,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r247,lp33fa36e064r253,lp33fa36e064r298,lp33fa36e064r301,lp33fa36e064r261],[2,7105500952,136328510481,76729481341,5551786736,45551786736,854298718,1106451258,2897477018,1875887668,92302999060,-46151499330,16343833347,49133838256,36389999536]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r19,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r298,lp33fa36e064r21,lp33fa36e064r5,lp33fa36e064r263,lp33fa36e064r237,lp33fa36e064r256,lp33fa36e064r297,lp33fa36e064r302],[6,21316502856,16450405766,2562896154,8692431054,5627663004,70307479146,63435827422,103078390510,120000000000,140614957092,32274371640,47401484244,80357418912,1659676887]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r266,lp33fa36e064r298,lp33fa36e064r21,lp33fa36e064r5,lp33fa36e064r263,lp33fa36e064r256,lp33fa36e064r303,lp33fa36e064r1,lp33fa36e064r304],[18,63949508568,7688688462,26077293162,16882989012,-16179475866,113550956652,38906206730,498486765950,360000000000,421844871276,142204452732,4979030661,139900377122,16727841732]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r266,lp33fa36e064r21,lp33fa36e064r5,lp33fa36e064r263,lp33fa36e064r256,lp33fa36e064r303,lp33fa36e064r1,lp33fa36e064r305,lp33fa36e064r306],[14,49738506664,5980091026,20282339126,13131213676,-77427714668,101286146306,357451546060,280000000000,250289153088,110603463236,3872579403,234175848336,116718620190,51833134314]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r232,lp33fa36e064r19,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r266,lp33fa36e064r21,lp33fa36e064r5,lp33fa36e064r263,lp33fa36e064r303,lp33fa36e064r307,lp33fa36e064r308],[18,63949508568,9685337794,98297104378,7688688462,26077293162,65211820240,15421513630,50348977660,459580559220,360000000000,232238934300,4979030661,48328831228,284408905464]⟩]
private theorem lp33fa36e064k16:FQ.allOk 14 lp33fa36e064c16=true:=by decide +kernel
@[reducible] private noncomputable def lp33fa36e064c17:List FQ.C:=[⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r232,lp33fa36e064r19,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r283,lp33fa36e064r247,lp33fa36e064r253,lp33fa36e064r21,lp33fa36e064r5,lp33fa36e064r303,lp33fa36e064r309,lp33fa36e064r308,lp33fa36e064r310],[2,7105500952,12264810346,38893554742,854298718,2897477018,15131565600,41327644180,-20663821890,51064506580,40000000000,553225629,17007453268,31600989496,50348977660]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r232,lp33fa36e064r19,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r21,lp33fa36e064r5,lp33fa36e064r263,lp33fa36e064r256,lp33fa36e064r303,lp33fa36e064r311,lp33fa36e064r288],[2,7105500952,12264810346,38893554742,854298718,2897477018,1875887668,61286145266,51064506580,40000000000,122572290132,15800494748,553225629,64942513888,113550956652]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r232,lp33fa36e064r19,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r21,lp33fa36e064r5,lp33fa36e064r263,lp33fa36e064r256,lp33fa36e064r303,lp33fa36e064r312,lp33fa36e064r313],[2,7105500952,12264810346,38893554742,854298718,2897477018,66818401556,61286145266,51064506580,40000000000,122572290132,15800494748,553225629,64942513888,113550956652]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r19,lp33fa36e064r222,lp33fa36e064r238,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r298,lp33fa36e064r21,lp33fa36e064r5,lp33fa36e064r263,lp33fa36e064r256,lp33fa36e064r314,lp33fa36e064r315],[3,10658251428,99878110487,1281448077,1659676887,4346215527,2813831502,62055033933,45664042492,105664033492,60000000000,124110067266,13742680800,120536128368,57581525544]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r222,lp33fa36e064r238,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r266,lp33fa36e064r298,lp33fa36e064r21,lp33fa36e064r5,lp33fa36e064r263,lp33fa36e064r256,lp33fa36e064r1,lp33fa36e064r316],[5,17763752380,2135746795,2766128145,7243692545,4689719170,7455847315,19193841848,31321106508,131321091508,100000000000,91687061022,22904468000,19076953719,28148970648]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r19,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r253,lp33fa36e064r266,lp33fa36e064r21,lp33fa36e064r5,lp33fa36e064r263,lp33fa36e064r317,lp33fa36e064r314,lp33fa36e064r318,lp33fa36e064r229],[5,17763752380,58138126195,2135746795,7243692545,4689719170,4689719170,8372377761,99999985000,100000000000,42868948384,23679910840,22859762851,2766128145,64265055408]⟩,⟨[lp33fa36e064r246,lp33fa36e064r19,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r215,lp33fa36e064r265,lp33fa36e064r258,lp33fa36e064r253,lp33fa36e064r298,lp33fa36e064r21,lp33fa36e064r5,lp33fa36e064r267,lp33fa36e064r268],[9,80112696427,6058807803,4979030661,3844344231,13038646581,8441494506,25911362184,15253111953,62480974599,28517813600,123270107576,143434968291,-10658255622,-31974754284]⟩,⟨[lp33fa36e064r246,lp33fa36e064r19,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r215,lp33fa36e064r265,lp33fa36e064r258,lp33fa36e064r253,lp33fa36e064r298,lp33fa36e064r21,lp33fa36e064r5,lp33fa36e064r269,lp33fa36e064r270],[9,80112696427,6058807803,4979030661,3844344231,13038646581,8441494506,25911362184,15253111953,62480974599,28517813600,123270107576,143434968291,-4194,10658251428]⟩,⟨[lp33fa36e064r246,lp33fa36e064r19,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r215,lp33fa36e064r252,lp33fa36e064r265,lp33fa36e064r258,lp33fa36e064r253,lp33fa36e064r298,lp33fa36e064r21,lp33fa36e064r5,lp33fa36e064r271],[9,80112696427,6058807803,4979030661,3844344231,13038646581,8441494506,21316498662,25911362184,15253111953,62480974599,28517813600,123270107576,143434968291,10658255622]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r226,lp33fa36e064r30,lp33fa36e064r202,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r247,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r319,lp33fa36e064r320,lp33fa36e064r261],[1,3552750476,239481215069,43723803874,18266210980,38266210980,427149359,1448738509,937943834,63854719658,62692564275,-31927359729,35631431708,553225629,24833707316]⟩,⟨[lp33fa36e064r246,lp33fa36e064r200,lp33fa36e064r110,lp33fa36e064r226,lp33fa36e064r201,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r248,lp33fa36e064r253,lp33fa36e064r266,lp33fa36e064r320,lp33fa36e064r300,lp33fa36e064r263,lp33fa36e064r256],[5,17763752380,175767538665,23028448618,100000000000,2135746795,7243692545,4689719170,252739075047,18520359895,43535769524,2766128145,30361873164,211183796886,67162518320]⟩,⟨[lp33fa36e064r246,lp33fa36e064r110,lp33fa36e064r226,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r248,lp33fa36e064r265,lp33fa36e064r253,lp33fa36e064r319,lp33fa36e064r267,lp33fa36e064r268],[3,32229808155,16685856739,52896026748,7103973252,1659676887,1281448077,4346215527,2813831502,47128049408,16535322881,36623395839,15796404306,-3552751874,-10658251428]⟩,⟨[lp33fa36e064r246,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r248,lp33fa36e064r265,lp33fa36e064r253,lp33fa36e064r319,lp33fa36e064r321,lp33fa36e064r269,lp33fa36e064r270,lp33fa36e064r228,lp33fa36e064r322],[18,354299102421,5700897579,9958061322,7688688462,26077293162,298619451805,70021300963,185974397010,24089505879,38576903879,49230580856,21316502856,16882989012,73845883866]⟩,⟨[lp33fa36e064r246,lp33fa36e064r110,lp33fa36e064r226,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r252,lp33fa36e064r248,lp33fa36e064r265,lp33fa36e064r253,lp33fa36e064r319,lp33fa36e064r271],[3,32229808155,16685856739,52896026748,7103973252,1659676887,1281448077,4346215527,2813831502,7105499554,47128049408,16535322881,36623395839,15796404306,3552751874]⟩,⟨[lp33fa36e064r246,lp33fa36e064r232,lp33fa36e064r110,lp33fa36e064r201,lp33fa36e064r202,lp33fa36e064r203,lp33fa36e064r222,lp33fa36e064r223,lp33fa36e064r205,lp33fa36e064r248,lp33fa36e064r265,lp33fa36e064r253,lp33fa36e064r319,lp33fa36e064r267,lp33fa36e064r268],[3,16685856739,32229808155,52896026748,7103973252,1659676887,1281448077,4346215527,2813831502,63813906147,16535322881,36623395839,15796404306,-3552751874,-10658251428]⟩]
private theorem lp33fa36e064k17:FQ.allOk 14 lp33fa36e064c17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x328p0r1:EvenRules53 128 ⟨20000003000,3000,-19999997000,4735982168,10331910945,-15067892713,-9310321595,937943834,3552750476,20000000120,553225629,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos av ay ez ezr az d0x0 d1x0 d2x0
    ·rcases step53 r (0) with d3x0|d3x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.pay.pos un yn ez d0x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 2 ζ h.q.hc h.q.hi h.bi h.pay.pos re un yn ezr d0x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 3 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos un yn ez erz d0x0 d2x0 d3x0
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 4 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 5 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 re un yn ezr d0x0 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 6 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 ut ay ez erz d0x0 d1x1 d2x0 d3x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 lp33fa36e064k1 0 d2x0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 7 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut ay d0x0 d1x1 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 8 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 ut ez erz d0x0 d2x0 d3x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 9 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 10 ζ h.q.hc h.q.he.2 h.bi h.pay.pos h.pay.pole.1 ut ay ez erz d0x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 9 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 11 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 ut ay ez erz d0x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 9 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 10 ζ h.q.hc h.q.he.2 h.bi h.pay.pos h.pay.pole.1 ut ay ez erz d0x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 9 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 12 ζ h.q.hc h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez erz d0x0 d1x1 d1x3 d2x0
   ·rcases step53 a (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 13 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 14 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d1x3 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k12 15 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.floor um ut ay rb ez az hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp33fa36e064k13 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 uk yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with d0x0|d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k14 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 re ut uk yn hg ie d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k14 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.pos h.pay.pole.1 h.pay.floor ut av yn hg ie hw d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·exact False.elim (FQ.f2 lp33fa36e064k1 1 d0x0 d1x0 d2x0)
    ·rcases step53 r (85) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact False.elim (FQ.f8 lp33fa36e064k7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d3x0 d4x0)
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact False.elim (FQ.f1 lp33fa36e064k0 0 d0x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k14 2 ζ h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.pay.floor un yn cm ie high.eq high.w2 d3x0 d4x0 d5x1
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with d5x0|d5x0
       ·exact False.elim (FQ.f2 lp33fa36e064k1 2 h.q.he.2 d3x0 d5x0)
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·rcases step53 w (154) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (50) with d8x0|d8x0
          ·exact False.elim (FQ.f5 lp33fa36e064k4 0 h.q.he.2 h.q.ha hg high.eq d7x0 d8x0)
          ·rcases step53 k (76) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k14 3 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos un yn hg ie la high.eq d2x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k14 4 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos un yn hg ie la high.eq d2x0 d6x0 d9x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k14 5 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos un ay ie high.eq d2x0 d4x0 d6x0 d7x0
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·exact False.elim (FQ.f1 lp33fa36e064k0 0 d0x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k14 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ay ie lm high.eq high.w5 d4x0 d6x0 d7x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k14 7 ζ h.q.hv.1 h.q.hv.2 h.bi h.pay.pos un yn ay ie lm la high.eq d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k14 8 ζ h.q.hv.1 h.q.hv.2 h.bi h.pay.pos un yn ay ie lm la high.eq d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k14 9 ζ h.q.hv.1 h.q.hv.2 h.bi h.pay.pos un yn ay cm ie lm la high.eq d2x0 d4x1
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·exact False.elim (FQ.f1 lp33fa36e064k0 0 d0x0 d2x0)
    ·rcases step53 r (86) with d3x0|d3x0
     ·exact False.elim (FQ.f6 lp33fa36e064k5 0 h.q.hv.1 h.q.hv.2 hg ie lm d1x2 d3x0)
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·rcases step53 T (2) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact False.elim (FQ.f9 lp33fa36e064k8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d1x2 d6x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k14 10 ζ h.q.hc h.q.hi h.bi uv ay high.eq d0x1 d1x0 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact False.elim (FQ.f9 lp33fa36e064k8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d1x2 d6x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k14 11 ζ h.q.hc h.q.hi h.bi h.pay.floor uv ay high.eq d1x0 d2x1 d3x0 d4x0 d5x0 d6x0 d8x0
        ·rcases step53 k (85) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·rcases step53 T (2) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (51) with d10x0|d10x0
            ·exact False.elim (FQ.f9 lp33fa36e064k8 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d1x2 d8x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k14 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos um ay hg ie high.eq d0x0 d1x2 d8x0 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (51) with d10x0|d10x0
            ·exact False.elim (FQ.f9 lp33fa36e064k8 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d1x2 d8x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k14 13 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos um ay hg ie high.eq d1x2 d8x0 d9x0 d10x0
          ·exact False.elim (FQ.f7 lp33fa36e064k6 0 h.q.hv.1 h.q.hv.2 ie high.w5 d4x0 d6x0 d7x0 d8x0)
         ·rcases splitGap53 h.modT (by decide) (0) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k14 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi uv ay high.eq d1x0 d2x1 d4x0 d5x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k14 15 ζ h.q.hc h.q.he.1 h.q.hi h.bi uv ay high.eq d1x0 d2x1 d4x0 d5x0 d6x0 d8x0 d9x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k15 0 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor uv ay high.eq d1x0 d2x1 d4x0 d5x0 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k15 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor uv ay high.eq d1x0 d2x1 d4x0 d5x0 d6x0 d9x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
         ·exact False.elim (FQ.f2 lp33fa36e064k1 3 d3x0 d6x0 d7x0)
         ·rcases step53 k (86) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k15 2 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos um ya hg ie high.eq d0x0 d5x0 d6x0 d9x0
           ·exact False.elim (FQ.f7 lp33fa36e064k6 1 h.q.hv.1 h.q.hv.2 ie high.w5 d4x0 d7x0 d8x0 d9x0)
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k15 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.pay.floor uv ay high.eq d1x0 d2x1 d4x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k15 4 ζ h.q.hc h.q.he.1 h.bi h.pay.floor uv ay ie high.eq high.w5 d1x0 d2x1 d4x0 d7x0 d9x0
        ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
         ·rcases step53 k (85) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k15 5 ζ h.q.hc h.q.hv.1 h.bi h.so ya hg ie high.eq d1x0 d2x1 d5x0 d6x0 d7x0 d9x0
           ·exact False.elim (FQ.f7 lp33fa36e064k6 2 h.q.hv.1 h.q.hv.2 ie high.w5 d3x0 d4x0 d8x0 d9x0)
          ·rcases step53 p (1) with d9x0|d9x0
           ·rcases step53 r (87) with d10x0|d10x0
            ·exact False.elim (FQ.f11 lp33fa36e064k10 0 ya hg lm high.w5 d1x0 d2x1 d5x0 d6x0 d7x0 d8x0 d9x0 d10x0)
            ·rcases splitGap53 h.q.hp (by decide) (43) with d11x0|d11x0
             ·exact False.elim (FQ.f2 lp33fa36e064k1 4 h.q.he.2 d10x0 d11x0)
             ·exact False.elim (FQ.f12 lp33fa36e064k11 0 h.q.hv.1 h.b0 h.so high.eq d0x1 d1x0 d2x1 d4x0 d6x0 d7x0 d8x0 d9x0 d11x0)
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k15 6 ζ h.q.hc h.bi h.so um uv ay high.eq d0x1 d2x1 d4x0 d6x0 d7x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k15 7 ζ h.q.hc h.bi uv ie high.eq high.w5 d1x0 d2x1 d3x0 d4x0 d5x0 d6x0 d7x0 d10x0
         ·rcases step53 k (85) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (43) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact False.elim (FQ.f9 lp33fa36e064k8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d1x2 d9x0 d10x0)
            ·exact False.elim (FQ.f7 lp33fa36e064k6 2 h.q.hv.1 h.q.hv.2 ie high.w5 d3x0 d4x0 d8x0 d10x0)
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k15 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pos ya hg ie high.eq d1x0 d5x0 d7x0 d10x0
            ·exact False.elim (FQ.f7 lp33fa36e064k6 3 h.q.hv.1 h.q.hv.2 ie high.w5 d4x0 d8x0 d9x0 d10x0)
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k15 9 ζ h.q.hc h.q.hi h.bi h.so h.pay.floor uv ay high.eq d1x0 d2x1 d4x0 d6x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k15 10 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor ie high.eq high.w5 d1x0 d2x1 d3x0 d4x0 d5x0 d6x0 d9x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k15 11 ζ h.q.hv.1 h.bi h.so h.pay.pos ay ie lm high.eq d0x0 d1x0 d1x2 d2x1 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k15 12 ζ h.q.hv.1 h.bi h.so h.pay.pos ay ie lm high.eq d0x0 d1x0 d1x2 d2x1 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k15 13 ζ h.q.hv.1 h.bi h.so h.pay.pos ay cm ie lm high.eq d0x0 d1x0 d1x2 d2x1 d4x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 w (154) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (50) with d3x0|d3x0
     ·exact False.elim (FQ.f5 lp33fa36e064k4 0 h.q.he.2 h.q.ha hg high.eq d2x0 d3x0)
     ·rcases step53 k (76) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k15 14 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pos h.pay.pole.1 ut yn cm hg ie la hw high.eq d5x0
       ·exact False.elim (FQ.f7 lp33fa36e064k6 4 h.q.hv.1 h.b0 h.so ie d2x0 d3x0 d4x0 d5x0)
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 r (102) with d6x0|d6x0
        ·exact False.elim (FQ.f5 lp33fa36e064k4 1 h.q.ha hg high.eq d1x0 d4x0 d6x0)
        ·rcases splitGap53 h.q.hp (by decide) (51) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k15 15 ζ h.q.hi h.bi h.pay.pos h.pay.pole.1 ut yn cm hg d2x0 d4x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k16 0 ζ h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 ut ay cm hg high.eq d2x0 d4x0 d5x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k16 1 ζ h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 yn cm hg ie high.eq d1x0 d5x0 d5x1 d5x5
    ·rcases step53 k (76) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k16 2 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pos h.pay.pole.1 ut ay cm hg ie high.eq d1x0 d2x0 d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k16 3 ζ h.bi h.so h.pay.pos h.pay.pole.1 ut ay cm hg ie high.eq d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k16 4 ζ h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 yn cm ie high.eq d1x0 d2x0 d4x0 d4x1 d4x5
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases step53 p (373) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k16 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 ut yn high.eq d0x1 d0x3 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k16 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.pay.pole.1 ut yn high.eq high.w2 d0x1 d1x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k16 7 ζ h.q.hv.2 h.q.ha h.bi h.pay.pos h.pay.pole.1 ut yn ie la high.eq high.w2 d0x1 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
     ·exact False.elim (FQ.f6 lp33fa36e064k5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d3x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k16 8 ζ h.q.ha h.bi h.so h.pay.pos h.pay.pole.1 ut yn ie high.eq high.w2 d0x1 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k16 9 ζ h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 ut yn cm ie la high.eq high.w2 d0x1 d0x2 d2x1
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
     ·exact False.elim (FQ.f6 lp33fa36e064k5 2 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d3x0)
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases step53 a (2) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact False.elim (FQ.f8 lp33fa36e064k7 1 h.q.hi ay high.eq d0x1 d0x2 d1x0 d3x0 d4x0 d6x0)
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f9 lp33fa36e064k8 2 h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so hg high.eq d0x2 d5x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k16 10 ζ h.q.hc h.q.hi h.pay.pole.1 ut high.eq d0x1 d0x3 d1x0 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k16 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 h.pay.floor ut ay hg high.eq d0x1 d0x2 d6x0
        ·rcases h.highCash64 high.toHigh53 with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
         ·exact False.elim (FQ.f1 lp33fa36e064k0 1 d0x0 d7x0)
         ·exact False.elim (FQ.f1 lp33fa36e064k0 2 d5x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k16 12 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq d0x1 d1x0 d2x0 d4x0 d5x0 d6x0 d7x2 d7x3
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (17) with d8x0|d8x0
          ·rcases step53 r (104) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (51) with d10x0|d10x0
            ·rcases step53 i (0) with d11x0|d11x0
             ·rcases step53 a (31) with d12x0|d12x0
              ·rcases step53 r (102) with d13x0|d13x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (14) with d14x0|d14x0
                ·rcases splitGap53 h.q.hp (by decide) (50) with d15x0|d15x0
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (13) with d16x0|d16x0
                  ·rcases step53 k (109) with d17x0|d17x0
                   ·rcases splitGap53 h.q.hp (by decide) (48) with d18x0|d18x0
                    ·rcases step53 a (20) with d19x0|d19x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k16 13 ζ h.q.hc h.pay.pole.1 ut ay high.eq high.w5 d0x1 d1x0 d2x0 d4x0 d6x0 d7x3 d11x0 d19x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k16 14 ζ h.q.hc h.pay.pole.1 ut ay high.eq high.w5 d1x0 d2x0 d4x0 d6x0 d7x3 d11x0 d18x0 d19x0
                    ·exact False.elim (FQ.f7 lp33fa36e064k6 5 high.w5 d0x1 d1x0 d4x0 d6x0 d11x0 d17x0 d18x0)
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k16 15 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d2x0 d4x0 d7x3 d16x0 d17x0
                  ·rcases step53 k (109) with d17x0|d17x0
                   ·exact False.elim (FQ.f9 lp33fa36e064k8 3 ya high.eq high.w5 d0x1 d1x0 d4x0 d6x0 d11x0 d16x0 d17x0)
                   ·rcases step53 p (196) with d18x0|d18x0
                    ·exact False.elim (FQ.f9 lp33fa36e064k8 4 h.q.he.2 high.eq high.w5 d1x0 d4x0 d7x3 d11x0 d15x0 d17x0 d18x0)
                    ·rcases step53 w (183) with d19x0|d19x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 0 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 ut ya hg high.eq d1x0 d2x0 d7x3 d16x0 d17x0 d19x0
                     ·exact False.elim (FQ.f5 lp33fa36e064k4 2 h.q.he.2 high.w5 d4x0 d11x0 d15x0 d19x0)
                 ·exact False.elim (FQ.f4 lp33fa36e064k3 0 h.q.hi d0x1 d1x0 d13x0 d15x0)
                ·rcases step53 p (181) with d15x0|d15x0
                 ·rcases splitGap53 h.q.hp (by decide) (50) with d16x0|d16x0
                  ·exact False.elim (FQ.f7 lp33fa36e064k6 6 h.q.he.2 ya hg high.eq high.w5 d11x0 d14x0 d16x0)
                  ·exact False.elim (FQ.f4 lp33fa36e064k3 0 h.q.hi d0x1 d1x0 d13x0 d16x0)
                 ·rcases splitGap53 h.q.hp (by decide) (50) with d16x0|d16x0
                  ·exact False.elim (FQ.f7 lp33fa36e064k6 6 h.q.he.2 ya hg high.eq high.w5 d11x0 d14x0 d16x0)
                  ·exact False.elim (FQ.f4 lp33fa36e064k3 0 h.q.hi d0x1 d1x0 d13x0 d16x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 1 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 ut ay high.eq d1x0 d2x0 d4x0 d6x0 d7x3 d12x0 d13x0
              ·exact False.elim (FQ.f6 lp33fa36e064k5 3 h.q.he.2 hg high.eq high.w5 d10x0 d11x0 d12x0)
             ·exact False.elim (FQ.f3 lp33fa36e064k2 0 h.q.he.2 d0x1 d1x0 d11x0)
            ·exact False.elim (FQ.f4 lp33fa36e064k3 1 h.q.hi d0x1 d1x0 d9x0 d10x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 2 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 ut ay high.eq d1x0 d2x0 d4x0 d6x0 d7x3 d8x0 d9x0
          ·rcases step53 i (0) with d9x0|d9x0
           ·rcases step53 k (110) with d10x0|d10x0
            ·exact False.elim (FQ.f9 lp33fa36e064k8 5 ya high.eq high.w5 d0x1 d1x0 d4x0 d6x0 d8x0 d9x0 d10x0)
            ·rcases splitGap53 h.q.hp (by decide) (52) with d11x0|d11x0
             ·exact False.elim (FQ.f7 lp33fa36e064k6 7 h.q.he.2 ya hg high.eq high.w5 d8x0 d9x0 d11x0)
             ·rcases step53 a (38) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 3 ζ h.q.hc h.q.hi h.pay.pole.1 h.pay.floor ut ay high.eq d0x1 d1x0 d2x0 d4x0 d6x0 d11x0 d12x0
              ·rcases step53 p (141) with d13x0|d13x0
               ·rcases step53 a (39) with d14x0|d14x0
                ·exact False.elim (FQ.f9 lp33fa36e064k8 6 h.pay.floor high.eq high.w5 d0x1 d1x0 d4x0 d9x0 d10x0 d13x0 d14x0)
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (19) with d15x0|d15x0
                 ·exact False.elim (FQ.f2 lp33fa36e064k1 5 ay d14x0 d15x0)
                 ·rcases splitGap53 h.q.hp (by decide) (53) with d16x0|d16x0
                  ·exact False.elim (FQ.f6 lp33fa36e064k5 4 h.q.he.2 hg high.eq high.w5 d9x0 d14x0 d16x0)
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 4 ζ h.q.hc h.pay.pole.1 h.pay.floor ut ay high.eq high.w5 d0x1 d1x0 d2x0 d4x0 d6x0 d9x0 d16x0
               ·rcases step53 e (0) with d14x0|d14x0
                ·exact False.elim (FQ.f3 lp33fa36e064k2 1 h.q.hi d0x1 d1x0 d14x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 5 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d2x0 d4x0 d10x0 d11x0 d13x0 d14x0
           ·exact False.elim (FQ.f3 lp33fa36e064k2 0 h.q.he.2 d0x1 d1x0 d9x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 6 ζ h.q.hi h.so h.pay.pos h.pay.pole.1 ut yn lm la high.eq d0x1 d1x0 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 7 ζ h.q.hi h.so h.pay.pos h.pay.pole.1 ut yn lm la high.eq d0x1 d1x0 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 8 ζ h.q.hi h.so h.pay.pos h.pay.pole.1 ut yn cm lm la high.eq d0x1 d1x0 d2x0 d4x1
    ·exact False.elim (FQ.f4 lp33fa36e064k3 2 h.q.he.2 h.bi d0x1 d1x0 d2x0)
   ·exact False.elim (FQ.f6 lp33fa36e064k5 5 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
  ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
   ·exact False.elim (FQ.f7 lp33fa36e064k6 8 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x1 d1x0)
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact False.elim (FQ.f6 lp33fa36e064k5 6 h.q.he.1 ay high.eq d0x1 d1x0 d2x0 d3x0)
     ·rcases step53 k (85) with d4x0|d4x0
      ·rcases step53 w (172) with d5x0|d5x0
       ·exact False.elim (FQ.f9 lp33fa36e064k8 7 h.q.hv.1 h.b0 h.so hg ie high.eq d0x1 d1x0 d4x0 d5x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact False.elim (FQ.f8 lp33fa36e064k7 2 h.q.hv.1 ay ie high.eq high.w5 d1x0 d2x0 d5x0 d6x0)
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f9 lp33fa36e064k8 8 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d0x1 d4x0 d7x0)
         ·exact False.elim (FQ.f7 lp33fa36e064k6 9 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d4x0 d7x0)
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 9 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 ut ay hg ie high.eq d0x1 d0x3 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 10 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x3 d1x0 d2x0 d6x0
       ·exact False.elim (FQ.f6 lp33fa36e064k5 7 ie high.w2 d0x1 d5x0 d5x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 11 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ie lm high.eq d0x1 d2x0 d2x1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact False.elim (FQ.f8 lp33fa36e064k7 3 h.q.hv.1 ay ie lm high.eq d0x1 d3x0)
     ·rcases step53 k (255) with d4x0|d4x0
      ·exact False.elim (FQ.f10 lp33fa36e064k9 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ya ie high.eq d0x1 d2x0 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 12 ζ h.bi h.so h.pay.pos h.pay.pole.1 ut ie lm high.eq d0x1 d0x2 d2x0 d2x1 d3x0 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 13 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut ay cm ie lm high.eq d0x1 d2x1
  ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
   ·exact False.elim (FQ.f7 lp33fa36e064k6 8 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x1 d1x0)
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact False.elim (FQ.f6 lp33fa36e064k5 6 h.q.he.1 ay high.eq d0x1 d1x0 d2x0 d3x0)
     ·rcases step53 k (85) with d4x0|d4x0
      ·rcases step53 w (172) with d5x0|d5x0
       ·exact False.elim (FQ.f9 lp33fa36e064k8 7 h.q.hv.1 h.b0 h.so hg ie high.eq d0x1 d1x0 d4x0 d5x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact False.elim (FQ.f8 lp33fa36e064k7 2 h.q.hv.1 ay ie high.eq high.w5 d1x0 d2x0 d5x0 d6x0)
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f9 lp33fa36e064k8 8 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d0x1 d4x0 d7x0)
         ·exact False.elim (FQ.f7 lp33fa36e064k6 9 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d4x0 d7x0)
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 9 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 ut ay hg ie high.eq d0x1 d0x3 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 10 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x3 d1x0 d2x0 d6x0
       ·exact False.elim (FQ.f6 lp33fa36e064k5 7 ie high.w2 d0x1 d5x0 d5x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 14 ζ h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ie lm high.eq d0x1 d2x0 d2x1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact False.elim (FQ.f8 lp33fa36e064k7 3 h.q.hv.1 ay ie lm high.eq d0x1 d3x0)
     ·rcases step53 k (255) with d4x0|d4x0
      ·exact False.elim (FQ.f10 lp33fa36e064k9 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ya ie high.eq d0x1 d2x0 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 12 ζ h.bi h.so h.pay.pos h.pay.pole.1 ut ie lm high.eq d0x1 d0x2 d2x0 d2x1 d3x0 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp33fa36e064k17 13 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut ay cm ie lm high.eq d0x1 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x328p0r1

section ProofsLocalPay72PriceProofE6463x503tr2
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp748ad82100r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp748ad82100r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp748ad82100r2:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp748ad82100r3:FQ.R:=.le (.k 3) (.v 0)
private noncomputable def lp748ad82100r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp748ad82100r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp748ad82100r6:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp748ad82100r7:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp748ad82100r8:FQ.R:=.le (.add (.k 513) (.k 1)) (.v 1)
private noncomputable def lp748ad82100r9:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 256))
private noncomputable def lp748ad82100r10:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp748ad82100r11:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp748ad82100r12:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 2))
private noncomputable def lp748ad82100r13:FQ.R:=.le (.mul (2) (.add (.sub (.v 1) (.v 3)) (.v 2))) (.mul (256) (.k 0))
private noncomputable def lp748ad82100r14:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 2)
private noncomputable def lp748ad82100r15:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp748ad82100r16:FQ.R:=.eq (.add (.sub (.v 1) (.v 2)) (.v 3)) (.k 0)
private noncomputable def lp748ad82100r17:FQ.R:=.le (.add (.sub (.v 4) (.mul (2) (.v 3))) (.k 1)) (.v 1)
private noncomputable def lp748ad82100r18:FQ.R:=.le (.add (.v 2) (.mul (2) (.v 3))) (.mul (2) (.v 4))
private noncomputable def lp748ad82100r19:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp748ad82100r20:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp748ad82100r21:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp748ad82100r22:FQ.R:=.le (.v 2) (.add (.v 3) (.v 1))
private noncomputable def lp748ad82100r23:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lp748ad82100r24:FQ.R:=.le (.mul (256) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 2)))
private noncomputable def lp748ad82100r25:FQ.R:=.le (.v 4) (.k 2)
private noncomputable def lp748ad82100r26:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def lp748ad82100r27:FQ.R:=.le (.v 2) (.add (.v 3) (.v 0))
private noncomputable def lp748ad82100r28:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def lp748ad82100r29:FQ.R:=.le (.v 4) (.k 3)
private noncomputable def lp748ad82100r30:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp748ad82100r31:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp748ad82100r32:FQ.R:=.le (.add (.k 307) (.k 1)) (.v 4)
private noncomputable def lp748ad82100r33:FQ.R:=.le (.v 3) (.k 152)
private noncomputable def lp748ad82100r34:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lp748ad82100r35:FQ.R:=.eq (.v 2) (.mul (3) (.k 256))
private noncomputable def lp748ad82100r36:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def lp748ad82100r37:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lp748ad82100r38:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp748ad82100r39:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp748ad82100r40:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp748ad82100r41:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 100))
private noncomputable def lp748ad82100r42:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 3)
private noncomputable def lp748ad82100r43:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp748ad82100r44:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp748ad82100r45:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp748ad82100r46:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp748ad82100r47:FQ.R:=.eq (.v 5) (.mul (3) (.k 256))
private noncomputable def lp748ad82100r48:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 255))
private noncomputable def lp748ad82100r49:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lp748ad82100r50:FQ.R:=.eq (.v 4) (.mul (3) (.k 256))
private noncomputable def lp748ad82100r51:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp748ad82100r52:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 256))
private noncomputable def lp748ad82100r53:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp748ad82100r54:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp748ad82100r55:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp748ad82100r56:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp748ad82100r57:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def lp748ad82100r58:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 1)))
private noncomputable def lp748ad82100r59:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 3)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def lp748ad82100r60:FQ.R:=.le (.v 5) (.v 6)
private noncomputable def lp748ad82100r61:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def lp748ad82100r62:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lp748ad82100r63:FQ.R:=.le (.mul (256) (.add (.neg (.k 1)) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 6)) (.v 4)))
private noncomputable def lp748ad82100r64:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp748ad82100r65:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 6)) (.v 5))) (.mul (256) (.k 2))
private noncomputable def lp748ad82100r66:FQ.R:=.le (.add (.k 307) (.k 1)) (.v 5)
private noncomputable def lp748ad82100r67:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp748ad82100r68:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 102))
private noncomputable def lp748ad82100r69:FQ.R:=.le (.mul (2) (.add (.k 255) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lp748ad82100r70:FQ.R:=.le (.v 3) (.k 511)
private noncomputable def lp748ad82100r71:FQ.R:=.le (.mul (256) (.add (.k 7) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 6)) (.v 4)))
private noncomputable def lp748ad82100r72:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp748ad82100r73:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lp748ad82100r74:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lp748ad82100r75:FQ.R:=.le (.v 3) (.k 513)
private noncomputable def lp748ad82100r76:FQ.R:=.le (.add (.k 1025) (.k 1)) (.v 6)
private noncomputable def lp748ad82100r77:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp748ad82100r78:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 3))) (.mul (2) (.v 4))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp748ad82100r79:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp748ad82100r80:FQ.R:=.eq (.v 1) (.mul (3) (.k 256))
private noncomputable def lp748ad82100r81:FQ.R:=.le (.mul (2) (.add (.k 255) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lp748ad82100r82:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def lp748ad82100r83:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def lp748ad82100r84:FQ.R:=.le (.add (.k 1024) (.k 1)) (.v 0)
private noncomputable def lp748ad82100r85:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp748ad82100r86:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 6)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def lp748ad82100r87:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lp748ad82100r88:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp748ad82100r89:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lp748ad82100r90:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp748ad82100r91:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 256))
private noncomputable def lp748ad82100r92:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp748ad82100r93:FQ.R:=.le (.add (.v 6) (.k 1)) (.v 5)
private noncomputable def lp748ad82100r94:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 6))
private noncomputable def lp748ad82100r95:FQ.R:=.eq (.v 7) (.mul (3) (.k 256))
private noncomputable def lp748ad82100r96:FQ.R:=.le (.mul (4) (.k 256)) (.v 7)
private noncomputable def lp748ad82100r97:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def lp748ad82100r98:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def lp748ad82100r99:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (256) (.k 2))
private noncomputable def lp748ad82100r100:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def lp748ad82100r101:FQ.R:=.le (.v 7) (.k 205)
private noncomputable def lp748ad82100r102:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp748ad82100r103:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp748ad82100r104:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def lp748ad82100r105:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp748ad82100r106:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (256) (.k 2))
private noncomputable def lp748ad82100r107:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 101))
private noncomputable def lp748ad82100r108:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lp748ad82100r109:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp748ad82100r110:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 4)) (.v 1)))
private noncomputable def lp748ad82100r111:FQ.R:=.eq (.v 2) (.k 256)
private noncomputable def lp748ad82100r112:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5))))) (.mul (2) (.v 8))
private noncomputable def lp748ad82100r113:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 101))
private noncomputable def lp748ad82100r114:FQ.R:=.le (.v 8) (.k 402)
private noncomputable def lp748ad82100r115:FQ.R:=.le (.v 8) (.k 428)
private noncomputable def lp748ad82100r116:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 99))
private noncomputable def lp748ad82100r117:FQ.R:=.le (.v 8) (.k 454)
private noncomputable def lp748ad82100r118:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 98))
private noncomputable def lp748ad82100r119:FQ.R:=.le (.v 8) (.k 480)
private noncomputable def lp748ad82100r120:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 96))
private noncomputable def lp748ad82100r121:FQ.R:=.le (.v 8) (.k 532)
private noncomputable def lp748ad82100r122:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lp748ad82100r123:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 5))
private noncomputable def lp748ad82100r124:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 5)) (.v 3)))
private noncomputable def lp748ad82100r125:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lp748ad82100r126:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 8)) (.v 6)) (.mul (2) (.v 0)))
private noncomputable def lp748ad82100r127:FQ.R:=.le (.v 7) (.k 220)
private noncomputable def lp748ad82100r128:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 24))
private noncomputable def lp748ad82100r129:FQ.R:=.le (.mul (2) (.add (.k 98) (.k 1))) (.sub (.v 5) (.v 8))
private noncomputable def lp748ad82100r130:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 26))
private noncomputable def lp748ad82100r131:FQ.R:=.le (.mul (2) (.add (.k 99) (.k 1))) (.sub (.v 5) (.v 8))
private noncomputable def lp748ad82100r132:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 28))
private noncomputable def lp748ad82100r133:FQ.R:=.le (.mul (2) (.add (.k 100) (.k 1))) (.sub (.v 5) (.v 8))
private noncomputable def lp748ad82100r134:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lp748ad82100r135:FQ.R:=.eq (.v 6) (.mul (3) (.k 256))
private noncomputable def lp748ad82100r136:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def lp748ad82100r137:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def lp748ad82100r138:FQ.R:=.le (.v 4) (.k 512)
private noncomputable def lp748ad82100r139:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp748ad82100r140:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp748ad82100r141:FQ.R:=.le (.v 4) (.k 511)
private noncomputable def lp748ad82100r142:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (256) (.k 7))
private noncomputable def lp748ad82100r143:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40000003000) (.sub (.v 0) (.v 1))) (.mul (40000003000) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (14665598443) (.v 3))) (.mul (18249581226) (.sub (.v 4) (.v 5)))) (.mul (-32915179269) (.v 6))) (.mul (-19454822929) (.sub (.v 7) (.v 5)))) (.mul (602620952) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (5960015932) (.v 11))) (.mul (516898034) (.v 12))) (.mul (200) (.v 10))) (.k 0)
private noncomputable def lp748ad82100r144:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp748ad82100r145:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp748ad82100r146:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp748ad82100r147:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def lp748ad82100r148:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def lp748ad82100r149:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp748ad82100r150:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp748ad82100r151:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def lp748ad82100r152:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp748ad82100r153:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp748ad82100r154:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp748ad82100r155:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp748ad82100r156:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp748ad82100r157:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp748ad82100r158:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp748ad82100r159:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp748ad82100r160:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def lp748ad82100r161:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp748ad82100r162:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 0))
private noncomputable def lp748ad82100r163:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp748ad82100r164:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 1))
private noncomputable def lp748ad82100r165:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp748ad82100r166:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp748ad82100r167:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def lp748ad82100r168:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp748ad82100r169:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 8)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 12))
private noncomputable def lp748ad82100r170:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 8)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 12))
private noncomputable def lp748ad82100r171:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp748ad82100r172:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp748ad82100r173:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def lp748ad82100r174:FQ.R:=.le (.k 256) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp748ad82100r175:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp748ad82100r176:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lp748ad82100r177:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40000003000) (.sub (.v 0) (.v 1))) (.mul (40000003000) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (14665598443) (.v 3))) (.mul (18249581226) (.sub (.v 4) (.v 5)))) (.mul (-32915179269) (.v 6))) (.mul (-19454822929) (.sub (.v 7) (.v 5)))) (.mul (602620952) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (5960015932) (.v 11))) (.mul (120) (.v 6))) (.mul (516898034) (.v 12))) (.mul (200) (.v 10))) (.mul (22967305) (.v 13))) (.k 0)
private noncomputable def lp748ad82100r178:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp748ad82100r179:FQ.R:=.le (.k 256) (.v 13)
private noncomputable def lp748ad82100r180:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp748ad82100r181:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.neg (.k 1)))
private noncomputable def lp748ad82100r182:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp748ad82100r183:FQ.R:=.le (.mul (256) (.add (.neg (.k 1)) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp748ad82100r184:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp748ad82100r185:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lp748ad82100r186:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.k 0))
private noncomputable def lp748ad82100r187:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def lp748ad82100r188:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def lp748ad82100r189:FQ.R:=.le (.v 7) (.k 3)
private noncomputable def lp748ad82100r190:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp748ad82100r191:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 7)
private noncomputable def lp748ad82100r192:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 4)
private noncomputable def lp748ad82100r193:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def lp748ad82100r194:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 1))
private noncomputable def lp748ad82100r195:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def lp748ad82100r196:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp748ad82100r197:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def lp748ad82100r198:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp748ad82100r199:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp748ad82100r200:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp748ad82100r201:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def lp748ad82100r202:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def lp748ad82100r203:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 12) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp748ad82100r204:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp748ad82100r205:FQ.R:=.le (.mul (256) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp748ad82100r206:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def lp748ad82100r207:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def lp748ad82100r208:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def lp748ad82100r209:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 2))
private noncomputable def lp748ad82100r210:FQ.R:=.le (.mul (2) (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp748ad82100r211:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp748ad82100r212:FQ.R:=.le (.sub (.v 13) (.k 256)) (.v 11)
private noncomputable def lp748ad82100r213:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def lp748ad82100r214:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 4))
private noncomputable def lp748ad82100r215:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.k 2))
private noncomputable def lp748ad82100r216:FQ.R:=.le (.v 7) (.k 307)
private noncomputable def lp748ad82100r217:FQ.R:=.le (.mul (2) (.add (.k 102) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp748ad82100r218:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp748ad82100r219:FQ.R:=.le (.add (.k 152) (.k 1)) (.v 3)
private noncomputable def lp748ad82100r220:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def lp748ad82100r221:FQ.R:=.le (.mul (2) (.add (.k 101) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp748ad82100r222:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def lp748ad82100r223:FQ.R:=.eq (.v 13) (.k 256)
private noncomputable def lp748ad82100r224:FQ.R:=.eq (.v 13) (.mul (2) (.k 256))
private noncomputable def lp748ad82100r225:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def lp748ad82100r226:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp748ad82100r227:FQ.R:=.le (.add (.k 205) (.k 1)) (.v 4)
private noncomputable def lp748ad82100r228:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp748ad82100r229:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def lp748ad82100r230:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 13)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp748ad82100r231:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp748ad82100r232:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 12)
private noncomputable def lp748ad82100r233:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp748ad82100r234:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def lp748ad82100r235:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def lp748ad82100r236:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp748ad82100r237:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp748ad82100r238:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp748ad82100r239:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def lp748ad82100r240:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp748ad82100r241:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp748ad82100r242:FQ.R:=.le (.add (.k 532) (.k 1)) (.v 12)
private noncomputable def lp748ad82100r243:FQ.R:=.le (.v 3) (.k 218)
private noncomputable def lp748ad82100r244:FQ.R:=.le (.mul (2) (.add (.k 96) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp748ad82100r245:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 98))
private noncomputable def lp748ad82100r246:FQ.R:=.le (.add (.k 218) (.k 1)) (.v 3)
private noncomputable def lp748ad82100r247:FQ.R:=.le (.v 8) (.k 50)
private noncomputable def lp748ad82100r248:FQ.R:=.le (.mul (2) (.add (.k 24) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp748ad82100r249:FQ.R:=.le (.add (.k 454) (.k 1)) (.v 12)
private noncomputable def lp748ad82100r250:FQ.R:=.le (.add (.k 50) (.k 1)) (.v 8)
private noncomputable def lp748ad82100r251:FQ.R:=.le (.v 8) (.k 54)
private noncomputable def lp748ad82100r252:FQ.R:=.le (.mul (2) (.add (.k 26) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp748ad82100r253:FQ.R:=.le (.add (.k 402) (.k 1)) (.v 12)
private noncomputable def lp748ad82100r254:FQ.R:=.le (.mul (2) (.add (.k 28) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp748ad82100r255:FQ.R:=.le (.v 3) (.k 220)
private noncomputable def lp748ad82100r256:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 104))
private noncomputable def lp748ad82100r257:FQ.R:=.le (.add (.k 220) (.k 1)) (.v 3)
private noncomputable def lp748ad82100r258:FQ.R:=.le (.v 12) (.k 324)
private noncomputable def lp748ad82100r259:FQ.R:=.le (.v 8) (.k 68)
private noncomputable def lp748ad82100r260:FQ.R:=.le (.add (.k 324) (.k 1)) (.v 12)
private noncomputable def lp748ad82100r261:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 8)
private noncomputable def lp748ad82100r262:FQ.R:=.le (.mul (2) (.add (.k 104) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp748ad82100r263:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 12)
private noncomputable def lp748ad82100r264:FQ.R:=.eq (.v 13) (.mul (3) (.k 256))
private noncomputable def lp748ad82100r265:FQ.R:=.le (.mul (2) (.v 13)) (.mul (3) (.v 11))
private noncomputable def lp748ad82100r266:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.k 7))
private noncomputable def lp748ad82100r267:FQ.R:=.le (.mul (2) (.add (.k 255) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp748ad82100r268:FQ.R:=.le (.mul (256) (.add (.k 7) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp748ad82100r269:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 0))
private noncomputable def lp748ad82100r270:FQ.R:=.le (.add (.k 512) (.k 1)) (.v 4)
private noncomputable def lp748ad82100r271:FQ.R:=.le (.v 3) (.k 512)
private noncomputable def lp748ad82100r272:FQ.R:=.le (.add (.k 511) (.k 1)) (.v 3)
private noncomputable def lp748ad82100r273:FQ.R:=.le (.v 7) (.k 1025)
private noncomputable def lp748ad82100r274:FQ.R:=.le (.mul (2) (.add (.k 256) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp748ad82100r275:FQ.R:=.le (.add (.k 512) (.k 1)) (.v 3)
private noncomputable def lp748ad82100r276:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 256))
private noncomputable def lp748ad82100r277:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp748ad82100r278:FQ.R:=.le (.v 10) (.k 3)
private noncomputable def lp748ad82100r279:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 10)
private noncomputable def lp748ad82100r280:FQ.R:=.le (.v 7) (.k 1024)
private noncomputable def lp748ad82100r281:FQ.R:=.le (.v 7) (.k 1026)
private noncomputable def lp748ad82100r282:FQ.R:=.le (.add (.k 1026) (.k 1)) (.v 7)
private noncomputable def lp748ad82100r283:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lp748ad82100r284:FQ.R:=.eq (.v 8) (.k 1)
@[reducible] private noncomputable def lp748ad82100c0:List FQ.C:=[⟨[lp748ad82100r0,lp748ad82100r1],[1,1]⟩,⟨[lp748ad82100r1,lp748ad82100r0],[1,1]⟩,⟨[lp748ad82100r2,lp748ad82100r3],[1,1]⟩]
private theorem lp748ad82100k0:FQ.allOk 1 lp748ad82100c0=true:=by decide +kernel
@[reducible] private noncomputable def lp748ad82100c1:List FQ.C:=[⟨[lp748ad82100r0,lp748ad82100r4,lp748ad82100r5],[1,2,1]⟩,⟨[lp748ad82100r6,lp748ad82100r0,lp748ad82100r7],[1,1,1]⟩,⟨[lp748ad82100r2,lp748ad82100r8,lp748ad82100r9],[1,1,1]⟩]
private theorem lp748ad82100k1:FQ.allOk 2 lp748ad82100c1=true:=by decide +kernel
@[reducible] private noncomputable def lp748ad82100c2:List FQ.C:=[⟨[lp748ad82100r2,lp748ad82100r4,lp748ad82100r10,lp748ad82100r11],[3,1,1,2]⟩]
private theorem lp748ad82100k2:FQ.allOk 3 lp748ad82100c2=true:=by decide +kernel
@[reducible] private noncomputable def lp748ad82100c3:List FQ.C:=[⟨[lp748ad82100r2,lp748ad82100r12,lp748ad82100r13,lp748ad82100r14,lp748ad82100r15],[2,1,1,3,2]⟩]
private theorem lp748ad82100k3:FQ.allOk 4 lp748ad82100c3=true:=by decide +kernel
@[reducible] private noncomputable def lp748ad82100c4:List FQ.C:=[⟨[lp748ad82100r2,lp748ad82100r16,lp748ad82100r17,lp748ad82100r18,lp748ad82100r19],[1,2,2,1,1]⟩,⟨[lp748ad82100r20,lp748ad82100r21,lp748ad82100r22,lp748ad82100r23,lp748ad82100r24],[2,2,2,2,1]⟩,⟨[lp748ad82100r20,lp748ad82100r21,lp748ad82100r22,lp748ad82100r25,lp748ad82100r24],[2,2,2,2,1]⟩,⟨[lp748ad82100r26,lp748ad82100r27,lp748ad82100r25,lp748ad82100r28,lp748ad82100r24],[2,2,2,-2,1]⟩,⟨[lp748ad82100r26,lp748ad82100r27,lp748ad82100r29,lp748ad82100r28,lp748ad82100r24],[2,2,2,-2,1]⟩,⟨[lp748ad82100r20,lp748ad82100r21,lp748ad82100r30,lp748ad82100r31,lp748ad82100r32,lp748ad82100r33],[7,3,1,1,1,2]⟩,⟨[lp748ad82100r2,lp748ad82100r34,lp748ad82100r35,lp748ad82100r36,lp748ad82100r9,lp748ad82100r23],[5,1,-4,3,6,3]⟩]
private theorem lp748ad82100k4:FQ.allOk 5 lp748ad82100c4=true:=by decide +kernel
@[reducible] private noncomputable def lp748ad82100c5:List FQ.C:=[⟨[lp748ad82100r2,lp748ad82100r37,lp748ad82100r38,lp748ad82100r39,lp748ad82100r40,lp748ad82100r41,lp748ad82100r42],[7,6,-5,1,5,9,5]⟩,⟨[lp748ad82100r2,lp748ad82100r43,lp748ad82100r44,lp748ad82100r45,lp748ad82100r46,lp748ad82100r47,lp748ad82100r48],[5,3,3,3,1,-4,6]⟩,⟨[lp748ad82100r2,lp748ad82100r43,lp748ad82100r44,lp748ad82100r49,lp748ad82100r50,lp748ad82100r51,lp748ad82100r52],[5,3,3,1,-4,3,6]⟩,⟨[lp748ad82100r2,lp748ad82100r43,lp748ad82100r53,lp748ad82100r54,lp748ad82100r55,lp748ad82100r56],[2,1,1,-3,1,1]⟩,⟨[lp748ad82100r57,lp748ad82100r58,lp748ad82100r28,lp748ad82100r55,lp748ad82100r59],[1,1,-5,1,1]⟩]
private theorem lp748ad82100k5:FQ.allOk 6 lp748ad82100c5=true:=by decide +kernel
@[reducible] private noncomputable def lp748ad82100c6:List FQ.C:=[⟨[lp748ad82100r20,lp748ad82100r21,lp748ad82100r30,lp748ad82100r31,lp748ad82100r60,lp748ad82100r61,lp748ad82100r62,lp748ad82100r63],[14,4,2,2,2,2,6,1]⟩,⟨[lp748ad82100r2,lp748ad82100r43,lp748ad82100r30,lp748ad82100r64,lp748ad82100r65,lp748ad82100r66,lp748ad82100r67,lp748ad82100r68],[2,4,1,1,1,3,3,2]⟩,⟨[lp748ad82100r20,lp748ad82100r21,lp748ad82100r30,lp748ad82100r31,lp748ad82100r61,lp748ad82100r69,lp748ad82100r70,lp748ad82100r71],[14,4,2,2,2,2,6,1]⟩,⟨[lp748ad82100r20,lp748ad82100r21,lp748ad82100r72,lp748ad82100r73,lp748ad82100r74,lp748ad82100r50,lp748ad82100r75,lp748ad82100r76],[3,2,1,1,3,2,3,3]⟩,⟨[lp748ad82100r77,lp748ad82100r78,lp748ad82100r79,lp748ad82100r80,lp748ad82100r81,lp748ad82100r82,lp748ad82100r83,lp748ad82100r84],[19,2,5,46,11,19,5,29]⟩,⟨[lp748ad82100r20,lp748ad82100r72,lp748ad82100r73,lp748ad82100r74,lp748ad82100r85,lp748ad82100r86],[3,3,1,2,1,2]⟩,⟨[lp748ad82100r2,lp748ad82100r87,lp748ad82100r88,lp748ad82100r89,lp748ad82100r90,lp748ad82100r55,lp748ad82100r50,lp748ad82100r91],[3,1,-1,1,-5,-1,-2,3]⟩]
private theorem lp748ad82100k6:FQ.allOk 7 lp748ad82100c6=true:=by decide +kernel
@[reducible] private noncomputable def lp748ad82100c7:List FQ.C:=[⟨[lp748ad82100r20,lp748ad82100r21,lp748ad82100r30,lp748ad82100r45,lp748ad82100r92,lp748ad82100r93,lp748ad82100r94,lp748ad82100r65,lp748ad82100r95],[14,6,1,2,2,5,-1,2,-2]⟩,⟨[lp748ad82100r20,lp748ad82100r21,lp748ad82100r30,lp748ad82100r45,lp748ad82100r92,lp748ad82100r93,lp748ad82100r94,lp748ad82100r65,lp748ad82100r96],[14,6,1,2,2,5,-1,2,2]⟩,⟨[lp748ad82100r20,lp748ad82100r21,lp748ad82100r30,lp748ad82100r31,lp748ad82100r97,lp748ad82100r98,lp748ad82100r99,lp748ad82100r100,lp748ad82100r101],[7,3,1,1,6,-3,1,3,5]⟩]
private theorem lp748ad82100k7:FQ.allOk 8 lp748ad82100c7=true:=by decide +kernel
@[reducible] private noncomputable def lp748ad82100c8:List FQ.C:=[⟨[lp748ad82100r2,lp748ad82100r43,lp748ad82100r44,lp748ad82100r45,lp748ad82100r102,lp748ad82100r103,lp748ad82100r104,lp748ad82100r105,lp748ad82100r106,lp748ad82100r107],[5,7,3,3,1,1,6,-3,1,5]⟩,⟨[lp748ad82100r2,lp748ad82100r108,lp748ad82100r109,lp748ad82100r79,lp748ad82100r110,lp748ad82100r111,lp748ad82100r112,lp748ad82100r40,lp748ad82100r113,lp748ad82100r114],[38,-10,14,20,20,36,1,72,26,2]⟩,⟨[lp748ad82100r2,lp748ad82100r108,lp748ad82100r109,lp748ad82100r79,lp748ad82100r110,lp748ad82100r111,lp748ad82100r112,lp748ad82100r40,lp748ad82100r41,lp748ad82100r115],[38,-10,14,20,20,36,1,72,26,2]⟩,⟨[lp748ad82100r2,lp748ad82100r108,lp748ad82100r109,lp748ad82100r79,lp748ad82100r110,lp748ad82100r111,lp748ad82100r112,lp748ad82100r40,lp748ad82100r116,lp748ad82100r117],[38,-10,14,20,20,36,1,72,26,2]⟩,⟨[lp748ad82100r2,lp748ad82100r108,lp748ad82100r109,lp748ad82100r79,lp748ad82100r110,lp748ad82100r111,lp748ad82100r112,lp748ad82100r40,lp748ad82100r118,lp748ad82100r119],[38,-10,14,20,20,36,1,72,26,2]⟩,⟨[lp748ad82100r2,lp748ad82100r108,lp748ad82100r109,lp748ad82100r79,lp748ad82100r110,lp748ad82100r111,lp748ad82100r112,lp748ad82100r40,lp748ad82100r120,lp748ad82100r121],[38,-10,14,20,20,36,1,72,26,2]⟩,⟨[lp748ad82100r20,lp748ad82100r122,lp748ad82100r123,lp748ad82100r79,lp748ad82100r124,lp748ad82100r125,lp748ad82100r126,lp748ad82100r127,lp748ad82100r128,lp748ad82100r129],[8,6,6,4,3,12,4,6,6,12]⟩,⟨[lp748ad82100r20,lp748ad82100r122,lp748ad82100r123,lp748ad82100r79,lp748ad82100r124,lp748ad82100r125,lp748ad82100r126,lp748ad82100r127,lp748ad82100r130,lp748ad82100r131],[8,6,6,4,3,12,4,6,6,12]⟩,⟨[lp748ad82100r20,lp748ad82100r122,lp748ad82100r123,lp748ad82100r79,lp748ad82100r124,lp748ad82100r125,lp748ad82100r126,lp748ad82100r127,lp748ad82100r132,lp748ad82100r133],[8,6,6,4,3,12,4,6,6,12]⟩,⟨[lp748ad82100r2,lp748ad82100r43,lp748ad82100r30,lp748ad82100r64,lp748ad82100r134,lp748ad82100r135,lp748ad82100r136,lp748ad82100r137,lp748ad82100r138,lp748ad82100r67],[2,11,3,3,-2,-4,1,1,6,7]⟩,⟨[lp748ad82100r2,lp748ad82100r43,lp748ad82100r44,lp748ad82100r45,lp748ad82100r139,lp748ad82100r134,lp748ad82100r135,lp748ad82100r140,lp748ad82100r141,lp748ad82100r142],[4,8,2,2,2,-2,-4,2,2,1]⟩]
private theorem lp748ad82100k8:FQ.allOk 9 lp748ad82100c8=true:=by decide +kernel
@[reducible] private noncomputable def lp748ad82100c9:List FQ.C:=[⟨[lp748ad82100r143,lp748ad82100r144,lp748ad82100r20,lp748ad82100r30,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r147,lp748ad82100r148,lp748ad82100r149,lp748ad82100r150,lp748ad82100r151,lp748ad82100r152,lp748ad82100r153],[4,23840063728,23518326512,103321449352,800,800,2067592136,601,2410483207,402,131660716674,2410483207,-58662392172,4820968416]⟩,⟨[lp748ad82100r143,lp748ad82100r144,lp748ad82100r20,lp748ad82100r30,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r155,lp748ad82100r147,lp748ad82100r149,lp748ad82100r152,lp748ad82100r156],[1,5960015932,40000002400,25830362338,200,200,516898034,1205242104,65830358337,602620952,32915179269,-14665598043,34120420772]⟩,⟨[lp748ad82100r143,lp748ad82100r144,lp748ad82100r30,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r158,lp748ad82100r150,lp748ad82100r159,lp748ad82100r160,lp748ad82100r161,lp748ad82100r162],[2,11920031864,167993606258,1033796068,2410484007,201,1205241904,29331196086,78794763296,30536438790,1205241904,42295601246,42295600844]⟩,⟨[lp748ad82100r143,lp748ad82100r144,lp748ad82100r20,lp748ad82100r30,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r150,lp748ad82100r152,lp748ad82100r160,lp748ad82100r163],[2,11920031864,12964405160,52865964976,602621352,602621352,1033796068,2410484007,201,1205241904,65227736784,-29331196086,1205241904,602621754]⟩,⟨[lp748ad82100r143,lp748ad82100r144,lp748ad82100r20,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r158,lp748ad82100r151,lp748ad82100r152,lp748ad82100r163,lp748ad82100r164],[6,35760095592,115277482168,39999997400,39999997400,3101388204,7231452021,603,42361268016,79999992400,42361268016,-7993595858,117491083214,38745542304]⟩,⟨[lp748ad82100r143,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r30,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r152,lp748ad82100r163,lp748ad82100r166],[6,35760095592,136481683088,35277489768,32963388976,68240842744,68240842744,3101388204,7231452021,603,48488094830,61009392526,3615725712]⟩,⟨[lp748ad82100r143,lp748ad82100r144,lp748ad82100r20,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r150,lp748ad82100r151,lp748ad82100r152,lp748ad82100r163,lp748ad82100r164],[2,11920031864,11759163256,400,400,1033796068,2410484007,201,14120422672,39999996200,14120422672,-29331196086,25830362338,12915180768]⟩,⟨[lp748ad82100r143,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r30,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r167,lp748ad82100r150,lp748ad82100r168,lp748ad82100r166],[10,59600159320,146655980430,34285586206,209283163232,61072877178,61072877178,5168980340,12052420035,1005,24510230074,182495812260,24510230074,30536439594]⟩,⟨[lp748ad82100r143,lp748ad82100r144,lp748ad82100r30,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r150,lp748ad82100r151,lp748ad82100r152,lp748ad82100r168,lp748ad82100r169,lp748ad82100r164],[134,798642134888,3343676821532,45746011644,161502428469,13467,198342818661,4351838209766,257138684541,-1436027827242,999528862360,11759162456,117591611093]⟩,⟨[lp748ad82100r143,lp748ad82100r144,lp748ad82100r30,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r158,lp748ad82100r150,lp748ad82100r152,lp748ad82100r168,lp748ad82100r170],[94,560241497608,3013862628212,235183214146,235183214146,25070091892,113292748329,9447,56646369488,237332596424,2797898446602,-612071345278,766494946152,11759161652]⟩,⟨[lp748ad82100r143,lp748ad82100r144,lp748ad82100r171,lp748ad82100r30,lp748ad82100r172,lp748ad82100r43,lp748ad82100r145,lp748ad82100r154,lp748ad82100r173,lp748ad82100r157,lp748ad82100r148,lp748ad82100r150,lp748ad82100r151,lp748ad82100r174],[2,11920031864,5168981944,100895529432,32694067668,2067591734,2067591734,2410484007,1033796068,201,1205241904,69965544414,2239037972,16733190981]⟩,⟨[lp748ad82100r143,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r30,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r175,lp748ad82100r147,lp748ad82100r159,lp748ad82100r176],[1,5960015932,32915179269,5879581628,25830361936,1205241703,1205241703,516898034,1205242104,201,602620952,30504696062,9124790613]⟩]
private theorem lp748ad82100k9:FQ.allOk 13 lp748ad82100c9=true:=by decide +kernel
@[reducible] private noncomputable def lp748ad82100c10:List FQ.C:=[⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r178,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r175,lp748ad82100r147,lp748ad82100r179,lp748ad82100r180,lp748ad82100r181],[1,5960015932,32915179149,5879581628,30504696062,1205241703,1205241703,516898034,1205242104,201,602620952,22967305,35179030188,9124790613]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r30,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r155,lp748ad82100r182,lp748ad82100r147,lp748ad82100r179,lp748ad82100r67,lp748ad82100r1,lp748ad82100r183],[2,11920031864,192963372816,68240841704,68240841704,1033796068,2410484208,65830357896,65830358298,1205241904,45934610,136481682368,190552877410,14665597923]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r178,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r175,lp748ad82100r147,lp748ad82100r179,lp748ad82100r180,lp748ad82100r184,lp748ad82100r181],[1,5960015932,32915179149,30504696062,1205241703,1205241703,516898034,1205242104,201,602620952,22967305,35179030188,5879581628,9124790613]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r146,lp748ad82100r155,lp748ad82100r157,lp748ad82100r147,lp748ad82100r179,lp748ad82100r180,lp748ad82100r184,lp748ad82100r185,lp748ad82100r162,lp748ad82100r186],[2,11920031864,68240841704,1033796068,4820968014,2410484208,1205241904,45934610,79999994000,80000006000,68240842744,2410483406,19454822929]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r30,lp748ad82100r172,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r155,lp748ad82100r157,lp748ad82100r147,lp748ad82100r179,lp748ad82100r67,lp748ad82100r163],[1,5960015932,14665597923,56183760503,18364465787,19454822929,19454822929,516898034,2410484007,1205242104,602620952,22967305,24244047415,18249581226]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r146,lp748ad82100r155,lp748ad82100r157,lp748ad82100r147,lp748ad82100r179,lp748ad82100r180,lp748ad82100r187,lp748ad82100r162,lp748ad82100r186],[2,11920031864,68240841704,80000006000,1033796068,4820968014,2410484208,1205241904,45934610,79999994000,68240842744,2410483406,19454822929]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r30,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r155,lp748ad82100r157,lp748ad82100r147,lp748ad82100r179,lp748ad82100r163,lp748ad82100r188,lp748ad82100r1],[1,5960015932,14665597923,37819294716,19454822929,19454822929,516898034,2410484007,1205242104,602620952,22967305,18249581226,24244047415,18364465787]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r146,lp748ad82100r155,lp748ad82100r157,lp748ad82100r147,lp748ad82100r179,lp748ad82100r180,lp748ad82100r187,lp748ad82100r163,lp748ad82100r189,lp748ad82100r184],[1,5960015932,14665597923,516898034,2410484007,1205242104,602620952,22967305,39999997000,14665598443,18249581226,19454822929,40000003000]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r146,lp748ad82100r155,lp748ad82100r157,lp748ad82100r147,lp748ad82100r179,lp748ad82100r190,lp748ad82100r180,lp748ad82100r187,lp748ad82100r191,lp748ad82100r29],[1,5960015932,32915179149,516898034,2410484007,1205242104,602620952,22967305,40000003000,39999997000,14665598443,20545180071,21750421774]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r30,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r155,lp748ad82100r157,lp748ad82100r147,lp748ad82100r179,lp748ad82100r190,lp748ad82100r188,lp748ad82100r192],[2,11920031864,65830358298,2180726284,20545180071,20545180071,1033796068,4820968014,2410484208,1205241904,45934610,18364465787,11759163256,18134696665]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r146,lp748ad82100r155,lp748ad82100r157,lp748ad82100r147,lp748ad82100r179,lp748ad82100r180,lp748ad82100r193,lp748ad82100r194,lp748ad82100r186],[2,11920031864,68240841704,80000006000,1033796068,4820968014,2410484208,1205241904,45934610,79999994000,68240842744,2410483406,19454822929]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r30,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r147,lp748ad82100r179,lp748ad82100r190,lp748ad82100r195,lp748ad82100r196],[2,11920031864,47695661633,2180726284,20545180071,20545180071,1033796068,2410484007,201,1205241904,45934610,18364465787,11759163256,18134696665]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r146,lp748ad82100r154,lp748ad82100r147,lp748ad82100r179,lp748ad82100r90,lp748ad82100r197,lp748ad82100r198,lp748ad82100r40,lp748ad82100r188],[1,5960015932,32915179149,40000003000,516898034,1205242104,602620952,22967305,39999997000,18249581226,19454822929,201,24244047415]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r146,lp748ad82100r154,lp748ad82100r147,lp748ad82100r179,lp748ad82100r90,lp748ad82100r197,lp748ad82100r40,lp748ad82100r199,lp748ad82100r193],[1,5960015932,32915179149,40000003000,516898034,1205242104,602620952,22967305,39999997000,18249581226,201,19454822929,14665598443]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r172,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r147,lp748ad82100r179,lp748ad82100r195,lp748ad82100r90,lp748ad82100r40,lp748ad82100r163],[1,5960015932,14665597923,18364465787,19454822929,19454822929,516898034,1205242104,602620952,22967305,24244047415,-56183760503,201,18249581226]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r146,lp748ad82100r155,lp748ad82100r157,lp748ad82100r200,lp748ad82100r147,lp748ad82100r179,lp748ad82100r201,lp748ad82100r162,lp748ad82100r186],[2,11920031864,68240841704,80000006000,1033796068,84820962014,2410484208,79999994000,1205241904,45934610,68240842744,2410483406,19454822929]⟩]
private theorem lp748ad82100k10:FQ.allOk 14 lp748ad82100c10=true:=by decide +kernel
@[reducible] private noncomputable def lp748ad82100c11:List FQ.C:=[⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r173,lp748ad82100r155,lp748ad82100r202,lp748ad82100r147,lp748ad82100r203,lp748ad82100r179,lp748ad82100r204,lp748ad82100r190,lp748ad82100r162,lp748ad82100r205],[2,11920031864,155732017308,37935872378,732485542,992214120,732485542,1205241904,100436842,45934610,79267508458,83056879768,11366636094,19604277451]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r147,lp748ad82100r179,lp748ad82100r190,lp748ad82100r201,lp748ad82100r180],[2,11920031864,65830358298,36269393330,2410483406,2410483406,1033796068,2410484007,201,1205241904,45934610,36499162452,24510230074,70358060376]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r146,lp748ad82100r154,lp748ad82100r147,lp748ad82100r179,lp748ad82100r201,lp748ad82100r90,lp748ad82100r198,lp748ad82100r40,lp748ad82100r186],[1,5960015932,32915179149,40000003000,516898034,1205242104,602620952,22967305,30504696263,39999997000,1205241703,201,9124790613]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r173,lp748ad82100r155,lp748ad82100r157,lp748ad82100r200,lp748ad82100r202,lp748ad82100r147,lp748ad82100r179,lp748ad82100r206,lp748ad82100r194,lp748ad82100r186],[2,11920031864,71342229908,47952327892,1033796068,86888554150,2410484208,78966197932,1033796068,1205241904,45934610,80646395560,6545667678,21522415065]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r173,lp748ad82100r155,lp748ad82100r202,lp748ad82100r147,lp748ad82100r203,lp748ad82100r179,lp748ad82100r204,lp748ad82100r190,lp748ad82100r194,lp748ad82100r205],[2,11920031864,155732017308,37935872378,732485542,992214120,732485542,1205241904,100436842,45934610,79267508458,83056879768,11366636094,19604277451]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r147,lp748ad82100r179,lp748ad82100r190,lp748ad82100r206,lp748ad82100r180],[2,11920031864,65830358298,36269393330,2410483406,2410483406,1033796068,2410484007,201,1205241904,45934610,36499162452,24510230074,70358060376]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r146,lp748ad82100r154,lp748ad82100r147,lp748ad82100r179,lp748ad82100r196,lp748ad82100r207,lp748ad82100r90,lp748ad82100r198,lp748ad82100r40],[1,5960015932,14665597923,40000003000,516898034,1205242104,602620952,22967305,18249581226,24244047415,39999997000,19454822929,201]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r172,lp748ad82100r146,lp748ad82100r154,lp748ad82100r202,lp748ad82100r147,lp748ad82100r148,lp748ad82100r179,lp748ad82100r190,lp748ad82100r208,lp748ad82100r209],[1,5960015932,34120420852,60545177004,39999996933,516898034,1205242104,67,602620885,67,22967305,19454822929,14665598443,1205241703]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r172,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r202,lp748ad82100r147,lp748ad82100r148,lp748ad82100r179,lp748ad82100r190,lp748ad82100r210],[2,11920031864,53575243261,33096763350,21337600094,14665598443,14665598443,1033796068,2410484208,134,1205241770,134,45934610,24244047415,12255115037]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r30,lp748ad82100r211,lp748ad82100r43,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r147,lp748ad82100r212,lp748ad82100r179,lp748ad82100r213,lp748ad82100r214,lp748ad82100r215,lp748ad82100r216],[2,45830356798,12000,5830354838,40000003000,1033796068,2410484007,201,1205241904,11920031864,63626679150,20000001500,-25830356338,5334403057,34071194582]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r20,lp748ad82100r30,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r212,lp748ad82100r179,lp748ad82100r214,lp748ad82100r215,lp748ad82100r217],[2,43485157616,12964405160,9380807120,22345200280,22345200280,1033796068,2410484007,201,1205241904,11920031864,9555482666,1205241904,7679601837,22345200682]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r146,lp748ad82100r155,lp748ad82100r147,lp748ad82100r148,lp748ad82100r212,lp748ad82100r179,lp748ad82100r214,lp748ad82100r180,lp748ad82100r215,lp748ad82100r184,lp748ad82100r218,lp748ad82100r219],[4,131660716596,2067592136,9641936028,402,2410483406,23840063728,19110966136,2410483406,159999988000,37704404155,160000012000,4820968416,134071202082]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r30,lp748ad82100r172,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r85,lp748ad82100r148,lp748ad82100r212,lp748ad82100r179,lp748ad82100r214,lp748ad82100r215,lp748ad82100r153,lp748ad82100r220],[10,329151791490,138498414574,2213576246,134071202082,134071202082,5168980340,2010,6026209520,59600159320,181848617422,-61009392526,60743209867,12052421040,67035602046]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r146,lp748ad82100r155,lp748ad82100r157,lp748ad82100r147,lp748ad82100r204,lp748ad82100r214,lp748ad82100r180,lp748ad82100r221,lp748ad82100r184,lp748ad82100r222,lp748ad82100r223,lp748ad82100r219],[1,5960015932,516898034,2410484007,1205242104,602620952,4789225006,19454822929,35210771994,37704404155,44789228006,19454822929,38886678553,14665598443]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r30,lp748ad82100r172,lp748ad82100r211,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r147,lp748ad82100r214,lp748ad82100r215,lp748ad82100r224,lp748ad82100r225],[10,329151791490,138498414574,2213576246,61009392526,134071202082,134071202082,5168980340,12052420035,1005,6026209520,-61009392526,60743209867,-181848617422,-59600159320]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r30,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r212,lp748ad82100r179,lp748ad82100r215,lp748ad82100r184,lp748ad82100r226,lp748ad82100r227],[6,197491074894,32963388976,68240842744,68240842744,3101388204,7231452021,603,35760095592,35897899422,24244047415,35277489768,3615725712,61009392526]⟩]
private theorem lp748ad82100k11:FQ.allOk 14 lp748ad82100c11=true:=by decide +kernel
@[reducible] private noncomputable def lp748ad82100c12:List FQ.C:=[⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r30,lp748ad82100r172,lp748ad82100r43,lp748ad82100r145,lp748ad82100r154,lp748ad82100r173,lp748ad82100r157,lp748ad82100r148,lp748ad82100r212,lp748ad82100r179,lp748ad82100r214,lp748ad82100r215,lp748ad82100r228],[2,209205727002,175339149790,30455029696,74272174120,74272174120,2410484007,1033796068,201,1205241904,11920031864,151897055302,-69965544414,55471391405,72204582386]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r172,lp748ad82100r173,lp748ad82100r155,lp748ad82100r148,lp748ad82100r229,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r231,lp748ad82100r223,lp748ad82100r232],[6,35760095592,75346990040,28089878628,1293525048,18078630354,3615725712,70479883126,225388215918,20665680450,211910103372,85328158641,251381817302,1807863156]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r30,lp748ad82100r154,lp748ad82100r157,lp748ad82100r147,lp748ad82100r214,lp748ad82100r233,lp748ad82100r231,lp748ad82100r223,lp748ad82100r234,lp748ad82100r235,lp748ad82100r236],[6,35760095592,119057347558,51313585430,7231452021,603,3615725712,112003168870,58250895592,75010677369,223868533910,38186242788,58309985062,1550694102]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r154,lp748ad82100r157,lp748ad82100r147,lp748ad82100r229,lp748ad82100r214,lp748ad82100r180,lp748ad82100r231,lp748ad82100r223,lp748ad82100r237,lp748ad82100r238,lp748ad82100r222],[12,71520191184,458505307747,14462904042,1206,7231451424,185761005482,595528348704,583770606507,150021354738,447737067820,41742878427,3101388204,69259214298]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r214,lp748ad82100r180,lp748ad82100r231,lp748ad82100r223,lp748ad82100r237,lp748ad82100r239,lp748ad82100r235,lp748ad82100r240],[6,35760095592,89931899762,7231452021,603,3615725712,112003168870,152564549142,75010677369,223868533910,67311690584,61866621304,154747123442,1550694102]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r231,lp748ad82100r223,lp748ad82100r241,lp748ad82100r1,lp748ad82100r242],[26,154960414232,587652256926,31336292091,2613,15668144752,-51367458098,268142406174,1174071127700,324723985459,969237558570,6703560285,314119073440,32228314]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r231,lp748ad82100r223,lp748ad82100r241,lp748ad82100r1,lp748ad82100r243,lp748ad82100r244],[6,35760095592,7231452021,603,3615725712,-11891215308,107182200616,271013864040,188138484079,404808568018,1550694102,299012373284,226255613420,45154437742]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r223,lp748ad82100r241,lp748ad82100r245,lp748ad82100r246],[10,59600159320,376276968158,128774324790,12052420035,1005,6026209520,-19818692180,53211344974,451689773400,172978322486,2584490170,50168259816,250035591230]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r154,lp748ad82100r157,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r231,lp748ad82100r223,lp748ad82100r241,lp748ad82100r1,lp748ad82100r247,lp748ad82100r248],[18,107280286776,407034505958,21694356063,1809,-35512504354,185761005482,813041592120,225032032107,671605601730,4652082306,218109138022,11008318706,10847177136]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r231,lp748ad82100r223,lp748ad82100r249,lp748ad82100r250],[6,35760095592,108110273506,16548014530,7231452021,603,3615725712,-18729475238,44690400694,239999982000,43996795329,141164848470,3101388204,22345200950]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r154,lp748ad82100r157,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r231,lp748ad82100r223,lp748ad82100r241,lp748ad82100r1,lp748ad82100r251,lp748ad82100r252],[18,107280286776,407034505958,21694356063,1809,-35512504354,185761005482,813041592120,225032032107,671605601730,4652082306,218109138022,11008318706,10847177136]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r154,lp748ad82100r157,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r231,lp748ad82100r223,lp748ad82100r241,lp748ad82100r1,lp748ad82100r253,lp748ad82100r254],[130,774802071160,2841841932310,156681460455,13065,-280942128570,1280449935670,5761883867140,1515148155935,4556929735890,28094212857,1258437714064,11008318706,78340723760]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r231,lp748ad82100r223,lp748ad82100r241,lp748ad82100r255,lp748ad82100r1,lp748ad82100r221],[6,35760095592,7231452021,603,3615725712,-11891215308,107182200616,271013864040,188138484079,404808568018,1550694102,226255613420,299012373284,45154437742]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r223,lp748ad82100r241,lp748ad82100r256,lp748ad82100r257,lp748ad82100r258],[160,953602549120,10012435559018,192838720560,16080,96419352320,-960970698830,1237704493954,8514779622300,3025201809356,105739005115,2991855678486,6576055955480,128774324790]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r223,lp748ad82100r241,lp748ad82100r257,lp748ad82100r259],[6,35760095592,202354326314,93987348146,7231452021,603,3615725712,4831537964,28582256330,271013864040,123854297418,1550694102,150021354738,16722753272]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r223,lp748ad82100r257,lp748ad82100r260,lp748ad82100r261],[18,107280286776,441655608062,342956012450,21694356063,1809,10847177136,-26857228828,75408808310,719999946000,247507364094,263980771974,9304164612,37704405964]⟩]
private theorem lp748ad82100k12:FQ.allOk 14 lp748ad82100c12=true:=by decide +kernel
@[reducible] private noncomputable def lp748ad82100c13:List FQ.C:=[⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r154,lp748ad82100r173,lp748ad82100r157,lp748ad82100r148,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r231,lp748ad82100r223,lp748ad82100r237,lp748ad82100r262],[10,59600159320,327511419776,12052420035,5168980340,1005,6026209520,11195189860,78407357588,476137544240,94003913575,335790137022,76137574240,68069398918]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r172,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r204,lp748ad82100r229,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r231,lp748ad82100r223,lp748ad82100r263],[6,35760095592,136015489900,7231452021,603,3615725712,60796798124,72204583190,235736416302,31013880834,43187693976,106024559409,306572219350,3101388204]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r147,lp748ad82100r229,lp748ad82100r213,lp748ad82100r214,lp748ad82100r233,lp748ad82100r180,lp748ad82100r224,lp748ad82100r225],[6,150224652748,61635540213,26358050445,3101388204,7231452021,603,3615725712,29627677262,17638744884,71244286902,1487855343,58061379312,-11920034666,-35760095592]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r30,lp748ad82100r172,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r155,lp748ad82100r147,lp748ad82100r213,lp748ad82100r214,lp748ad82100r264,lp748ad82100r265,lp748ad82100r218,lp748ad82100r266],[30,804427196892,598523421300,189668906316,585241783824,219185428668,15506941020,72314520210,18078628560,183028177578,-183028177578,-485945692946,59600159320,36157263120,182229629601]⟩,⟨[lp748ad82100r177,lp748ad82100r20,lp748ad82100r30,lp748ad82100r146,lp748ad82100r155,lp748ad82100r147,lp748ad82100r233,lp748ad82100r264,lp748ad82100r265,lp748ad82100r267,lp748ad82100r218,lp748ad82100r268,lp748ad82100r138],[6,35277489768,578890130928,3101388204,14462904042,3615725712,204722528232,-23977867558,11920031864,197491074894,7231452624,43996795329,409445053344]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r20,lp748ad82100r146,lp748ad82100r155,lp748ad82100r148,lp748ad82100r214,lp748ad82100r180,lp748ad82100r264,lp748ad82100r265,lp748ad82100r218,lp748ad82100r269,lp748ad82100r268,lp748ad82100r270],[6,197491074894,240000018000,3101388204,14462904042,204722528232,204722528232,239999982000,385467188906,11920031864,7231452624,201106802520,43996795329,402213606246]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r30,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r155,lp748ad82100r167,lp748ad82100r214,lp748ad82100r264,lp748ad82100r265,lp748ad82100r218,lp748ad82100r226,lp748ad82100r271,lp748ad82100r1],[3,98745537447,332452858860,113113212465,113113212465,1550694102,7231452021,54748743678,-54748743678,-121486421135,5960015932,3615726312,56556606534,182229629601,219339628395]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r30,lp748ad82100r172,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r155,lp748ad82100r167,lp748ad82100r214,lp748ad82100r264,lp748ad82100r265,lp748ad82100r218,lp748ad82100r226,lp748ad82100r266],[30,987455374470,415495243722,6640728738,402213606246,402213606246,15506941020,72314520210,183028177578,-183028177578,-485945692946,59600159320,36157263120,201106806138,182229629601]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r146,lp748ad82100r155,lp748ad82100r180,lp748ad82100r264,lp748ad82100r265,lp748ad82100r267,lp748ad82100r218,lp748ad82100r226,lp748ad82100r184,lp748ad82100r272,lp748ad82100r273],[3,43996793769,1550694102,7231452021,119999991000,-11988933779,5960015932,54748743678,3615726312,1807862856,120000009000,43996795329,58364468787]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r30,lp748ad82100r172,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r155,lp748ad82100r148,lp748ad82100r214,lp748ad82100r264,lp748ad82100r265,lp748ad82100r218,lp748ad82100r271,lp748ad82100r274],[3,42188930913,155896241517,49669808793,56556605931,56556605931,1550694102,7231452021,1807862856,1807862856,-8373208067,5960015932,3615726312,69116416533,56556606534]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r146,lp748ad82100r155,lp748ad82100r167,lp748ad82100r229,lp748ad82100r214,lp748ad82100r180,lp748ad82100r264,lp748ad82100r265,lp748ad82100r226,lp748ad82100r275,lp748ad82100r276,lp748ad82100r232],[3,235348576772,646762524,9039315177,91465282287,54462908248,76443100347,119999991000,-76954366077,5960015932,93273145143,80154058449,195585605463,903931578]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r20,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r155,lp748ad82100r148,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r264,lp748ad82100r265,lp748ad82100r218,lp748ad82100r274],[30,560122142196,194466077400,219983976645,219983976645,15506941020,72314520210,18078628560,18078628560,69116416533,320064003420,192733585462,59600159320,36157263120,289100399208]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r20,lp748ad82100r30,lp748ad82100r43,lp748ad82100r145,lp748ad82100r148,lp748ad82100r214,lp748ad82100r230,lp748ad82100r264,lp748ad82100r265,lp748ad82100r277,lp748ad82100r274,lp748ad82100r232,lp748ad82100r278],[30,374038849956,85917490260,920491278180,530122797045,530122797045,18078628560,95613333660,53609475513,285775231582,59600159320,155069404170,428662868388,15506941020,25870500960]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r20,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r85,lp748ad82100r148,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r264,lp748ad82100r265,lp748ad82100r274,lp748ad82100r279],[30,560122142196,194466077400,219983976645,219983976645,15506941020,6030,18078628560,18078628560,69116416533,320064003420,192733585462,59600159320,289100399208,36157263120]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r30,lp748ad82100r172,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r147,lp748ad82100r213,lp748ad82100r214,lp748ad82100r264,lp748ad82100r265,lp748ad82100r266],[30,804427196892,598523421300,189668906316,585241783824,219185428668,15506941020,36157260105,3015,18078628560,183028177578,-183028177578,-485945692946,59600159320,182229629601]⟩,⟨[lp748ad82100r177,lp748ad82100r20,lp748ad82100r30,lp748ad82100r146,lp748ad82100r155,lp748ad82100r147,lp748ad82100r233,lp748ad82100r264,lp748ad82100r265,lp748ad82100r267,lp748ad82100r268,lp748ad82100r218,lp748ad82100r138],[6,35277489768,578890130928,3101388204,14462904042,3615725712,204722528232,-23977867558,11920031864,197491074894,43996795329,7231452624,409445053344]⟩]
private theorem lp748ad82100k13:FQ.allOk 14 lp748ad82100c13=true:=by decide +kernel
@[reducible] private noncomputable def lp748ad82100c14:List FQ.C:=[⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r20,lp748ad82100r146,lp748ad82100r155,lp748ad82100r147,lp748ad82100r214,lp748ad82100r180,lp748ad82100r264,lp748ad82100r265,lp748ad82100r222,lp748ad82100r268,lp748ad82100r218,lp748ad82100r270],[6,197491074894,240000018000,3101388204,14462904042,3615725712,204722528232,239999982000,385467188906,11920031864,204722528232,43996795329,7231452624,402213606246]⟩,⟨[lp748ad82100r177,lp748ad82100r20,lp748ad82100r30,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r147,lp748ad82100r233,lp748ad82100r264,lp748ad82100r265,lp748ad82100r267,lp748ad82100r268,lp748ad82100r138],[6,35277489768,578890130928,3101388204,7231452021,603,3615725712,204722528232,-23977867558,11920031864,197491074894,43996795329,409445053344]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r20,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r147,lp748ad82100r214,lp748ad82100r180,lp748ad82100r264,lp748ad82100r265,lp748ad82100r222,lp748ad82100r268,lp748ad82100r270],[6,197491074894,240000018000,3101388204,7231452021,603,3615725712,204722528232,239999982000,385467188906,11920031864,204722528232,43996795329,402213606246]⟩,⟨[lp748ad82100r177,lp748ad82100r20,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r147,lp748ad82100r214,lp748ad82100r180,lp748ad82100r264,lp748ad82100r265,lp748ad82100r267,lp748ad82100r268,lp748ad82100r228,lp748ad82100r280],[6,240000024240,3101388204,7231452021,603,3615725712,-3120,239999985120,-23977873798,11920031864,197491081134,43996795329,3120,204722534472]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r30,lp748ad82100r172,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r214,lp748ad82100r264,lp748ad82100r265,lp748ad82100r239,lp748ad82100r226,lp748ad82100r266],[30,987455374470,415495243722,6640728738,402213606246,402213606246,15506941020,36157260105,3015,-183028177578,-485945692946,59600159320,183028177578,18078628560,182229629601]⟩,⟨[lp748ad82100r177,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r204,lp748ad82100r214,lp748ad82100r180,lp748ad82100r264,lp748ad82100r265,lp748ad82100r239,lp748ad82100r235,lp748ad82100r226,lp748ad82100r268],[18,42508943106,42508943106,9304164612,21694356063,1809,70257510790,155275387642,148341295050,238617172610,35760095592,176089980094,331365367736,10847177136,89481442881]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r180,lp748ad82100r264,lp748ad82100r265,lp748ad82100r267,lp748ad82100r226,lp748ad82100r184,lp748ad82100r272,lp748ad82100r273],[6,87993587538,3101388204,7231452021,603,239999982000,-23977867558,11920031864,109497487356,3615725712,240000018000,87993590658,116728937574]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r30,lp748ad82100r172,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r214,lp748ad82100r264,lp748ad82100r265,lp748ad82100r271,lp748ad82100r274],[6,84377861826,311792483034,99339617586,113113211862,113113211862,3101388204,7231452021,603,3615725712,3615725712,-16746416134,11920031864,138232833066,113113213068]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r229,lp748ad82100r214,lp748ad82100r180,lp748ad82100r264,lp748ad82100r265,lp748ad82100r226,lp748ad82100r275,lp748ad82100r276,lp748ad82100r184],[6,165812879254,3101388204,7231452021,603,38909645858,116728937574,239999982000,53841424158,11920031864,3615725712,87993590658,7231450218,123271080426]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r20,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r214,lp748ad82100r180,lp748ad82100r264,lp748ad82100r265,lp748ad82100r275,lp748ad82100r274,lp748ad82100r281],[6,84377861826,240000018000,3101388204,7231452021,603,3615725712,3615725712,239999982000,-16746416134,11920031864,87993590658,113113213068,113113211862]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r148,lp748ad82100r214,lp748ad82100r230,lp748ad82100r180,lp748ad82100r264,lp748ad82100r265,lp748ad82100r275,lp748ad82100r282],[6,140934468360,32869500555,32869500555,3101388204,7231452021,603,3615725712,3615725712,28278303267,108521979780,96366796934,11920031864,22254589548,61147805028]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r157,lp748ad82100r147,lp748ad82100r212,lp748ad82100r229,lp748ad82100r213,lp748ad82100r214,lp748ad82100r233,lp748ad82100r180,lp748ad82100r283],[6,150224652748,61635540213,26358050445,3101388204,7231452021,603,3615725712,23840060926,29627677262,17638744884,71244286902,1487855343,58061379312,11920034666]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r172,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r147,lp748ad82100r212,lp748ad82100r179,lp748ad82100r214,lp748ad82100r90,lp748ad82100r284,lp748ad82100r40,lp748ad82100r215],[10,329151791490,2213576246,134071202082,134071202082,5168980340,12052421040,6026209520,59600159320,181848617422,-61009392526,-138498414574,-61009392526,2010,60743209867]⟩,⟨[lp748ad82100r177,lp748ad82100r144,lp748ad82100r165,lp748ad82100r20,lp748ad82100r154,lp748ad82100r147,lp748ad82100r214,lp748ad82100r233,lp748ad82100r90,lp748ad82100r284,lp748ad82100r40,lp748ad82100r231,lp748ad82100r223,lp748ad82100r236],[6,35760095592,197491074894,20123742274,7231452624,3615725712,112003168870,154747123442,-378988511768,96496227850,1206,75010677369,223868533910,1550694102]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r20,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r147,lp748ad82100r214,lp748ad82100r233,lp748ad82100r90,lp748ad82100r284,lp748ad82100r40,lp748ad82100r224,lp748ad82100r225],[6,197491074894,47266422146,43996795329,43996795329,3101388204,7231452624,3615725712,11988932378,60743209867,-178960038784,11988932378,1206,-11920034666,-35760095592]⟩,⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r20,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r147,lp748ad82100r214,lp748ad82100r90,lp748ad82100r284,lp748ad82100r40,lp748ad82100r264,lp748ad82100r265,lp748ad82100r274],[6,15261445293,108009632013,43996795329,43996795329,3101388204,7231452624,3615725712,72732142245,64012800684,72732142245,1206,121486416932,11920031864,182229629601]⟩]
private theorem lp748ad82100k14:FQ.allOk 14 lp748ad82100c14=true:=by decide +kernel
@[reducible] private noncomputable def lp748ad82100c15:List FQ.C:=[⟨[lp748ad82100r177,lp748ad82100r165,lp748ad82100r20,lp748ad82100r43,lp748ad82100r145,lp748ad82100r146,lp748ad82100r154,lp748ad82100r147,lp748ad82100r212,lp748ad82100r214,lp748ad82100r233,lp748ad82100r90,lp748ad82100r284,lp748ad82100r40,lp748ad82100r283],[6,197491074894,47266422146,43996795329,43996795329,3101388204,7231452624,3615725712,23840060926,11988932378,60743209867,-178960038784,11988932378,1206,11920034666]⟩]
private theorem lp748ad82100k15:FQ.allOk 14 lp748ad82100c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE6463x503tr2:EvenRules53 256 ⟨40000003000,40000003000,-39999997000,14665598443,18249581226,-32915179269,-19454822929,602620952,5960015932,120,516898034,200,22967305,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp748ad82100k9 0 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos yn ay ezr erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp748ad82100k9 1 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un yn ezr d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp748ad82100k9 2 ζ h.q.hc h.q.hv.1 h.pay.pos h.pay.pole.1 ut ay ez erz kz d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp748ad82100k9 3 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut ay erz d0x0 d1x1 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact False.elim (FQ.f5 lp748ad82100k4 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp748ad82100k9 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp748ad82100k9 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact False.elim (FQ.f5 lp748ad82100k4 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp748ad82100k9 6 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ay erz az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp748ad82100k9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut ya erz d1x1 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact False.elim (FQ.f5 lp748ad82100k4 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp748ad82100k9 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp748ad82100k9 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut d0x0 d2x0 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp748ad82100k9 8 ζ h.q.hc h.q.hv.1 h.pay.pos h.pay.pole.1 ut ay erz az d0x0 d1x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp748ad82100k9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut ya erz d1x1 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp748ad82100k9 9 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut ay ez erz d0x0 d1x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp748ad82100k9 10 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 h.pay.floor ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp748ad82100k9 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 uk yn kz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k10 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.b0 h.so h.pay.pos h.pay.pole.1 uk yn hg d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k10 1 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ue yn hg d2x0 d3x0 d4x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k10 2 ζ h.q.hc h.q.he.2 h.q.hK h.b0 h.so h.pay.pos h.pay.pole.1 uk yn hg d1x0 d3x0 d5x0
       ·exact False.elim (FQ.f7 lp748ad82100k6 0 h.q.hv.1 h.q.hv.2 h.b0 h.so re ie d4x0 d5x0)
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k10 3 ζ h.q.hc h.q.he.2 h.pay.pos un ut yn hg d1x0 d3x0 d4x0 d5x0 d6x0
        ·exact False.elim (FQ.f5 lp748ad82100k4 1 h.q.hv.1 h.q.hv.2 hw d2x0 d6x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k10 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos un ut yn hg d2x0 d5x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k10 5 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pos un ut yn hg d1x0 d2x0 d3x0 d4x0
      ·exact False.elim (FQ.f5 lp748ad82100k4 2 h.q.hv.1 h.q.hv.2 hw d0x0 d4x0)
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases step53 w (3) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k10 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos un ut yn hg d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k10 7 ζ h.q.hc h.q.he.2 h.pay.pos un ut yn hg d1x0 d2x0 d3x0 d5x0 d6x0
       ·rcases step53 r (3) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k10 8 ζ h.q.hc h.q.he.2 h.pay.pos un ut yn hg hw d1x0 d2x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k10 9 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos un ut yn hg hw d4x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k10 10 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pos un ut yn hg d1x0 d4x0 d5x0 d6x0
        ·exact False.elim (FQ.f5 lp748ad82100k4 2 h.q.hv.1 h.q.hv.2 hw d0x0 d6x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut yn hg hw d0x0 d5x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k10 12 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pos h.pay.pole.1 yn hg d1x0 d1x2 d1x3 d1x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k10 13 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pos h.pay.pole.1 yn hg d1x0 d1x2 d1x5 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f4 lp748ad82100k3 0 h.q.he.2 d1x3 d2x0 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k10 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 yn hg d0x0 d1x0 d1x5 d4x0
    ·exact False.elim (FQ.f5 lp748ad82100k4 3 h.q.hv.2 hw d0x0 d1x0 d2x0)
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k10 15 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pos un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k11 0 ζ h.q.hc h.q.he.2 h.q.hi h.pay.floor un av yn rb hg ie hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k11 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k11 2 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pos h.pay.pole.1 yn hg d0x0 d3x0 d3x3 d3x5 d4x0
      ·exact False.elim (FQ.f5 lp748ad82100k4 4 h.q.hv.2 hw d2x0 d3x0 d4x0)
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k11 3 ζ h.q.hc h.q.he.2 h.q.hi h.pay.floor un ut uv av yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k11 4 ζ h.q.hc h.q.he.2 h.q.hi h.pay.floor un av yn rb hg ie hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k11 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut yn hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k11 6 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pos h.pay.pole.1 yn hg d3x0 d4x0 d5x0 d5x3 d5x5
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k11 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.pay.pos h.pay.pole.1 av yn ay hg hw d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k11 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 av yn ay hg hw d5x0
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
   ·rcases splitGap53 h.q.hp (by decide) (101) with d2x0|d2x0
    ·exact False.elim (FQ.f9 lp748ad82100k8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d2x0)
    ·rcases step53 w (307) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k11 9 ζ h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.pay.pos h.pay.pole.1 ut yn cm hg la high.eq d1x0 d3x0
     ·rcases step53 i (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (102) with d5x0|d5x0
       ·exact False.elim (FQ.f7 lp748ad82100k6 1 h.q.he.2 h.q.hv.1 h.b0 h.so d1x0 d3x0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k11 10 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut ay cm hg high.eq d1x0 d5x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
         ·exact False.elim (FQ.f2 lp748ad82100k1 0 d5x0 d6x0 d7x0)
         ·rcases step53 k (152) with d8x0|d8x0
          ·exact False.elim (FQ.f5 lp748ad82100k4 5 h.q.hv.1 h.q.hv.2 h.b0 h.so d3x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k11 11 ζ h.q.he.2 h.pay.pos un yn ay cm hg high.eq d0x0 d1x0 d4x0 d7x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k11 12 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos um ay cm hg high.eq d1x0 d5x0 d6x2
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·rcases step53 k (152) with d7x0|d7x0
         ·exact False.elim (FQ.f5 lp748ad82100k4 5 h.q.hv.1 h.q.hv.2 h.b0 h.so d3x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k11 13 ζ h.q.hc h.pay.pos un ut yn ie high.eq d0x0 d2x0 d4x0 d5x0 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k11 14 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 ut yn high.eq d1x0 d6x0 d6x1
        ·exact False.elim (FQ.f8 lp748ad82100k7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d6x0)
        ·exact False.elim (FQ.f8 lp748ad82100k7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d6x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact False.elim (FQ.f2 lp748ad82100k1 1 ay d5x1 d6x0)
        ·rcases step53 r (205) with d7x0|d7x0
         ·exact False.elim (FQ.f8 lp748ad82100k7 2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d1x0 d5x1 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k11 15 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut cm hg d1x0 d4x0 d6x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k12 0 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 h.pay.floor ut ay cm hg high.eq d1x0 d5x2
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·exact False.elim (FQ.f1 lp748ad82100k0 0 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k12 1 ζ h.q.hc h.q.he.2 h.q.hv.2 h.pay.floor un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d4x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k12 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.pay.pole.1 ut yn high.eq high.w2 d1x0 d2x0 d3x1 d3x2 d3x3
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact False.elim (FQ.f1 lp748ad82100k0 1 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k12 3 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut yn lm high.eq d0x0 d1x0 d2x0 d3x1 d3x3 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k12 4 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2 d4x3
      ·rcases splitGap53 h.q.hp (by decide) (104) with d5x0|d5x0
       ·rcases step53 k (220) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (101) with d8x0|d8x0
          ·rcases step53 p (402) with d9x0|d9x0
           ·exact False.elim (FQ.f9 lp748ad82100k8 1 h.q.he.2 high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d7x0 d8x0 d9x0)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (28) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (100) with d11x0|d11x0
             ·rcases step53 p (428) with d12x0|d12x0
              ·exact False.elim (FQ.f9 lp748ad82100k8 2 h.q.he.2 high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d7x0 d11x0 d12x0)
              ·rcases step53 a (54) with d13x0|d13x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (26) with d14x0|d14x0
                ·rcases splitGap53 h.q.hp (by decide) (99) with d15x0|d15x0
                 ·rcases step53 p (454) with d16x0|d16x0
                  ·exact False.elim (FQ.f9 lp748ad82100k8 3 h.q.he.2 high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d7x0 d15x0 d16x0)
                  ·rcases step53 a (50) with d17x0|d17x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (24) with d18x0|d18x0
                    ·rcases splitGap53 h.q.hp (by decide) (98) with d19x0|d19x0
                     ·rcases step53 p (480) with d20x0|d20x0
                      ·exact False.elim (FQ.f9 lp748ad82100k8 4 h.q.he.2 high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d7x0 d19x0 d20x0)
                      ·rcases step53 k (218) with d21x0|d21x0
                       ·rcases splitGap53 h.q.hp (by decide) (96) with d22x0|d22x0
                        ·rcases step53 p (532) with d23x0|d23x0
                         ·exact False.elim (FQ.f9 lp748ad82100k8 5 h.q.he.2 high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d7x0 d22x0 d23x0)
                         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k12 5 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d7x0 d23x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k12 6 ζ h.q.hc h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d7x0 d21x0 d22x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k12 7 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d4x3 d19x0 d21x0
                     ·exact False.elim (FQ.f9 lp748ad82100k8 6 h.q.hi ay high.eq d0x0 d1x0 d2x0 d3x1 d6x0 d18x0 d19x0)
                    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k12 8 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d7x0 d17x0 d18x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k12 9 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x0 d2x0 d16x0 d17x0
                 ·exact False.elim (FQ.f9 lp748ad82100k8 7 h.q.hi ay high.eq d0x0 d1x0 d2x0 d3x1 d6x0 d14x0 d15x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k12 10 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d7x0 d13x0 d14x0
               ·exact False.elim (FQ.f6 lp748ad82100k5 0 h.q.he.2 hg high.eq high.w5 d7x0 d11x0 d13x0)
             ·exact False.elim (FQ.f9 lp748ad82100k8 8 h.q.hi ay high.eq d0x0 d1x0 d2x0 d3x1 d6x0 d10x0 d11x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k12 11 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d7x0 d9x0 d10x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k12 12 ζ h.q.hc h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d6x0 d7x0 d8x0
         ·exact False.elim (FQ.f3 lp748ad82100k2 0 h.q.he.2 d0x0 d3x1 d7x0)
        ·rcases step53 p (324) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k12 13 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d4x3 d5x0 d6x0 d7x0
         ·rcases step53 a (68) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k12 14 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d4x3 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k12 15 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d6x0 d7x0 d8x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 0 ζ h.q.hc h.q.he.2 h.pay.pole.1 h.pay.floor ut ay high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 1 ζ h.q.hc h.q.hv.2 h.pay.pole.1 ut ay ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 1 ζ h.q.hc h.q.hv.2 h.pay.pole.1 ut ay ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 2 ζ h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 ut yn lm la high.eq high.w2 d0x0 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (255) with d3x0|d3x0
     ·exact False.elim (FQ.f6 lp748ad82100k5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d3x0)
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
        ·exact False.elim (FQ.f2 lp748ad82100k1 0 d4x0 d5x0 d6x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (7) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 3 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos un yn la high.eq d2x0 d2x1 d6x0 d8x0
          ·rcases step53 r (512) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 4 ζ h.q.hi h.q.hv.1 h.pay.pos un yn high.w2 d2x0 d2x1 d3x0 d6x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 5 ζ h.q.he.2 h.q.hi h.pay.pos un ay high.eq d0x0 d2x0 d2x1 d6x0 d7x0 d8x0 d9x0
         ·rcases step53 k (512) with d8x0|d8x0
          ·rcases step53 i (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 6 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos un ya high.eq d2x0 d2x1 d6x0 d7x0 d8x0 d9x0
           ·rcases step53 k (511) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (7) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 7 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos un ya high.eq d2x0 d2x1 d6x0 d7x0 d11x0
             ·exact False.elim (FQ.f7 lp748ad82100k6 2 h.q.hv.1 h.q.hv.2 h.b0 h.so ie d3x0 d10x0 d11x0)
            ·rcases step53 r (513) with d11x0|d11x0
             ·rcases step53 w (1025) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 8 ζ h.q.he.2 h.pay.pos un d0x0 d2x0 d2x1 d3x0 d6x0 d7x0 d9x0 d10x0 d12x0
              ·exact False.elim (FQ.f7 lp748ad82100k6 3 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d11x0 d12x0)
             ·rcases splitGap53 h.q.hp (by decide) (256) with d12x0|d12x0
              ·exact False.elim (FQ.f2 lp748ad82100k1 2 h.q.he.2 d11x0 d12x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 9 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos un ay high.eq d2x0 d2x1 d6x0 d8x0 d12x0
          ·rcases splitGap53 h.q.hp (by decide) (256) with d9x0|d9x0
           ·rcases h.cash67 with d10x0|⟨d10x0,d10x1⟩
            ·exact False.elim (FQ.f1 lp748ad82100k0 0 d4x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 10 ζ h.q.he.2 h.pay.pos un ya lm high.eq d0x0 d2x0 d2x1 d7x0 d8x0 d9x0 d10x1
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 11 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos un ay high.eq high.w5 d0x0 d2x0 d2x1 d6x0 d9x0
       ·rcases splitGap53 h.q.hp (by decide) (256) with d6x0|d6x0
        ·exact False.elim (FQ.f6 lp748ad82100k5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 lm d2x0 d5x2 d6x0)
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·exact False.elim (FQ.f1 lp748ad82100k0 0 d4x0 d7x0)
         ·rcases step53 T (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 12 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so ay high.eq high.w5 d2x0 d2x1 d5x0 d6x0 d7x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 13 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos um ay high.eq high.w5 d0x0 d2x0 d2x1 d6x0 d8x0
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 14 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 ut yn la high.eq d2x0 d2x1 d5x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
         ·rcases splitGap53 h.modT (by decide) (0) with d8x0|d8x0
          ·exact False.elim (FQ.f2 lp748ad82100k1 0 d6x0 d7x0 d8x0)
          ·rcases step53 r (512) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k13 15 ζ h.q.hi h.q.hv.1 h.pay.pos un yn high.w2 d2x0 d2x1 d3x0 d5x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k14 0 ζ h.q.he.2 h.q.hi h.pay.pos un yn high.eq d0x0 d2x0 d2x1 d4x0 d5x0 d8x0 d9x0
         ·exact False.elim (FQ.f1 lp748ad82100k0 2 d4x0 d7x2)
        ·rcases step53 r (512) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k14 1 ζ h.q.hi h.q.hv.1 h.pay.pos h.pay.pole.1 ut yn high.w2 d2x0 d2x1 d3x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k14 2 ζ h.q.he.2 h.q.hi h.pay.pos h.pay.pole.1 ut yn high.eq d0x0 d2x0 d2x1 d4x0 d5x0 d7x0
        ·rcases step53 w (1024) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k14 3 ζ h.q.hi h.pay.pos h.pay.pole.1 ut yn high.eq d0x0 d2x0 d2x1 d3x0 d5x0 d6x2 d7x0
         ·exact False.elim (FQ.f7 lp748ad82100k6 4 high.eq high.w5 d0x0 d2x0 d3x0 d4x0 d6x1 d7x0)
        ·exact False.elim (FQ.f7 lp748ad82100k6 5 h.q.hv.1 ie lm high.eq d4x0 d6x1)
        ·exact False.elim (FQ.f7 lp748ad82100k6 5 h.q.hv.1 ie lm high.eq d4x0 d6x1)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 lp748ad82100k1 1 ay d4x1 d5x0)
       ·rcases splitMultiple53 hb0 (by decide) (7) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k14 4 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 ut high.eq d2x0 d2x1 d4x1 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k14 5 ζ h.b0 h.so h.pay.pos h.pay.pole.1 ut ie high.eq d0x0 d2x0 d2x1 d4x1 d4x2 d5x0 d6x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 lp748ad82100k1 1 ay d4x1 d5x0)
       ·rcases step53 k (512) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·exact False.elim (FQ.f9 lp748ad82100k8 9 h.q.he.2 h.q.hv.1 h.b0 h.so high.eq d2x0 d4x1 d4x2 d6x0 d7x0)
         ·rcases step53 k (511) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (7) with d9x0|d9x0
           ·exact False.elim (FQ.f9 lp748ad82100k8 10 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so high.eq d2x0 d4x2 d8x0 d9x0)
           ·exact False.elim (FQ.f7 lp748ad82100k6 2 h.q.hv.1 h.q.hv.2 h.b0 h.so ie d3x0 d8x0 d9x0)
          ·rcases step53 r (513) with d9x0|d9x0
           ·rcases step53 w (1025) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k14 6 ζ h.q.he.2 h.pay.pos h.pay.pole.1 ut d0x0 d2x0 d2x1 d3x0 d5x0 d7x0 d8x0 d10x0
            ·exact False.elim (FQ.f7 lp748ad82100k6 3 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d9x0 d10x0)
           ·rcases splitGap53 h.q.hp (by decide) (256) with d10x0|d10x0
            ·exact False.elim (FQ.f2 lp748ad82100k1 2 h.q.he.2 d9x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k14 7 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 ut ay high.eq d2x0 d2x1 d6x0 d10x0
        ·rcases splitGap53 h.q.hp (by decide) (256) with d7x0|d7x0
         ·rcases step53 i (0) with d8x0|d8x0
          ·exact False.elim (FQ.f5 lp748ad82100k4 6 h.q.he.2 lm d2x0 d4x1 d7x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k14 8 ζ h.q.he.2 h.pay.pos h.pay.pole.1 ut lm high.eq d0x0 d2x0 d2x1 d5x0 d6x0 d7x0 d8x0
         ·rcases step53 w (1026) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k14 9 ζ h.q.he.2 h.q.hi h.pay.pos h.pay.pole.1 ut ay high.eq d0x0 d2x0 d2x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k14 10 ζ h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d2x1 d6x0 d8x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k14 11 ζ h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 ut yn cm lm la high.eq high.w2 d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k14 12 ζ h.q.he.2 h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 yn cm hg high.eq d0x0 d0x1 d0x5 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact False.elim (FQ.f1 lp748ad82100k0 1 d0x4 d3x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k14 13 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0 d3x3
     ·exact False.elim (FQ.f6 lp748ad82100k5 3 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d3x2)
     ·exact False.elim (FQ.f6 lp748ad82100k5 4 ie high.w2 d0x0 d0x1 d3x1)
     ·exact False.elim (FQ.f6 lp748ad82100k5 4 ie high.w2 d0x0 d0x1 d3x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k14 14 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (256) with d3x0|d3x0
     ·exact False.elim (FQ.f7 lp748ad82100k6 6 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d2x0 d3x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k14 15 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 yn high.eq d0x0 d0x1 d0x5 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp748ad82100k15 0 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 yn cm high.eq high.w2 d0x0 d0x1 d0x5 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE6463x503tr2

section ProofsLocalPay72PriceProofE6463x227tr3
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp45bce6f040r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp45bce6f040r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp45bce6f040r2:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp45bce6f040r3:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp45bce6f040r4:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp45bce6f040r5:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp45bce6f040r6:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp45bce6f040r7:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp45bce6f040r8:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 2))
private noncomputable def lp45bce6f040r9:FQ.R:=.le (.mul (2) (.add (.sub (.v 1) (.v 3)) (.v 2))) (.mul (512) (.k 0))
private noncomputable def lp45bce6f040r10:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 2)
private noncomputable def lp45bce6f040r11:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp45bce6f040r12:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp45bce6f040r13:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 2)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lp45bce6f040r14:FQ.R:=.le (.v 3) (.k 418)
private noncomputable def lp45bce6f040r15:FQ.R:=.le (.mul (2) (.add (.k 208) (.k 1))) (.sub (.v 3) (.v 2))
private noncomputable def lp45bce6f040r16:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp45bce6f040r17:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp45bce6f040r18:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp45bce6f040r19:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp45bce6f040r20:FQ.R:=.le (.v 2) (.k 1024)
private noncomputable def lp45bce6f040r21:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 3)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lp45bce6f040r22:FQ.R:=.le (.mul (2) (.add (.k 511) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def lp45bce6f040r23:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp45bce6f040r24:FQ.R:=.le (.v 2) (.add (.v 3) (.v 1))
private noncomputable def lp45bce6f040r25:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lp45bce6f040r26:FQ.R:=.le (.mul (512) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 2)))
private noncomputable def lp45bce6f040r27:FQ.R:=.le (.v 4) (.k 2)
private noncomputable def lp45bce6f040r28:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def lp45bce6f040r29:FQ.R:=.le (.v 2) (.add (.v 3) (.v 0))
private noncomputable def lp45bce6f040r30:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def lp45bce6f040r31:FQ.R:=.le (.v 4) (.k 3)
private noncomputable def lp45bce6f040r32:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 3))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp45bce6f040r33:FQ.R:=.eq (.v 2) (.k 512)
private noncomputable def lp45bce6f040r34:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 208))
private noncomputable def lp45bce6f040r35:FQ.R:=.le (.add (.k 743) (.k 1)) (.v 1)
private noncomputable def lp45bce6f040r36:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp45bce6f040r37:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp45bce6f040r38:FQ.R:=.le (.add (.k 2049) (.k 1)) (.v 4)
private noncomputable def lp45bce6f040r39:FQ.R:=.le (.v 3) (.k 1023)
private noncomputable def lp45bce6f040r40:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lp45bce6f040r41:FQ.R:=.eq (.v 2) (.mul (3) (.k 512))
private noncomputable def lp45bce6f040r42:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def lp45bce6f040r43:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 512))
private noncomputable def lp45bce6f040r44:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp45bce6f040r45:FQ.R:=.le (.k 512) (.v 2)
private noncomputable def lp45bce6f040r46:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lp45bce6f040r47:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp45bce6f040r48:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 170))
private noncomputable def lp45bce6f040r49:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lp45bce6f040r50:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def lp45bce6f040r51:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp45bce6f040r52:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp45bce6f040r53:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 207))
private noncomputable def lp45bce6f040r54:FQ.R:=.le (.add (.k 132) (.k 1)) (.v 3)
private noncomputable def lp45bce6f040r55:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp45bce6f040r56:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp45bce6f040r57:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp45bce6f040r58:FQ.R:=.eq (.v 5) (.mul (3) (.k 512))
private noncomputable def lp45bce6f040r59:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 511))
private noncomputable def lp45bce6f040r60:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp45bce6f040r61:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp45bce6f040r62:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp45bce6f040r63:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp45bce6f040r64:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def lp45bce6f040r65:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 1)))
private noncomputable def lp45bce6f040r66:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 3)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def lp45bce6f040r67:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def lp45bce6f040r68:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 3))
private noncomputable def lp45bce6f040r69:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 2)) (.v 5)) (.v 4))
private noncomputable def lp45bce6f040r70:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 170))
private noncomputable def lp45bce6f040r71:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def lp45bce6f040r72:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lp45bce6f040r73:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp45bce6f040r74:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp45bce6f040r75:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 6)) (.v 3)) (.sub (.add (.mul (3) (.v 6)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp45bce6f040r76:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def lp45bce6f040r77:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lp45bce6f040r78:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 2))
private noncomputable def lp45bce6f040r79:FQ.R:=.le (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 4)) (.mul (4) (.v 6)))
private noncomputable def lp45bce6f040r80:FQ.R:=.eq (.v 3) (.mul (3) (.k 512))
private noncomputable def lp45bce6f040r81:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def lp45bce6f040r82:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 511))
private noncomputable def lp45bce6f040r83:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp45bce6f040r84:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lp45bce6f040r85:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lp45bce6f040r86:FQ.R:=.eq (.v 4) (.mul (3) (.k 512))
private noncomputable def lp45bce6f040r87:FQ.R:=.le (.v 3) (.k 1024)
private noncomputable def lp45bce6f040r88:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 6)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def lp45bce6f040r89:FQ.R:=.le (.sub (.v 3) (.v 4)) (.v 3)
private noncomputable def lp45bce6f040r90:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp45bce6f040r91:FQ.R:=.eq (.v 6) (.mul (3) (.k 512))
private noncomputable def lp45bce6f040r92:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lp45bce6f040r93:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 512))
private noncomputable def lp45bce6f040r94:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lp45bce6f040r95:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp45bce6f040r96:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lp45bce6f040r97:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp45bce6f040r98:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 512))
private noncomputable def lp45bce6f040r99:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def lp45bce6f040r100:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 0)) (.v 4))
private noncomputable def lp45bce6f040r101:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp45bce6f040r102:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp45bce6f040r103:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 7)) (.mul (2) (.v 6)))
private noncomputable def lp45bce6f040r104:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp45bce6f040r105:FQ.R:=.le (.mul (2) (.add (.k 65) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp45bce6f040r106:FQ.R:=.le (.v 4) (.k 414)
private noncomputable def lp45bce6f040r107:FQ.R:=.le (.add (.v 1) (.mul (3) (.v 3))) (.v 4)
private noncomputable def lp45bce6f040r108:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 4) (.v 2))) (.v 0))
private noncomputable def lp45bce6f040r109:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def lp45bce6f040r110:FQ.R:=.le (.sub (.v 7) (.mul (2) (.v 3))) (.mul (4) (.k 0))
private noncomputable def lp45bce6f040r111:FQ.R:=.le (.v 2) (.add (.k 1) (.sub (.v 2) (.v 3)))
private noncomputable def lp45bce6f040r112:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lp45bce6f040r113:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lp45bce6f040r114:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 5))
private noncomputable def lp45bce6f040r115:FQ.R:=.le (.add (.k 2049) (.k 1)) (.v 7)
private noncomputable def lp45bce6f040r116:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul (2) (.k 1))
private noncomputable def lp45bce6f040r117:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp45bce6f040r118:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp45bce6f040r119:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def lp45bce6f040r120:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp45bce6f040r121:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 170))
private noncomputable def lp45bce6f040r122:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (512) (.k 2))
private noncomputable def lp45bce6f040r123:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp45bce6f040r124:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 4)) (.v 1)))
private noncomputable def lp45bce6f040r125:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5))))) (.mul (2) (.v 8))
private noncomputable def lp45bce6f040r126:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 208))
private noncomputable def lp45bce6f040r127:FQ.R:=.le (.v 8) (.k 692)
private noncomputable def lp45bce6f040r128:FQ.R:=.le (.v 8) (.k 718)
private noncomputable def lp45bce6f040r129:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 206))
private noncomputable def lp45bce6f040r130:FQ.R:=.le (.v 8) (.k 744)
private noncomputable def lp45bce6f040r131:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 4))
private noncomputable def lp45bce6f040r132:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp45bce6f040r133:FQ.R:=.eq (.v 3) (.k 512)
private noncomputable def lp45bce6f040r134:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 8) (.v 4)) (.v 2)))
private noncomputable def lp45bce6f040r135:FQ.R:=.le (.mul (2) (.add (.k 67) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp45bce6f040r136:FQ.R:=.le (.v 8) (.k 441)
private noncomputable def lp45bce6f040r137:FQ.R:=.le (.add (.k 441) (.k 1)) (.v 7)
private noncomputable def lp45bce6f040r138:FQ.R:=.le (.v 8) (.k 696)
private noncomputable def lp45bce6f040r139:FQ.R:=.le (.mul (2) (.add (.k 69) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp45bce6f040r140:FQ.R:=.le (.v 8) (.k 442)
private noncomputable def lp45bce6f040r141:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp45bce6f040r142:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lp45bce6f040r143:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 512))
private noncomputable def lp45bce6f040r144:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (512) (.k 7))
private noncomputable def lp45bce6f040r145:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp45bce6f040r146:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def lp45bce6f040r147:FQ.R:=.le (.v 4) (.k 1024)
private noncomputable def lp45bce6f040r148:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def lp45bce6f040r149:FQ.R:=.le (.v 5) (.k 2049)
private noncomputable def lp45bce6f040r150:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10000003000) (.sub (.v 0) (.v 1))) (.mul (9790651988) (.v 1))) (.mul (-9398112841) (.v 2))) (.mul (3384421588) (.v 3))) (.mul (4291782581) (.sub (.v 4) (.v 5)))) (.mul (-7171101552) (.v 6))) (.mul (-4544333489) (.sub (.v 7) (.v 5)))) (.mul (1409638232) (.v 8))) (.mul (139567346) (.v 9))) (.mul (158883565) (.v 10))) (.k 0)
private noncomputable def lp45bce6f040r151:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp45bce6f040r152:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp45bce6f040r153:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp45bce6f040r154:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp45bce6f040r155:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp45bce6f040r156:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp45bce6f040r157:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp45bce6f040r158:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp45bce6f040r159:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp45bce6f040r160:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp45bce6f040r161:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp45bce6f040r162:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lp45bce6f040r163:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp45bce6f040r164:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp45bce6f040r165:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 11)) (.v 6)) (.v 9)
private noncomputable def lp45bce6f040r166:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 11)
private noncomputable def lp45bce6f040r167:FQ.R:=.le (.k 512) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp45bce6f040r168:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10000003000) (.sub (.v 0) (.v 1))) (.mul (9790651988) (.v 1))) (.mul (-9398112841) (.v 2))) (.mul (3384421588) (.v 3))) (.mul (4291782581) (.sub (.v 4) (.v 5)))) (.mul (-7171101552) (.v 6))) (.mul (-4544333489) (.sub (.v 7) (.v 5)))) (.mul (1409638232) (.v 8))) (.mul (120) (.v 6))) (.mul (139567346) (.v 9))) (.mul (158883565) (.v 10))) (.mul (1883518) (.v 11))) (.k 0)
private noncomputable def lp45bce6f040r169:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def lp45bce6f040r170:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp45bce6f040r171:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (512) (.neg (.k 1)))
private noncomputable def lp45bce6f040r172:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp45bce6f040r173:FQ.R:=.le (.mul (512) (.add (.neg (.k 1)) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp45bce6f040r174:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp45bce6f040r175:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lp45bce6f040r176:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp45bce6f040r177:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp45bce6f040r178:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lp45bce6f040r179:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 0))
private noncomputable def lp45bce6f040r180:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (512) (.k 0))
private noncomputable def lp45bce6f040r181:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp45bce6f040r182:FQ.R:=.le (.v 7) (.k 3)
private noncomputable def lp45bce6f040r183:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp45bce6f040r184:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 7)
private noncomputable def lp45bce6f040r185:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 4)
private noncomputable def lp45bce6f040r186:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def lp45bce6f040r187:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 1))
private noncomputable def lp45bce6f040r188:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def lp45bce6f040r189:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp45bce6f040r190:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def lp45bce6f040r191:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp45bce6f040r192:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp45bce6f040r193:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp45bce6f040r194:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def lp45bce6f040r195:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def lp45bce6f040r196:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def lp45bce6f040r197:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def lp45bce6f040r198:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 2))
private noncomputable def lp45bce6f040r199:FQ.R:=.le (.mul (2) (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp45bce6f040r200:FQ.R:=.eq (.v 11) (.mul (3) (.k 512))
private noncomputable def lp45bce6f040r201:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp45bce6f040r202:FQ.R:=.le (.add (.k 1024) (.k 1)) (.v 4)
private noncomputable def lp45bce6f040r203:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp45bce6f040r204:FQ.R:=.le (.v 7) (.k 2049)
private noncomputable def lp45bce6f040r205:FQ.R:=.le (.mul (512) (.add (.k 7) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp45bce6f040r206:FQ.R:=.le (.mul (2) (.add (.k 512) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp45bce6f040r207:FQ.R:=.le (.add (.k 1024) (.k 1)) (.v 3)
private noncomputable def lp45bce6f040r208:FQ.R:=.le (.v 7) (.k 2050)
private noncomputable def lp45bce6f040r209:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp45bce6f040r210:FQ.R:=.le (.add (.k 2050) (.k 1)) (.v 7)
private noncomputable def lp45bce6f040r211:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 12)) (.v 6)) (.v 9)
private noncomputable def lp45bce6f040r212:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 12)
private noncomputable def lp45bce6f040r213:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp45bce6f040r214:FQ.R:=.le (.mul (512) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp45bce6f040r215:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def lp45bce6f040r216:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 12)) (.v 4))
private noncomputable def lp45bce6f040r217:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp45bce6f040r218:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 170))
private noncomputable def lp45bce6f040r219:FQ.R:=.le (.mul (512) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp45bce6f040r220:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp45bce6f040r221:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 12))
private noncomputable def lp45bce6f040r222:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 12))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)))) (.mul (2) (.v 9))
private noncomputable def lp45bce6f040r223:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp45bce6f040r224:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 12)) (.v 0))
private noncomputable def lp45bce6f040r225:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (512) (.k 2))
private noncomputable def lp45bce6f040r226:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def lp45bce6f040r227:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12))
private noncomputable def lp45bce6f040r228:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp45bce6f040r229:FQ.R:=.le (.k 2) (.v 12)
private noncomputable def lp45bce6f040r230:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 12))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)))) (.mul (2) (.v 9))
private noncomputable def lp45bce6f040r231:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 12))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp45bce6f040r232:FQ.R:=.le (.v 12) (.k 128)
private noncomputable def lp45bce6f040r233:FQ.R:=.le (.add (.k 744) (.k 1)) (.v 9)
private noncomputable def lp45bce6f040r234:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 12)
private noncomputable def lp45bce6f040r235:FQ.R:=.le (.v 12) (.k 132)
private noncomputable def lp45bce6f040r236:FQ.R:=.le (.add (.k 414) (.k 1)) (.v 4)
private noncomputable def lp45bce6f040r237:FQ.R:=.le (.add (.k 442) (.k 1)) (.v 3)
private noncomputable def lp45bce6f040r238:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp45bce6f040r239:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp45bce6f040r240:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 12) (.v 0))) (.v 6))
private noncomputable def lp45bce6f040r241:FQ.R:=.eq (.v 11) (.mul (2) (.k 512))
private noncomputable def lp45bce6f040r242:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp45bce6f040r243:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp45bce6f040r244:FQ.R:=.le (.mul (2) (.add (.k 511) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp45bce6f040r245:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp45bce6f040r246:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lp45bce6f040r247:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (512) (.k 7))
private noncomputable def lp45bce6f040r248:FQ.R:=.le (.v 12) (.k 1)
private noncomputable def lp45bce6f040r249:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 512))
private noncomputable def lp45bce6f040r250:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def lp45bce6f040r251:FQ.R:=.eq (.v 12) (.k 1)
private noncomputable def lp45bce6f040r252:FQ.R:=.le (.v 12) (.add (.k 1) (.sub (.v 12) (.v 13)))
private noncomputable def lp45bce6f040r253:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 1))
private noncomputable def lp45bce6f040r254:FQ.R:=.le (.sub (.v 12) (.v 13)) (.v 12)
private noncomputable def lp45bce6f040r255:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def lp45bce6f040r256:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 173))
private noncomputable def lp45bce6f040r257:FQ.R:=.le (.mul (4) (.add (.k 173) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp45bce6f040r258:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 65))
private noncomputable def lp45bce6f040r259:FQ.R:=.le (.mul (2) (.add (.k 206) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp45bce6f040r260:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 67))
private noncomputable def lp45bce6f040r261:FQ.R:=.le (.mul (2) (.add (.k 207) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp45bce6f040r262:FQ.R:=.le (.mul (2) (.add (.k 67) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def lp45bce6f040r263:FQ.R:=.le (.add (.k 441) (.k 1)) (.v 3)
private noncomputable def lp45bce6f040r264:FQ.R:=.le (.v 7) (.k 743)
private noncomputable def lp45bce6f040r265:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 69))
private noncomputable def lp45bce6f040r266:FQ.R:=.le (.add (.k 418) (.k 1)) (.v 4)
private noncomputable def lp45bce6f040r267:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 0))
private noncomputable def lp45bce6f040r268:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 12) (.v 13))
@[reducible] private noncomputable def lp45bce6f040c0:List FQ.C:=[⟨[lp45bce6f040r0,lp45bce6f040r1],[1,1]⟩,⟨[lp45bce6f040r1,lp45bce6f040r0],[1,1]⟩]
private theorem lp45bce6f040k0:FQ.allOk 1 lp45bce6f040c0=true:=by decide +kernel
@[reducible] private noncomputable def lp45bce6f040c1:List FQ.C:=[⟨[lp45bce6f040r2,lp45bce6f040r0,lp45bce6f040r3],[1,1,1]⟩]
private theorem lp45bce6f040k1:FQ.allOk 2 lp45bce6f040c1=true:=by decide +kernel
@[reducible] private noncomputable def lp45bce6f040c2:List FQ.C:=[⟨[lp45bce6f040r4,lp45bce6f040r5,lp45bce6f040r6,lp45bce6f040r7],[3,1,1,2]⟩]
private theorem lp45bce6f040k2:FQ.allOk 3 lp45bce6f040c2=true:=by decide +kernel
@[reducible] private noncomputable def lp45bce6f040c3:List FQ.C:=[⟨[lp45bce6f040r4,lp45bce6f040r8,lp45bce6f040r9,lp45bce6f040r10,lp45bce6f040r11],[2,1,1,3,2]⟩,⟨[lp45bce6f040r12,lp45bce6f040r5,lp45bce6f040r13,lp45bce6f040r14,lp45bce6f040r15],[2,1,1,3,3]⟩,⟨[lp45bce6f040r4,lp45bce6f040r16,lp45bce6f040r17,lp45bce6f040r18,lp45bce6f040r19],[3,2,1,1,2]⟩,⟨[lp45bce6f040r12,lp45bce6f040r5,lp45bce6f040r20,lp45bce6f040r21,lp45bce6f040r22],[2,1,3,1,3]⟩]
private theorem lp45bce6f040k3:FQ.allOk 4 lp45bce6f040c3=true:=by decide +kernel
@[reducible] private noncomputable def lp45bce6f040c4:List FQ.C:=[⟨[lp45bce6f040r12,lp45bce6f040r23,lp45bce6f040r24,lp45bce6f040r25,lp45bce6f040r26],[2,2,2,2,1]⟩,⟨[lp45bce6f040r12,lp45bce6f040r23,lp45bce6f040r24,lp45bce6f040r27,lp45bce6f040r26],[2,2,2,2,1]⟩,⟨[lp45bce6f040r28,lp45bce6f040r29,lp45bce6f040r27,lp45bce6f040r30,lp45bce6f040r26],[2,2,2,-2,1]⟩,⟨[lp45bce6f040r28,lp45bce6f040r29,lp45bce6f040r31,lp45bce6f040r30,lp45bce6f040r26],[2,2,2,-2,1]⟩,⟨[lp45bce6f040r4,lp45bce6f040r32,lp45bce6f040r33,lp45bce6f040r25,lp45bce6f040r34,lp45bce6f040r35],[2,1,4,5,4,5]⟩,⟨[lp45bce6f040r12,lp45bce6f040r23,lp45bce6f040r36,lp45bce6f040r37,lp45bce6f040r38,lp45bce6f040r39],[7,3,1,1,1,2]⟩,⟨[lp45bce6f040r4,lp45bce6f040r40,lp45bce6f040r41,lp45bce6f040r42,lp45bce6f040r43,lp45bce6f040r25],[5,1,-4,3,6,3]⟩]
private theorem lp45bce6f040k4:FQ.allOk 5 lp45bce6f040c4=true:=by decide +kernel
@[reducible] private noncomputable def lp45bce6f040c5:List FQ.C:=[⟨[lp45bce6f040r4,lp45bce6f040r44,lp45bce6f040r45,lp45bce6f040r46,lp45bce6f040r47,lp45bce6f040r48,lp45bce6f040r49],[19,6,8,2,3,12,3]⟩,⟨[lp45bce6f040r4,lp45bce6f040r50,lp45bce6f040r51,lp45bce6f040r52,lp45bce6f040r47,lp45bce6f040r53,lp45bce6f040r54],[7,6,-5,1,5,9,5]⟩,⟨[lp45bce6f040r4,lp45bce6f040r44,lp45bce6f040r55,lp45bce6f040r56,lp45bce6f040r57,lp45bce6f040r58,lp45bce6f040r59],[5,3,3,3,1,-4,6]⟩,⟨[lp45bce6f040r4,lp45bce6f040r44,lp45bce6f040r60,lp45bce6f040r61,lp45bce6f040r62,lp45bce6f040r63],[2,1,1,-3,1,1]⟩,⟨[lp45bce6f040r64,lp45bce6f040r65,lp45bce6f040r30,lp45bce6f040r62,lp45bce6f040r66],[1,1,-5,1,1]⟩]
private theorem lp45bce6f040k5:FQ.allOk 6 lp45bce6f040c5=true:=by decide +kernel
@[reducible] private noncomputable def lp45bce6f040c6:List FQ.C:=[⟨[lp45bce6f040r12,lp45bce6f040r23,lp45bce6f040r45,lp45bce6f040r67,lp45bce6f040r68,lp45bce6f040r69,lp45bce6f040r70,lp45bce6f040r71],[6,4,2,2,2,3,3,3]⟩,⟨[lp45bce6f040r12,lp45bce6f040r72,lp45bce6f040r47,lp45bce6f040r73,lp45bce6f040r33,lp45bce6f040r74,lp45bce6f040r75,lp45bce6f040r76],[8,3,4,9,6,1,3,6]⟩,⟨[lp45bce6f040r4,lp45bce6f040r44,lp45bce6f040r77,lp45bce6f040r78,lp45bce6f040r79,lp45bce6f040r80,lp45bce6f040r81,lp45bce6f040r82],[80,24,7,-3,3,-34,12,51]⟩,⟨[lp45bce6f040r12,lp45bce6f040r23,lp45bce6f040r83,lp45bce6f040r84,lp45bce6f040r85,lp45bce6f040r86,lp45bce6f040r87,lp45bce6f040r88],[6,1,5,2,3,-2,3,3]⟩,⟨[lp45bce6f040r4,lp45bce6f040r44,lp45bce6f040r55,lp45bce6f040r89,lp45bce6f040r90,lp45bce6f040r91,lp45bce6f040r92,lp45bce6f040r93],[5,3,3,3,1,-4,3,6]⟩,⟨[lp45bce6f040r4,lp45bce6f040r94,lp45bce6f040r95,lp45bce6f040r96,lp45bce6f040r97,lp45bce6f040r62,lp45bce6f040r86,lp45bce6f040r98],[3,1,-1,1,-5,-1,-2,3]⟩]
private theorem lp45bce6f040k6:FQ.allOk 7 lp45bce6f040c6=true:=by decide +kernel
@[reducible] private noncomputable def lp45bce6f040c7:List FQ.C:=[⟨[lp45bce6f040r99,lp45bce6f040r45,lp45bce6f040r100,lp45bce6f040r101,lp45bce6f040r102,lp45bce6f040r103,lp45bce6f040r104,lp45bce6f040r105,lp45bce6f040r106],[15,18,-15,3,2,2,11,15,27]⟩,⟨[lp45bce6f040r4,lp45bce6f040r44,lp45bce6f040r55,lp45bce6f040r107,lp45bce6f040r108,lp45bce6f040r91,lp45bce6f040r109,lp45bce6f040r110,lp45bce6f040r93],[10,12,6,6,2,-8,9,9,12]⟩,⟨[lp45bce6f040r12,lp45bce6f040r23,lp45bce6f040r111,lp45bce6f040r112,lp45bce6f040r113,lp45bce6f040r114,lp45bce6f040r91,lp45bce6f040r115,lp45bce6f040r116],[3,2,3,1,1,6,8,6,3]⟩]
private theorem lp45bce6f040k7:FQ.allOk 8 lp45bce6f040c7=true:=by decide +kernel
@[reducible] private noncomputable def lp45bce6f040c8:List FQ.C:=[⟨[lp45bce6f040r4,lp45bce6f040r44,lp45bce6f040r55,lp45bce6f040r56,lp45bce6f040r117,lp45bce6f040r118,lp45bce6f040r119,lp45bce6f040r120,lp45bce6f040r121,lp45bce6f040r122],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[lp45bce6f040r4,lp45bce6f040r72,lp45bce6f040r123,lp45bce6f040r104,lp45bce6f040r33,lp45bce6f040r124,lp45bce6f040r125,lp45bce6f040r47,lp45bce6f040r126,lp45bce6f040r127],[38,-10,14,20,36,20,1,72,26,2]⟩,⟨[lp45bce6f040r4,lp45bce6f040r72,lp45bce6f040r123,lp45bce6f040r104,lp45bce6f040r33,lp45bce6f040r124,lp45bce6f040r125,lp45bce6f040r47,lp45bce6f040r53,lp45bce6f040r128],[38,-10,14,20,36,20,1,72,26,2]⟩,⟨[lp45bce6f040r4,lp45bce6f040r72,lp45bce6f040r123,lp45bce6f040r104,lp45bce6f040r33,lp45bce6f040r124,lp45bce6f040r125,lp45bce6f040r47,lp45bce6f040r129,lp45bce6f040r130],[38,-10,14,20,36,20,1,72,26,2]⟩,⟨[lp45bce6f040r99,lp45bce6f040r131,lp45bce6f040r132,lp45bce6f040r102,lp45bce6f040r133,lp45bce6f040r134,lp45bce6f040r103,lp45bce6f040r104,lp45bce6f040r135,lp45bce6f040r136],[6,-6,12,8,36,27,8,44,6,54]⟩,⟨[lp45bce6f040r4,lp45bce6f040r72,lp45bce6f040r123,lp45bce6f040r104,lp45bce6f040r33,lp45bce6f040r125,lp45bce6f040r47,lp45bce6f040r126,lp45bce6f040r137,lp45bce6f040r138],[62,-10,6,20,4,1,32,34,40,2]⟩,⟨[lp45bce6f040r99,lp45bce6f040r131,lp45bce6f040r132,lp45bce6f040r102,lp45bce6f040r133,lp45bce6f040r134,lp45bce6f040r103,lp45bce6f040r104,lp45bce6f040r139,lp45bce6f040r140],[6,-6,12,8,36,27,8,44,6,54]⟩,⟨[lp45bce6f040r4,lp45bce6f040r44,lp45bce6f040r55,lp45bce6f040r56,lp45bce6f040r141,lp45bce6f040r142,lp45bce6f040r91,lp45bce6f040r109,lp45bce6f040r143,lp45bce6f040r144],[5,7,3,1,1,-3,-6,3,5,1]⟩,⟨[lp45bce6f040r4,lp45bce6f040r44,lp45bce6f040r36,lp45bce6f040r145,lp45bce6f040r142,lp45bce6f040r91,lp45bce6f040r109,lp45bce6f040r146,lp45bce6f040r147,lp45bce6f040r17],[2,11,3,3,-2,-4,1,1,6,7]⟩,⟨[lp45bce6f040r4,lp45bce6f040r44,lp45bce6f040r36,lp45bce6f040r145,lp45bce6f040r142,lp45bce6f040r91,lp45bce6f040r146,lp45bce6f040r148,lp45bce6f040r149,lp45bce6f040r144],[4,2,1,1,-2,-4,2,1,1,1]⟩]
private theorem lp45bce6f040k8:FQ.allOk 9 lp45bce6f040c8=true:=by decide +kernel
@[reducible] private noncomputable def lp45bce6f040c9:List FQ.C:=[⟨[lp45bce6f040r150,lp45bce6f040r151,lp45bce6f040r12,lp45bce6f040r36,lp45bce6f040r152,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r157,lp45bce6f040r158],[1,1409638232,2071247923,5954292827,267,43199629,252550641,139567346,158883565,252550908,7171101552,-2879319238]⟩,⟨[lp45bce6f040r150,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r160,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r161,lp45bce6f040r162],[2,2819276464,14342203104,4142495846,5954295497,86399792,505101816,279134692,317767130,505101816,8387909209,4291782581]⟩]
private theorem lp45bce6f040k9:FQ.allOk 11 lp45bce6f040c9=true:=by decide +kernel
@[reducible] private noncomputable def lp45bce6f040c10:List FQ.C:=[⟨[lp45bce6f040r150,lp45bce6f040r151,lp45bce6f040r163,lp45bce6f040r36,lp45bce6f040r164,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r155,lp45bce6f040r165,lp45bce6f040r156,lp45bce6f040r157,lp45bce6f040r166,lp45bce6f040r167],[1,1409638232,697837531,12117520988,3930147955,322334588,531685600,158883565,139567346,252550908,7729371737,139567346,1718794578]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r160,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r170,lp45bce6f040r171],[2,2819276464,14342202864,4142495846,14342204706,86399792,505101816,279134692,317767130,505101816,3767036,16775818418,4291782581]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r36,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r172,lp45bce6f040r169,lp45bce6f040r17,lp45bce6f040r1,lp45bce6f040r173],[2,2819276464,40592993038,14428602656,14847304680,279134692,317767130,14847304680,14342202864,3767036,28684403886,38884110904,2879318851]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r36,lp45bce6f040r164,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r174,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r175],[1,1409638232,2879318851,12412218582,3632997467,4334982477,4544333489,139567346,158883565,4291782581,252550908,1883518,5704245390]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r170,lp45bce6f040r177,lp45bce6f040r178,lp45bce6f040r179,lp45bce6f040r180],[2,2819276464,14847304680,418702024,279134692,317767130,505101816,3767036,18796225682,19581303976,15857510154,505101816,4544333489]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r36,lp45bce6f040r164,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r17,lp45bce6f040r181],[1,1409638232,2879318851,12412218582,3632997467,4334982477,4544333489,139567346,158883565,252550908,1883518,5704245390,4291782581]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r170,lp45bce6f040r148,lp45bce6f040r179,lp45bce6f040r180],[2,2819276464,14847304680,19581303976,418702024,279134692,317767130,505101816,3767036,18796225682,15857510154,505101816,4544333489]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r36,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r181,lp45bce6f040r76,lp45bce6f040r1],[1,1409638232,2879318851,8779221115,4334982477,4544333489,139567346,158883565,252550908,1883518,4291782581,5704245390,3632997467]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r170,lp45bce6f040r148,lp45bce6f040r181,lp45bce6f040r182,lp45bce6f040r177],[1,1409638232,2879318851,209351012,139567346,158883565,252550908,1883518,9398112841,3384421588,4291782581,4544333489,9790651988]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r183,lp45bce6f040r170,lp45bce6f040r148,lp45bce6f040r184,lp45bce6f040r31],[1,1409638232,7171101432,209351012,139567346,158883565,252550908,1883518,9371949964,8560708793,2965719564,5036967487,5080167383]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r36,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r183,lp45bce6f040r76,lp45bce6f040r185],[2,2819276464,14342202864,3026452362,5036967487,5455669511,279134692,317767130,505101816,3767036,3632997467,4142495846,4950567695]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r170,lp45bce6f040r186,lp45bce6f040r187,lp45bce6f040r180],[2,2819276464,14847304680,19581303976,418702024,279134692,317767130,505101816,3767036,18796225682,15857510154,505101816,4544333489]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r36,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r183,lp45bce6f040r188,lp45bce6f040r189],[2,2819276464,9391635169,3026452362,5036967487,5455669511,279134692,317767130,505101816,3767036,3632997467,4142495846,4950567695]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r97,lp45bce6f040r190,lp45bce6f040r191,lp45bce6f040r76],[1,1409638232,7171101432,9790651988,209351012,139567346,158883565,252550908,1883518,9398112841,4291782581,4544333489,5704245390]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r97,lp45bce6f040r190,lp45bce6f040r192,lp45bce6f040r186],[1,1409638232,7171101432,9790651988,209351012,139567346,158883565,252550908,1883518,9398112841,4291782581,4544333489,3384421588]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r164,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r188,lp45bce6f040r97,lp45bce6f040r181],[1,1409638232,2879318851,3632997467,4334982477,4544333489,139567346,158883565,252550908,1883518,5704245390,-12412218582,4291782581]⟩]
private theorem lp45bce6f040k10:FQ.allOk 12 lp45bce6f040c10=true:=by decide +kernel
@[reducible] private noncomputable def lp45bce6f040c11:List FQ.C:=[⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r193,lp45bce6f040r169,lp45bce6f040r194,lp45bce6f040r179,lp45bce6f040r180],[2,2819276464,14847304680,19581303976,418702024,279134692,317767130,19301327498,18796225682,3767036,15857510154,505101816,4544333489]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r183,lp45bce6f040r194,lp45bce6f040r170],[1,1409638232,7171101432,4950567695,43199896,252550908,139567346,158883565,252550908,1883518,4291782581,2879319772,8387909209]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r194,lp45bce6f040r97,lp45bce6f040r191,lp45bce6f040r180],[2,2819276464,14342202864,19581303976,418702024,279134692,317767130,505101816,3767036,14342204706,18796225682,505101816,4291782581]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r183,lp45bce6f040r195,lp45bce6f040r170],[1,1409638232,7171101432,4950567695,43199896,252550908,139567346,158883565,252550908,1883518,4291782581,2879319772,8387909209]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r189,lp45bce6f040r196,lp45bce6f040r97,lp45bce6f040r191],[1,1409638232,2879318851,9790651988,209351012,139567346,158883565,252550908,1883518,4291782581,5704245390,9398112841,4544333489]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r193,lp45bce6f040r169,lp45bce6f040r183,lp45bce6f040r197,lp45bce6f040r198],[1,1409638232,7423652340,5246318499,209351012,139567346,158883565,9650663749,9398112841,1883518,4544333489,3384421588,252550908]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r193,lp45bce6f040r169,lp45bce6f040r183,lp45bce6f040r199],[1,1409638232,5731441546,2071247923,1482859782,1692210794,139567346,158883565,2881820573,2629269665,1883518,2852122695,1439659886]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r156,lp45bce6f040r170,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r202,lp45bce6f040r203,lp45bce6f040r177,lp45bce6f040r204,lp45bce6f040r205],[3,21513304296,628053036,418702038,1710954114,28194338523,-2824927018,1409638232,23028612507,476650695,29371955964,23786265231,5076632382]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r36,lp45bce6f040r164,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r156,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r203,lp45bce6f040r87,lp45bce6f040r206],[3,8637956553,37236655746,10898992401,13004947431,13633000467,418702038,1710954114,-2824927018,1409638232,476650695,17112736170,12875347743]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r156,lp45bce6f040r170,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r203,lp45bce6f040r207,lp45bce6f040r206,lp45bce6f040r208],[3,8637956553,29371955964,628053036,418702038,1710954114,28194338523,-2824927018,1409638232,476650695,10153264764,12875347743,13633000467]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r156,lp45bce6f040r209,lp45bce6f040r170,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r203,lp45bce6f040r207,lp45bce6f040r210],[12,60302521698,16028886951,18541099095,1674808152,6843816456,12875347743,38612957712,40201682900,5638552928,1906602780,3530860866,28385835942]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r170,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r202,lp45bce6f040r177,lp45bce6f040r204,lp45bce6f040r205],[3,21513304296,628053036,418702038,476650695,757652724,28194338523,-2824927018,1409638232,23028612507,29371955964,23786265231,5076632382]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r36,lp45bce6f040r164,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r87,lp45bce6f040r206],[3,8637956553,37236655746,10898992401,13004947431,13633000467,418702038,476650695,757652724,-2824927018,1409638232,17112736170,12875347743]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r170,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r207,lp45bce6f040r206,lp45bce6f040r208],[3,8637956553,28115849892,628053036,418702038,476650695,757652724,25682126379,-2824927018,1409638232,8897158692,12875347743,13004947431]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r209,lp45bce6f040r170,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r207,lp45bce6f040r210],[12,60302521698,16028886951,18541099095,1674808152,1906602780,3030610896,12875347743,38612957712,40201682900,5638552928,3530860866,28385835942]⟩]
private theorem lp45bce6f040k11:FQ.allOk 12 lp45bce6f040c11=true:=by decide +kernel
@[reducible] private noncomputable def lp45bce6f040c12:List FQ.C:=[⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r164,lp45bce6f040r176,lp45bce6f040r211,lp45bce6f040r156,lp45bce6f040r193,lp45bce6f040r212,lp45bce6f040r213,lp45bce6f040r169,lp45bce6f040r183,lp45bce6f040r179,lp45bce6f040r214],[24,33831317568,196319566887,113011961798,5024424288,2872965609,122443296616,109669780777,2872965609,158883565,45204432,234298723056,27086098128,55282592792]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r176,lp45bce6f040r155,lp45bce6f040r211,lp45bce6f040r156,lp45bce6f040r193,lp45bce6f040r212,lp45bce6f040r169,lp45bce6f040r195,lp45bce6f040r187,lp45bce6f040r180],[2,2819276464,15684708756,10928128524,418702024,317767130,279134692,19859596882,18517090990,279134692,3767036,19207126458,1621640584,5102602873]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r164,lp45bce6f040r176,lp45bce6f040r211,lp45bce6f040r156,lp45bce6f040r193,lp45bce6f040r212,lp45bce6f040r213,lp45bce6f040r169,lp45bce6f040r183,lp45bce6f040r187,lp45bce6f040r214],[24,33831317568,196319566887,113011961798,5024424288,2872965609,122443296616,109669780777,2872965609,158883565,45204432,234298723056,27086098128,55282592792]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r36,lp45bce6f040r164,lp45bce6f040r176,lp45bce6f040r211,lp45bce6f040r156,lp45bce6f040r215,lp45bce6f040r169,lp45bce6f040r216,lp45bce6f040r217,lp45bce6f040r218,lp45bce6f040r219,lp45bce6f040r220],[4,75735273396,152233791913,10438801709,837404048,399385819,2599039282,5638552928,3258479712,1193803644,44846860392,48244671312,11544057752,158883565]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r36,lp45bce6f040r164,lp45bce6f040r176,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r215,lp45bce6f040r216,lp45bce6f040r217,lp45bce6f040r218,lp45bce6f040r219,lp45bce6f040r221,lp45bce6f040r222],[1,18825742777,33774234322,3146679255,209351012,158883565,252550908,1409638232,705760875,10006416977,11646717200,3087884254,7924145,69783673]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r36,lp45bce6f040r223,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r169,lp45bce6f040r224,lp45bce6f040r216,lp45bce6f040r225],[5,7048191160,32670369898,15429272779,3985965091,17743341448,12419821984,697836730,794417825,1262754540,14351622296,3185137262,-7171102353,7143905276]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r12,lp45bce6f040r176,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r216,lp45bce6f040r170,lp45bce6f040r73,lp45bce6f040r226,lp45bce6f040r219,lp45bce6f040r221,lp45bce6f040r227,lp45bce6f040r222],[6,8457829392,5881123132,1256106072,953301390,1515305448,34253816181,38750025446,20177449593,68496331254,18527305524,12428144201,17638651600,418702038]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r176,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r216,lp45bce6f040r170,lp45bce6f040r73,lp45bce6f040r226,lp45bce6f040r219,lp45bce6f040r228,lp45bce6f040r229,lp45bce6f040r227,lp45bce6f040r230],[4,5638552928,837404048,635534260,1010203632,21365596671,23872975920,9040790713,42723659270,12351537016,7795335873,2940561566,21514811317,279134692]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r216,lp45bce6f040r209,lp45bce6f040r170,lp45bce6f040r226,lp45bce6f040r219,lp45bce6f040r231,lp45bce6f040r5,lp45bce6f040r1,lp45bce6f040r232],[9,12686744088,44495382076,1429952085,2272958172,-3874653617,22583326546,97144076709,82567047288,27790958286,628053057,1884159108,24172711844,2405876953]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r216,lp45bce6f040r209,lp45bce6f040r170,lp45bce6f040r226,lp45bce6f040r219,lp45bce6f040r5,lp45bce6f040r233,lp45bce6f040r234],[3,4228914696,11109998132,3991743590,476650695,757652724,-2222000179,5201653082,28194338523,16356961416,5076632382,628053036,418702038,2222000179]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r216,lp45bce6f040r170,lp45bce6f040r226,lp45bce6f040r219,lp45bce6f040r231,lp45bce6f040r5,lp45bce6f040r235,lp45bce6f040r236],[1,1409638232,9962448352,9860435654,158883565,252550908,12115775457,10793786301,24229667396,3087884254,69783673,209351012,12813612187,22583326546]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r155,lp45bce6f040r211,lp45bce6f040r156,lp45bce6f040r216,lp45bce6f040r209,lp45bce6f040r170,lp45bce6f040r226,lp45bce6f040r231,lp45bce6f040r5,lp45bce6f040r237],[52,73301188064,287298394802,64595037168,8261945380,5721096974,13132647216,-1960928116,55302941524,504065917912,217191966928,768202509,10886252624,252486798728]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r164,lp45bce6f040r176,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r238,lp45bce6f040r216,lp45bce6f040r209,lp45bce6f040r170,lp45bce6f040r73,lp45bce6f040r226,lp45bce6f040r219,lp45bce6f040r239],[5,7048191160,13094389404,1046755060,794417825,1262754540,30631717521,3489183650,15604959107,3264457280,7363837267,69388786138,22417788570,697836730]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r240,lp45bce6f040r224,lp45bce6f040r216,lp45bce6f040r170,lp45bce6f040r241,lp45bce6f040r242],[3,15781861829,1894764111,6608069175,2917142553,418702038,476650695,757652724,3571952638,2159489829,8556368085,7887808995,-1409639632,-4228914696]⟩,⟨[lp45bce6f040r168,lp45bce6f040r36,lp45bce6f040r44,lp45bce6f040r154,lp45bce6f040r156,lp45bce6f040r238,lp45bce6f040r240,lp45bce6f040r224,lp45bce6f040r217,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r147,lp45bce6f040r243,lp45bce6f040r244],[3,30277184340,9525211728,418702038,757652724,3939520995,1692210794,5076632382,8556368085,-9593770194,1409638232,33074635306,476650695,18683982115]⟩,⟨[lp45bce6f040r168,lp45bce6f040r36,lp45bce6f040r44,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r238,lp45bce6f040r240,lp45bce6f040r224,lp45bce6f040r217,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r147,lp45bce6f040r244],[3,30277184340,9525211728,418702038,476650695,757652724,3939520995,1692210794,5076632382,8556368085,-9593770194,1409638232,33074635306,18683982115]⟩]
private theorem lp45bce6f040k12:FQ.allOk 13 lp45bce6f040c12=true:=by decide +kernel
@[reducible] private noncomputable def lp45bce6f040c13:List FQ.C:=[⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r36,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r216,lp45bce6f040r209,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r243,lp45bce6f040r245,lp45bce6f040r246,lp45bce6f040r206,lp45bce6f040r220],[48,112577269296,409733664720,205161921696,215210770272,33496163040,20681145264,104518074848,22554211712,5066994506,1094276501,39557384832,156777145872,5604956107]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r36,lp45bce6f040r223,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r156,lp45bce6f040r224,lp45bce6f040r216,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r203,lp45bce6f040r247],[15,98011109694,46287818337,11957895273,53230024344,37259465952,2093510190,8554770570,9555411786,-21513307059,-57151249208,7048191160,2383253475,21431715828]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r36,lp45bce6f040r223,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r224,lp45bce6f040r216,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r247],[15,98011109694,46287818337,11957895273,53230024344,37259465952,2093510190,2383253475,3788263620,9555411786,-21513307059,-57151249208,7048191160,21431715828]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r216,lp45bce6f040r170,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r202,lp45bce6f040r248,lp45bce6f040r205],[3,21513304296,29371955964,628053036,418702038,476650695,757652724,23786265231,28194338523,44747603444,1409638232,46814877738,23786265231,5076632382]⟩,⟨[lp45bce6f040r168,lp45bce6f040r36,lp45bce6f040r164,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r202,lp45bce6f040r229,lp45bce6f040r227,lp45bce6f040r249,lp45bce6f040r205],[3,13792501206,18200574498,628053036,418702038,476650695,757652724,-2824927018,1409638232,1515308211,23786265231,23786265231,26059226166,5076632382]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r216,lp45bce6f040r170,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r227,lp45bce6f040r206],[6,8719545021,12427487538,8897158692,10153264764,837404076,953301390,1515305448,8556368085,7219249905,11462882134,2819276464,8556368085,17194327401]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r240,lp45bce6f040r216,lp45bce6f040r170,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r207,lp45bce6f040r249,lp45bce6f040r5,lp45bce6f040r177],[3,17726623531,418702038,476650695,757652724,4544333489,13633000467,28194338523,6263739960,1409638232,10153264764,757652724,628053036,16367008533]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r240,lp45bce6f040r216,lp45bce6f040r170,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r207,lp45bce6f040r249,lp45bce6f040r19],[3,17726623531,16367008533,418702038,476650695,757652724,4544333489,13633000467,28194338523,6263739960,1409638232,10153264764,757652724,15738955497]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r215,lp45bce6f040r240,lp45bce6f040r224,lp45bce6f040r216,lp45bce6f040r170,lp45bce6f040r250],[3,15781861829,1894764111,6608069175,2917142553,418702038,476650695,757652724,2819275064,3571952638,2159489829,8556368085,7887808995,1409639632]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r215,lp45bce6f040r169,lp45bce6f040r216,lp45bce6f040r97,lp45bce6f040r251,lp45bce6f040r225],[5,35855507160,3185137262,14558204186,15604959246,697836730,794417825,1262754540,7048191160,21399813456,-7171102353,-15429272779,-7171102353,7143905276]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r176,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r216,lp45bce6f040r217,lp45bce6f040r97,lp45bce6f040r251,lp45bce6f040r219,lp45bce6f040r226,lp45bce6f040r222],[3,4228914696,21513304296,2182907000,628053036,476650695,757652724,13763999825,18396306166,-45390886141,11670489635,9263652762,27522349096,209351019]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r216,lp45bce6f040r217,lp45bce6f040r97,lp45bce6f040r251,lp45bce6f040r241,lp45bce6f040r242],[3,21513304296,7626206578,4448579346,5076632382,418702038,476650695,757652724,1412462809,7143905276,-20687812109,1412462809,-1409639632,-4228914696]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r216,lp45bce6f040r97,lp45bce6f040r251,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r206],[3,81588468,14770111854,4448579346,5076632382,418702038,476650695,757652724,8556368085,7887808995,8556368085,14287809152,1409638232,21431715828]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r215,lp45bce6f040r216,lp45bce6f040r217,lp45bce6f040r97,lp45bce6f040r251,lp45bce6f040r250],[3,21513304296,7626206578,4448579346,5076632382,418702038,476650695,757652724,2819275064,1412462809,7143905276,-20687812109,1412462809,1409639632]⟩]
private theorem lp45bce6f040k13:FQ.allOk 13 lp45bce6f040c13=true:=by decide +kernel
@[reducible] private noncomputable def lp45bce6f040c14:List FQ.C:=[⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r176,lp45bce6f040r211,lp45bce6f040r156,lp45bce6f040r252,lp45bce6f040r238,lp45bce6f040r240,lp45bce6f040r216,lp45bce6f040r170,lp45bce6f040r73,lp45bce6f040r226,lp45bce6f040r219,lp45bce6f040r220,lp45bce6f040r253],[32,45108423424,6699232384,3195086552,20792314256,79134783747,4375629925,93213366463,368325312288,296363980987,131087080134,363736886148,92352462016,1271068520,79134783747]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r176,lp45bce6f040r211,lp45bce6f040r156,lp45bce6f040r254,lp45bce6f040r238,lp45bce6f040r240,lp45bce6f040r209,lp45bce6f040r170,lp45bce6f040r226,lp45bce6f040r219,lp45bce6f040r220,lp45bce6f040r255,lp45bce6f040r256],[338,476457722416,70760642056,976331672,285162359396,271703515761,6770308999,13246675903,1092696214530,3169791831259,4317161525424,1499821200580,46197431276,271703515761,131087080134]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r164,lp45bce6f040r176,lp45bce6f040r211,lp45bce6f040r156,lp45bce6f040r254,lp45bce6f040r240,lp45bce6f040r209,lp45bce6f040r170,lp45bce6f040r226,lp45bce6f040r219,lp45bce6f040r255,lp45bce6f040r257],[30,42289146960,90153802063,140833354317,6280530360,4187020380,17109541140,20835405687,5549461769,57621379374,141110030913,208231164880,67514405340,20835405687,4766506950]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r12,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r252,lp45bce6f040r216,lp45bce6f040r170,lp45bce6f040r226,lp45bce6f040r219,lp45bce6f040r228,lp45bce6f040r231,lp45bce6f040r5,lp45bce6f040r258,lp45bce6f040r259],[1,1409638232,18274354450,158883565,252550908,12813612187,12115775457,15000745699,24229667396,3087884254,4206959398,69783673,209351012,12813612187,22583326546]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r12,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r252,lp45bce6f040r216,lp45bce6f040r170,lp45bce6f040r226,lp45bce6f040r219,lp45bce6f040r228,lp45bce6f040r231,lp45bce6f040r5,lp45bce6f040r260,lp45bce6f040r261],[1,1409638232,18274354450,158883565,252550908,12813612187,12115775457,15000745699,24229667396,3087884254,4206959398,69783673,209351012,12813612187,22583326546]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r254,lp45bce6f040r169,lp45bce6f040r216,lp45bce6f040r170,lp45bce6f040r231,lp45bce6f040r5,lp45bce6f040r262,lp45bce6f040r263,lp45bce6f040r264],[1,1409638232,9962448352,9860435654,158883565,252550908,3593945851,8585448680,-4291782581,10793786301,69783673,209351012,3593945851,6175768508,10231789530]⟩,⟨[lp45bce6f040r168,lp45bce6f040r151,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r155,lp45bce6f040r156,lp45bce6f040r252,lp45bce6f040r216,lp45bce6f040r170,lp45bce6f040r226,lp45bce6f040r219,lp45bce6f040r231,lp45bce6f040r5,lp45bce6f040r265,lp45bce6f040r266],[1,1409638232,9962448352,9860435654,158883565,252550908,12813612187,12115775457,10793786301,24229667396,3087884254,69783673,209351012,12813612187,22583326546]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r12,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r156,lp45bce6f040r252,lp45bce6f040r216,lp45bce6f040r170,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r202,lp45bce6f040r203,lp45bce6f040r267,lp45bce6f040r205],[3,21513304296,29371955964,628053036,418702038,1710954114,23786265231,23786265231,28194338523,44747603444,1409638232,46814877738,476650695,23786265231,5076632382]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r36,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r156,lp45bce6f040r254,lp45bce6f040r216,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r203,lp45bce6f040r268,lp45bce6f040r87,lp45bce6f040r1],[3,21513304296,77839054317,25880295174,26508348210,418702038,1710954114,12875347743,-12875347743,-28575622504,1409638232,476650695,12875347743,42863431656,49525035630]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r36,lp45bce6f040r44,lp45bce6f040r153,lp45bce6f040r154,lp45bce6f040r156,lp45bce6f040r254,lp45bce6f040r216,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r203,lp45bce6f040r268,lp45bce6f040r177,lp45bce6f040r247],[15,107566521480,46287818337,43674612558,46814877738,2093510190,8554770570,21513307059,-21513307059,-57151249208,7048191160,2383253475,21513307059,9555411786,21431715828]⟩,⟨[lp45bce6f040r168,lp45bce6f040r159,lp45bce6f040r176,lp45bce6f040r154,lp45bce6f040r156,lp45bce6f040r254,lp45bce6f040r240,lp45bce6f040r216,lp45bce6f040r170,lp45bce6f040r200,lp45bce6f040r201,lp45bce6f040r268,lp45bce6f040r207,lp45bce6f040r249,lp45bce6f040r220],[12,202048652329,2512212144,1198157457,7797117846,78685294923,46789019072,64065015768,112777354092,-70325752824,5638552928,78685294923,59679086856,165167707692,476650695]⟩]
private theorem lp45bce6f040k14:FQ.allOk 14 lp45bce6f040c14=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE6463x227tr3:EvenRules53 512 ⟨10000003000,9790651988,-9398112841,3384421588,4291782581,-7171101552,-4544333489,0,1409638232,120,139567346,158883565,1883518,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp45bce6f040k9 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.b0 h.so h.pay.pos h.pay.pole.1 un erz d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k10 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 h.pay.floor un erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp45bce6f040k9 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.b0 h.so h.pay.pos h.pay.pole.1 un kz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k10 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.b0 h.so h.pay.pos h.pay.pole.1 un hg d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k10 2 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ue hg d2x0 d3x0 d4x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k10 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 re un hg d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k10 4 ζ h.q.hc h.q.he.2 h.bi h.pay.pos h.pay.pole.1 un hg d1x0 d3x0 d4x0 d5x0 d6x0
        ·exact False.elim (FQ.f5 lp45bce6f040k4 0 h.q.hv.1 h.q.hv.2 hw d2x0 d6x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k10 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 un hg d2x0 d5x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k10 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un hg d1x0 d2x0 d3x0 d4x0
      ·exact False.elim (FQ.f5 lp45bce6f040k4 1 h.q.hv.1 h.q.hv.2 hw d0x0 d4x0)
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases step53 w (3) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k10 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un hg d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k10 8 ζ h.q.hc h.q.he.2 h.bi h.pay.pos h.pay.pole.1 un hg d1x0 d2x0 d3x0 d5x0 d6x0
       ·rcases step53 r (3) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k10 9 ζ h.q.hc h.q.he.2 h.so h.pay.pos h.pay.pole.1 un hg hw d1x0 d2x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k10 10 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un hg hw d4x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k10 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un hg d1x0 d4x0 d5x0 d6x0
        ·exact False.elim (FQ.f5 lp45bce6f040k4 1 h.q.hv.1 h.q.hv.2 hw d0x0 d6x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k10 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un hg hw d0x0 d5x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k10 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un hg d1x0 d1x2 d1x3 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k10 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un hg d1x0 d1x2 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f4 lp45bce6f040k3 0 h.q.he.2 d1x3 d2x0 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k10 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 un hg d0x0 d1x0 d4x0
    ·exact False.elim (FQ.f5 lp45bce6f040k4 2 h.q.hv.2 hw d0x0 d1x0 d2x0)
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k11 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un uv hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.floor un uv av rb hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k11 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k11 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un hg d0x0 d3x0 d3x3 d4x0
      ·exact False.elim (FQ.f5 lp45bce6f040k4 3 h.q.hv.2 hw d2x0 d3x0 d4x0)
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 h.pay.floor un uv av hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 2 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.floor un uv av rb hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k11 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k11 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un hg d3x0 d4x0 d5x0 d5x3
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k11 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un uv hg hw d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k11 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hw d5x0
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
  ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact False.elim (FQ.f9 lp45bce6f040k8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d2x0)
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·exact False.elim (FQ.f1 lp45bce6f040k0 0 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 3 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.pay.floor un cm hg high.eq high.w2 d1x0 d2x0 d4x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 4 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 un cm high.eq high.w2 d1x0 d2x0 d3x1 d3x3
     ·exact False.elim (FQ.f6 lp45bce6f040k5 0 h.q.he.2 h.q.ha hg lm d0x0 d1x0 d3x1)
     ·exact False.elim (FQ.f7 lp45bce6f040k6 0 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d1x0 d3x1)
     ·exact False.elim (FQ.f7 lp45bce6f040k6 0 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d1x0 d3x1)
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 un hg la high.eq d3x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact False.elim (FQ.f1 lp45bce6f040k0 0 d4x0 d5x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp45bce6f040k14 0 ζ h.q.hc h.bi h.pay.floor un ay ie lm high.eq d0x0 d1x0 d2x0 d3x0 d5x1 d6x0
        ·rcases splitGap53 h.modT (by decide) (173) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp45bce6f040k14 1 ζ h.q.hc h.bi h.pay.floor un ya ie lm high.w5 d0x0 d2x0 d3x0 d5x1 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp45bce6f040k14 2 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.floor un ya lm high.w5 d0x0 d2x0 d3x0 d6x0 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 6 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact False.elim (FQ.f1 lp45bce6f040k0 1 d4x0 d5x0)
       ·exact False.elim (FQ.f7 lp45bce6f040k6 1 h.q.hi high.eq d0x0 d1x0 d2x0 d4x1 d4x2 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 7 ζ h.q.hc h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d5x1 d5x2 d5x3
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (69) with d8x0|d8x0
          ·rcases step53 r (418) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (208) with d10x0|d10x0
            ·rcases step53 p (692) with d11x0|d11x0
             ·exact False.elim (FQ.f9 lp45bce6f040k8 1 h.q.he.2 high.eq high.w5 d0x0 d2x0 d3x0 d5x3 d7x0 d10x0 d11x0)
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (67) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (207) with d13x0|d13x0
               ·rcases step53 p (718) with d14x0|d14x0
                ·exact False.elim (FQ.f9 lp45bce6f040k8 2 h.q.he.2 high.eq high.w5 d0x0 d2x0 d3x0 d5x3 d7x0 d13x0 d14x0)
                ·rcases step53 a (132) with d15x0|d15x0
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (65) with d16x0|d16x0
                  ·rcases splitGap53 h.q.hp (by decide) (206) with d17x0|d17x0
                   ·rcases step53 p (744) with d18x0|d18x0
                    ·exact False.elim (FQ.f9 lp45bce6f040k8 3 h.q.he.2 high.eq high.w5 d0x0 d2x0 d3x0 d5x3 d7x0 d17x0 d18x0)
                    ·rcases step53 a (128) with d19x0|d19x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 8 ζ h.q.hc h.q.he.2 h.pay.pole.1 un high.eq high.w5 d0x0 d2x0 d3x0 d5x3 d6x0 d7x0 d19x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 9 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un high.eq high.w5 d0x0 d2x0 d3x0 d6x0 d18x0 d19x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp45bce6f040k14 3 ζ h.q.hc h.q.hi h.pay.pole.1 un ay high.eq d0x0 d2x0 d3x0 d4x1 d5x3 d6x0 d16x0 d17x0
                  ·rcases step53 r (414) with d17x0|d17x0
                   ·exact False.elim (FQ.f8 lp45bce6f040k7 0 ya hg high.eq high.w5 d0x0 d4x1 d7x0 d16x0 d17x0)
                   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 10 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un high.eq d0x0 d2x0 d3x0 d5x3 d6x0 d15x0 d17x0
                 ·exact False.elim (FQ.f6 lp45bce6f040k5 1 h.q.he.2 hg high.eq high.w5 d7x0 d13x0 d15x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp45bce6f040k14 4 ζ h.q.hc h.q.hi h.pay.pole.1 un ay high.eq d0x0 d2x0 d3x0 d4x1 d5x3 d6x0 d12x0 d13x0
              ·rcases step53 k (441) with d13x0|d13x0
               ·exact False.elim (FQ.f9 lp45bce6f040k8 4 ya high.eq high.w5 d0x0 d2x0 d3x0 d4x1 d7x0 d12x0 d13x0)
               ·rcases step53 p (696) with d14x0|d14x0
                ·exact False.elim (FQ.f9 lp45bce6f040k8 5 h.q.he.2 high.eq high.w5 d0x0 d2x0 d5x3 d7x0 d10x0 d13x0 d14x0)
                ·rcases step53 w (743) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp45bce6f040k14 5 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ya hg high.eq d0x0 d5x3 d6x0 d12x0 d13x0 d15x0
                 ·exact False.elim (FQ.f5 lp45bce6f040k4 4 h.q.he.2 high.w5 d2x0 d7x0 d10x0 d15x0)
            ·exact False.elim (FQ.f4 lp45bce6f040k3 1 h.q.hi d0x0 d4x1 d9x0 d10x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp45bce6f040k14 6 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay high.eq d0x0 d2x0 d3x0 d5x3 d6x0 d8x0 d9x0
          ·rcases step53 k (442) with d9x0|d9x0
           ·exact False.elim (FQ.f9 lp45bce6f040k8 6 ya high.eq high.w5 d0x0 d2x0 d3x0 d4x1 d7x0 d8x0 d9x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 11 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 h.pay.floor un high.eq high.w5 d0x0 d2x0 d5x3 d6x0 d9x0
         ·exact False.elim (FQ.f3 lp45bce6f040k2 0 h.q.he.2 d0x0 d4x1 d7x0)
        ·exact False.elim (FQ.f4 lp45bce6f040k3 2 h.q.he.2 h.bi d0x0 d4x1 d6x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 12 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d3x0 d4x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 12 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d3x0 d4x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 13 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un lm la high.eq d0x0 d2x0 d2x1
    ·rcases step53 r (1024) with d3x0|d3x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (511) with d5x0|d5x0
       ·exact False.elim (FQ.f6 lp45bce6f040k5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 14 ζ h.q.hv.1 h.b0 h.pay.pos un ie lm la high.w2 d2x0 d2x1 d3x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (511) with d5x0|d5x0
       ·exact False.elim (FQ.f6 lp45bce6f040k5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k12 15 ζ h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 un ie lm la high.w2 d2x0 d2x1 d3x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (511) with d5x0|d5x0
       ·exact False.elim (FQ.f7 lp45bce6f040k6 2 h.q.he.2 h.q.ha lm high.eq high.w2 d2x0 d4x1 d5x0)
       ·exact False.elim (FQ.f4 lp45bce6f040k3 3 h.q.hi d0x0 d3x0 d4x1 d5x0)
      ·exact False.elim (FQ.f7 lp45bce6f040k6 3 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x0 d4x1)
      ·exact False.elim (FQ.f7 lp45bce6f040k6 3 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x0 d4x1)
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (512) with d6x0|d6x0
        ·exact False.elim (FQ.f8 lp45bce6f040k7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 av lm d2x0 d4x0 d5x0 d6x0)
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·exact False.elim (FQ.f1 lp45bce6f040k0 0 d4x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k13 0 ζ h.q.he.2 h.q.hv.1 h.b0 h.so high.eq high.w5 d2x0 d2x1 d4x0 d4x1 d5x0 d6x0 d7x1
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (7) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k13 1 ζ h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos un la high.eq d2x0 d2x1 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp45bce6f040k14 7 ζ h.q.he.2 h.q.hi h.bi h.pay.pos un ay high.eq d0x0 d2x0 d2x1 d3x0 d5x0 d6x0 d7x0
        ·rcases step53 k (1024) with d7x0|d7x0
         ·rcases step53 i (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp45bce6f040k14 8 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos un ya high.eq d2x0 d2x1 d5x0 d6x0 d7x0 d8x0
          ·rcases step53 w (2049) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (7) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp45bce6f040k14 9 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos un ya high.eq d2x0 d2x1 d5x0 d6x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k11 7 ζ h.q.he.2 h.bi h.pay.pos un d0x0 d2x0 d2x1 d3x0 d5x0 d8x0 d9x0 d10x0
           ·rcases step53 k (1023) with d10x0|d10x0
            ·exact False.elim (FQ.f5 lp45bce6f040k4 5 h.q.hv.1 h.q.hv.2 h.b0 h.so d9x0 d10x0)
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d11x0|d11x0
             ·exact False.elim (FQ.f8 lp45bce6f040k7 2 h.q.hv.1 h.q.hv.2 ay ie lm high.eq d2x0 d9x0 d11x0)
             ·rcases splitGap53 h.q.hp (by decide) (512) with d12x0|d12x0
              ·exact False.elim (FQ.f7 lp45bce6f040k6 4 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm d2x0 d11x0 d12x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k11 8 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos un d2x0 d2x1 d5x0 d7x0 d12x0
         ·rcases splitGap53 h.q.hp (by decide) (512) with d8x0|d8x0
          ·rcases h.cash67 with d9x0|⟨d9x0,d9x1⟩
           ·exact False.elim (FQ.f1 lp45bce6f040k0 0 d4x0 d9x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp45bce6f040k14 10 ζ h.q.he.2 h.bi h.pay.pos un ya lm high.eq d0x0 d2x0 d2x1 d6x0 d7x0 d8x0 d9x1
          ·rcases step53 w (2050) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k11 9 ζ h.q.he.2 h.q.hi h.bi h.pay.pos un d0x0 d2x0 d2x1 d5x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k11 10 ζ h.q.he.2 h.b0 h.so h.pay.pos un high.w5 d0x0 d2x0 d2x1 d5x0 d7x0 d9x0
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k13 2 ζ h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 un la high.eq d2x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k13 3 ζ h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un high.eq d0x0 d2x0 d2x1 d3x0 d4x0 d5x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 lp45bce6f040k1 0 ay d4x1 d5x0)
       ·rcases splitGap53 h.q.hp (by decide) (512) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (7) with d7x0|d7x0
         ·exact False.elim (FQ.f9 lp45bce6f040k8 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so high.eq d2x0 d4x1 d6x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k13 4 ζ h.q.hv.1 h.q.hv.2 h.bi h.pay.pos h.pay.pole.1 un d2x0 d2x1 d3x0 d4x1 d4x2 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k13 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un high.eq d0x0 d2x0 d2x1 d4x2 d6x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 lp45bce6f040k1 0 ay d4x1 d5x0)
       ·rcases step53 k (1024) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·exact False.elim (FQ.f9 lp45bce6f040k8 8 h.q.he.2 h.q.hv.1 h.b0 h.so high.eq d2x0 d4x1 d4x2 d6x0 d7x0)
         ·rcases step53 w (2049) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (7) with d9x0|d9x0
           ·exact False.elim (FQ.f9 lp45bce6f040k8 9 h.q.he.2 h.q.hv.1 h.b0 h.so high.eq d2x0 d4x2 d7x0 d8x0 d9x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k11 11 ζ h.q.he.2 h.bi h.pay.pos h.pay.pole.1 un d0x0 d2x0 d2x1 d3x0 d7x0 d8x0 d9x0
          ·rcases step53 k (1023) with d9x0|d9x0
           ·exact False.elim (FQ.f5 lp45bce6f040k4 5 h.q.hv.1 h.q.hv.2 h.b0 h.so d8x0 d9x0)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d10x0|d10x0
            ·exact False.elim (FQ.f8 lp45bce6f040k7 2 h.q.hv.1 h.q.hv.2 ay ie lm high.eq d2x0 d8x0 d10x0)
            ·rcases splitGap53 h.q.hp (by decide) (512) with d11x0|d11x0
             ·exact False.elim (FQ.f7 lp45bce6f040k6 4 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm d2x0 d10x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k11 12 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 un d2x0 d2x1 d6x0 d11x0
        ·rcases splitGap53 h.q.hp (by decide) (512) with d7x0|d7x0
         ·rcases step53 b (0) with d8x0|d8x0
          ·rcases step53 i (0) with d9x0|d9x0
           ·exact False.elim (FQ.f5 lp45bce6f040k4 6 h.q.he.2 lm d2x0 d4x1 d7x0 d9x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k13 6 ζ h.q.he.2 h.pay.pos h.pay.pole.1 un lm high.eq d0x0 d2x0 d2x1 d6x0 d7x0 d8x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k13 7 ζ h.q.he.2 h.bi h.pay.pos h.pay.pole.1 un lm high.eq d0x0 d2x0 d2x1 d6x0 d7x0 d8x0
         ·rcases step53 w (2050) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k11 13 ζ h.q.he.2 h.q.hi h.so h.pay.pos h.pay.pole.1 un d0x0 d2x0 d2x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp45bce6f040k11 14 ζ h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 un high.w5 d0x0 d2x0 d2x1 d6x0 d8x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k13 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un cm lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k13 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un cm hg high.eq d0x0 d0x1 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact False.elim (FQ.f1 lp45bce6f040k0 1 d0x4 d3x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k13 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un high.eq high.w2 d0x0 d0x1 d1x0 d2x0 d3x3
     ·exact False.elim (FQ.f6 lp45bce6f040k5 3 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d3x2)
     ·exact False.elim (FQ.f6 lp45bce6f040k5 4 ie high.w2 d0x0 d0x1 d3x1)
     ·exact False.elim (FQ.f6 lp45bce6f040k5 4 ie high.w2 d0x0 d0x1 d3x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k13 11 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un high.eq high.w2 d0x0 d0x1 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (512) with d3x0|d3x0
     ·exact False.elim (FQ.f7 lp45bce6f040k6 5 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d2x0 d3x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k13 12 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un high.eq d0x0 d0x1 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp45bce6f040k13 13 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un cm high.eq high.w2 d0x0 d0x1 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE6463x227tr3

section ProofsLocalPay71PriceProofE6463x300p0r1
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp243ce89d7cr0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp243ce89d7cr1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp243ce89d7cr2:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def lp243ce89d7cr3:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp243ce89d7cr4:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp243ce89d7cr5:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp243ce89d7cr6:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp243ce89d7cr7:FQ.R:=.le (.add (.k 31) (.k 1)) (.v 0)
private noncomputable def lp243ce89d7cr8:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 15))
private noncomputable def lp243ce89d7cr9:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp243ce89d7cr10:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp243ce89d7cr11:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp243ce89d7cr12:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp243ce89d7cr13:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 1)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp243ce89d7cr14:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp243ce89d7cr15:FQ.R:=.le (.v 3) (.k 102)
private noncomputable def lp243ce89d7cr16:FQ.R:=.le (.mul (2) (.add (.k 50) (.k 1))) (.sub (.v 3) (.v 1))
private noncomputable def lp243ce89d7cr17:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp243ce89d7cr18:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp243ce89d7cr19:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp243ce89d7cr20:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp243ce89d7cr21:FQ.R:=.le (.v 3) (.k 104)
private noncomputable def lp243ce89d7cr22:FQ.R:=.le (.mul (2) (.add (.k 51) (.k 1))) (.sub (.v 3) (.v 1))
private noncomputable def lp243ce89d7cr23:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lp243ce89d7cr24:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 0))
private noncomputable def lp243ce89d7cr25:FQ.R:=.eq (.v 2) (.k 128)
private noncomputable def lp243ce89d7cr26:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def lp243ce89d7cr27:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 0)) (.v 3)) (.k 0)
private noncomputable def lp243ce89d7cr28:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp243ce89d7cr29:FQ.R:=.eq (.v 1) (.k 128)
private noncomputable def lp243ce89d7cr30:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 0)))
private noncomputable def lp243ce89d7cr31:FQ.R:=.le (.v 4) (.k 109)
private noncomputable def lp243ce89d7cr32:FQ.R:=.le (.v 2) (.k 20)
private noncomputable def lp243ce89d7cr33:FQ.R:=.le (.add (.k 96) (.k 1)) (.v 3)
private noncomputable def lp243ce89d7cr34:FQ.R:=.le (.k 128) (.v 1)
private noncomputable def lp243ce89d7cr35:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp243ce89d7cr36:FQ.R:=.le (.k 3) (.v 3)
private noncomputable def lp243ce89d7cr37:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 43))
private noncomputable def lp243ce89d7cr38:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 5)
private noncomputable def lp243ce89d7cr39:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (128) (.k 2))
private noncomputable def lp243ce89d7cr40:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp243ce89d7cr41:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 51))
private noncomputable def lp243ce89d7cr42:FQ.R:=.le (.add (.k 31) (.k 1)) (.v 3)
private noncomputable def lp243ce89d7cr43:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp243ce89d7cr44:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp243ce89d7cr45:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def lp243ce89d7cr46:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lp243ce89d7cr47:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 1)) (.v 3))
private noncomputable def lp243ce89d7cr48:FQ.R:=.le (.v 5) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.mul (4) (.v 6)))
private noncomputable def lp243ce89d7cr49:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 42))
private noncomputable def lp243ce89d7cr50:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def lp243ce89d7cr51:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp243ce89d7cr52:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def lp243ce89d7cr53:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 3))
private noncomputable def lp243ce89d7cr54:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 2)) (.v 5)) (.v 4))
private noncomputable def lp243ce89d7cr55:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 42))
private noncomputable def lp243ce89d7cr56:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def lp243ce89d7cr57:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp243ce89d7cr58:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lp243ce89d7cr59:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lp243ce89d7cr60:FQ.R:=.eq (.v 4) (.k 128)
private noncomputable def lp243ce89d7cr61:FQ.R:=.le (.v 6) (.k 85)
private noncomputable def lp243ce89d7cr62:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 3)))
private noncomputable def lp243ce89d7cr63:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lp243ce89d7cr64:FQ.R:=.le (.v 6) (.k 86)
private noncomputable def lp243ce89d7cr65:FQ.R:=.le (.v 1) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def lp243ce89d7cr66:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp243ce89d7cr67:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp243ce89d7cr68:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 6)) (.v 3)) (.sub (.add (.mul (3) (.v 6)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp243ce89d7cr69:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 2))) (.mul (2) (.v 3))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp243ce89d7cr70:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 5) (.v 2)) (.v 0)))
private noncomputable def lp243ce89d7cr71:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 3)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def lp243ce89d7cr72:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp243ce89d7cr73:FQ.R:=.le (.v 5) (.k 109)
private noncomputable def lp243ce89d7cr74:FQ.R:=.le (.mul (2) (.add (.k 48) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def lp243ce89d7cr75:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lp243ce89d7cr76:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp243ce89d7cr77:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp243ce89d7cr78:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def lp243ce89d7cr79:FQ.R:=.le (.add (.v 6) (.k 1)) (.v 4)
private noncomputable def lp243ce89d7cr80:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 6))
private noncomputable def lp243ce89d7cr81:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def lp243ce89d7cr82:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 6)) (.v 4))) (.mul (128) (.k 1))
private noncomputable def lp243ce89d7cr83:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lp243ce89d7cr84:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def lp243ce89d7cr85:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 5))
private noncomputable def lp243ce89d7cr86:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp243ce89d7cr87:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 6)))
private noncomputable def lp243ce89d7cr88:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp243ce89d7cr89:FQ.R:=.le (.mul (2) (.add (.k 9) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp243ce89d7cr90:FQ.R:=.le (.v 5) (.k 96)
private noncomputable def lp243ce89d7cr91:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp243ce89d7cr92:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 4)) (.v 1)))
private noncomputable def lp243ce89d7cr93:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 5)))
private noncomputable def lp243ce89d7cr94:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 3)
private noncomputable def lp243ce89d7cr95:FQ.R:=.le (.v 6) (.k 108)
private noncomputable def lp243ce89d7cr96:FQ.R:=.le (.mul (2) (.add (.k 13) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp243ce89d7cr97:FQ.R:=.le (.v 5) (.k 100)
private noncomputable def lp243ce89d7cr98:FQ.R:=.le (.mul (2) (.add (.k 14) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp243ce89d7cr99:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 50))
private noncomputable def lp243ce89d7cr100:FQ.R:=.le (.mul (2) (.add (.k 17) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp243ce89d7cr101:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 52))
private noncomputable def lp243ce89d7cr102:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 5) (.v 4)) (.v 1)))
private noncomputable def lp243ce89d7cr103:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 7)) (.mul (2) (.v 0)))
private noncomputable def lp243ce89d7cr104:FQ.R:=.le (.mul (2) (.add (.k 52) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp243ce89d7cr105:FQ.R:=.le (.v 3) (.k 38)
private noncomputable def lp243ce89d7cr106:FQ.R:=.le (.v 5) (.k 111)
private noncomputable def lp243ce89d7cr107:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lp243ce89d7cr108:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lp243ce89d7cr109:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp243ce89d7cr110:FQ.R:=.eq (.v 6) (.k 128)
private noncomputable def lp243ce89d7cr111:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 0) (.v 7)) (.v 1)))
private noncomputable def lp243ce89d7cr112:FQ.R:=.le (.v 5) (.k 141)
private noncomputable def lp243ce89d7cr113:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def lp243ce89d7cr114:FQ.R:=.le (.add (.k 188) (.k 1)) (.v 1)
private noncomputable def lp243ce89d7cr115:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp243ce89d7cr116:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp243ce89d7cr117:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp243ce89d7cr118:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp243ce89d7cr119:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def lp243ce89d7cr120:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp243ce89d7cr121:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 42))
private noncomputable def lp243ce89d7cr122:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (128) (.k 2))
private noncomputable def lp243ce89d7cr123:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp243ce89d7cr124:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp243ce89d7cr125:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lp243ce89d7cr126:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp243ce89d7cr127:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 43))
private noncomputable def lp243ce89d7cr128:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (128) (.k 2))
private noncomputable def lp243ce89d7cr129:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lp243ce89d7cr130:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 5))
private noncomputable def lp243ce89d7cr131:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 7)) (.v 8)) (.mul (2) (.v 0)))
private noncomputable def lp243ce89d7cr132:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lp243ce89d7cr133:FQ.R:=.le (.v 6) (.k 109)
private noncomputable def lp243ce89d7cr134:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 9))
private noncomputable def lp243ce89d7cr135:FQ.R:=.le (.mul (2) (.add (.k 47) (.k 1))) (.sub (.v 5) (.v 7))
private noncomputable def lp243ce89d7cr136:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 3))) (.mul (2) (.v 4))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp243ce89d7cr137:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 0))) (.v 2)) (.v 4))) (.mul (15) (.v 4))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 2))) (.mul (20) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 5))))) (.mul (2) (.v 8))
private noncomputable def lp243ce89d7cr138:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 3)) (.v 0)))
private noncomputable def lp243ce89d7cr139:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 5)))
private noncomputable def lp243ce89d7cr140:FQ.R:=.le (.v 8) (.k 208)
private noncomputable def lp243ce89d7cr141:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp243ce89d7cr142:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 5)) (.v 3)))
private noncomputable def lp243ce89d7cr143:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def lp243ce89d7cr144:FQ.R:=.le (.v 7) (.k 109)
private noncomputable def lp243ce89d7cr145:FQ.R:=.le (.v 7) (.k 110)
private noncomputable def lp243ce89d7cr146:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (20000003000) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-19999997000) (.v 2))) (.mul (4257456668) (.v 3))) (.mul (10844002953) (.sub (.v 4) (.v 5)))) (.mul (20000000000) (.v 6))) (.mul (-9489103300) (.sub (.v 7) (.v 5)))) (.mul (732008685) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (3876747379) (.v 11))) (.mul (586261469) (.v 12))) (.mul (200) (.v 10))) (.k 0)
private noncomputable def lp243ce89d7cr147:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp243ce89d7cr148:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp243ce89d7cr149:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp243ce89d7cr150:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp243ce89d7cr151:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp243ce89d7cr152:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp243ce89d7cr153:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def lp243ce89d7cr154:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def lp243ce89d7cr155:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp243ce89d7cr156:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp243ce89d7cr157:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp243ce89d7cr158:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lp243ce89d7cr159:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp243ce89d7cr160:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def lp243ce89d7cr161:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp243ce89d7cr162:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lp243ce89d7cr163:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lp243ce89d7cr164:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp243ce89d7cr165:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp243ce89d7cr166:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp243ce89d7cr167:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def lp243ce89d7cr168:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp243ce89d7cr169:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def lp243ce89d7cr170:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp243ce89d7cr171:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp243ce89d7cr172:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 8))
private noncomputable def lp243ce89d7cr173:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def lp243ce89d7cr174:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp243ce89d7cr175:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 12) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp243ce89d7cr176:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def lp243ce89d7cr177:FQ.R:=.le (.k 128) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp243ce89d7cr178:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp243ce89d7cr179:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp243ce89d7cr180:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lp243ce89d7cr181:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (20000003000) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-19999997000) (.v 2))) (.mul (4257456668) (.v 3))) (.mul (10844002953) (.sub (.v 4) (.v 5)))) (.mul (20000000000) (.v 6))) (.mul (-9489103300) (.sub (.v 7) (.v 5)))) (.mul (732008685) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (3876747379) (.v 11))) (.mul (20000000120) (.v 6))) (.mul (586261469) (.v 12))) (.mul (200) (.v 10))) (.mul (200) (.v 13))) (.k 0)
private noncomputable def lp243ce89d7cr182:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp243ce89d7cr183:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def lp243ce89d7cr184:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp243ce89d7cr185:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp243ce89d7cr186:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp243ce89d7cr187:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp243ce89d7cr188:FQ.R:=.le (.sub (.v 13) (.k 128)) (.v 11)
private noncomputable def lp243ce89d7cr189:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 4))
private noncomputable def lp243ce89d7cr190:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp243ce89d7cr191:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def lp243ce89d7cr192:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp243ce89d7cr193:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 12)
private noncomputable def lp243ce89d7cr194:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp243ce89d7cr195:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def lp243ce89d7cr196:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.k 2))
private noncomputable def lp243ce89d7cr197:FQ.R:=.le (.v 4) (.k 102)
private noncomputable def lp243ce89d7cr198:FQ.R:=.eq (.v 13) (.k 128)
private noncomputable def lp243ce89d7cr199:FQ.R:=.le (.add (.k 102) (.k 1)) (.v 4)
private noncomputable def lp243ce89d7cr200:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 51))
private noncomputable def lp243ce89d7cr201:FQ.R:=.le (.mul (2) (.add (.k 51) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp243ce89d7cr202:FQ.R:=.le (.v 7) (.k 154)
private noncomputable def lp243ce89d7cr203:FQ.R:=.le (.add (.k 154) (.k 1)) (.v 7)
private noncomputable def lp243ce89d7cr204:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def lp243ce89d7cr205:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 13)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp243ce89d7cr206:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp243ce89d7cr207:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def lp243ce89d7cr208:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 43))
private noncomputable def lp243ce89d7cr209:FQ.R:=.le (.v 3) (.k 77)
private noncomputable def lp243ce89d7cr210:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp243ce89d7cr211:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 12)
private noncomputable def lp243ce89d7cr212:FQ.R:=.le (.add (.k 77) (.k 1)) (.v 3)
private noncomputable def lp243ce89d7cr213:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 1))
private noncomputable def lp243ce89d7cr214:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 3)
private noncomputable def lp243ce89d7cr215:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def lp243ce89d7cr216:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp243ce89d7cr217:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 52))
private noncomputable def lp243ce89d7cr218:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 3)
private noncomputable def lp243ce89d7cr219:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp243ce89d7cr220:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def lp243ce89d7cr221:FQ.R:=.le (.v 12) (.k 399)
private noncomputable def lp243ce89d7cr222:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def lp243ce89d7cr223:FQ.R:=.le (.add (.k 399) (.k 1)) (.v 12)
private noncomputable def lp243ce89d7cr224:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def lp243ce89d7cr225:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp243ce89d7cr226:FQ.R:=.le (.mul (128) (.add (.k 1) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp243ce89d7cr227:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp243ce89d7cr228:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def lp243ce89d7cr229:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp243ce89d7cr230:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 12)
private noncomputable def lp243ce89d7cr231:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp243ce89d7cr232:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp243ce89d7cr233:FQ.R:=.le (.v 3) (.k 108)
private noncomputable def lp243ce89d7cr234:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 47))
private noncomputable def lp243ce89d7cr235:FQ.R:=.le (.add (.k 108) (.k 1)) (.v 3)
private noncomputable def lp243ce89d7cr236:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 48))
private noncomputable def lp243ce89d7cr237:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 8)
private noncomputable def lp243ce89d7cr238:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 13))
private noncomputable def lp243ce89d7cr239:FQ.R:=.le (.add (.k 109) (.k 1)) (.v 3)
private noncomputable def lp243ce89d7cr240:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp243ce89d7cr241:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 50))
private noncomputable def lp243ce89d7cr242:FQ.R:=.le (.mul (2) (.add (.k 13) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp243ce89d7cr243:FQ.R:=.le (.add (.k 100) (.k 1)) (.v 4)
private noncomputable def lp243ce89d7cr244:FQ.R:=.le (.v 8) (.k 31)
private noncomputable def lp243ce89d7cr245:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 17))
private noncomputable def lp243ce89d7cr246:FQ.R:=.le (.add (.k 104) (.k 1)) (.v 4)
private noncomputable def lp243ce89d7cr247:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 18))
private noncomputable def lp243ce89d7cr248:FQ.R:=.le (.v 8) (.k 38)
private noncomputable def lp243ce89d7cr249:FQ.R:=.le (.mul (2) (.add (.k 18) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp243ce89d7cr250:FQ.R:=.le (.add (.k 111) (.k 1)) (.v 3)
private noncomputable def lp243ce89d7cr251:FQ.R:=.le (.add (.k 110) (.k 1)) (.v 3)
private noncomputable def lp243ce89d7cr252:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 8)
private noncomputable def lp243ce89d7cr253:FQ.R:=.le (.v 12) (.k 141)
private noncomputable def lp243ce89d7cr254:FQ.R:=.le (.v 7) (.k 188)
private noncomputable def lp243ce89d7cr255:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 12)
private noncomputable def lp243ce89d7cr256:FQ.R:=.eq (.v 13) (.mul (2) (.k 128))
private noncomputable def lp243ce89d7cr257:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def lp243ce89d7cr258:FQ.R:=.eq (.v 13) (.mul (3) (.k 128))
private noncomputable def lp243ce89d7cr259:FQ.R:=.le (.mul (2) (.v 13)) (.mul (3) (.v 11))
private noncomputable def lp243ce89d7cr260:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
@[reducible] private noncomputable def lp243ce89d7cc0:List FQ.C:=[⟨[lp243ce89d7cr0,lp243ce89d7cr1],[1,1]⟩,⟨[lp243ce89d7cr1,lp243ce89d7cr0],[1,1]⟩,⟨[lp243ce89d7cr0,lp243ce89d7cr2],[1,1]⟩]
private theorem lp243ce89d7ck0:FQ.allOk 1 lp243ce89d7cc0=true:=by decide +kernel
@[reducible] private noncomputable def lp243ce89d7cc1:List FQ.C:=[⟨[lp243ce89d7cr0,lp243ce89d7cr3,lp243ce89d7cr4],[1,2,1]⟩,⟨[lp243ce89d7cr5,lp243ce89d7cr0,lp243ce89d7cr6],[1,1,1]⟩,⟨[lp243ce89d7cr5,lp243ce89d7cr7,lp243ce89d7cr8],[1,1,1]⟩]
private theorem lp243ce89d7ck1:FQ.allOk 2 lp243ce89d7cc1=true:=by decide +kernel
@[reducible] private noncomputable def lp243ce89d7cc2:List FQ.C:=[⟨[lp243ce89d7cr9,lp243ce89d7cr10,lp243ce89d7cr3,lp243ce89d7cr11],[3,1,1,2]⟩,⟨[lp243ce89d7cr12,lp243ce89d7cr13,lp243ce89d7cr14,lp243ce89d7cr3],[2,1,1,3]⟩]
private theorem lp243ce89d7ck2:FQ.allOk 3 lp243ce89d7cc2=true:=by decide +kernel
@[reducible] private noncomputable def lp243ce89d7cc3:List FQ.C:=[⟨[lp243ce89d7cr12,lp243ce89d7cr13,lp243ce89d7cr14,lp243ce89d7cr15,lp243ce89d7cr16],[2,1,1,3,3]⟩,⟨[lp243ce89d7cr9,lp243ce89d7cr17,lp243ce89d7cr18,lp243ce89d7cr19,lp243ce89d7cr20],[3,2,1,1,2]⟩,⟨[lp243ce89d7cr12,lp243ce89d7cr13,lp243ce89d7cr14,lp243ce89d7cr21,lp243ce89d7cr22],[2,1,1,3,3]⟩]
private theorem lp243ce89d7ck3:FQ.allOk 4 lp243ce89d7cc3=true:=by decide +kernel
@[reducible] private noncomputable def lp243ce89d7cc4:List FQ.C:=[⟨[lp243ce89d7cr12,lp243ce89d7cr23,lp243ce89d7cr24,lp243ce89d7cr25,lp243ce89d7cr26,lp243ce89d7cr27],[4,1,3,2,2,1]⟩,⟨[lp243ce89d7cr28,lp243ce89d7cr29,lp243ce89d7cr30,lp243ce89d7cr31,lp243ce89d7cr32,lp243ce89d7cr33],[2,4,1,2,2,4]⟩]
private theorem lp243ce89d7ck4:FQ.allOk 5 lp243ce89d7cc4=true:=by decide +kernel
@[reducible] private noncomputable def lp243ce89d7cc5:List FQ.C:=[⟨[lp243ce89d7cr9,lp243ce89d7cr34,lp243ce89d7cr35,lp243ce89d7cr36,lp243ce89d7cr37,lp243ce89d7cr38,lp243ce89d7cr39],[4,4,-2,2,4,2,1]⟩,⟨[lp243ce89d7cr9,lp243ce89d7cr34,lp243ce89d7cr35,lp243ce89d7cr40,lp243ce89d7cr41,lp243ce89d7cr42,lp243ce89d7cr43],[7,6,-5,1,9,5,5]⟩]
private theorem lp243ce89d7ck5:FQ.allOk 6 lp243ce89d7cc5=true:=by decide +kernel
@[reducible] private noncomputable def lp243ce89d7cc6:List FQ.C:=[⟨[lp243ce89d7cr9,lp243ce89d7cr44,lp243ce89d7cr45,lp243ce89d7cr46,lp243ce89d7cr47,lp243ce89d7cr48,lp243ce89d7cr49,lp243ce89d7cr50],[80,24,34,7,-3,3,51,12]⟩,⟨[lp243ce89d7cr12,lp243ce89d7cr51,lp243ce89d7cr45,lp243ce89d7cr52,lp243ce89d7cr53,lp243ce89d7cr54,lp243ce89d7cr55,lp243ce89d7cr56],[6,4,2,2,2,3,3,3]⟩,⟨[lp243ce89d7cr12,lp243ce89d7cr51,lp243ce89d7cr57,lp243ce89d7cr58,lp243ce89d7cr59,lp243ce89d7cr60,lp243ce89d7cr61,lp243ce89d7cr62],[10,4,6,2,2,8,10,5]⟩,⟨[lp243ce89d7cr12,lp243ce89d7cr51,lp243ce89d7cr57,lp243ce89d7cr58,lp243ce89d7cr60,lp243ce89d7cr63,lp243ce89d7cr61,lp243ce89d7cr62],[10,4,6,2,8,2,10,5]⟩,⟨[lp243ce89d7cr12,lp243ce89d7cr51,lp243ce89d7cr57,lp243ce89d7cr58,lp243ce89d7cr60,lp243ce89d7cr63,lp243ce89d7cr64,lp243ce89d7cr62],[10,4,6,2,8,2,10,5]⟩,⟨[lp243ce89d7cr12,lp243ce89d7cr23,lp243ce89d7cr65,lp243ce89d7cr66,lp243ce89d7cr25,lp243ce89d7cr26,lp243ce89d7cr67,lp243ce89d7cr68],[28,11,4,33,22,26,1,15]⟩,⟨[lp243ce89d7cr69,lp243ce89d7cr29,lp243ce89d7cr70,lp243ce89d7cr71,lp243ce89d7cr72,lp243ce89d7cr73,lp243ce89d7cr74,lp243ce89d7cr75],[2,8,5,2,2,10,2,6]⟩]
private theorem lp243ce89d7ck6:FQ.allOk 7 lp243ce89d7cc6=true:=by decide +kernel
@[reducible] private noncomputable def lp243ce89d7cc7:List FQ.C:=[⟨[lp243ce89d7cr12,lp243ce89d7cr51,lp243ce89d7cr76,lp243ce89d7cr77,lp243ce89d7cr78,lp243ce89d7cr79,lp243ce89d7cr80,lp243ce89d7cr81,lp243ce89d7cr82],[14,6,2,2,2,5,-1,1,2]⟩,⟨[lp243ce89d7cr9,lp243ce89d7cr83,lp243ce89d7cr84,lp243ce89d7cr85,lp243ce89d7cr86,lp243ce89d7cr87,lp243ce89d7cr88,lp243ce89d7cr89,lp243ce89d7cr90],[11,10,12,-10,2,5,5,10,18]⟩,⟨[lp243ce89d7cr9,lp243ce89d7cr23,lp243ce89d7cr91,lp243ce89d7cr25,lp243ce89d7cr92,lp243ce89d7cr93,lp243ce89d7cr88,lp243ce89d7cr94,lp243ce89d7cr95],[22,-2,4,12,9,10,10,2,18]⟩,⟨[lp243ce89d7cr9,lp243ce89d7cr83,lp243ce89d7cr84,lp243ce89d7cr85,lp243ce89d7cr86,lp243ce89d7cr87,lp243ce89d7cr88,lp243ce89d7cr96,lp243ce89d7cr97],[11,10,12,-10,2,5,5,10,18]⟩,⟨[lp243ce89d7cr9,lp243ce89d7cr83,lp243ce89d7cr84,lp243ce89d7cr85,lp243ce89d7cr86,lp243ce89d7cr87,lp243ce89d7cr88,lp243ce89d7cr98,lp243ce89d7cr99],[29,10,12,-10,2,5,5,10,18]⟩,⟨[lp243ce89d7cr9,lp243ce89d7cr83,lp243ce89d7cr84,lp243ce89d7cr85,lp243ce89d7cr86,lp243ce89d7cr87,lp243ce89d7cr88,lp243ce89d7cr100,lp243ce89d7cr101],[29,10,12,-10,2,5,5,10,18]⟩,⟨[lp243ce89d7cr12,lp243ce89d7cr23,lp243ce89d7cr25,lp243ce89d7cr102,lp243ce89d7cr103,lp243ce89d7cr88,lp243ce89d7cr104,lp243ce89d7cr105,lp243ce89d7cr106],[8,6,12,3,4,4,12,6,6]⟩,⟨[lp243ce89d7cr107,lp243ce89d7cr108,lp243ce89d7cr109,lp243ce89d7cr110,lp243ce89d7cr111,lp243ce89d7cr112,lp243ce89d7cr113,lp243ce89d7cr114,lp243ce89d7cr14],[4,4,9,44,16,4,22,1,169]⟩]
private theorem lp243ce89d7ck7:FQ.allOk 8 lp243ce89d7cc7=true:=by decide +kernel
@[reducible] private noncomputable def lp243ce89d7cc8:List FQ.C:=[⟨[lp243ce89d7cr9,lp243ce89d7cr44,lp243ce89d7cr115,lp243ce89d7cr116,lp243ce89d7cr117,lp243ce89d7cr118,lp243ce89d7cr119,lp243ce89d7cr120,lp243ce89d7cr121,lp243ce89d7cr122],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[lp243ce89d7cr9,lp243ce89d7cr44,lp243ce89d7cr115,lp243ce89d7cr116,lp243ce89d7cr123,lp243ce89d7cr124,lp243ce89d7cr125,lp243ce89d7cr126,lp243ce89d7cr127,lp243ce89d7cr128],[5,7,3,1,1,6,-3,3,5,1]⟩,⟨[lp243ce89d7cr12,lp243ce89d7cr129,lp243ce89d7cr130,lp243ce89d7cr60,lp243ce89d7cr62,lp243ce89d7cr131,lp243ce89d7cr132,lp243ce89d7cr133,lp243ce89d7cr134,lp243ce89d7cr135],[8,6,6,12,3,4,4,6,6,12]⟩,⟨[lp243ce89d7cr28,lp243ce89d7cr136,lp243ce89d7cr29,lp243ce89d7cr137,lp243ce89d7cr138,lp243ce89d7cr139,lp243ce89d7cr88,lp243ce89d7cr133,lp243ce89d7cr140,lp243ce89d7cr43],[-30,120,420,3,255,40,100,390,6,526]⟩,⟨[lp243ce89d7cr9,lp243ce89d7cr83,lp243ce89d7cr130,lp243ce89d7cr141,lp243ce89d7cr60,lp243ce89d7cr142,lp243ce89d7cr143,lp243ce89d7cr132,lp243ce89d7cr96,lp243ce89d7cr144],[22,2,-2,4,12,9,10,10,2,18]⟩,⟨[lp243ce89d7cr9,lp243ce89d7cr83,lp243ce89d7cr130,lp243ce89d7cr141,lp243ce89d7cr60,lp243ce89d7cr142,lp243ce89d7cr143,lp243ce89d7cr132,lp243ce89d7cr100,lp243ce89d7cr145],[22,2,-2,4,12,9,10,10,2,18]⟩]
private theorem lp243ce89d7ck8:FQ.allOk 9 lp243ce89d7cc8=true:=by decide +kernel
@[reducible] private noncomputable def lp243ce89d7cc9:List FQ.C:=[⟨[lp243ce89d7cr146,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr76,lp243ce89d7cr149,lp243ce89d7cr150,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr153,lp243ce89d7cr154,lp243ce89d7cr155,lp243ce89d7cr156,lp243ce89d7cr157,lp243ce89d7cr158],[1,3876747379,25937086309,20099301239,9164370312,15417813344,4582186656,586261469,732008685,732008685,5937086309,4906916644,7089658395,5625640825]⟩,⟨[lp243ce89d7cr146,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr76,lp243ce89d7cr149,lp243ce89d7cr117,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr159,lp243ce89d7cr160,lp243ce89d7cr156,lp243ce89d7cr161,lp243ce89d7cr162],[1,3876747379,20000000000,100000000000,39999997000,21354899653,20000000000,586261469,109118117,732008685,-10510896700,1464017570,46253440032]⟩,⟨[lp243ce89d7cr146,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr149,lp243ce89d7cr150,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr159,lp243ce89d7cr160,lp243ce89d7cr155,lp243ce89d7cr156,lp243ce89d7cr161,lp243ce89d7cr163],[4,15506989516,94064698959,17290188694,71354899653,8645100347,2345045876,28565870386,2928034740,14064698959,29311312853,5856070280,29050938831]⟩,⟨[lp243ce89d7cr146,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr76,lp243ce89d7cr149,lp243ce89d7cr117,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr160,lp243ce89d7cr156,lp243ce89d7cr162],[2,7753494758,40000000000,200000000000,79999994000,42709799306,40000000000,1172522938,109118117,2818917023,1464017370,-21021793400,92506880064]⟩,⟨[lp243ce89d7cr146,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr117,lp243ce89d7cr150,lp243ce89d7cr152,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr160,lp243ce89d7cr166,lp243ce89d7cr156,lp243ce89d7cr163,lp243ce89d7cr14],[2,7753494758,40000006000,2709799306,40000000000,1172522938,109118117,2818917023,1464017370,6000,18978200600,27493113936,39999982000]⟩,⟨[lp243ce89d7cr146,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr12,lp243ce89d7cr150,lp243ce89d7cr152,lp243ce89d7cr164,lp243ce89d7cr160,lp243ce89d7cr156,lp243ce89d7cr167,lp243ce89d7cr168,lp243ce89d7cr169,lp243ce89d7cr43,lp243ce89d7cr170],[1,3876747379,20000000000,3000,20000000000,586261469,1464017570,732008685,-18004016636,13746559968,19999997000,13746559968,2818917023,28848019589]⟩,⟨[lp243ce89d7cr146,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr76,lp243ce89d7cr149,lp243ce89d7cr150,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr154,lp243ce89d7cr156,lp243ce89d7cr171,lp243ce89d7cr172],[2,7753494758,40000000000,12058205132,17352729044,31323632478,8676367522,1172522938,109118117,2818917023,1464017370,36002207474,27164385766,14314201568]⟩,⟨[lp243ce89d7cr146,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr76,lp243ce89d7cr149,lp243ce89d7cr150,lp243ce89d7cr173,lp243ce89d7cr174,lp243ce89d7cr165,lp243ce89d7cr154,lp243ce89d7cr175,lp243ce89d7cr166,lp243ce89d7cr176,lp243ce89d7cr177],[54,209344358466,2135949253173,3223663892804,2245203098600,1080000000000,26718937071,92891266782,39543490740,39528468990,1646394085,1029230316102,66247406061,254754960020]⟩,⟨[lp243ce89d7cr146,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr76,lp243ce89d7cr149,lp243ce89d7cr150,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr164,lp243ce89d7cr178,lp243ce89d7cr160,lp243ce89d7cr179,lp243ce89d7cr180],[6,23260484274,120000000000,58029901286,90608739726,98144714110,21855285890,3517568814,8784105420,16913502138,4392052110,29984683808,32532008859]⟩]
private theorem lp243ce89d7ck9:FQ.allOk 13 lp243ce89d7cc9=true:=by decide +kernel
@[reducible] private noncomputable def lp243ce89d7cc10:List FQ.C:=[⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr117,lp243ce89d7cr150,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr164,lp243ce89d7cr178,lp243ce89d7cr182,lp243ce89d7cr160,lp243ce89d7cr183,lp243ce89d7cr184,lp243ce89d7cr185],[8,31013979032,215781703796,16593355804,146054580291,13945419709,4690091752,11712140560,6168813926,8191261129,5856069480,1600,104218297164,61967406691]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr186,lp243ce89d7cr76,lp243ce89d7cr187,lp243ce89d7cr150,lp243ce89d7cr173,lp243ce89d7cr159,lp243ce89d7cr160,lp243ce89d7cr188,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr190,lp243ce89d7cr191,lp243ce89d7cr192,lp243ce89d7cr193],[2,46004029179,302634863528,223810499,40000000000,440514153,1682253804,1464017370,7753494758,51342580356,3876747579,72823069293,78762007141,20659688980,732008785]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr76,lp243ce89d7cr149,lp243ce89d7cr187,lp243ce89d7cr150,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr160,lp243ce89d7cr188,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr190,lp243ce89d7cr191,lp243ce89d7cr192,lp243ce89d7cr194],[2,219957137283,51743801988,1985867111,40000000000,109118117,2818917023,1464017370,7753494758,19946004827,3876747579,47066831117,60053995413,15982686048,586261469]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr76,lp243ce89d7cr187,lp243ce89d7cr44,lp243ce89d7cr152,lp243ce89d7cr159,lp243ce89d7cr160,lp243ce89d7cr183,lp243ce89d7cr184,lp243ce89d7cr195,lp243ce89d7cr189,lp243ce89d7cr161,lp243ce89d7cr196,lp243ce89d7cr197],[1,3876747379,120000008320,26253442112,20000002080,586261469,109118117,732008685,92506886504,60000001160,20000001040,-46253443152,1464017570,17871272706,71151985611]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr76,lp243ce89d7cr149,lp243ce89d7cr150,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr159,lp243ce89d7cr154,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr161,lp243ce89d7cr196,lp243ce89d7cr199,lp243ce89d7cr200],[1,3876747379,6029102566,8676364522,15661816239,4338183761,586261469,109118117,732008685,732008685,1464017170,1464017570,2209455427,47157100904,40000000120]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr12,lp243ce89d7cr150,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr159,lp243ce89d7cr154,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr161,lp243ce89d7cr201,lp243ce89d7cr202],[1,3876747379,40090928094,7227629996,17871271666,2128728334,586261469,109118117,732008685,11485083664,732008685,1464017170,1464017570,11576011638,6628366281]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr76,lp243ce89d7cr150,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr159,lp243ce89d7cr154,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr161,lp243ce89d7cr196,lp243ce89d7cr203],[1,3876747379,24166534814,27500404918,12083265847,7916734153,586261469,109118117,732008685,15833465306,732008685,1464017170,1464017570,5788005819,10735651176]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr76,lp243ce89d7cr150,lp243ce89d7cr173,lp243ce89d7cr159,lp243ce89d7cr154,lp243ce89d7cr184,lp243ce89d7cr204,lp243ce89d7cr189,lp243ce89d7cr205,lp243ce89d7cr198,lp243ce89d7cr192,lp243ce89d7cr193],[6,23260484274,177035941027,28964275461,120000000000,1321542459,5046761412,4392052110,148964257461,58318830874,191650218966,7689846330,180784498556,61979066940,2196026355]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr76,lp243ce89d7cr150,lp243ce89d7cr173,lp243ce89d7cr154,lp243ce89d7cr184,lp243ce89d7cr204,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr206,lp243ce89d7cr207,lp243ce89d7cr208,lp243ce89d7cr193,lp243ce89d7cr192],[16,62027958064,244020880483,320000000000,3524113224,11712138960,564020832483,245288247993,613598534976,246044074780,13458030432,166782812587,354071882054,5856070280,165277511840]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr76,lp243ce89d7cr44,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr174,lp243ce89d7cr154,lp243ce89d7cr183,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr157,lp243ce89d7cr207,lp243ce89d7cr196,lp243ce89d7cr209],[4,15506989516,400000029120,4160,80000004160,2345045876,11275668092,2928034740,85419603572,160000000480,-42709801386,5856070280,45637836126,333105213,142303971222]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr12,lp243ce89d7cr150,lp243ce89d7cr152,lp243ce89d7cr210,lp243ce89d7cr154,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr211,lp243ce89d7cr206,lp243ce89d7cr207,lp243ce89d7cr196,lp243ce89d7cr212],[36,139562905644,1454640180020,108000,720000000000,18177377744,719999892000,26352312660,4892157646,9784308092,2928035140,647799230572,36100330714,197638131977,665666109602]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr12,lp243ce89d7cr150,lp243ce89d7cr210,lp243ce89d7cr154,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr206,lp243ce89d7cr213,lp243ce89d7cr214,lp243ce89d7cr193,lp243ce89d7cr158,lp243ce89d7cr196],[4,15506989516,171725229860,112562214048,80000000000,79999988000,9015430074,20740659454,41481318108,85126552220,6087395334,174948332978,2345045876,3524113224,32058335633]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr12,lp243ce89d7cr150,lp243ce89d7cr173,lp243ce89d7cr210,lp243ce89d7cr154,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr206,lp243ce89d7cr213,lp243ce89d7cr214,lp243ce89d7cr193,lp243ce89d7cr196],[4,15506989516,168201116636,42960977874,80000000000,881028306,79999988000,5491316850,13692433006,27384865212,83364495608,2563282110,139707200738,1464017570,28534222409]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr76,lp243ce89d7cr150,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr174,lp243ce89d7cr215,lp243ce89d7cr183,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr157,lp243ce89d7cr216,lp243ce89d7cr196,lp243ce89d7cr217],[7,27137231653,273088136254,71151977291,68848022709,4103830283,19732419161,110318148351,220636298102,137696024418,-110318148351,10248122990,115442209146,53946924371,142303976422]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr76,lp243ce89d7cr150,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr174,lp243ce89d7cr154,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr211,lp243ce89d7cr196,lp243ce89d7cr104],[27,104672179233,987739267364,404348668332,382608555278,157391444722,13633033308,54150496071,19764234495,314782808444,30744366270,61488727140,2196026355,55995252604,211541940793]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr12,lp243ce89d7cr150,lp243ce89d7cr151,lp243ce89d7cr173,lp243ce89d7cr210,lp243ce89d7cr154,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr206,lp243ce89d7cr218,lp243ce89d7cr193,lp243ce89d7cr196],[2,7753494758,84100558318,16353924717,37436717890,2563282110,440514153,29746865560,1464017370,5564575448,11129150496,31429119364,63445395094,732008785,13626290677]⟩]
private theorem lp243ce89d7ck10:FQ.allOk 14 lp243ce89d7cc10=true:=by decide +kernel
@[reducible] private noncomputable def lp243ce89d7cc11:List FQ.C:=[⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr76,lp243ce89d7cr150,lp243ce89d7cr173,lp243ce89d7cr154,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr205,lp243ce89d7cr198,lp243ce89d7cr206,lp243ce89d7cr219,lp243ce89d7cr193,lp243ce89d7cr192],[10,38767473790,372818342877,48273792435,200000000000,2202570765,7320086850,248273762435,27822877240,71135241424,340186718176,8411269020,58318830874,3660043925,103298444900]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr76,lp243ce89d7cr187,lp243ce89d7cr44,lp243ce89d7cr152,lp243ce89d7cr159,lp243ce89d7cr165,lp243ce89d7cr160,lp243ce89d7cr183,lp243ce89d7cr184,lp243ce89d7cr195,lp243ce89d7cr189,lp243ce89d7cr196,lp243ce89d7cr197],[1,3876747379,120000008320,26253442112,20000002080,586261469,109118117,1464017570,732008685,92506886504,60000001160,20000001040,-46253443152,17871272706,71151985611]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr149,lp243ce89d7cr150,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr159,lp243ce89d7cr165,lp243ce89d7cr160,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr220,lp243ce89d7cr196,lp243ce89d7cr199,lp243ce89d7cr200],[3,11630242137,19999991000,50000000000,10000000000,1758784407,327354351,4392052710,2196026055,11239679904,22479359208,11239679904,3613814998,156544059127,120000000360]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr12,lp243ce89d7cr150,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr159,lp243ce89d7cr165,lp243ce89d7cr160,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr220,lp243ce89d7cr201],[1,3876747379,46719294375,7227629996,17871271666,2128728334,586261469,109118117,1464017570,732008685,11485083664,7360374966,14720749732,7360374966,18204377919]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr12,lp243ce89d7cr150,lp243ce89d7cr164,lp243ce89d7cr173,lp243ce89d7cr165,lp243ce89d7cr153,lp243ce89d7cr160,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr214,lp243ce89d7cr196],[4,15506989516,82709811786,6938824414,80000000000,765366379,2345045876,5090703901,364753430,2928034740,79635234570,1980292446,3960584092,81146497938,22678152129]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr12,lp243ce89d7cr150,lp243ce89d7cr173,lp243ce89d7cr159,lp243ce89d7cr160,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr66,lp243ce89d7cr198,lp243ce89d7cr220,lp243ce89d7cr192,lp243ce89d7cr193],[2,7753494758,183807765056,61480482937,40000000000,440514153,1682253804,1464017370,39999994000,76699816872,139707200738,153399633344,72599258794,20659688980,732008785]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr76,lp243ce89d7cr150,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr160,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr66,lp243ce89d7cr198,lp243ce89d7cr220,lp243ce89d7cr192,lp243ce89d7cr194,lp243ce89d7cr221],[2,7753494758,2851616953778,40000000000,109118117,2818917023,1464017370,2891616947778,2781414028296,2811616947538,5562828056192,2092933801206,1381217910848,68848022709,136523522480]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr12,lp243ce89d7cr150,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr160,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr66,lp243ce89d7cr198,lp243ce89d7cr192,lp243ce89d7cr222,lp243ce89d7cr223],[2,7753494758,42709805546,40000000000,40000000000,109118117,2818917023,1464017370,39999994000,13746559968,16456359274,27493119536,4257456668,13746559968,1172522938]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr12,lp243ce89d7cr150,lp243ce89d7cr152,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr183,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr224,lp243ce89d7cr225,lp243ce89d7cr202,lp243ce89d7cr226],[2,7753494758,40000006240,40000000000,40000000000,1172522938,109118117,2818917023,60405838884,39999994000,-30202919242,30202919242,1464017370,57696039178,4257456668]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr76,lp243ce89d7cr44,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr183,lp243ce89d7cr184,lp243ce89d7cr225,lp243ce89d7cr196,lp243ce89d7cr203,lp243ce89d7cr209],[2,7753494758,200000014560,2080,40000002080,1172522938,109118117,2818917023,400,80000000240,1464017370,10844002953,42709801386,49797084918]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr12,lp243ce89d7cr150,lp243ce89d7cr152,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr154,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr196,lp243ce89d7cr203,lp243ce89d7cr212],[2,7753494758,40000006240,40000000000,40000000000,1172522938,109118117,2818917023,1464017370,39999994000,1464017370,2928034340,11576011638,5637834046,31666936612]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr12,lp243ce89d7cr150,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr224,lp243ce89d7cr227,lp243ce89d7cr225,lp243ce89d7cr192,lp243ce89d7cr222],[2,7753494758,12951173594,15377018302,40000000000,109118117,2818917023,39999994000,23894746050,47789491700,9016701286,586261469,1464017370,15982686048,27048832646]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr12,lp243ce89d7cr150,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr215,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr228,lp243ce89d7cr227,lp243ce89d7cr225,lp243ce89d7cr192,lp243ce89d7cr229],[4,15506989516,50180796995,80000000000,218236234,5637834046,18033402572,86475574797,47789492100,95578983400,54097665292,1172522938,20961437312,31965372096,60573252089]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr76,lp243ce89d7cr150,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr224,lp243ce89d7cr228,lp243ce89d7cr225,lp243ce89d7cr192,lp243ce89d7cr230],[6,23260484274,306833826186,478713944028,120000000000,327354351,8456751069,423765593050,118585155670,237170310140,73951021378,174948332978,4392052110,83123746284,3517568814]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr186,lp243ce89d7cr76,lp243ce89d7cr44,lp243ce89d7cr151,lp243ce89d7cr164,lp243ce89d7cr173,lp243ce89d7cr165,lp243ce89d7cr154,lp243ce89d7cr183,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr231,lp243ce89d7cr196],[2,7753494758,51712975572,128519571464,5512431224,45512431224,109118117,1172522938,2818917023,1464017370,92337358572,35275059962,-46168679086,48805219394,36564882804]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr12,lp243ce89d7cr150,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr184,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr224,lp243ce89d7cr232,lp243ce89d7cr225,lp243ce89d7cr192,lp243ce89d7cr222,lp243ce89d7cr228],[4,15506989516,50180796995,80000000000,218236234,5637834046,86475574797,47789492100,95578983400,18033402572,1172522938,2928034740,31965372096,60573252089,16974871963]⟩]
private theorem lp243ce89d7ck11:FQ.allOk 14 lp243ce89d7cc11=true:=by decide +kernel
@[reducible] private noncomputable def lp243ce89d7cc12:List FQ.C:=[⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr12,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr154,lp243ce89d7cr189,lp243ce89d7cr205,lp243ce89d7cr198,lp243ce89d7cr232,lp243ce89d7cr192,lp243ce89d7cr229,lp243ce89d7cr14,lp243ce89d7cr3,lp243ce89d7cr233],[6,23260484274,33642660292,327354351,8456751069,4392052110,-13195791960,53437874142,187359911448,1758784407,80941635405,92174790908,247350461048,120000000000,65987154522]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr12,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr154,lp243ce89d7cr189,lp243ce89d7cr205,lp243ce89d7cr198,lp243ce89d7cr232,lp243ce89d7cr229,lp243ce89d7cr14,lp243ce89d7cr3,lp243ce89d7cr234,lp243ce89d7cr235],[6,23260484274,130772622778,327354351,8456751069,4392052110,-13195791960,21061219980,57853294800,1758784407,59798136746,214973806886,120000000000,32376654162,95896116288]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr154,lp243ce89d7cr183,lp243ce89d7cr189,lp243ce89d7cr205,lp243ce89d7cr232,lp243ce89d7cr229,lp243ce89d7cr14,lp243ce89d7cr3,lp243ce89d7cr236,lp243ce89d7cr237,lp243ce89d7cr235],[58,224851347982,3164425393,81748593667,42456503730,225387220268,-781422436170,334364415918,17001582601,272912535396,1772944013416,1160000000000,1489927928568,653863113890,926995790784]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr12,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr154,lp243ce89d7cr189,lp243ce89d7cr205,lp243ce89d7cr198,lp243ce89d7cr232,lp243ce89d7cr14,lp243ce89d7cr3,lp243ce89d7cr238,lp243ce89d7cr239,lp243ce89d7cr240],[6,23260484274,29163379376,327354351,8456751069,22379082200,4791238130,17463813962,79437730908,1758784407,155175670140,120000000000,17987030090,95896116288,204576252364]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr12,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr189,lp243ce89d7cr205,lp243ce89d7cr198,lp243ce89d7cr232,lp243ce89d7cr14,lp243ce89d7cr3,lp243ce89d7cr241,lp243ce89d7cr242,lp243ce89d7cr239,lp243ce89d7cr243],[2,7753494758,2261432392,109118117,2818917023,-5862614690,7313210134,17527610756,586261469,51725223380,40000000000,71175961748,1464017370,31965372096,57748512428]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr12,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr154,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr232,lp243ce89d7cr192,lp243ce89d7cr14,lp243ce89d7cr200,lp243ce89d7cr3,lp243ce89d7cr244,lp243ce89d7cr199],[2,7753494758,38827483062,109118117,2818917023,1464017370,62668808076,125337615752,586261469,15982686048,51725223380,56549541480,40000000000,67067405396,172871727558]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr150,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr154,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr232,lp243ce89d7cr192,lp243ce89d7cr229,lp243ce89d7cr14,lp243ce89d7cr245,lp243ce89d7cr246,lp243ce89d7cr240],[2,7753494758,40000000000,109118117,2818917023,68531422766,62668808076,125337615752,586261469,15982686048,586258469,52311481849,67067405396,116322186078,54790766073]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr12,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr154,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr232,lp243ce89d7cr192,lp243ce89d7cr229,lp243ce89d7cr14,lp243ce89d7cr3,lp243ce89d7cr104,lp243ce89d7cr247],[2,7753494758,154075301434,109118117,2818917023,68531422766,62668808076,125337615752,586261469,15982686048,57623909186,109349132566,40000000000,116322186078,67067405396]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr12,lp243ce89d7cr164,lp243ce89d7cr173,lp243ce89d7cr165,lp243ce89d7cr189,lp243ce89d7cr198,lp243ce89d7cr14,lp243ce89d7cr3,lp243ce89d7cr104,lp243ce89d7cr248,lp243ce89d7cr249,lp243ce89d7cr250,lp243ce89d7cr240],[2,7753494758,3651794922,109118117,1172522938,2818917023,23668298352,47336596304,39999994000,40000000000,45356304258,22495775414,1464017370,17895096840,126528827436]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr164,lp243ce89d7cr173,lp243ce89d7cr165,lp243ce89d7cr154,lp243ce89d7cr183,lp243ce89d7cr14,lp243ce89d7cr3,lp243ce89d7cr251,lp243ce89d7cr104,lp243ce89d7cr252,lp243ce89d7cr253,lp243ce89d7cr240,lp243ce89d7cr254],[62,240358337498,3382661627,40000006000,87386427713,45384538470,12400,1239999814000,1240000000000,583962361416,672328183086,85384544470,3651794922,3192328196526,748324428600]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr12,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr154,lp243ce89d7cr205,lp243ce89d7cr198,lp243ce89d7cr192,lp243ce89d7cr14,lp243ce89d7cr3,lp243ce89d7cr104,lp243ce89d7cr252,lp243ce89d7cr255,lp243ce89d7cr240],[10,38767473790,62534430320,545590585,14094585115,7320086850,27493119936,109972477744,21287283340,199999970000,200000000000,41042116466,7320086850,5862614690,496028357538]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr147,lp243ce89d7cr148,lp243ce89d7cr76,lp243ce89d7cr150,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr154,lp243ce89d7cr184,lp243ce89d7cr204,lp243ce89d7cr189,lp243ce89d7cr205,lp243ce89d7cr198,lp243ce89d7cr192,lp243ce89d7cr230],[6,23260484274,131885493208,225422537562,120000000000,327354351,8456751069,4392052110,345422519562,60080887486,202222558638,18262186002,237170310140,83123746284,3517568814]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr148,lp243ce89d7cr76,lp243ce89d7cr150,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr164,lp243ce89d7cr153,lp243ce89d7cr160,lp243ce89d7cr184,lp243ce89d7cr204,lp243ce89d7cr189,lp243ce89d7cr190,lp243ce89d7cr256,lp243ce89d7cr257],[3,89023261437,25288268616,53613814998,6386185002,1758784407,4392052710,2818917023,2196026055,37672402925,6695664002,17268074983,4813049915,-3876748779,-11630242137]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr148,lp243ce89d7cr76,lp243ce89d7cr150,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr164,lp243ce89d7cr153,lp243ce89d7cr160,lp243ce89d7cr184,lp243ce89d7cr204,lp243ce89d7cr189,lp243ce89d7cr190,lp243ce89d7cr258,lp243ce89d7cr259],[3,89023261437,25288268616,53613814998,6386185002,1758784407,4392052710,2818917023,2196026055,37672402925,6695664002,17268074983,4813049915,-1400,3876747379]⟩,⟨[lp243ce89d7cr181,lp243ce89d7cr148,lp243ce89d7cr76,lp243ce89d7cr150,lp243ce89d7cr151,lp243ce89d7cr152,lp243ce89d7cr164,lp243ce89d7cr165,lp243ce89d7cr160,lp243ce89d7cr188,lp243ce89d7cr184,lp243ce89d7cr204,lp243ce89d7cr189,lp243ce89d7cr190,lp243ce89d7cr260],[2,59348840958,28134513836,35742543332,4257456668,1172522938,109118117,2818917023,1464017370,5168995572,23235657268,2584497986,7753493958,6967255974,2584499186]⟩]
private theorem lp243ce89d7ck12:FQ.allOk 14 lp243ce89d7cc12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x300p0r1:EvenRules53 128 ⟨20000003000,3000,-19999997000,4257456668,10844002953,20000000000,-9489103300,732008685,3876747379,20000000120,586261469,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp243ce89d7ck9 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos av ay ezr d0x0 d1x0 d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp243ce89d7ck9 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.so h.pay.pos un yn d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp243ce89d7ck9 2 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pos un yn ezr d0x0 d2x0 d3x0
   ·rcases step53 k (-1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp243ce89d7ck9 3 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.so h.pay.pos h.pay.pole.1 ut yn d0x0 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp243ce89d7ck9 4 ζ h.q.hc h.q.he.1 h.q.hr h.bi h.pay.pos h.pay.pole.1 ut yn erz d0x0 d2x0 d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f13 lp243ce89d7ck9 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 yn d0x0 d1x1 d3x0 d3x1 d3x5 vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp243ce89d7ck9 6 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut ay d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp243ce89d7ck9 6 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut ay d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp243ce89d7ck9 6 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut ay d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp243ce89d7ck9 6 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut ay d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp243ce89d7ck9 6 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut ay d0x0 d1x1 d1x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp243ce89d7ck9 7 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.pay.floor um ut ay rb erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp243ce89d7ck9 8 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 uk yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck10 0 ζ h.q.hc h.q.he.1 h.q.hr h.bi h.so h.pay.pos h.pay.pole.1 uk ur yn hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (42) with d0x0|d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact False.elim (FQ.f9 lp243ce89d7ck8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d1x0)
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
     ·exact False.elim (FQ.f1 lp243ce89d7ck0 0 d2x0 d3x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck10 1 ζ h.q.he.2 h.q.hv.1 h.q.ha h.bi h.pay.floor un yn cm ie high.eq high.w2 d0x0 d1x0 d3x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck10 2 ζ h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.pay.pole.1 ut yn cm ie high.eq high.w2 d0x0 d1x0 d2x3
    ·exact False.elim (FQ.f7 lp243ce89d7ck6 0 h.q.he.2 h.q.ha hg lm high.eq high.w2 d0x0 d2x1)
    ·exact False.elim (FQ.f7 lp243ce89d7ck6 1 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d2x1)
    ·exact False.elim (FQ.f7 lp243ce89d7ck6 1 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d2x1)
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f2 lp243ce89d7ck1 0 d2x0 d3x0 d4x0)
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·rcases step53 r (102) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck10 3 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.pay.pos un yn hg ie la high.eq d4x0 d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (51) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck10 4 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos un ay high.eq d1x0 d4x0 d5x0 d6x0 d7x0
         ·rcases step53 w (154) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck10 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.pay.pos un ay ie high.eq d1x0 d4x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck10 6 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.so h.pay.pos un ay ie high.eq d1x0 d4x0 d5x0 d8x0
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact False.elim (FQ.f1 lp243ce89d7ck0 0 d2x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck10 7 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.floor un ay ie lm high.eq high.w5 d1x0 d5x0 d6x1
     ·rcases splitGap53 h.q.hp (by decide) (43) with d4x0|d4x0
      ·rcases step53 k (85) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact False.elim (FQ.f9 lp243ce89d7ck8 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d3x2 d4x0 d6x0)
        ·exact False.elim (FQ.f7 lp243ce89d7ck6 2 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d5x0 d6x0)
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact False.elim (FQ.f1 lp243ce89d7ck0 0 d2x0 d6x0)
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f6 lp243ce89d7ck5 0 h.q.he.2 hg high.eq d3x2 d4x0 d5x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck10 8 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor ay ie lm high.eq d1x0 d3x0 d3x2 d4x0 d6x1 d7x0
      ·rcases step53 k (86) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases step53 k (85) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·rcases step53 k (77) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck10 9 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos um ay hg ie high.eq d2x0 d3x2 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck10 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos uv ay high.eq d1x0 d2x1 d3x0 d3x2 d8x0 d9x0
          ·exact False.elim (FQ.f7 lp243ce89d7ck6 3 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d4x0 d7x0 d8x0)
         ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
          ·exact False.elim (FQ.f1 lp243ce89d7ck0 0 d2x0 d8x0)
          ·rcases splitGap53 h.modT (by decide) (0) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck10 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi uv ay high.eq d1x0 d3x0 d6x0 d7x0 d8x1 d9x0 d10x0
            ·exact False.elim (FQ.f7 lp243ce89d7ck6 4 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d4x0 d5x0 d10x0)
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck10 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor uv ay high.eq d1x0 d3x0 d6x0 d7x0 d8x1 d10x0
            ·exact False.elim (FQ.f7 lp243ce89d7ck6 4 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d4x0 d5x0 d10x0)
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (52) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck10 13 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos um ya hg ie high.eq d2x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck10 14 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.so h.pay.pos um ay ie high.eq d1x0 d2x1 d7x0 d8x0
         ·exact False.elim (FQ.f7 lp243ce89d7ck6 4 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d4x0 d5x0 d7x0)
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact False.elim (FQ.f1 lp243ce89d7ck0 0 d2x0 d6x0)
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck10 15 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.pay.floor uv ay high.eq d1x0 d3x0 d5x0 d6x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.floor ay ie high.eq high.w5 d1x0 d3x0 d4x0 d6x1 d7x0
    ·rcases step53 k (85) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases step53 r (102) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 1 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.pay.pos un ut yn hg ie la high.eq d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (51) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 2 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pos un ut yn high.eq d1x0 d2x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.pay.pos un ut yn ie high.eq d1x0 d2x0 d6x0
      ·exact False.elim (FQ.f7 lp243ce89d7ck6 2 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d3x0 d4x0)
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 h.pay.floor ut av yn ie high.eq d1x0 d3x0 d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact False.elim (FQ.f1 lp243ce89d7ck0 0 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un yn ie high.eq d0x0 d1x0 d2x0 d4x0 d6x1
       ·rcases step53 p (399) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 6 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut yn ie high.eq d0x0 d1x0 d2x0 d4x0 d5x3 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 7 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut yn ie high.eq d0x0 d1x0 d4x0 d5x1 d6x0
       ·exact False.elim (FQ.f7 lp243ce89d7ck6 5 h.q.hi high.eq high.w2 d0x0 d1x0 d2x0 d5x1 d5x2)
       ·exact False.elim (FQ.f5 lp243ce89d7ck4 0 h.q.he.1 high.eq d0x0 d1x0 d2x0 d5x1)
       ·exact False.elim (FQ.f5 lp243ce89d7ck4 0 h.q.he.1 high.eq d0x0 d1x0 d2x0 d5x1)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact False.elim (FQ.f2 lp243ce89d7ck1 1 ay d2x1 d3x0)
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases step53 w (154) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (1) with d6x0|d6x0
        ·exact False.elim (FQ.f8 lp243ce89d7ck7 0 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq d2x1 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 8 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 ut hg ie high.eq d2x1 d3x0 d5x0 d6x0
       ·rcases step53 k (77) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 9 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut hg ie d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 ut ay ie high.eq d1x0 d4x0 d5x0 d6x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact False.elim (FQ.f1 lp243ce89d7ck0 1 d2x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ie high.eq d1x0 d2x1 d2x3 d3x0 d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 12 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ya ie high.eq d1x0 d2x2 d2x3 d3x0 d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 13 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ut ie high.eq d1x0 d2x1 d2x2 d3x0 d4x0 d5x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 13 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ut ie high.eq d1x0 d2x1 d2x2 d3x0 d4x0 d5x3
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact False.elim (FQ.f2 lp243ce89d7ck1 1 ay d2x1 d3x0)
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 h.pay.floor ut ay hg ie high.eq d2x2 d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact False.elim (FQ.f1 lp243ce89d7ck0 1 d2x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck11 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ie high.eq d1x0 d2x1 d2x3 d3x0 d4x0 d5x1 d5x2
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (17) with d7x0|d7x0
         ·rcases step53 r (104) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (51) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 a (31) with d11x0|d11x0
             ·rcases step53 r (102) with d12x0|d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (14) with d13x0|d13x0
               ·rcases splitGap53 h.q.hp (by decide) (50) with d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (13) with d15x0|d15x0
                 ·rcases step53 k (109) with d16x0|d16x0
                  ·rcases splitGap53 h.q.hp (by decide) (48) with d17x0|d17x0
                   ·rcases step53 a (20) with d18x0|d18x0
                    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (9) with d19x0|d19x0
                     ·rcases splitGap53 h.q.hp (by decide) (47) with d20x0|d20x0
                      ·rcases step53 k (108) with d21x0|d21x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck12 0 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d2x3 d4x0 d5x1 d6x0 d10x0 d21x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck12 1 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d2x3 d5x1 d6x0 d10x0 d20x0 d21x0
                      ·exact False.elim (FQ.f9 lp243ce89d7ck8 2 h.q.hi ay high.eq d1x0 d4x0 d5x1 d6x0 d16x0 d19x0 d20x0)
                     ·rcases step53 r (96) with d20x0|d20x0
                      ·exact False.elim (FQ.f8 lp243ce89d7ck7 1 h.q.he.2 ya hg high.eq high.w5 d5x1 d6x0 d19x0 d20x0)
                      ·exact False.elim (FQ.f5 lp243ce89d7ck4 1 high.eq d1x0 d4x0 d16x0 d18x0 d20x0)
                    ·rcases step53 k (108) with d19x0|d19x0
                     ·exact False.elim (FQ.f8 lp243ce89d7ck7 2 h.q.he.2 high.eq high.w5 d1x0 d4x0 d5x1 d6x0 d18x0 d19x0)
                     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck12 2 ζ h.q.hc h.pay.pole.1 ut ay hg high.eq high.w5 d2x3 d5x1 d6x0 d10x0 d17x0 d18x0 d19x0
                   ·rcases step53 p (208) with d18x0|d18x0
                    ·rcases step53 i (0) with d19x0|d19x0
                     ·exact False.elim (FQ.f9 lp243ce89d7ck8 3 high.eq high.w5 d1x0 d2x3 d4x0 d5x1 d6x0 d16x0 d18x0 d19x0)
                     ·exact False.elim (FQ.f3 lp243ce89d7ck2 0 h.q.he.2 d5x1 d6x0 d19x0)
                    ·rcases step53 i (0) with d19x0|d19x0
                     ·exact False.elim (FQ.f7 lp243ce89d7ck6 6 high.w5 d1x0 d4x0 d5x1 d6x0 d16x0 d17x0 d19x0)
                     ·exact False.elim (FQ.f3 lp243ce89d7ck2 0 h.q.he.2 d5x1 d6x0 d19x0)
                  ·rcases step53 e (0) with d17x0|d17x0
                   ·exact False.elim (FQ.f3 lp243ce89d7ck2 1 h.q.hi d5x1 d6x0 d17x0)
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck12 3 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d2x3 d6x0 d10x0 d15x0 d16x0 d17x0
                 ·rcases step53 k (109) with d16x0|d16x0
                  ·exact False.elim (FQ.f9 lp243ce89d7ck8 4 h.q.he.2 ya high.eq high.w5 d1x0 d4x0 d5x1 d6x0 d15x0 d16x0)
                  ·rcases step53 r (100) with d17x0|d17x0
                   ·exact False.elim (FQ.f8 lp243ce89d7ck7 3 h.q.he.2 ya hg high.eq high.w5 d5x1 d6x0 d15x0 d17x0)
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck12 4 ζ h.q.hc h.q.hi h.pay.pole.1 ut high.eq high.w5 d1x0 d2x3 d6x0 d10x0 d14x0 d15x0 d16x0 d17x0
                ·exact False.elim (FQ.f4 lp243ce89d7ck3 0 h.q.hi d5x1 d6x0 d12x0 d14x0)
               ·rcases step53 p (181) with d14x0|d14x0
                ·rcases splitGap53 h.q.hp (by decide) (50) with d15x0|d15x0
                 ·exact False.elim (FQ.f8 lp243ce89d7ck7 4 h.q.he.2 ya hg high.eq high.w5 d5x1 d6x0 d13x0 d15x0)
                 ·exact False.elim (FQ.f4 lp243ce89d7ck3 0 h.q.hi d5x1 d6x0 d12x0 d15x0)
                ·rcases splitGap53 h.q.hp (by decide) (50) with d15x0|d15x0
                 ·exact False.elim (FQ.f8 lp243ce89d7ck7 4 h.q.he.2 ya hg high.eq high.w5 d5x1 d6x0 d13x0 d15x0)
                 ·exact False.elim (FQ.f4 lp243ce89d7ck3 0 h.q.hi d5x1 d6x0 d12x0 d15x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck12 5 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq d1x0 d2x3 d4x0 d6x0 d9x0 d10x0 d11x0 d12x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (15) with d12x0|d12x0
              ·exact False.elim (FQ.f2 lp243ce89d7ck1 2 ay d11x0 d12x0)
              ·rcases step53 i (0) with d13x0|d13x0
               ·exact False.elim (FQ.f6 lp243ce89d7ck5 1 h.q.he.2 hg high.eq high.w5 d9x0 d11x0 d13x0)
               ·exact False.elim (FQ.f3 lp243ce89d7ck2 0 h.q.he.2 d5x1 d6x0 d13x0)
            ·exact False.elim (FQ.f4 lp243ce89d7ck3 1 h.q.he.2 h.bi d5x1 d6x0 d10x0)
           ·exact False.elim (FQ.f4 lp243ce89d7ck3 2 h.q.hi d5x1 d6x0 d8x0 d9x0)
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact False.elim (FQ.f3 lp243ce89d7ck2 1 h.q.hi d5x1 d6x0 d9x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck12 6 ζ h.q.hc h.bi h.pay.pole.1 ut ay high.eq d1x0 d2x3 d4x0 d5x1 d6x0 d7x0 d8x0 d9x0
         ·rcases step53 b (0) with d8x0|d8x0
          ·rcases step53 k (110) with d9x0|d9x0
           ·exact False.elim (FQ.f9 lp243ce89d7ck8 5 h.q.he.2 ya high.eq high.w5 d1x0 d4x0 d5x1 d6x0 d7x0 d9x0)
           ·rcases splitGap53 h.q.hp (by decide) (52) with d10x0|d10x0
            ·exact False.elim (FQ.f8 lp243ce89d7ck7 5 h.q.he.2 ya hg high.eq high.w5 d5x1 d6x0 d7x0 d10x0)
            ·rcases step53 a (38) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (18) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck12 7 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq d1x0 d2x3 d4x0 d5x1 d6x0 d8x0 d10x0 d12x0
              ·rcases step53 k (111) with d13x0|d13x0
               ·exact False.elim (FQ.f8 lp243ce89d7ck7 6 h.q.hi high.eq d1x0 d4x0 d5x1 d6x0 d10x0 d11x0 d13x0)
               ·rcases step53 e (0) with d14x0|d14x0
                ·exact False.elim (FQ.f3 lp243ce89d7ck2 1 h.q.hi d5x1 d6x0 d14x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck12 8 ζ h.q.hc h.q.hi h.pay.pole.1 h.pay.floor ut high.eq d1x0 d6x0 d8x0 d10x0 d11x0 d12x0 d13x0 d14x0
             ·rcases step53 p (141) with d12x0|d12x0
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact False.elim (FQ.f3 lp243ce89d7ck2 1 h.q.hi d5x1 d6x0 d13x0)
               ·rcases step53 w (188) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck12 9 ζ h.q.hc h.pay.pole.1 h.pay.floor ut ay hg d6x0 d8x0 d9x0 d10x0 d11x0 d12x0 d13x0 d14x0
                ·rcases step53 i (0) with d15x0|d15x0
                 ·exact False.elim (FQ.f8 lp243ce89d7ck7 7 h.pay.floor high.eq high.w5 d1x0 d4x0 d12x0 d13x0 d14x0 d15x0)
                 ·exact False.elim (FQ.f3 lp243ce89d7ck2 0 h.q.he.2 d5x1 d6x0 d15x0)
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact False.elim (FQ.f3 lp243ce89d7ck2 1 h.q.hi d5x1 d6x0 d13x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck12 10 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.w5 d1x0 d4x0 d6x0 d8x0 d10x0 d11x0 d12x0 d13x0
          ·exact False.elim (FQ.f4 lp243ce89d7ck3 1 h.q.he.2 h.bi d5x1 d6x0 d8x0)
        ·exact False.elim (FQ.f1 lp243ce89d7ck0 2 d2x1 d6x1)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck12 11 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ut ay ie lm high.eq high.w5 d1x0 d4x0 d5x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck12 11 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ut ay ie lm high.eq high.w5 d1x0 d4x0 d5x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck12 12 ζ h.q.he.1 h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 av yn ie lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck12 13 ζ h.q.he.1 h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 av yn ie lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp243ce89d7ck12 14 ζ h.q.he.1 h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut yn cm ie lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x300p0r1

section ProofsLocalPay72PriceProofE6463x167tr6
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp8aa03c3670r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp8aa03c3670r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp8aa03c3670r2:FQ.R:=.le (.add (.k 168) (.k 1)) (.v 0)
private noncomputable def lp8aa03c3670r3:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 42))
private noncomputable def lp8aa03c3670r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp8aa03c3670r5:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp8aa03c3670r6:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 0)
private noncomputable def lp8aa03c3670r7:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 2))
private noncomputable def lp8aa03c3670r8:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp8aa03c3670r9:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp8aa03c3670r10:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp8aa03c3670r11:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp8aa03c3670r12:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 1)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp8aa03c3670r13:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp8aa03c3670r14:FQ.R:=.le (.v 3) (.k 102)
private noncomputable def lp8aa03c3670r15:FQ.R:=.le (.mul (2) (.add (.k 50) (.k 1))) (.sub (.v 3) (.v 1))
private noncomputable def lp8aa03c3670r16:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp8aa03c3670r17:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp8aa03c3670r18:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp8aa03c3670r19:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp8aa03c3670r20:FQ.R:=.le (.v 3) (.k 104)
private noncomputable def lp8aa03c3670r21:FQ.R:=.le (.mul (2) (.add (.k 51) (.k 1))) (.sub (.v 3) (.v 1))
private noncomputable def lp8aa03c3670r22:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp8aa03c3670r23:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 0)))
private noncomputable def lp8aa03c3670r24:FQ.R:=.eq (.v 1) (.k 128)
private noncomputable def lp8aa03c3670r25:FQ.R:=.le (.v 4) (.k 109)
private noncomputable def lp8aa03c3670r26:FQ.R:=.le (.v 2) (.k 20)
private noncomputable def lp8aa03c3670r27:FQ.R:=.le (.add (.k 96) (.k 1)) (.v 3)
private noncomputable def lp8aa03c3670r28:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 3))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp8aa03c3670r29:FQ.R:=.eq (.v 2) (.k 128)
private noncomputable def lp8aa03c3670r30:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lp8aa03c3670r31:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 50))
private noncomputable def lp8aa03c3670r32:FQ.R:=.le (.add (.k 183) (.k 1)) (.v 1)
private noncomputable def lp8aa03c3670r33:FQ.R:=.le (.k 128) (.v 1)
private noncomputable def lp8aa03c3670r34:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp8aa03c3670r35:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp8aa03c3670r36:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 51))
private noncomputable def lp8aa03c3670r37:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp8aa03c3670r38:FQ.R:=.le (.add (.k 31) (.k 1)) (.v 3)
private noncomputable def lp8aa03c3670r39:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp8aa03c3670r40:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp8aa03c3670r41:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp8aa03c3670r42:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp8aa03c3670r43:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp8aa03c3670r44:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp8aa03c3670r45:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp8aa03c3670r46:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lp8aa03c3670r47:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 3)))
private noncomputable def lp8aa03c3670r48:FQ.R:=.eq (.v 4) (.k 128)
private noncomputable def lp8aa03c3670r49:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lp8aa03c3670r50:FQ.R:=.le (.v 6) (.k 106)
private noncomputable def lp8aa03c3670r51:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lp8aa03c3670r52:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 1)) (.v 5)) (.v 6))
private noncomputable def lp8aa03c3670r53:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 6))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp8aa03c3670r54:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 6) (.v 3))
private noncomputable def lp8aa03c3670r55:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 5)
private noncomputable def lp8aa03c3670r56:FQ.R:=.le (.v 6) (.k 88)
private noncomputable def lp8aa03c3670r57:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 2))) (.mul (2) (.v 3))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp8aa03c3670r58:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 5) (.v 2)) (.v 0)))
private noncomputable def lp8aa03c3670r59:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 3)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def lp8aa03c3670r60:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp8aa03c3670r61:FQ.R:=.le (.v 5) (.k 109)
private noncomputable def lp8aa03c3670r62:FQ.R:=.le (.mul (2) (.add (.k 48) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def lp8aa03c3670r63:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lp8aa03c3670r64:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def lp8aa03c3670r65:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 5))
private noncomputable def lp8aa03c3670r66:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp8aa03c3670r67:FQ.R:=.le (.mul (2) (.add (.k 14) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp8aa03c3670r68:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 50))
private noncomputable def lp8aa03c3670r69:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def lp8aa03c3670r70:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def lp8aa03c3670r71:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 0)) (.v 4))
private noncomputable def lp8aa03c3670r72:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp8aa03c3670r73:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 7)) (.mul (2) (.v 6)))
private noncomputable def lp8aa03c3670r74:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp8aa03c3670r75:FQ.R:=.le (.mul (2) (.add (.k 9) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp8aa03c3670r76:FQ.R:=.le (.v 4) (.k 96)
private noncomputable def lp8aa03c3670r77:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 6)))
private noncomputable def lp8aa03c3670r78:FQ.R:=.le (.mul (2) (.add (.k 17) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp8aa03c3670r79:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 52))
private noncomputable def lp8aa03c3670r80:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp8aa03c3670r81:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp8aa03c3670r82:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp8aa03c3670r83:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp8aa03c3670r84:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def lp8aa03c3670r85:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp8aa03c3670r86:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (128) (.k 2))
private noncomputable def lp8aa03c3670r87:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 50))
private noncomputable def lp8aa03c3670r88:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp8aa03c3670r89:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp8aa03c3670r90:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp8aa03c3670r91:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp8aa03c3670r92:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp8aa03c3670r93:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (128) (.k 2))
private noncomputable def lp8aa03c3670r94:FQ.R:=.le (.v 8) (.k 102)
private noncomputable def lp8aa03c3670r95:FQ.R:=.le (.mul (2) (.add (.k 50) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp8aa03c3670r96:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lp8aa03c3670r97:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 5))
private noncomputable def lp8aa03c3670r98:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 7)) (.v 8)) (.mul (2) (.v 0)))
private noncomputable def lp8aa03c3670r99:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lp8aa03c3670r100:FQ.R:=.le (.v 6) (.k 109)
private noncomputable def lp8aa03c3670r101:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 9))
private noncomputable def lp8aa03c3670r102:FQ.R:=.le (.mul (2) (.add (.k 47) (.k 1))) (.sub (.v 5) (.v 7))
private noncomputable def lp8aa03c3670r103:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lp8aa03c3670r104:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp8aa03c3670r105:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 4)) (.v 1)))
private noncomputable def lp8aa03c3670r106:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 5))))) (.mul (2) (.v 8))
private noncomputable def lp8aa03c3670r107:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 48))
private noncomputable def lp8aa03c3670r108:FQ.R:=.le (.v 8) (.k 244)
private noncomputable def lp8aa03c3670r109:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 4))
private noncomputable def lp8aa03c3670r110:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp8aa03c3670r111:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 4)) (.v 2)))
private noncomputable def lp8aa03c3670r112:FQ.R:=.eq (.v 3) (.k 128)
private noncomputable def lp8aa03c3670r113:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def lp8aa03c3670r114:FQ.R:=.le (.mul (2) (.add (.k 13) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp8aa03c3670r115:FQ.R:=.le (.v 7) (.k 109)
private noncomputable def lp8aa03c3670r116:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5))))) (.mul (2) (.v 8))
private noncomputable def lp8aa03c3670r117:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 50))
private noncomputable def lp8aa03c3670r118:FQ.R:=.le (.add (.k 109) (.k 1)) (.v 7)
private noncomputable def lp8aa03c3670r119:FQ.R:=.le (.v 8) (.k 196)
private noncomputable def lp8aa03c3670r120:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp8aa03c3670r121:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 5)) (.v 3)))
private noncomputable def lp8aa03c3670r122:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def lp8aa03c3670r123:FQ.R:=.le (.v 7) (.k 110)
private noncomputable def lp8aa03c3670r124:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def lp8aa03c3670r125:FQ.R:=.le (.v 8) (.k 132)
private noncomputable def lp8aa03c3670r126:FQ.R:=.le (.add (.k 110) (.k 1)) (.v 7)
private noncomputable def lp8aa03c3670r127:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 52))
private noncomputable def lp8aa03c3670r128:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lp8aa03c3670r129:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lp8aa03c3670r130:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp8aa03c3670r131:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 0) (.v 7)) (.v 1)))
private noncomputable def lp8aa03c3670r132:FQ.R:=.eq (.v 6) (.k 128)
private noncomputable def lp8aa03c3670r133:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 8)) (.mul (2) (.v 2)))
private noncomputable def lp8aa03c3670r134:FQ.R:=.le (.v 5) (.k 132)
private noncomputable def lp8aa03c3670r135:FQ.R:=.le (.add (.k 110) (.k 1)) (.v 0)
private noncomputable def lp8aa03c3670r136:FQ.R:=.le (.add (.v 3) (.v 1)) (.v 0)
private noncomputable def lp8aa03c3670r137:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 3))) (.v 0))
private noncomputable def lp8aa03c3670r138:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def lp8aa03c3670r139:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 8) (.v 4)) (.v 7)))
private noncomputable def lp8aa03c3670r140:FQ.R:=.eq (.v 5) (.k 128)
private noncomputable def lp8aa03c3670r141:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 0))) (.mul (4) (.v 9))) (.mul (10) (.v 2))) (.mul (48) (.v 3))) (.k 28)) (.v 10)
private noncomputable def lp8aa03c3670r142:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 43))
private noncomputable def lp8aa03c3670r143:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 2))) (.mul (4) (.k 42))
private noncomputable def lp8aa03c3670r144:FQ.R:=.le (.v 10) (.k 146)
private noncomputable def lp8aa03c3670r145:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (11107612636) (.sub (.v 0) (.v 1))) (.mul (10344408945) (.v 1))) (.mul (-9941775957) (.v 2))) (.mul (3650254108) (.v 3))) (.mul (4465253909) (.sub (.v 4) (.v 5)))) (.mul (-7624556054) (.v 6))) (.mul (-4818956657) (.sub (.v 7) (.v 5)))) (.mul (54113583) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1522405697) (.v 11))) (.mul (139567346) (.v 12))) (.mul (72598392) (.v 10))) (.k 0)
private noncomputable def lp8aa03c3670r146:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp8aa03c3670r147:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp8aa03c3670r148:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp8aa03c3670r149:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp8aa03c3670r150:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp8aa03c3670r151:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def lp8aa03c3670r152:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def lp8aa03c3670r153:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp8aa03c3670r154:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def lp8aa03c3670r155:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp8aa03c3670r156:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp8aa03c3670r157:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp8aa03c3670r158:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp8aa03c3670r159:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp8aa03c3670r160:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp8aa03c3670r161:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp8aa03c3670r162:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def lp8aa03c3670r163:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp8aa03c3670r164:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 0))
private noncomputable def lp8aa03c3670r165:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp8aa03c3670r166:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp8aa03c3670r167:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp8aa03c3670r168:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 1))
private noncomputable def lp8aa03c3670r169:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def lp8aa03c3670r170:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp8aa03c3670r171:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 8)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 12))
private noncomputable def lp8aa03c3670r172:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 8)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 12))
private noncomputable def lp8aa03c3670r173:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp8aa03c3670r174:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp8aa03c3670r175:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def lp8aa03c3670r176:FQ.R:=.le (.k 128) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp8aa03c3670r177:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp8aa03c3670r178:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lp8aa03c3670r179:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (11107612636) (.sub (.v 0) (.v 1))) (.mul (10344408945) (.v 1))) (.mul (-9941775957) (.v 2))) (.mul (3650254108) (.v 3))) (.mul (4465253909) (.sub (.v 4) (.v 5)))) (.mul (-7624556054) (.v 6))) (.mul (-4818956657) (.sub (.v 7) (.v 5)))) (.mul (54113583) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1522405697) (.v 11))) (.mul (8753198393) (.v 6))) (.mul (139567346) (.v 12))) (.mul (72598392) (.v 10))) (.mul (200) (.v 13))) (.k 0)
private noncomputable def lp8aa03c3670r180:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp8aa03c3670r181:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def lp8aa03c3670r182:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp8aa03c3670r183:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp8aa03c3670r184:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def lp8aa03c3670r185:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp8aa03c3670r186:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def lp8aa03c3670r187:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp8aa03c3670r188:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp8aa03c3670r189:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def lp8aa03c3670r190:FQ.R:=.le (.sub (.v 13) (.k 128)) (.v 11)
private noncomputable def lp8aa03c3670r191:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.k 2))
private noncomputable def lp8aa03c3670r192:FQ.R:=.le (.add (.k 102) (.k 1)) (.v 4)
private noncomputable def lp8aa03c3670r193:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 51))
private noncomputable def lp8aa03c3670r194:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 4))
private noncomputable def lp8aa03c3670r195:FQ.R:=.le (.mul (2) (.add (.k 51) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp8aa03c3670r196:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def lp8aa03c3670r197:FQ.R:=.le (.mul (128) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp8aa03c3670r198:FQ.R:=.eq (.v 13) (.k 128)
private noncomputable def lp8aa03c3670r199:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 12)
private noncomputable def lp8aa03c3670r200:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 42))
private noncomputable def lp8aa03c3670r201:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def lp8aa03c3670r202:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 43))
private noncomputable def lp8aa03c3670r203:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def lp8aa03c3670r204:FQ.R:=.le (.v 10) (.k 173)
private noncomputable def lp8aa03c3670r205:FQ.R:=.le (.v 7) (.k 171)
private noncomputable def lp8aa03c3670r206:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 13)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp8aa03c3670r207:FQ.R:=.le (.add (.k 171) (.k 1)) (.v 7)
private noncomputable def lp8aa03c3670r208:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def lp8aa03c3670r209:FQ.R:=.le (.add (.k 173) (.k 1)) (.v 10)
private noncomputable def lp8aa03c3670r210:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 43))
private noncomputable def lp8aa03c3670r211:FQ.R:=.le (.mul (4) (.add (.k 43) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp8aa03c3670r212:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp8aa03c3670r213:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 45))
private noncomputable def lp8aa03c3670r214:FQ.R:=.le (.mul (4) (.add (.k 45) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp8aa03c3670r215:FQ.R:=.le (.v 10) (.k 168)
private noncomputable def lp8aa03c3670r216:FQ.R:=.le (.v 7) (.k 173)
private noncomputable def lp8aa03c3670r217:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 44))
private noncomputable def lp8aa03c3670r218:FQ.R:=.le (.add (.k 173) (.k 1)) (.v 7)
private noncomputable def lp8aa03c3670r219:FQ.R:=.le (.mul (2) (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp8aa03c3670r220:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp8aa03c3670r221:FQ.R:=.le (.v 12) (.k 132)
private noncomputable def lp8aa03c3670r222:FQ.R:=.le (.v 8) (.k 5)
private noncomputable def lp8aa03c3670r223:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 4)
private noncomputable def lp8aa03c3670r224:FQ.R:=.le (.mul (4) (.add (.k 42) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp8aa03c3670r225:FQ.R:=.le (.v 12) (.k 134)
private noncomputable def lp8aa03c3670r226:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 8)
private noncomputable def lp8aa03c3670r227:FQ.R:=.le (.mul (2) (.add (.k 2) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp8aa03c3670r228:FQ.R:=.le (.add (.k 132) (.k 1)) (.v 12)
private noncomputable def lp8aa03c3670r229:FQ.R:=.le (.add (.k 134) (.k 1)) (.v 12)
private noncomputable def lp8aa03c3670r230:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp8aa03c3670r231:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def lp8aa03c3670r232:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def lp8aa03c3670r233:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp8aa03c3670r234:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp8aa03c3670r235:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp8aa03c3670r236:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def lp8aa03c3670r237:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def lp8aa03c3670r238:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp8aa03c3670r239:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp8aa03c3670r240:FQ.R:=.le (.v 3) (.k 108)
private noncomputable def lp8aa03c3670r241:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 47))
private noncomputable def lp8aa03c3670r242:FQ.R:=.le (.add (.k 108) (.k 1)) (.v 3)
private noncomputable def lp8aa03c3670r243:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 48))
private noncomputable def lp8aa03c3670r244:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 8)
private noncomputable def lp8aa03c3670r245:FQ.R:=.le (.add (.k 244) (.k 1)) (.v 12)
private noncomputable def lp8aa03c3670r246:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 13))
private noncomputable def lp8aa03c3670r247:FQ.R:=.le (.add (.k 109) (.k 1)) (.v 3)
private noncomputable def lp8aa03c3670r248:FQ.R:=.le (.mul (2) (.add (.k 13) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp8aa03c3670r249:FQ.R:=.le (.v 7) (.k 183)
private noncomputable def lp8aa03c3670r250:FQ.R:=.le (.v 8) (.k 31)
private noncomputable def lp8aa03c3670r251:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 17))
private noncomputable def lp8aa03c3670r252:FQ.R:=.le (.add (.k 104) (.k 1)) (.v 4)
private noncomputable def lp8aa03c3670r253:FQ.R:=.le (.mul (2) (.add (.k 52) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp8aa03c3670r254:FQ.R:=.le (.v 8) (.k 38)
private noncomputable def lp8aa03c3670r255:FQ.R:=.le (.add (.k 110) (.k 1)) (.v 3)
private noncomputable def lp8aa03c3670r256:FQ.R:=.le (.v 12) (.k 141)
private noncomputable def lp8aa03c3670r257:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp8aa03c3670r258:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 8)
private noncomputable def lp8aa03c3670r259:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 12)
private noncomputable def lp8aa03c3670r260:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 12)
private noncomputable def lp8aa03c3670r261:FQ.R:=.eq (.v 13) (.mul (2) (.k 128))
private noncomputable def lp8aa03c3670r262:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def lp8aa03c3670r263:FQ.R:=.eq (.v 13) (.mul (3) (.k 128))
private noncomputable def lp8aa03c3670r264:FQ.R:=.le (.mul (2) (.v 13)) (.mul (3) (.v 11))
private noncomputable def lp8aa03c3670r265:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
@[reducible] private noncomputable def lp8aa03c3670c0:List FQ.C:=[⟨[lp8aa03c3670r0,lp8aa03c3670r1],[1,1]⟩,⟨[lp8aa03c3670r1,lp8aa03c3670r0],[1,1]⟩]
private theorem lp8aa03c3670k0:FQ.allOk 1 lp8aa03c3670c0=true:=by decide +kernel
@[reducible] private noncomputable def lp8aa03c3670c1:List FQ.C:=[⟨[lp8aa03c3670r2,lp8aa03c3670r3,lp8aa03c3670r4],[1,1,2]⟩,⟨[lp8aa03c3670r5,lp8aa03c3670r6,lp8aa03c3670r7],[1,1,1]⟩]
private theorem lp8aa03c3670k1:FQ.allOk 2 lp8aa03c3670c1=true:=by decide +kernel
@[reducible] private noncomputable def lp8aa03c3670c2:List FQ.C:=[⟨[lp8aa03c3670r8,lp8aa03c3670r9,lp8aa03c3670r4,lp8aa03c3670r10],[3,1,1,2]⟩,⟨[lp8aa03c3670r11,lp8aa03c3670r12,lp8aa03c3670r13,lp8aa03c3670r4],[2,1,1,3]⟩]
private theorem lp8aa03c3670k2:FQ.allOk 3 lp8aa03c3670c2=true:=by decide +kernel
@[reducible] private noncomputable def lp8aa03c3670c3:List FQ.C:=[⟨[lp8aa03c3670r11,lp8aa03c3670r12,lp8aa03c3670r13,lp8aa03c3670r14,lp8aa03c3670r15],[2,1,1,3,3]⟩,⟨[lp8aa03c3670r8,lp8aa03c3670r16,lp8aa03c3670r17,lp8aa03c3670r18,lp8aa03c3670r19],[3,2,1,1,2]⟩,⟨[lp8aa03c3670r11,lp8aa03c3670r12,lp8aa03c3670r13,lp8aa03c3670r20,lp8aa03c3670r21],[2,1,1,3,3]⟩]
private theorem lp8aa03c3670k3:FQ.allOk 4 lp8aa03c3670c3=true:=by decide +kernel
@[reducible] private noncomputable def lp8aa03c3670c4:List FQ.C:=[⟨[lp8aa03c3670r22,lp8aa03c3670r23,lp8aa03c3670r24,lp8aa03c3670r25,lp8aa03c3670r26,lp8aa03c3670r27],[2,1,4,2,2,4]⟩,⟨[lp8aa03c3670r8,lp8aa03c3670r28,lp8aa03c3670r29,lp8aa03c3670r30,lp8aa03c3670r31,lp8aa03c3670r32],[2,1,4,5,4,5]⟩]
private theorem lp8aa03c3670k4:FQ.allOk 5 lp8aa03c3670c4=true:=by decide +kernel
@[reducible] private noncomputable def lp8aa03c3670c5:List FQ.C:=[⟨[lp8aa03c3670r8,lp8aa03c3670r33,lp8aa03c3670r34,lp8aa03c3670r35,lp8aa03c3670r36,lp8aa03c3670r37,lp8aa03c3670r38],[7,6,-5,1,9,5,5]⟩,⟨[lp8aa03c3670r8,lp8aa03c3670r39,lp8aa03c3670r40,lp8aa03c3670r41,lp8aa03c3670r42,lp8aa03c3670r43],[2,1,1,1,-3,1]⟩]
private theorem lp8aa03c3670k5:FQ.allOk 6 lp8aa03c3670c5=true:=by decide +kernel
@[reducible] private noncomputable def lp8aa03c3670c6:List FQ.C:=[⟨[lp8aa03c3670r11,lp8aa03c3670r44,lp8aa03c3670r45,lp8aa03c3670r46,lp8aa03c3670r47,lp8aa03c3670r48,lp8aa03c3670r49,lp8aa03c3670r50],[10,4,6,2,5,8,2,10]⟩,⟨[lp8aa03c3670r11,lp8aa03c3670r33,lp8aa03c3670r51,lp8aa03c3670r52,lp8aa03c3670r53,lp8aa03c3670r54,lp8aa03c3670r55,lp8aa03c3670r56],[5,6,5,-5,1,3,5,12]⟩,⟨[lp8aa03c3670r57,lp8aa03c3670r58,lp8aa03c3670r24,lp8aa03c3670r59,lp8aa03c3670r60,lp8aa03c3670r30,lp8aa03c3670r61,lp8aa03c3670r62],[2,5,8,2,2,6,10,2]⟩,⟨[lp8aa03c3670r8,lp8aa03c3670r63,lp8aa03c3670r64,lp8aa03c3670r65,lp8aa03c3670r66,lp8aa03c3670r60,lp8aa03c3670r67,lp8aa03c3670r68],[7,5,6,-5,1,5,5,9]⟩]
private theorem lp8aa03c3670k6:FQ.allOk 7 lp8aa03c3670c6=true:=by decide +kernel
@[reducible] private noncomputable def lp8aa03c3670c7:List FQ.C:=[⟨[lp8aa03c3670r69,lp8aa03c3670r70,lp8aa03c3670r71,lp8aa03c3670r72,lp8aa03c3670r73,lp8aa03c3670r74,lp8aa03c3670r60,lp8aa03c3670r75,lp8aa03c3670r76],[15,18,-15,3,2,2,11,15,27]⟩,⟨[lp8aa03c3670r8,lp8aa03c3670r63,lp8aa03c3670r64,lp8aa03c3670r65,lp8aa03c3670r66,lp8aa03c3670r77,lp8aa03c3670r74,lp8aa03c3670r78,lp8aa03c3670r79],[29,10,12,-10,2,5,5,10,18]⟩]
private theorem lp8aa03c3670k7:FQ.allOk 8 lp8aa03c3670c7=true:=by decide +kernel
@[reducible] private noncomputable def lp8aa03c3670c8:List FQ.C:=[⟨[lp8aa03c3670r8,lp8aa03c3670r39,lp8aa03c3670r80,lp8aa03c3670r81,lp8aa03c3670r82,lp8aa03c3670r83,lp8aa03c3670r84,lp8aa03c3670r85,lp8aa03c3670r86,lp8aa03c3670r87],[5,7,3,3,1,1,6,-3,1,5]⟩,⟨[lp8aa03c3670r11,lp8aa03c3670r39,lp8aa03c3670r88,lp8aa03c3670r89,lp8aa03c3670r90,lp8aa03c3670r91,lp8aa03c3670r92,lp8aa03c3670r93,lp8aa03c3670r94,lp8aa03c3670r95],[7,3,1,1,6,3,-3,1,8,3]⟩,⟨[lp8aa03c3670r11,lp8aa03c3670r96,lp8aa03c3670r97,lp8aa03c3670r47,lp8aa03c3670r48,lp8aa03c3670r98,lp8aa03c3670r99,lp8aa03c3670r100,lp8aa03c3670r101,lp8aa03c3670r102],[8,6,6,3,12,4,4,6,6,12]⟩,⟨[lp8aa03c3670r8,lp8aa03c3670r103,lp8aa03c3670r104,lp8aa03c3670r105,lp8aa03c3670r29,lp8aa03c3670r74,lp8aa03c3670r106,lp8aa03c3670r37,lp8aa03c3670r107,lp8aa03c3670r108],[38,-10,14,20,36,20,1,72,26,2]⟩,⟨[lp8aa03c3670r69,lp8aa03c3670r109,lp8aa03c3670r110,lp8aa03c3670r111,lp8aa03c3670r112,lp8aa03c3670r113,lp8aa03c3670r99,lp8aa03c3670r60,lp8aa03c3670r114,lp8aa03c3670r115],[6,-6,12,27,36,8,8,44,6,54]⟩,⟨[lp8aa03c3670r8,lp8aa03c3670r103,lp8aa03c3670r104,lp8aa03c3670r29,lp8aa03c3670r60,lp8aa03c3670r116,lp8aa03c3670r37,lp8aa03c3670r117,lp8aa03c3670r118,lp8aa03c3670r119],[62,-10,6,4,20,1,32,34,40,2]⟩,⟨[lp8aa03c3670r8,lp8aa03c3670r63,lp8aa03c3670r97,lp8aa03c3670r120,lp8aa03c3670r121,lp8aa03c3670r48,lp8aa03c3670r122,lp8aa03c3670r99,lp8aa03c3670r78,lp8aa03c3670r123],[22,2,-2,4,9,12,10,10,2,18]⟩,⟨[lp8aa03c3670r8,lp8aa03c3670r103,lp8aa03c3670r104,lp8aa03c3670r29,lp8aa03c3670r124,lp8aa03c3670r60,lp8aa03c3670r116,lp8aa03c3670r125,lp8aa03c3670r126,lp8aa03c3670r127],[110,-10,6,4,16,36,1,2,40,34]⟩,⟨[lp8aa03c3670r128,lp8aa03c3670r129,lp8aa03c3670r130,lp8aa03c3670r131,lp8aa03c3670r132,lp8aa03c3670r133,lp8aa03c3670r99,lp8aa03c3670r134,lp8aa03c3670r135,lp8aa03c3670r13],[6,6,12,21,60,10,10,6,6,226]⟩]
private theorem lp8aa03c3670k8:FQ.allOk 9 lp8aa03c3670c8=true:=by decide +kernel
@[reducible] private noncomputable def lp8aa03c3670c9:List FQ.C:=[⟨[lp8aa03c3670r11,lp8aa03c3670r39,lp8aa03c3670r88,lp8aa03c3670r136,lp8aa03c3670r137,lp8aa03c3670r138,lp8aa03c3670r139,lp8aa03c3670r140,lp8aa03c3670r141,lp8aa03c3670r142,lp8aa03c3670r143,lp8aa03c3670r144],[19,21,6,21,55,180,60,140,3,30,12,3]⟩]
private theorem lp8aa03c3670k9:FQ.allOk 11 lp8aa03c3670c9=true:=by decide +kernel
@[reducible] private noncomputable def lp8aa03c3670c10:List FQ.C:=[⟨[lp8aa03c3670r145,lp8aa03c3670r146,lp8aa03c3670r11,lp8aa03c3670r88,lp8aa03c3670r147,lp8aa03c3670r148,lp8aa03c3670r149,lp8aa03c3670r150,lp8aa03c3670r151,lp8aa03c3670r152,lp8aa03c3670r153,lp8aa03c3670r154,lp8aa03c3670r155,lp8aa03c3670r156],[4,6089622788,8482696646,25156960308,2070910838,981903926,558269384,981902328,799,216453533,30498224216,216453533,-12637208580,723302232]⟩,⟨[lp8aa03c3670r145,lp8aa03c3670r146,lp8aa03c3670r11,lp8aa03c3670r88,lp8aa03c3670r147,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r151,lp8aa03c3670r158,lp8aa03c3670r159,lp8aa03c3670r155,lp8aa03c3670r74],[1,1522405697,9853456982,5307336151,763203691,139567346,180825558,15494587690,54113583,7624556054,490951963,-3159302145,8469210765]⟩,⟨[lp8aa03c3670r145,lp8aa03c3670r146,lp8aa03c3670r88,lp8aa03c3670r148,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r160,lp8aa03c3670r153,lp8aa03c3670r161,lp8aa03c3670r162,lp8aa03c3670r163,lp8aa03c3670r164],[1,1522405697,20224948368,763203691,139567346,180825558,245475582,54113583,3159302145,9799343399,2177960309,54113583,5851817599,5334089490]⟩,⟨[lp8aa03c3670r145,lp8aa03c3670r146,lp8aa03c3670r165,lp8aa03c3670r11,lp8aa03c3670r88,lp8aa03c3670r39,lp8aa03c3670r148,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r153,lp8aa03c3670r162,lp8aa03c3670r166],[2,3044811394,6318604290,5385030908,6368101432,2177960309,3704367691,279134692,361651116,490951164,108227166,5717091291,108227166,3213416527]⟩,⟨[lp8aa03c3670r145,lp8aa03c3670r146,lp8aa03c3670r11,lp8aa03c3670r88,lp8aa03c3670r147,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r153,lp8aa03c3670r154,lp8aa03c3670r155,lp8aa03c3670r167,lp8aa03c3670r168],[1,1522405697,1384246217,5307336151,763203691,139567346,180825558,245475582,176851374,7624556054,667803337,-3159302145,490951963,122737791]⟩,⟨[lp8aa03c3670r145,lp8aa03c3670r146,lp8aa03c3670r165,lp8aa03c3670r11,lp8aa03c3670r88,lp8aa03c3670r39,lp8aa03c3670r148,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r169,lp8aa03c3670r155,lp8aa03c3670r167,lp8aa03c3670r170],[5,7612028485,38122780270,5783906834,16629995343,12768700327,16584718782,697836730,904127790,1227377910,7408102521,22326269545,7408102521,7678670436]⟩,⟨[lp8aa03c3670r145,lp8aa03c3670r146,lp8aa03c3670r165,lp8aa03c3670r11,lp8aa03c3670r88,lp8aa03c3670r147,lp8aa03c3670r148,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r153,lp8aa03c3670r155,lp8aa03c3670r170],[1,1522405697,216453533,2228900928,6289240077,409500943,353702748,139567346,180825558,245475582,7408102521,-2942848612,54113583]⟩,⟨[lp8aa03c3670r145,lp8aa03c3670r146,lp8aa03c3670r88,lp8aa03c3670r147,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r153,lp8aa03c3670r154,lp8aa03c3670r155,lp8aa03c3670r167,lp8aa03c3670r171,lp8aa03c3670r168],[67,102001181699,341749059947,51134647297,6582519748,12115312386,16446863994,25691504228,503924024533,65506516834,-149382163950,150554709966,1384246217,22065894167]⟩,⟨[lp8aa03c3670r145,lp8aa03c3670r146,lp8aa03c3670r88,lp8aa03c3670r39,lp8aa03c3670r148,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r160,lp8aa03c3670r153,lp8aa03c3670r155,lp8aa03c3670r167,lp8aa03c3670r172],[47,71553067759,416865632707,28434800317,64305373794,1282863118,8498801226,11537352354,2543338401,63416650846,281745478332,33657498271,182144736639,2638401072]⟩,⟨[lp8aa03c3670r145,lp8aa03c3670r146,lp8aa03c3670r173,lp8aa03c3670r88,lp8aa03c3670r174,lp8aa03c3670r147,lp8aa03c3670r148,lp8aa03c3670r157,lp8aa03c3670r175,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r153,lp8aa03c3670r154,lp8aa03c3670r176],[1,1522405697,697837529,12123905037,3601587424,238593417,524610274,180825558,139567346,245475582,54113583,8182826237,193680929,1858786164]⟩,⟨[lp8aa03c3670r145,lp8aa03c3670r146,lp8aa03c3670r165,lp8aa03c3670r11,lp8aa03c3670r177,lp8aa03c3670r147,lp8aa03c3670r148,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r151,lp8aa03c3670r161,lp8aa03c3670r178],[2,3044811394,15249112108,4457801856,6289240077,819001886,707405496,279134692,361651116,490951164,108227166,8526964965,4465253909]⟩]
private theorem lp8aa03c3670k10:FQ.allOk 13 lp8aa03c3670c10=true:=by decide +kernel
@[reducible] private noncomputable def lp8aa03c3670c11:List FQ.C:=[⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r173,lp8aa03c3670r11,lp8aa03c3670r82,lp8aa03c3670r180,lp8aa03c3670r147,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r151,lp8aa03c3670r181,lp8aa03c3670r182,lp8aa03c3670r13],[1,1522405697,1128642339,1875198180,558860779,912563527,763203691,139567346,180825558,245475582,54113583,200,2993829603,9941775957]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r151,lp8aa03c3670r181,lp8aa03c3670r183,lp8aa03c3670r184,lp8aa03c3670r185,lp8aa03c3670r186,lp8aa03c3670r187],[1,1522405697,11473051284,763203691,139567346,180825558,245475582,54113583,200,1128642339,5987659206,8813133618,4465253909,4818956657]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r148,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r188,lp8aa03c3670r151,lp8aa03c3670r181,lp8aa03c3670r183,lp8aa03c3670r182,lp8aa03c3670r189],[1,1522405697,6300391879,409500943,353702748,139567346,180825558,7643798208,7398322626,54113583,200,1128642339,4465253909,2942848612]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r11,lp8aa03c3670r88,lp8aa03c3670r39,lp8aa03c3670r148,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r151,lp8aa03c3670r190,lp8aa03c3670r181,lp8aa03c3670r191,lp8aa03c3670r192,lp8aa03c3670r193],[1,2638401871,1350505063,2059866564,2823070255,139567346,180825558,245475582,54113583,1522405697,1522405897,997943201,3598009846,1128642339]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r173,lp8aa03c3670r11,lp8aa03c3670r88,lp8aa03c3670r39,lp8aa03c3670r148,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r190,lp8aa03c3670r181,lp8aa03c3670r194,lp8aa03c3670r191,lp8aa03c3670r195],[1,3688199151,2692515454,1278353619,2041828703,2805032394,139567346,180825558,245475582,54113583,1522405697,1414178731,54113583,979905340,2559556812]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r88,lp8aa03c3670r147,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r183,lp8aa03c3670r196,lp8aa03c3670r194,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r168,lp8aa03c3670r200,lp8aa03c3670r201],[1,1522405697,1319763423,763203691,886261390,874688104,11261539380,9435060311,29877705767,11133701095,22015170090,139567346,820574521,377443826,13034454242]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r173,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r196,lp8aa03c3670r194,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r13,lp8aa03c3670r202,lp8aa03c3670r200,lp8aa03c3670r203],[3,4567217091,7414343345,30555864867,2289611073,2658784170,162340749,6858353264,22830910731,18228407806,418702038,29825327871,4923447126,1132331478,27698843844]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r147,lp8aa03c3670r175,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r183,lp8aa03c3670r196,lp8aa03c3670r194,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r13,lp8aa03c3670r168,lp8aa03c3670r201],[8,12179245576,6105629528,754887652,5580315816,3977954224,55744926874,44152644930,138999032246,45097403031,101387483172,361651116,23789280782,3545045560,40487627342]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r173,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r150,lp8aa03c3670r151,lp8aa03c3670r196,lp8aa03c3670r194,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r13,lp8aa03c3670r203,lp8aa03c3670r204,lp8aa03c3670r205],[1,1522405697,3547509282,11880550914,763203691,1641149042,54113583,1721030213,5860927369,4837733686,139567346,9941775957,9232947948,377443826,1749376208]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r147,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r196,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r13,lp8aa03c3670r202,lp8aa03c3670r203,lp8aa03c3670r204,lp8aa03c3670r207],[4,6089622788,3052814764,6564596168,216454332,1131133349,6401201299,12956233233,60102801334,558269384,39767103828,34349516091,36931791792,1509775304,40741153156]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r208,lp8aa03c3670r152,lp8aa03c3670r196,lp8aa03c3670r194,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r13,lp8aa03c3670r202,lp8aa03c3670r203,lp8aa03c3670r209,lp8aa03c3670r210],[2,3044811394,17404839240,1526407382,2965737338,108227166,5560814622,15220607154,8197955420,279134692,16917814576,9213772760,18465895896,5334867397,6089755049]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r173,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r175,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r196,lp8aa03c3670r194,lp8aa03c3670r198,lp8aa03c3670r13,lp8aa03c3670r202,lp8aa03c3670r203,lp8aa03c3670r211],[3,4567217091,7414343345,2502828321,2289611073,418702038,1821380094,162340749,5183545112,16131678123,11529175198,29825327871,1573830822,14300378628,542476674]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r173,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r175,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r194,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r13,lp8aa03c3670r168,lp8aa03c3670r212],[2,3044811394,48883224210,19178251979,1526407382,188721913,1395078954,23987065418,24627851226,6213397340,49255702052,90412779,19883551914,23878838252,45985153724]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r147,lp8aa03c3670r150,lp8aa03c3670r169,lp8aa03c3670r183,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r13,lp8aa03c3670r170,lp8aa03c3670r202,lp8aa03c3670r213],[1,1522405697,763203691,886261390,4442741040,3544514282,-3744904310,4117631167,4616473974,8980715848,139567346,6397261675,4496854623,6517227121,377443826]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r147,lp8aa03c3670r175,lp8aa03c3670r150,lp8aa03c3670r169,lp8aa03c3670r183,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r13,lp8aa03c3670r170,lp8aa03c3670r202,lp8aa03c3670r214],[6,9134434182,4579222146,837404076,3642760188,6628532089,30548314201,-5791128013,13331048303,14300378628,41741935986,29102341541,6953213587,3723040515,1084953348]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r173,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r150,lp8aa03c3670r194,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r13,lp8aa03c3670r170,lp8aa03c3670r212,lp8aa03c3670r215,lp8aa03c3670r203,lp8aa03c3670r216],[1,1522405697,6989569708,17043641553,763203691,1641149042,697836730,1395673260,139567346,9941775957,54113583,5163090639,377443826,9232947948,6912466847]⟩]
private theorem lp8aa03c3670k11:FQ.allOk 14 lp8aa03c3670c11=true:=by decide +kernel
@[reducible] private noncomputable def lp8aa03c3670c12:List FQ.C:=[⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r147,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r183,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r13,lp8aa03c3670r215,lp8aa03c3670r203,lp8aa03c3670r217,lp8aa03c3670r218],[7,10656839879,5342425837,11488043294,378795081,1131133349,5263652191,24087324844,106876602358,976971422,68461298350,2642106782,64630635636,59828869822,72428151372]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r173,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r13,lp8aa03c3670r215,lp8aa03c3670r219],[5,7612028485,49200553771,4761701705,3816018455,8205745210,270567915,3759751565,16091301212,23082369870,71884706978,697836730,49708879785,1887219130,7885556002]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r173,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r152,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r13,lp8aa03c3670r200,lp8aa03c3670r220,lp8aa03c3670r203,lp8aa03c3670r217],[5,7612028485,21501709927,50926441445,3816018455,270567915,3759751565,6858353264,34952915186,697836730,49708879785,1887219130,4431306950,46164739740,1347391946]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r173,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r152,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r13,lp8aa03c3670r200,lp8aa03c3670r220,lp8aa03c3670r219],[5,7612028485,49200553771,4761701705,3816018455,270567915,3759751565,16091301212,23082369870,71884706978,697836730,49708879785,1887219130,4431306950,7885556002]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r88,lp8aa03c3670r147,lp8aa03c3670r175,lp8aa03c3670r150,lp8aa03c3670r183,lp8aa03c3670r194,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r170,lp8aa03c3670r212,lp8aa03c3670r221,lp8aa03c3670r222],[20,30448113940,1719287722929,15264073820,69948695319,13950789540,1918123242069,1063016226528,334379878156,2126032449056,904127790,1082271660,1821081061020,68061476189,988546892259]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r147,lp8aa03c3670r175,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r183,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r13,lp8aa03c3670r223,lp8aa03c3670r217],[10,15224056970,7632036910,943609565,6975394770,541135830,23502931365,3745064870,23878838252,31066986700,103005480748,452063895,75914828205,53761321921,38745097569]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r147,lp8aa03c3670r175,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r183,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r13,lp8aa03c3670r224,lp8aa03c3670r221,lp8aa03c3670r219],[91,138538918427,69451535881,19653842073,55248529518,4924336053,649893996633,24578178126,196393221273,244701930206,834729223144,254807615454,16455125778,6953213587,134747259165]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r88,lp8aa03c3670r147,lp8aa03c3670r175,lp8aa03c3670r150,lp8aa03c3670r183,lp8aa03c3670r194,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r170,lp8aa03c3670r212,lp8aa03c3670r225,lp8aa03c3670r222],[20,30448113940,1719287722929,15264073820,69948695319,13950789540,1918123242069,1063016226528,334379878156,2126032449056,904127790,1082271660,1821081061020,68061476189,988546892259]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r147,lp8aa03c3670r175,lp8aa03c3670r150,lp8aa03c3670r181,lp8aa03c3670r183,lp8aa03c3670r194,lp8aa03c3670r197,lp8aa03c3670r199,lp8aa03c3670r13,lp8aa03c3670r225,lp8aa03c3670r226,lp8aa03c3670r227,lp8aa03c3670r216],[4,6089622788,3052814764,1849198657,2790157908,108977288088,7267895803,-54488643644,18313814004,180825558,32499208025,1471754831,57241970091,216454332,121405404068]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r147,lp8aa03c3670r150,lp8aa03c3670r183,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r13,lp8aa03c3670r228,lp8aa03c3670r203,lp8aa03c3670r227,lp8aa03c3670r218,lp8aa03c3670r217],[14,21313679758,10684851674,9765552678,10402338866,3164447265,37120551568,154811098002,632889453,128782524532,1321053391,76419135632,757590162,108644022847,82804204281]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r173,lp8aa03c3670r147,lp8aa03c3670r175,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r183,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r13,lp8aa03c3670r224,lp8aa03c3670r219],[5,7612028485,13906427174,3816018455,697836730,3035633490,270567915,19662583845,968404645,9950337988,11916982190,41738160242,30046295940,904127790,7327286618]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r173,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r150,lp8aa03c3670r181,lp8aa03c3670r13,lp8aa03c3670r170,lp8aa03c3670r212,lp8aa03c3670r224,lp8aa03c3670r203,lp8aa03c3670r229,lp8aa03c3670r216],[1,1522405697,5593896248,10344408945,763203691,607126698,200,9941775957,54113583,4465253909,180825558,3650254108,139567346,4818956657]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r147,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r183,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r198,lp8aa03c3670r199,lp8aa03c3670r13,lp8aa03c3670r203,lp8aa03c3670r229,lp8aa03c3670r218,lp8aa03c3670r217],[2,3044811394,1526407382,1395078954,108227166,1563353528,560291061,5318396962,22394169570,90412779,18320198386,10917019376,188721913,15706106977,11782788969]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r173,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r13,lp8aa03c3670r224,lp8aa03c3670r229,lp8aa03c3670r219],[5,7612028485,29661125331,9646558815,3816018455,3035633490,270567915,270567915,8415097182,9125635270,34201523558,49708879785,904127790,697836730,7187719272]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r151,lp8aa03c3670r196,lp8aa03c3670r194,lp8aa03c3670r230,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r231,lp8aa03c3670r232,lp8aa03c3670r233],[6,9134434182,18049774706,4579222146,1084953348,1472853492,324681498,602544143,30016302992,13525392935,19324803084,57622428212,18472566181,5549084002,418702038]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r165,lp8aa03c3670r147,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r151,lp8aa03c3670r196,lp8aa03c3670r194,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r234,lp8aa03c3670r235,lp8aa03c3670r13,lp8aa03c3670r236],[3,4567217091,301727191,2289611073,542476674,736426746,162340749,11781543041,37968693435,9662401542,28811214106,2365052163,209351019,36377400414,4717574502]⟩]
private theorem lp8aa03c3670k12:FQ.allOk 14 lp8aa03c3670c12=true:=by decide +kernel
@[reducible] private noncomputable def lp8aa03c3670c13:List FQ.C:=[⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r194,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r234,lp8aa03c3670r13,lp8aa03c3670r237,lp8aa03c3670r232,lp8aa03c3670r238],[9,13701651273,34741174741,6868833219,1627430022,2209280238,487022247,43216822059,28987204626,86433642318,42138058421,73485844928,21678927864,58128197106,628053057]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r234,lp8aa03c3670r13,lp8aa03c3670r239,lp8aa03c3670r4,lp8aa03c3670r1,lp8aa03c3670r240],[3,4567217091,542476674,736426746,162340749,-1931169441,9110467506,12488638869,32579530542,4410940423,38423288674,209351019,2289611073,3826320814,5652474654]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r165,lp8aa03c3670r11,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r198,lp8aa03c3670r13,lp8aa03c3670r239,lp8aa03c3670r4,lp8aa03c3670r241,lp8aa03c3670r242],[5,7612028485,2922575623,20548460130,904127790,1227377910,270567915,-3218615735,6858353264,20996180586,56687247085,348918365,3816018455,8325759246,32208005140]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r13,lp8aa03c3670r4,lp8aa03c3670r1,lp8aa03c3670r243,lp8aa03c3670r244,lp8aa03c3670r245],[7,10656839879,1265778906,1718329074,378795081,-29282330250,17713361121,12775889378,12288782584,69592431699,5342425837,10813517153,43327218615,29661125331,976971422]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r11,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r198,lp8aa03c3670r234,lp8aa03c3670r13,lp8aa03c3670r239,lp8aa03c3670r4,lp8aa03c3670r246,lp8aa03c3670r247],[9,13701651273,49576605362,1627430022,2209280238,8812781493,2532250923,10679884026,47784036150,2131808941,104168853694,628053057,6868833219,8325759246,57974409252]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r165,lp8aa03c3670r11,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r169,lp8aa03c3670r181,lp8aa03c3670r194,lp8aa03c3670r13,lp8aa03c3670r239,lp8aa03c3670r4,lp8aa03c3670r248,lp8aa03c3670r247,lp8aa03c3670r249],[1,1522405697,1662704581,10968045290,180825558,245475582,3767417179,8930508018,-4465253909,11337449417,69783673,763203691,3821530762,6441601028,10679884026]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r165,lp8aa03c3670r11,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r194,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r13,lp8aa03c3670r239,lp8aa03c3670r4,lp8aa03c3670r250,lp8aa03c3670r192],[1,1522405697,1662704581,10968045290,180825558,245475582,54113583,12656231145,3220800514,25312462090,11337449417,69783673,763203691,13299954292,23563086082]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r165,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r194,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r13,lp8aa03c3670r239,lp8aa03c3670r251,lp8aa03c3670r252],[1,1522405697,1662704581,10204841599,763203691,180825558,245475582,13354067875,12656231145,3220800514,25312462090,11337449417,69783673,13299954292,23563086082]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r11,lp8aa03c3670r157,lp8aa03c3670r175,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r194,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r234,lp8aa03c3670r13,lp8aa03c3670r4,lp8aa03c3670r253,lp8aa03c3670r254],[1,1522405697,20543875168,180825558,139567346,245475582,54113583,10144018917,2383396438,20288037634,6881425129,16823201086,763203691,19376065702,9950337988]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r157,lp8aa03c3670r175,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r198,lp8aa03c3670r13,lp8aa03c3670r4,lp8aa03c3670r255,lp8aa03c3670r253,lp8aa03c3670r256,lp8aa03c3670r257],[85,129404484245,15370172430,15856923905,20865424470,4599654555,20456578460,90516486601,402979086324,845050956345,64872313735,437126990420,37937214321,3993699495,330761710243]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r11,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r206,lp8aa03c3670r198,lp8aa03c3670r13,lp8aa03c3670r4,lp8aa03c3670r255,lp8aa03c3670r253,lp8aa03c3670r258,lp8aa03c3670r259,lp8aa03c3670r257],[5,7612028485,31443279895,904127790,1227377910,270567915,4818956657,19275825628,49708879785,3816018455,18251270540,3050442917,270567915,697836730,18331567926]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r146,lp8aa03c3670r173,lp8aa03c3670r11,lp8aa03c3670r147,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r152,lp8aa03c3670r183,lp8aa03c3670r196,lp8aa03c3670r194,lp8aa03c3670r206,lp8aa03c3670r197,lp8aa03c3670r198,lp8aa03c3670r260],[3,4567217091,8041130920,3791908272,2289611073,542476674,736426746,162340749,29825327871,7885556002,25912518945,4923447126,13849421922,39976601786,418702038]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r173,lp8aa03c3670r11,lp8aa03c3670r88,lp8aa03c3670r39,lp8aa03c3670r148,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r151,lp8aa03c3670r196,lp8aa03c3670r194,lp8aa03c3670r230,lp8aa03c3670r261,lp8aa03c3670r262],[3,4908332314,7915205613,9733288449,3185770089,5475381162,418702038,542476674,736426746,162340749,1522405297,4567215891,4414272918,-1522407097,-4567217091]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r173,lp8aa03c3670r11,lp8aa03c3670r88,lp8aa03c3670r39,lp8aa03c3670r148,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r151,lp8aa03c3670r196,lp8aa03c3670r194,lp8aa03c3670r230,lp8aa03c3670r263,lp8aa03c3670r264],[3,4908332314,7915205613,9733288449,3185770089,5475381162,418702038,542476674,736426746,162340749,1522405297,4567215891,4414272918,-1400,1522405697]⟩,⟨[lp8aa03c3670r179,lp8aa03c3670r11,lp8aa03c3670r88,lp8aa03c3670r39,lp8aa03c3670r148,lp8aa03c3670r149,lp8aa03c3670r157,lp8aa03c3670r150,lp8aa03c3670r151,lp8aa03c3670r190,lp8aa03c3670r183,lp8aa03c3670r196,lp8aa03c3670r194,lp8aa03c3670r230,lp8aa03c3670r265],[3,12823537927,14641620763,3185770089,5475381162,418702038,542476674,736426746,162340749,3044809994,4908332314,1522405297,4567215891,4414272918,1522407097]⟩]
private theorem lp8aa03c3670k13:FQ.allOk 14 lp8aa03c3670c13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE6463x167tr6:EvenRules53 128 ⟨11107612636,10344408945,-9941775957,3650254108,4465253909,-7624556054,-4818956657,54113583,1522405697,8753198393,139567346,72598392,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8aa03c3670k10 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8aa03c3670k10 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8aa03c3670k10 2 ζ h.q.hc h.q.hv.1 h.so h.pay.pos h.pay.pole.1 un ay ez erz kz d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8aa03c3670k10 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ay erz d1x1 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8aa03c3670k10 4 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8aa03c3670k10 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8aa03c3670k10 4 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8aa03c3670k10 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8aa03c3670k10 4 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8aa03c3670k10 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8aa03c3670k10 7 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 un ay erz az d0x0 d1x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8aa03c3670k10 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8aa03c3670k10 8 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ay ez erz d0x0 d1x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8aa03c3670k10 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 h.pay.floor un ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp8aa03c3670k10 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.bi h.so h.pay.pos h.pay.pole.1 un yn kz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k11 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.q.hs h.bi h.pay.pos h.pay.pole.1 un yn hg hw d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k11 1 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un yn hg ie d0x0 d1x0 d1x2 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k11 2 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un uv yn hg ie hw d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases step53 r (102) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (50) with d2x0|d2x0
    ·exact False.elim (FQ.f9 lp8aa03c3670k8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d2x0)
    ·exact False.elim (FQ.f9 lp8aa03c3670k8 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq d0x0 d1x0 d2x0)
   ·rcases splitGap53 h.q.hp (by decide) (51) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k11 3 ζ h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un yn cm hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k11 4 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ay cm hg high.eq d0x0 d2x0
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
     ·exact False.elim (FQ.f1 lp8aa03c3670k0 0 d2x0 d3x0)
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·rcases splitGap53 h.modT (by decide) (42) with d7x0|d7x0
         ·rcases step53 p (146) with d8x0|d8x0
          ·exact False.elim (FQ.f11 lp8aa03c3670k9 0 h.q.he.1 h.q.hv.1 un ie lm high.eq d0x0 d1x0 d3x1 d6x0 d7x0 d8x0)
          ·rcases step53 k (106) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k11 5 ζ h.q.hc h.q.hv.1 h.bi un ay ie lm high.eq d0x0 d1x0 d3x1 d5x0 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k11 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ay lm high.eq d1x0 d3x1 d4x0 d6x0 d7x0 d9x0
         ·rcases step53 k (106) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k11 7 ζ h.q.hc h.bi h.pay.floor un ay ie lm high.eq d0x0 d1x0 d3x1 d4x0 d5x0 d8x0
          ·rcases step53 T (173) with d9x0|d9x0
           ·rcases step53 w (171) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k11 8 ζ h.q.hc h.q.he.1 h.q.hi h.bi un yn lm high.eq d1x0 d3x1 d4x0 d8x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k11 9 ζ h.q.hc h.bi un ay lm high.eq high.w5 d1x0 d3x1 d4x0 d6x0 d8x0 d9x0 d10x0
           ·rcases splitGap53 h.modT (by decide) (43) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k11 10 ζ h.q.hc h.q.hi h.bi av ay lm high.eq d1x0 d3x1 d4x0 d6x0 d8x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k11 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ay lm high.eq d1x0 d4x0 d6x0 d8x0 d10x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k11 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ay high.eq d0x0 d1x0 d3x1 d4x0 d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·rcases splitGap53 h.modT (by decide) (45) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k11 13 ζ h.q.hc h.bi un ya ie high.eq high.w5 d0x0 d1x0 d3x1 d4x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k11 14 ζ h.q.hc h.bi h.pay.floor un ya ie high.eq high.w5 d0x0 d1x0 d4x0 d5x0 d6x0 d7x0
        ·rcases step53 T (168) with d7x0|d7x0
         ·rcases step53 k (106) with d8x0|d8x0
          ·exact False.elim (FQ.f7 lp8aa03c3670k6 0 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d6x0 d8x0)
          ·rcases splitGap53 h.q.hp (by decide) (44) with d9x0|d9x0
           ·rcases step53 w (173) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k11 15 ζ h.q.hc h.q.he.1 h.q.hi h.bi un high.eq d1x0 d3x1 d4x0 d5x0 d6x0 d7x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k12 0 ζ h.q.hc h.bi un ay ie high.eq high.w5 d1x0 d3x1 d4x0 d7x0 d8x0 d9x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k12 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ay high.eq high.w5 d0x0 d1x0 d3x1 d4x0 d7x0 d9x0
         ·rcases splitGap53 h.modT (by decide) (42) with d8x0|d8x0
          ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
           ·exact False.elim (FQ.f2 lp8aa03c3670k1 0 d7x0 d8x0 d9x0)
           ·rcases step53 k (106) with d10x0|d10x0
            ·exact False.elim (FQ.f7 lp8aa03c3670k6 0 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d6x0 d10x0)
            ·rcases splitGap53 h.q.hp (by decide) (44) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k12 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi ay high.eq high.w5 d1x0 d3x1 d4x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k12 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi ay high.eq high.w5 d0x0 d1x0 d3x1 d4x0 d8x0 d9x0 d11x0
          ·rcases step53 p (132) with d9x0|d9x0
           ·rcases step53 a (5) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k12 4 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ie high.eq d0x0 d1x0 d3x1 d5x0 d6x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·exact False.elim (FQ.f2 lp8aa03c3670k1 1 ay d10x0 d11x0)
             ·rcases step53 r (88) with d12x0|d12x0
              ·exact False.elim (FQ.f7 lp8aa03c3670k6 1 h.q.hv.1 hg ie high.eq high.w5 d6x0 d10x0 d12x0)
              ·rcases splitGap53 h.q.hp (by decide) (44) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k12 5 ζ h.q.hc h.bi h.pay.floor un ay ie high.eq high.w5 d0x0 d1x0 d3x1 d4x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k12 6 ζ h.q.hc h.bi h.pay.floor un ay ie high.eq high.w5 d0x0 d1x0 d4x0 d8x0 d9x0 d13x0
           ·rcases step53 k (106) with d10x0|d10x0
            ·exact False.elim (FQ.f7 lp8aa03c3670k6 0 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d6x0 d10x0)
            ·rcases step53 p (134) with d11x0|d11x0
             ·rcases step53 a (5) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k12 7 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ie high.eq d0x0 d1x0 d3x1 d5x0 d6x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d13x0|d13x0
               ·exact False.elim (FQ.f2 lp8aa03c3670k1 1 ay d12x0 d13x0)
               ·rcases step53 w (173) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k12 8 ζ h.q.hc h.bi h.pay.floor un hg ie high.eq d0x0 d3x1 d4x0 d11x0 d12x0 d13x0 d14x0
                ·rcases splitGap53 h.q.hp (by decide) (44) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k12 9 ζ h.q.hc h.bi un ie high.eq high.w5 d1x0 d3x1 d4x0 d9x0 d10x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k12 10 ζ h.q.hc h.q.he.1 h.bi h.pay.floor un ay ie high.eq high.w5 d0x0 d1x0 d4x0 d8x0 d15x0
             ·rcases step53 w (173) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k12 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi un hg d4x0 d5x0 d6x0 d8x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 h.q.hp (by decide) (44) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k12 12 ζ h.q.hc h.bi un ay ie high.eq high.w5 d1x0 d3x1 d4x0 d10x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k12 13 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ay high.eq high.w5 d0x0 d1x0 d4x0 d8x0 d11x0 d13x0
      ·exact False.elim (FQ.f1 lp8aa03c3670k0 0 d2x0 d4x4)
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k12 14 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn lm high.eq high.w2 d0x0 d1x0 d2x1 d2x2 d2x3
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact False.elim (FQ.f1 lp8aa03c3670k0 1 d2x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k12 15 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x1 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k13 0 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x1 d3x0 d4x1 d4x2 d4x3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (17) with d5x0|d5x0
       ·rcases step53 r (104) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (51) with d7x0|d7x0
         ·rcases step53 b (0) with d8x0|d8x0
          ·rcases step53 i (0) with d9x0|d9x0
           ·rcases step53 a (31) with d10x0|d10x0
            ·rcases step53 r (102) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (14) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (50) with d13x0|d13x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (13) with d14x0|d14x0
                ·rcases step53 k (109) with d15x0|d15x0
                 ·rcases splitGap53 h.q.hp (by decide) (48) with d16x0|d16x0
                  ·rcases step53 a (20) with d17x0|d17x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (9) with d18x0|d18x0
                    ·rcases splitGap53 h.q.hp (by decide) (47) with d19x0|d19x0
                     ·rcases step53 k (108) with d20x0|d20x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k13 1 ζ h.q.hc h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d4x3 d8x0 d9x0 d20x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k13 2 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay high.eq high.w5 d1x0 d3x0 d4x3 d8x0 d19x0 d20x0
                     ·exact False.elim (FQ.f9 lp8aa03c3670k8 2 h.q.hi ay high.eq d0x0 d1x0 d2x1 d3x0 d15x0 d18x0 d19x0)
                    ·rcases step53 r (96) with d19x0|d19x0
                     ·exact False.elim (FQ.f8 lp8aa03c3670k7 0 ya hg high.eq high.w5 d2x1 d3x0 d9x0 d18x0 d19x0)
                     ·exact False.elim (FQ.f5 lp8aa03c3670k4 0 high.eq d0x0 d1x0 d15x0 d17x0 d19x0)
                   ·rcases step53 p (244) with d18x0|d18x0
                    ·exact False.elim (FQ.f9 lp8aa03c3670k8 3 h.q.he.2 high.eq high.w5 d0x0 d1x0 d3x0 d4x3 d9x0 d16x0 d18x0)
                    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k13 3 ζ h.q.hc h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d3x0 d8x0 d9x0 d16x0 d17x0 d18x0
                  ·exact False.elim (FQ.f7 lp8aa03c3670k6 2 high.w5 d0x0 d1x0 d2x1 d3x0 d9x0 d15x0 d16x0)
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k13 4 ζ h.q.hc h.q.hi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x1 d3x0 d4x3 d8x0 d14x0 d15x0
                ·rcases step53 k (109) with d15x0|d15x0
                 ·exact False.elim (FQ.f9 lp8aa03c3670k8 4 ya high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d9x0 d14x0 d15x0)
                 ·rcases step53 p (196) with d16x0|d16x0
                  ·exact False.elim (FQ.f9 lp8aa03c3670k8 5 h.q.he.2 high.eq high.w5 d1x0 d3x0 d4x3 d9x0 d13x0 d15x0 d16x0)
                  ·rcases step53 w (183) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k13 5 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ya hg high.eq d3x0 d4x3 d8x0 d14x0 d15x0 d17x0
                   ·exact False.elim (FQ.f5 lp8aa03c3670k4 1 h.q.he.2 high.w5 d1x0 d9x0 d13x0 d17x0)
               ·exact False.elim (FQ.f4 lp8aa03c3670k3 0 h.q.hi d2x1 d3x0 d11x0 d13x0)
              ·rcases step53 p (181) with d13x0|d13x0
               ·rcases splitGap53 h.q.hp (by decide) (50) with d14x0|d14x0
                ·exact False.elim (FQ.f7 lp8aa03c3670k6 3 h.q.he.2 ya hg high.eq high.w5 d9x0 d12x0 d14x0)
                ·exact False.elim (FQ.f4 lp8aa03c3670k3 0 h.q.hi d2x1 d3x0 d11x0 d14x0)
               ·rcases splitGap53 h.q.hp (by decide) (50) with d14x0|d14x0
                ·exact False.elim (FQ.f7 lp8aa03c3670k6 3 h.q.he.2 ya hg high.eq high.w5 d9x0 d12x0 d14x0)
                ·exact False.elim (FQ.f4 lp8aa03c3670k3 0 h.q.hi d2x1 d3x0 d11x0 d14x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k13 6 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay high.eq d0x0 d1x0 d3x0 d4x3 d8x0 d10x0 d11x0
            ·exact False.elim (FQ.f6 lp8aa03c3670k5 0 h.q.he.2 hg high.eq high.w5 d7x0 d9x0 d10x0)
           ·exact False.elim (FQ.f3 lp8aa03c3670k2 0 h.q.he.2 d2x1 d3x0 d9x0)
          ·exact False.elim (FQ.f4 lp8aa03c3670k3 1 h.q.he.2 h.bi d2x1 d3x0 d8x0)
         ·exact False.elim (FQ.f4 lp8aa03c3670k3 2 h.q.hi d2x1 d3x0 d6x0 d7x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k13 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d3x0 d4x3 d5x0 d6x0
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 p (132) with d7x0|d7x0
         ·rcases step53 k (110) with d8x0|d8x0
          ·exact False.elim (FQ.f9 lp8aa03c3670k8 6 h.q.he.2 ya high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d5x0 d8x0)
          ·rcases splitGap53 h.q.hp (by decide) (52) with d9x0|d9x0
           ·exact False.elim (FQ.f9 lp8aa03c3670k8 7 h.q.he.2 high.eq high.w5 d1x0 d2x1 d3x0 d4x3 d7x0 d8x0 d9x0)
           ·rcases step53 i (0) with d10x0|d10x0
            ·exact False.elim (FQ.f9 lp8aa03c3670k8 8 h.pay.floor high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d7x0 d8x0 d10x0)
            ·exact False.elim (FQ.f3 lp8aa03c3670k2 0 h.q.he.2 d2x1 d3x0 d10x0)
         ·rcases step53 k (110) with d8x0|d8x0
          ·exact False.elim (FQ.f9 lp8aa03c3670k8 6 h.q.he.2 ya high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d5x0 d8x0)
          ·rcases splitGap53 h.q.hp (by decide) (52) with d9x0|d9x0
           ·exact False.elim (FQ.f8 lp8aa03c3670k7 1 h.q.he.2 ya hg high.eq high.w5 d2x1 d3x0 d5x0 d9x0)
           ·rcases step53 a (38) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k13 8 ζ h.q.hc h.q.hi h.pay.pole.1 h.pay.floor un ay high.eq d0x0 d1x0 d2x1 d3x0 d6x0 d9x0 d10x0
            ·rcases step53 p (141) with d11x0|d11x0
             ·rcases step53 e (0) with d12x0|d12x0
              ·exact False.elim (FQ.f3 lp8aa03c3670k2 1 h.q.hi d2x1 d3x0 d12x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k13 9 ζ h.q.hc h.pay.pole.1 h.pay.floor un ay high.eq high.w5 d1x0 d3x0 d6x0 d8x0 d9x0 d11x0 d12x0
             ·rcases step53 e (0) with d12x0|d12x0
              ·exact False.elim (FQ.f3 lp8aa03c3670k2 1 h.q.hi d2x1 d3x0 d12x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k13 10 ζ h.q.hc h.q.hi h.pay.pole.1 un ay high.w5 d1x0 d3x0 d6x0 d8x0 d9x0 d10x0 d11x0 d12x0
        ·exact False.elim (FQ.f4 lp8aa03c3670k3 1 h.q.he.2 h.bi d2x1 d3x0 d6x0)
     ·exact False.elim (FQ.f6 lp8aa03c3670k5 1 h.q.he.2 h.q.hi high.w2 d2x2 d3x0 d3x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k13 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay ie lm high.eq high.w5 d0x0 d1x0 d2x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k13 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay ie lm high.eq high.w5 d0x0 d1x0 d2x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k13 12 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k13 13 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp8aa03c3670k13 14 ζ h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un yn cm ie lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE6463x167tr6
