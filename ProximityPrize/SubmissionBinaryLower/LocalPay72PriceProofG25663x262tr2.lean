import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay72PriceProofG25663x262tr2
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp05e29c3bc5r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp05e29c3bc5r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp05e29c3bc5r2:FQ.R:=.le (.mul (2) (.k 512)) (.v 0)
private noncomputable def lp05e29c3bc5r3:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def lp05e29c3bc5r4:FQ.R:=.le (.k 512) (.v 0)
private noncomputable def lp05e29c3bc5r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp05e29c3bc5r6:FQ.R:=.le (.v 1) (.k 512)
private noncomputable def lp05e29c3bc5r7:FQ.R:=.le (.v 1) (.mul (2) (.k 512))
private noncomputable def lp05e29c3bc5r8:FQ.R:=.le (.v 1) (.mul (3) (.k 512))
private noncomputable def lp05e29c3bc5r9:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp05e29c3bc5r10:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp05e29c3bc5r11:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp05e29c3bc5r12:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp05e29c3bc5r13:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp05e29c3bc5r14:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp05e29c3bc5r15:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 512)
private noncomputable def lp05e29c3bc5r16:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 512))
private noncomputable def lp05e29c3bc5r17:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp05e29c3bc5r18:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp05e29c3bc5r19:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp05e29c3bc5r20:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp05e29c3bc5r21:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp05e29c3bc5r22:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 0)) (.v 3))
private noncomputable def lp05e29c3bc5r23:FQ.R:=.eq (.v 2) (.mul (2) (.k 512))
private noncomputable def lp05e29c3bc5r24:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 1)) (.v 4)) (.v 0))
private noncomputable def lp05e29c3bc5r25:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lp05e29c3bc5r26:FQ.R:=.le (.v 3) (.k 682)
private noncomputable def lp05e29c3bc5r27:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp05e29c3bc5r28:FQ.R:=.eq (.v 1) (.mul (2) (.k 512))
private noncomputable def lp05e29c3bc5r29:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 0)))
private noncomputable def lp05e29c3bc5r30:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp05e29c3bc5r31:FQ.R:=.le (.v 4) (.k 725)
private noncomputable def lp05e29c3bc5r32:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 3)
private noncomputable def lp05e29c3bc5r33:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def lp05e29c3bc5r34:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 5))
private noncomputable def lp05e29c3bc5r35:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def lp05e29c3bc5r36:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def lp05e29c3bc5r37:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 2))
private noncomputable def lp05e29c3bc5r38:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def lp05e29c3bc5r39:FQ.R:=.le (.k 512) (.v 1)
private noncomputable def lp05e29c3bc5r40:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp05e29c3bc5r41:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 512))
private noncomputable def lp05e29c3bc5r42:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 230))
private noncomputable def lp05e29c3bc5r43:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp05e29c3bc5r44:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp05e29c3bc5r45:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 512))
private noncomputable def lp05e29c3bc5r46:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 179))
private noncomputable def lp05e29c3bc5r47:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp05e29c3bc5r48:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp05e29c3bc5r49:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp05e29c3bc5r50:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp05e29c3bc5r51:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp05e29c3bc5r52:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp05e29c3bc5r53:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp05e29c3bc5r54:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp05e29c3bc5r55:FQ.R:=.eq (.v 5) (.mul (2) (.k 512))
private noncomputable def lp05e29c3bc5r56:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 340))
private noncomputable def lp05e29c3bc5r57:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lp05e29c3bc5r58:FQ.R:=.eq (.v 4) (.mul (2) (.k 512))
private noncomputable def lp05e29c3bc5r59:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp05e29c3bc5r60:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lp05e29c3bc5r61:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lp05e29c3bc5r62:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lp05e29c3bc5r63:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5)))
private noncomputable def lp05e29c3bc5r64:FQ.R:=.le (.v 6) (.k 725)
private noncomputable def lp05e29c3bc5r65:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lp05e29c3bc5r66:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lp05e29c3bc5r67:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp05e29c3bc5r68:FQ.R:=.le (.v 3) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lp05e29c3bc5r69:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp05e29c3bc5r70:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lp05e29c3bc5r71:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lp05e29c3bc5r72:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def lp05e29c3bc5r73:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 6)) (.mul (2) (.v 3)))
private noncomputable def lp05e29c3bc5r74:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp05e29c3bc5r75:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp05e29c3bc5r76:FQ.R:=.le (.add (.k 1365) (.k 1)) (.v 5)
private noncomputable def lp05e29c3bc5r77:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def lp05e29c3bc5r78:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 0) (.v 3))) (.v 4))
private noncomputable def lp05e29c3bc5r79:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 0)) (.v 1))
private noncomputable def lp05e29c3bc5r80:FQ.R:=.le (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.mul (4) (.v 6)))
private noncomputable def lp05e29c3bc5r81:FQ.R:=.le (.v 1) (.k 682)
private noncomputable def lp05e29c3bc5r82:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp05e29c3bc5r83:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp05e29c3bc5r84:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp05e29c3bc5r85:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 512)
private noncomputable def lp05e29c3bc5r86:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp05e29c3bc5r87:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 512))
private noncomputable def lp05e29c3bc5r88:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp05e29c3bc5r89:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp05e29c3bc5r90:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp05e29c3bc5r91:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp05e29c3bc5r92:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def lp05e29c3bc5r93:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp05e29c3bc5r94:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp05e29c3bc5r95:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 512))
private noncomputable def lp05e29c3bc5r96:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 512))
private noncomputable def lp05e29c3bc5r97:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 2)) (.mul (4) (.v 3))) (.k 34)) (.mul (31) (.v 4))) (.v 1)) (.v 0)) (.v 5)
private noncomputable def lp05e29c3bc5r98:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 7))
private noncomputable def lp05e29c3bc5r99:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp05e29c3bc5r100:FQ.R:=.eq (.v 6) (.k 512)
private noncomputable def lp05e29c3bc5r101:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 7)) (.v 3))) (.mul (6) (.k 512))
private noncomputable def lp05e29c3bc5r102:FQ.R:=.le (.v 5) (.k 621)
private noncomputable def lp05e29c3bc5r103:FQ.R:=.eq (.v 6) (.mul (2) (.k 512))
private noncomputable def lp05e29c3bc5r104:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 2) (.v 7)) (.v 3)))
private noncomputable def lp05e29c3bc5r105:FQ.R:=.le (.v 5) (.k 283)
private noncomputable def lp05e29c3bc5r106:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp05e29c3bc5r107:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lp05e29c3bc5r108:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lp05e29c3bc5r109:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6)))
private noncomputable def lp05e29c3bc5r110:FQ.R:=.le (.v 7) (.k 724)
private noncomputable def lp05e29c3bc5r111:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5)))
private noncomputable def lp05e29c3bc5r112:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 3)))
private noncomputable def lp05e29c3bc5r113:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp05e29c3bc5r114:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp05e29c3bc5r115:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp05e29c3bc5r116:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def lp05e29c3bc5r117:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp05e29c3bc5r118:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 512))
private noncomputable def lp05e29c3bc5r119:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 178))
private noncomputable def lp05e29c3bc5r120:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp05e29c3bc5r121:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp05e29c3bc5r122:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp05e29c3bc5r123:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 512))
private noncomputable def lp05e29c3bc5r124:FQ.R:=.le (.v 8) (.k 358)
private noncomputable def lp05e29c3bc5r125:FQ.R:=.le (.mul (2) (.add (.k 178) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp05e29c3bc5r126:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lp05e29c3bc5r127:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 179))
private noncomputable def lp05e29c3bc5r128:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp05e29c3bc5r129:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lp05e29c3bc5r130:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 1)))
private noncomputable def lp05e29c3bc5r131:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 5)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 6))) (.k 31)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 6))))) (.mul (2) (.v 8))
private noncomputable def lp05e29c3bc5r132:FQ.R:=.le (.add (.k 725) (.k 1)) (.v 5)
private noncomputable def lp05e29c3bc5r133:FQ.R:=.le (.v 8) (.k 832)
private noncomputable def lp05e29c3bc5r134:FQ.R:=.le (.v 1) (.k 1365)
private noncomputable def lp05e29c3bc5r135:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lp05e29c3bc5r136:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def lp05e29c3bc5r137:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 8) (.v 7)) (.v 4)))
private noncomputable def lp05e29c3bc5r138:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 4))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lp05e29c3bc5r139:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 7) (.v 3))
private noncomputable def lp05e29c3bc5r140:FQ.R:=.le (.v 9) (.k 355)
private noncomputable def lp05e29c3bc5r141:FQ.R:=.le (.v 10) (.k 271)
private noncomputable def lp05e29c3bc5r142:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp05e29c3bc5r143:FQ.R:=.le (.add (.v 1) (.v 2)) (.v 3)
private noncomputable def lp05e29c3bc5r144:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 7))) (.mul (2) (.v 3))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lp05e29c3bc5r145:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def lp05e29c3bc5r146:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 3)) (.v 2)) (.mul (2) (.v 1)))
private noncomputable def lp05e29c3bc5r147:FQ.R:=.le (.add (.k 725) (.k 1)) (.v 8)
private noncomputable def lp05e29c3bc5r148:FQ.R:=.le (.v 10) (.k 832)
private noncomputable def lp05e29c3bc5r149:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 4))) (.v 6)) (.v 3))) (.mul (18) (.v 9))) (.mul (10) (.v 0))) (.v 10)
private noncomputable def lp05e29c3bc5r150:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (23185061633) (.sub (.v 0) (.v 1))) (.mul (40000003000) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (4274678692) (.v 3))) (.mul (15725321708) (.sub (.v 4) (.v 5)))) (.mul (-20000000000) (.v 6))) (.mul (-3388694928) (.sub (.v 7) (.v 5)))) (.mul (411555816) (.v 8))) (.mul (473576905) (.v 9))) (.mul (704953242) (.v 10))) (.mul (40000000010) (.v 11))) (.mul (855262846) (.v 12))) (.mul (847172738) (.v 13))) (.k 0)
private noncomputable def lp05e29c3bc5r151:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp05e29c3bc5r152:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp05e29c3bc5r153:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp05e29c3bc5r154:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp05e29c3bc5r155:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp05e29c3bc5r156:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp05e29c3bc5r157:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp05e29c3bc5r158:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp05e29c3bc5r159:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp05e29c3bc5r160:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp05e29c3bc5r161:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp05e29c3bc5r162:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp05e29c3bc5r163:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def lp05e29c3bc5r164:FQ.R:=.le (.mul (0) (.k 512)) (.v 13)
private noncomputable def lp05e29c3bc5r165:FQ.R:=.le (.neg (.k 512)) (.v 12)
private noncomputable def lp05e29c3bc5r166:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp05e29c3bc5r167:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp05e29c3bc5r168:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp05e29c3bc5r169:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp05e29c3bc5r170:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp05e29c3bc5r171:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp05e29c3bc5r172:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def lp05e29c3bc5r173:FQ.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def lp05e29c3bc5r174:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 512))
private noncomputable def lp05e29c3bc5r175:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def lp05e29c3bc5r176:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp05e29c3bc5r177:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 14)
private noncomputable def lp05e29c3bc5r178:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp05e29c3bc5r179:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 512)
private noncomputable def lp05e29c3bc5r180:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp05e29c3bc5r181:FQ.R:=.le (.mul (-3) (.k 512)) (.v 13)
private noncomputable def lp05e29c3bc5r182:FQ.R:=.le (.v 10) (.k 1025)
private noncomputable def lp05e29c3bc5r183:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def lp05e29c3bc5r184:FQ.R:=.le (.add (.k 1025) (.k 1)) (.v 10)
private noncomputable def lp05e29c3bc5r185:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 256))
private noncomputable def lp05e29c3bc5r186:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp05e29c3bc5r187:FQ.R:=.le (.v 3) (.k 127)
private noncomputable def lp05e29c3bc5r188:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def lp05e29c3bc5r189:FQ.R:=.le (.mul (4) (.add (.k 256) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp05e29c3bc5r190:FQ.R:=.le (.add (.k 127) (.k 1)) (.v 3)
private noncomputable def lp05e29c3bc5r191:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp05e29c3bc5r192:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp05e29c3bc5r193:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp05e29c3bc5r194:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 14))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp05e29c3bc5r195:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp05e29c3bc5r196:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp05e29c3bc5r197:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def lp05e29c3bc5r198:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def lp05e29c3bc5r199:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp05e29c3bc5r200:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp05e29c3bc5r201:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp05e29c3bc5r202:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp05e29c3bc5r203:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def lp05e29c3bc5r204:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp05e29c3bc5r205:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp05e29c3bc5r206:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lp05e29c3bc5r207:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp05e29c3bc5r208:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp05e29c3bc5r209:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp05e29c3bc5r210:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp05e29c3bc5r211:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.v 14) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp05e29c3bc5r212:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp05e29c3bc5r213:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp05e29c3bc5r214:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp05e29c3bc5r215:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp05e29c3bc5r216:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp05e29c3bc5r217:FQ.R:=.le (.v 14) (.mul (2) (.v 4))
private noncomputable def lp05e29c3bc5r218:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp05e29c3bc5r219:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp05e29c3bc5r220:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp05e29c3bc5r221:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 512))
private noncomputable def lp05e29c3bc5r222:FQ.R:=.le (.mul (-6) (.k 512)) (.v 13)
private noncomputable def lp05e29c3bc5r223:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp05e29c3bc5r224:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (23185061633) (.sub (.v 0) (.v 1))) (.mul (40000003000) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (4274678692) (.v 3))) (.mul (15725321708) (.sub (.v 4) (.v 5)))) (.mul (-20000000000) (.v 6))) (.mul (-3388694928) (.sub (.v 7) (.v 5)))) (.mul (411555816) (.v 8))) (.mul (120) (.v 6))) (.mul (473576905) (.v 9))) (.mul (704953242) (.v 10))) (.mul (-8504087613) (.v 11))) (.mul (40000000010) (.v 12))) (.mul (855262846) (.v 13))) (.mul (847172738) (.v 14))) (.k 0)
private noncomputable def lp05e29c3bc5r225:FQ.R:=.le (.neg (.k 512)) (.v 13)
private noncomputable def lp05e29c3bc5r226:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp05e29c3bc5r227:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp05e29c3bc5r228:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def lp05e29c3bc5r229:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp05e29c3bc5r230:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp05e29c3bc5r231:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp05e29c3bc5r232:FQ.R:=.le (.mul (-6) (.k 512)) (.v 14)
private noncomputable def lp05e29c3bc5r233:FQ.R:=.le (.mul (2) (.k 512)) (.v 11)
private noncomputable def lp05e29c3bc5r234:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp05e29c3bc5r235:FQ.R:=.eq (.v 11) (.mul (3) (.k 512))
private noncomputable def lp05e29c3bc5r236:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp05e29c3bc5r237:FQ.R:=.le (.mul (4) (.k 512)) (.v 11)
private noncomputable def lp05e29c3bc5r238:FQ.R:=.le (.mul (4) (.k 512)) (.v 8)
private noncomputable def lp05e29c3bc5r239:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp05e29c3bc5r240:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def lp05e29c3bc5r241:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp05e29c3bc5r242:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def lp05e29c3bc5r243:FQ.R:=.le (.mul (4) (.k 512)) (.v 13)
private noncomputable def lp05e29c3bc5r244:FQ.R:=.le (.mul (6) (.k 512)) (.v 14)
private noncomputable def lp05e29c3bc5r245:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp05e29c3bc5r246:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp05e29c3bc5r247:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp05e29c3bc5r248:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp05e29c3bc5r249:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp05e29c3bc5r250:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def lp05e29c3bc5r251:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp05e29c3bc5r252:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 512))
private noncomputable def lp05e29c3bc5r253:FQ.R:=.le (.mul (-4) (.k 512)) (.v 14)
private noncomputable def lp05e29c3bc5r254:FQ.R:=.le (.mul (2) (.add (.k 230) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp05e29c3bc5r255:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 512))
private noncomputable def lp05e29c3bc5r256:FQ.R:=.le (.mul (0) (.k 512)) (.v 14)
private noncomputable def lp05e29c3bc5r257:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def lp05e29c3bc5r258:FQ.R:=.le (.mul (2) (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp05e29c3bc5r259:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp05e29c3bc5r260:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp05e29c3bc5r261:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def lp05e29c3bc5r262:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp05e29c3bc5r263:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp05e29c3bc5r264:FQ.R:=.le (.mul (5) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp05e29c3bc5r265:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp05e29c3bc5r266:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lp05e29c3bc5r267:FQ.R:=.le (.v 15) (.k 512)
private noncomputable def lp05e29c3bc5r268:FQ.R:=.le (.mul (2) (.k 512)) (.v 13)
private noncomputable def lp05e29c3bc5r269:FQ.R:=.le (.v 15) (.mul (2) (.k 512))
private noncomputable def lp05e29c3bc5r270:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 11)) (.k 512))
private noncomputable def lp05e29c3bc5r271:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp05e29c3bc5r272:FQ.R:=.le (.sub (.v 15) (.k 512)) (.v 13)
private noncomputable def lp05e29c3bc5r273:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) (.v 15))) (.v 14)
private noncomputable def lp05e29c3bc5r274:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lp05e29c3bc5r275:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp05e29c3bc5r276:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def lp05e29c3bc5r277:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 230))
private noncomputable def lp05e29c3bc5r278:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lp05e29c3bc5r279:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 512))
private noncomputable def lp05e29c3bc5r280:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def lp05e29c3bc5r281:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp05e29c3bc5r282:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lp05e29c3bc5r283:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 512))
private noncomputable def lp05e29c3bc5r284:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp05e29c3bc5r285:FQ.R:=.le (.mul (-3) (.k 512)) (.v 14)
private noncomputable def lp05e29c3bc5r286:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 174))
private noncomputable def lp05e29c3bc5r287:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp05e29c3bc5r288:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp05e29c3bc5r289:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp05e29c3bc5r290:FQ.R:=.le (.add (.k 621) (.k 1)) (.v 9)
private noncomputable def lp05e29c3bc5r291:FQ.R:=.le (.v 3) (.k 426)
private noncomputable def lp05e29c3bc5r292:FQ.R:=.le (.add (.k 426) (.k 1)) (.v 3)
private noncomputable def lp05e29c3bc5r293:FQ.R:=.le (.mul (4) (.add (.k 174) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp05e29c3bc5r294:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lp05e29c3bc5r295:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lp05e29c3bc5r296:FQ.R:=.le (.v 9) (.k 1653)
private noncomputable def lp05e29c3bc5r297:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lp05e29c3bc5r298:FQ.R:=.le (.add (.k 1653) (.k 1)) (.v 9)
private noncomputable def lp05e29c3bc5r299:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp05e29c3bc5r300:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp05e29c3bc5r301:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lp05e29c3bc5r302:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.k 1)
private noncomputable def lp05e29c3bc5r303:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp05e29c3bc5r304:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp05e29c3bc5r305:FQ.R:=.eq (.v 11) (.mul (2) (.k 512))
private noncomputable def lp05e29c3bc5r306:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 512))
private noncomputable def lp05e29c3bc5r307:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 512))
private noncomputable def lp05e29c3bc5r308:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp05e29c3bc5r309:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp05e29c3bc5r310:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 86))
private noncomputable def lp05e29c3bc5r311:FQ.R:=.le (.v 3) (.k 725)
private noncomputable def lp05e29c3bc5r312:FQ.R:=.le (.add (.k 725) (.k 1)) (.v 3)
private noncomputable def lp05e29c3bc5r313:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 15)
private noncomputable def lp05e29c3bc5r314:FQ.R:=.le (.v 9) (.k 283)
private noncomputable def lp05e29c3bc5r315:FQ.R:=.le (.v 10) (.k 355)
private noncomputable def lp05e29c3bc5r316:FQ.R:=.le (.add (.k 724) (.k 1)) (.v 3)
private noncomputable def lp05e29c3bc5r317:FQ.R:=.le (.add (.k 283) (.k 1)) (.v 9)
private noncomputable def lp05e29c3bc5r318:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp05e29c3bc5r319:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp05e29c3bc5r320:FQ.R:=.le (.v 9) (.k 798)
private noncomputable def lp05e29c3bc5r321:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def lp05e29c3bc5r322:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lp05e29c3bc5r323:FQ.R:=.le (.add (.k 1365) (.k 1)) (.v 7)
private noncomputable def lp05e29c3bc5r324:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lp05e29c3bc5r325:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def lp05e29c3bc5r326:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp05e29c3bc5r327:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 4)
private noncomputable def lp05e29c3bc5r328:FQ.R:=.le (.v 7) (.k 1365)
private noncomputable def lp05e29c3bc5r329:FQ.R:=.le (.add (.k 832) (.k 1)) (.v 9)
private noncomputable def lp05e29c3bc5r330:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 512))
private noncomputable def lp05e29c3bc5r331:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 512))
private noncomputable def lp05e29c3bc5r332:FQ.R:=.le (.mul (17) (.k 512)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp05e29c3bc5r333:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lp05e29c3bc5r334:FQ.R:=.le (.v 16) (.k 512)
private noncomputable def lp05e29c3bc5r335:FQ.R:=.le (.v 16) (.mul (2) (.k 512))
private noncomputable def lp05e29c3bc5r336:FQ.R:=.le (.v 16) (.mul (3) (.k 512))
private noncomputable def lp05e29c3bc5r337:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 13)
private noncomputable def lp05e29c3bc5r338:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) (.v 16))) (.v 14)
@[reducible] private noncomputable def lp05e29c3bc5c0:List FQ.C:=[⟨[lp05e29c3bc5r0,lp05e29c3bc5r1],[1,1]⟩,⟨[lp05e29c3bc5r1,lp05e29c3bc5r0],[1,1]⟩,⟨[lp05e29c3bc5r2,lp05e29c3bc5r3],[1,1]⟩]
private theorem lp05e29c3bc5k0:FQ.allOk 1 lp05e29c3bc5c0=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c1:List FQ.C:=[⟨[lp05e29c3bc5r4,lp05e29c3bc5r5,lp05e29c3bc5r6],[4,1,1]⟩,⟨[lp05e29c3bc5r4,lp05e29c3bc5r5,lp05e29c3bc5r7],[4,1,1]⟩,⟨[lp05e29c3bc5r4,lp05e29c3bc5r5,lp05e29c3bc5r8],[4,1,1]⟩,⟨[lp05e29c3bc5r9,lp05e29c3bc5r10,lp05e29c3bc5r11],[1,1,1]⟩]
private theorem lp05e29c3bc5k1:FQ.allOk 2 lp05e29c3bc5c1=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c2:List FQ.C:=[⟨[lp05e29c3bc5r12,lp05e29c3bc5r13],[1,1]⟩,⟨[lp05e29c3bc5r14,lp05e29c3bc5r15],[1,1]⟩,⟨[lp05e29c3bc5r16,lp05e29c3bc5r17],[1,1]⟩,⟨[lp05e29c3bc5r17,lp05e29c3bc5r16],[1,1]⟩,⟨[lp05e29c3bc5r9,lp05e29c3bc5r18,lp05e29c3bc5r19,lp05e29c3bc5r20],[3,1,1,2]⟩]
private theorem lp05e29c3bc5k2:FQ.allOk 3 lp05e29c3bc5c2=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c3:List FQ.C:=[⟨[lp05e29c3bc5r21,lp05e29c3bc5r22,lp05e29c3bc5r23,lp05e29c3bc5r24,lp05e29c3bc5r25,lp05e29c3bc5r26],[2,-1,-2,1,1,4]⟩,⟨[lp05e29c3bc5r27,lp05e29c3bc5r28,lp05e29c3bc5r29,lp05e29c3bc5r30,lp05e29c3bc5r31,lp05e29c3bc5r32],[4,8,1,4,4,8]⟩]
private theorem lp05e29c3bc5k3:FQ.allOk 5 lp05e29c3bc5c3=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c4:List FQ.C:=[⟨[lp05e29c3bc5r21,lp05e29c3bc5r33,lp05e29c3bc5r34,lp05e29c3bc5r35,lp05e29c3bc5r36,lp05e29c3bc5r37,lp05e29c3bc5r38],[1,1,-1,-1,1,1,3]⟩,⟨[lp05e29c3bc5r9,lp05e29c3bc5r39,lp05e29c3bc5r40,lp05e29c3bc5r41,lp05e29c3bc5r42,lp05e29c3bc5r43,lp05e29c3bc5r44],[10,12,-6,1,10,-6,2]⟩,⟨[lp05e29c3bc5r9,lp05e29c3bc5r39,lp05e29c3bc5r40,lp05e29c3bc5r45,lp05e29c3bc5r46,lp05e29c3bc5r43,lp05e29c3bc5r44],[10,12,-6,1,10,-6,2]⟩,⟨[lp05e29c3bc5r9,lp05e29c3bc5r47,lp05e29c3bc5r48,lp05e29c3bc5r49,lp05e29c3bc5r50,lp05e29c3bc5r51],[2,1,1,1,-3,1]⟩,⟨[lp05e29c3bc5r9,lp05e29c3bc5r47,lp05e29c3bc5r52,lp05e29c3bc5r53,lp05e29c3bc5r54,lp05e29c3bc5r55,lp05e29c3bc5r56],[5,3,3,3,1,-4,6]⟩,⟨[lp05e29c3bc5r9,lp05e29c3bc5r47,lp05e29c3bc5r52,lp05e29c3bc5r57,lp05e29c3bc5r58,lp05e29c3bc5r59,lp05e29c3bc5r60],[5,3,3,1,-4,3,6]⟩]
private theorem lp05e29c3bc5k4:FQ.allOk 6 lp05e29c3bc5c4=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c5:List FQ.C:=[⟨[lp05e29c3bc5r21,lp05e29c3bc5r61,lp05e29c3bc5r62,lp05e29c3bc5r23,lp05e29c3bc5r63,lp05e29c3bc5r64,lp05e29c3bc5r65],[4,4,12,8,3,12,12]⟩,⟨[lp05e29c3bc5r9,lp05e29c3bc5r66,lp05e29c3bc5r67,lp05e29c3bc5r68,lp05e29c3bc5r58,lp05e29c3bc5r69,lp05e29c3bc5r51,lp05e29c3bc5r70],[3,1,-1,1,-2,-5,-1,3]⟩,⟨[lp05e29c3bc5r71,lp05e29c3bc5r72,lp05e29c3bc5r28,lp05e29c3bc5r73,lp05e29c3bc5r74,lp05e29c3bc5r75,lp05e29c3bc5r76,lp05e29c3bc5r77],[3,18,24,1,1,7,18,9]⟩,⟨[lp05e29c3bc5r21,lp05e29c3bc5r78,lp05e29c3bc5r79,lp05e29c3bc5r80,lp05e29c3bc5r23,lp05e29c3bc5r73,lp05e29c3bc5r75,lp05e29c3bc5r81],[37,12,-1,1,-50,4,29,75]⟩]
private theorem lp05e29c3bc5k5:FQ.allOk 7 lp05e29c3bc5c5=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c6:List FQ.C:=[⟨[lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r52,lp05e29c3bc5r53,lp05e29c3bc5r82,lp05e29c3bc5r83,lp05e29c3bc5r84,lp05e29c3bc5r85,lp05e29c3bc5r86],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r52,lp05e29c3bc5r53,lp05e29c3bc5r82,lp05e29c3bc5r83,lp05e29c3bc5r84,lp05e29c3bc5r87,lp05e29c3bc5r86],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r52,lp05e29c3bc5r53,lp05e29c3bc5r82,lp05e29c3bc5r83,lp05e29c3bc5r84,lp05e29c3bc5r88,lp05e29c3bc5r86],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp05e29c3bc5r21,lp05e29c3bc5r89,lp05e29c3bc5r90,lp05e29c3bc5r53,lp05e29c3bc5r91,lp05e29c3bc5r92,lp05e29c3bc5r93,lp05e29c3bc5r94,lp05e29c3bc5r95],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp05e29c3bc5r21,lp05e29c3bc5r89,lp05e29c3bc5r90,lp05e29c3bc5r53,lp05e29c3bc5r91,lp05e29c3bc5r92,lp05e29c3bc5r93,lp05e29c3bc5r94,lp05e29c3bc5r96],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r97,lp05e29c3bc5r98,lp05e29c3bc5r99,lp05e29c3bc5r100,lp05e29c3bc5r101,lp05e29c3bc5r102,lp05e29c3bc5r65],[49,1,9,8,20,96,-18,9,379]⟩,⟨[lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r97,lp05e29c3bc5r98,lp05e29c3bc5r99,lp05e29c3bc5r103,lp05e29c3bc5r104,lp05e29c3bc5r105,lp05e29c3bc5r65],[49,1,9,8,20,96,18,9,379]⟩,⟨[lp05e29c3bc5r21,lp05e29c3bc5r89,lp05e29c3bc5r106,lp05e29c3bc5r107,lp05e29c3bc5r108,lp05e29c3bc5r58,lp05e29c3bc5r109,lp05e29c3bc5r110],[12,8,4,4,12,8,3,12]⟩,⟨[lp05e29c3bc5r71,lp05e29c3bc5r72,lp05e29c3bc5r28,lp05e29c3bc5r111,lp05e29c3bc5r112,lp05e29c3bc5r113,lp05e29c3bc5r75,lp05e29c3bc5r64],[12,36,24,9,4,4,28,36]⟩]
private theorem lp05e29c3bc5k6:FQ.allOk 8 lp05e29c3bc5c6=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c7:List FQ.C:=[⟨[lp05e29c3bc5r9,lp05e29c3bc5r47,lp05e29c3bc5r52,lp05e29c3bc5r53,lp05e29c3bc5r114,lp05e29c3bc5r115,lp05e29c3bc5r116,lp05e29c3bc5r117,lp05e29c3bc5r118,lp05e29c3bc5r119],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r90,lp05e29c3bc5r120,lp05e29c3bc5r92,lp05e29c3bc5r121,lp05e29c3bc5r122,lp05e29c3bc5r123,lp05e29c3bc5r124,lp05e29c3bc5r125],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lp05e29c3bc5r9,lp05e29c3bc5r47,lp05e29c3bc5r52,lp05e29c3bc5r53,lp05e29c3bc5r82,lp05e29c3bc5r92,lp05e29c3bc5r126,lp05e29c3bc5r123,lp05e29c3bc5r127,lp05e29c3bc5r128],[10,14,6,2,2,12,-6,1,10,6]⟩,⟨[lp05e29c3bc5r9,lp05e29c3bc5r129,lp05e29c3bc5r23,lp05e29c3bc5r130,lp05e29c3bc5r131,lp05e29c3bc5r113,lp05e29c3bc5r74,lp05e29c3bc5r132,lp05e29c3bc5r133,lp05e29c3bc5r134],[80,-20,-40,5,2,40,4,60,4,80]⟩]
private theorem lp05e29c3bc5k7:FQ.allOk 9 lp05e29c3bc5c7=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c8:List FQ.C:=[⟨[lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r135,lp05e29c3bc5r136,lp05e29c3bc5r55,lp05e29c3bc5r137,lp05e29c3bc5r138,lp05e29c3bc5r139,lp05e29c3bc5r20,lp05e29c3bc5r140,lp05e29c3bc5r141,lp05e29c3bc5r142],[105,10,105,60,120,10,1,100,153,4,1,55]⟩,⟨[lp05e29c3bc5r21,lp05e29c3bc5r143,lp05e29c3bc5r136,lp05e29c3bc5r144,lp05e29c3bc5r55,lp05e29c3bc5r137,lp05e29c3bc5r145,lp05e29c3bc5r146,lp05e29c3bc5r19,lp05e29c3bc5r147,lp05e29c3bc5r148,lp05e29c3bc5r149],[40,25,20,40,200,35,72,25,125,20,4,4]⟩]
private theorem lp05e29c3bc5k8:FQ.allOk 11 lp05e29c3bc5c8=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c9:List FQ.C:=[⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r21,lp05e29c3bc5r152,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r156,lp05e29c3bc5r157,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r160,lp05e29c3bc5r161,lp05e29c3bc5r162],[1,411555816,15521686513,80,16814941367,40000000010,473576905,704953242,12336625440,1500,12336625360,7663373140,-4274678372,855262846,847172738]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r21,lp05e29c3bc5r152,lp05e29c3bc5r47,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r156,lp05e29c3bc5r157,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r160,lp05e29c3bc5r161,lp05e29c3bc5r163,lp05e29c3bc5r164],[1,411555816,15521686513,80,16814941367,473576905,704953242,12336625440,1500,12336625360,7663373140,-4274678372,855262846,40000000010,847172738]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r154,lp05e29c3bc5r166,lp05e29c3bc5r167,lp05e29c3bc5r168,lp05e29c3bc5r169,lp05e29c3bc5r170,lp05e29c3bc5r171,lp05e29c3bc5r172,lp05e29c3bc5r173],[3,1234667448,2565788538,69555183699,50444824101,120000000030,1420730715,2114859726,26526690352,6253470536,60000000000,16736650324,37009880340,11793991281,2541518214]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r154,lp05e29c3bc5r166,lp05e29c3bc5r167,lp05e29c3bc5r168,lp05e29c3bc5r169,lp05e29c3bc5r170,lp05e29c3bc5r171,lp05e29c3bc5r172,lp05e29c3bc5r163,lp05e29c3bc5r164],[3,1234667448,2565788538,69555183699,50444824101,1420730715,2114859726,26526690352,6253470536,60000000000,16736650324,37009880340,11793991281,120000000030,2541518214]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r154,lp05e29c3bc5r166,lp05e29c3bc5r167,lp05e29c3bc5r168,lp05e29c3bc5r169,lp05e29c3bc5r170,lp05e29c3bc5r171,lp05e29c3bc5r174,lp05e29c3bc5r175],[3,1234667448,2565788538,69555183699,50444824101,120000000030,1420730715,2114859726,26526690352,6253470536,60000000000,16736650324,37009880340,9252473067,2541518214]⟩]
private theorem lp05e29c3bc5k9:FQ.allOk 14 lp05e29c3bc5c9=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c10:List FQ.C:=[⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r156,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r177,lp05e29c3bc5r178,lp05e29c3bc5r179,lp05e29c3bc5r180,lp05e29c3bc5r181,lp05e29c3bc5r182],[1,411555816,855262846,2367883025,9838765153,16814941367,40000000010,7600857730,7600857730,12399140770,2367884525,18943078100,-5804438723,473576905,847172738,1189354378]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r90,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r183,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r177,lp05e29c3bc5r179,lp05e29c3bc5r180,lp05e29c3bc5r181,lp05e29c3bc5r184,lp05e29c3bc5r185],[31,12758230296,26513148226,306444249367,544789872408,521263182377,1240000000310,9838765153,314336710854,578058178850,34049359663,-101227479189,4842118902,26262354878,149814665168,147329590274]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r90,lp05e29c3bc5r114,lp05e29c3bc5r186,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r183,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r180,lp05e29c3bc5r181,lp05e29c3bc5r187],[8,3292446528,6842102768,71141248736,123426039120,18683074836,9428241176,134519530936,320000000080,2378708756,42296974700,179416032860,-28648377183,1409906484,6777381904,4970149788]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r183,lp05e29c3bc5r156,lp05e29c3bc5r188,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r180,lp05e29c3bc5r181,lp05e29c3bc5r189,lp05e29c3bc5r190],[520,214009024320,444736679920,136196628252,8743769510840,20800000005200,239726284124,5799290627712,272394816504,5325466659584,4938335152164,-521658630897,6533706476,440529823760,340440859936,2315356928284]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r183,lp05e29c3bc5r188,lp05e29c3bc5r191,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r178,lp05e29c3bc5r179,lp05e29c3bc5r180,lp05e29c3bc5r163,lp05e29c3bc5r164],[2,823111632,1710525692,1178527147,8206359150,33629882734,594677189,2357060294,1242537447,5796115787,33025351066,10586119702,-6851459934,352476621,80000000020,1694345476]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r193,lp05e29c3bc5r188,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r178,lp05e29c3bc5r179,lp05e29c3bc5r194,lp05e29c3bc5r180,lp05e29c3bc5r181],[12,4938669792,10263154152,21089280390,5326628735,201779296404,480000000120,8230894825,28414614300,20823540600,194424494055,95788835625,-45866177116,1189354378,2114859726,10166072856]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r193,lp05e29c3bc5r188,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r178,lp05e29c3bc5r179,lp05e29c3bc5r194,lp05e29c3bc5r180,lp05e29c3bc5r163,lp05e29c3bc5r164],[12,4938669792,10263154152,21089280390,5326628735,201779296404,8230894825,28414614300,20823540600,194424494055,95788835625,-45866177116,1189354378,2114859726,480000000120,10166072856]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r193,lp05e29c3bc5r166,lp05e29c3bc5r157,lp05e29c3bc5r169,lp05e29c3bc5r179,lp05e29c3bc5r194,lp05e29c3bc5r196,lp05e29c3bc5r197,lp05e29c3bc5r30,lp05e29c3bc5r181],[3,1234667448,2565788538,50444824101,120000000030,44301081585,6761579756,10484443453,16040993434,34829542285,-20792961859,473576905,8369583727,51404735160,85170448715,2541518214]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r47,lp05e29c3bc5r195,lp05e29c3bc5r193,lp05e29c3bc5r166,lp05e29c3bc5r157,lp05e29c3bc5r169,lp05e29c3bc5r179,lp05e29c3bc5r194,lp05e29c3bc5r196,lp05e29c3bc5r197,lp05e29c3bc5r30,lp05e29c3bc5r163,lp05e29c3bc5r164],[3,1234667448,2565788538,50444824101,44301081585,6761579756,10484443453,16040993434,34829542285,-20792961859,473576905,8369583727,51404735160,85170448715,120000000030,2541518214]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r179,lp05e29c3bc5r194,lp05e29c3bc5r197,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r181],[3,1234667448,2565788538,25512532734,50444824101,120000000030,2114859726,-20792961859,473576905,51404735160,119999991000,44301081585,37009880340,57632115475,111404736360,2541518214]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r155,lp05e29c3bc5r179,lp05e29c3bc5r194,lp05e29c3bc5r197,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r163,lp05e29c3bc5r164],[3,1234667448,2565788538,25512532734,50444824101,2114859726,-20792961859,473576905,51404735160,119999991000,44301081585,37009880340,57632115475,111404736360,120000000030,2541518214]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r21,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r202,lp05e29c3bc5r181,lp05e29c3bc5r203],[2,823111632,1710525692,7103650575,1681607916,14207310950,33629882734,80000000020,11342222270,994404510,43741361540,-6873108396,9932315786,473576905,1694345476,4735769050]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r90,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r169,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r181,lp05e29c3bc5r204],[2,823111632,1710525692,30474367924,1065352114,5730177360,33629882734,80000000020,4735769050,12336626780,3054161134,43741361540,-6873108396,10926720296,1694345476,473576905]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r155,lp05e29c3bc5r156,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r178,lp05e29c3bc5r179,lp05e29c3bc5r181,lp05e29c3bc5r205],[2,823111632,1710525692,12680223583,3054161134,33629882734,80000000020,4735769050,1409906484,5730177360,15201715460,23271200973,1527084367,-6873108396,1694345476,473576905]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r206,lp05e29c3bc5r202,lp05e29c3bc5r181,lp05e29c3bc5r207],[30,12346674480,25657885380,317562422480,45812417010,504448241010,1200000000300,63578473425,121470928275,459826819010,-103096625940,42429876165,98146802045,420400079,25415182140,6683253496]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r155,lp05e29c3bc5r156,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r181,lp05e29c3bc5r208],[12,4938669792,10263154152,85552879598,18324966804,9162506202,201779296404,480000000120,18943076200,8459438904,16056051756,82047786558,148789712040,-41238650376,10166072856,473576905]⟩]
private theorem lp05e29c3bc5k10:FQ.allOk 15 lp05e29c3bc5c10=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c11:List FQ.C:=[⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r181,lp05e29c3bc5r209],[24,9877339584,20526308304,171105759196,36649933608,56211164804,403558592808,960000000240,18943076200,21830100644,126209420716,335465576480,-82477300752,4911222836,20332145712,473576905]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r90,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r202,lp05e29c3bc5r163,lp05e29c3bc5r164],[2,823111632,1710525692,6109246065,1065352114,3054161134,5730177360,33629882734,4735769050,12336626780,43741361540,-6873108396,10926720296,473576905,80000000020,1694345476]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r21,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r210,lp05e29c3bc5r203],[2,823111632,1710525692,27420206790,1681607916,15201715460,33629882734,80000000020,12336626780,43741361540,-6873108396,10926720296,1988809020,1694345476,473576905,4735769050]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r90,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r181,lp05e29c3bc5r204],[2,823111632,1710525692,27420206790,1065352114,3054161134,5730177360,33629882734,80000000020,4735769050,12336626780,43741361540,-6873108396,10926720296,1694345476,473576905]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r74,lp05e29c3bc5r205],[2,823111632,1710525692,3054161134,15201715460,33629882734,80000000020,4735769050,12336626780,24798285340,-6873108396,10926720296,27349262186,1694345476,994407510,473576905]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r206,lp05e29c3bc5r211,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r207],[20,8231116320,17105256920,32868759545,157334647200,336298827340,800000000200,123366267800,264798932560,-68731083960,109267202960,25224118740,1527080567,270402074880,16943454760,3208688483]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r208],[12,4938669792,10263154152,3505093040,18324966804,91210292760,201779296404,480000000120,18943076200,74019760680,148789712040,-41238650376,65560321776,164095573116,10166072856,473576905]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r209],[24,9877339584,20526308304,44896338480,36649933608,182420585520,403558592808,960000000240,18943076200,148039521360,335465576480,-82477300752,131120643552,252418841432,20332145712,473576905]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r74,lp05e29c3bc5r212,lp05e29c3bc5r203],[2,823111632,1710525692,1681607916,24673253560,33629882734,80000000020,12336626780,24798285340,-6873108396,10926720296,30403423320,1694345476,994407510,473576905,4735769050]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r74,lp05e29c3bc5r213,lp05e29c3bc5r205],[20,8231116320,17105256920,182558765940,336298827340,800000000200,77899301840,123366267800,186899630720,-68731083960,109267202960,426200678560,16943454760,71027297780,1527080567,3208688483]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r211,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r74,lp05e29c3bc5r214],[4,1646223264,3421051384,3363215832,39874969020,67259765468,160000000040,24673253560,49596570680,-13746216792,21853440592,473576905,60806846640,3388690952,4356699545,473576905]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r21,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r215,lp05e29c3bc5r203],[12,4938669792,10263154152,3505093040,618109396,129096445160,201779296404,480000000120,74019760680,148789712040,-41238650376,65560321776,182420539920,10166072856,473576905,18943076200]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r216],[24,9877339584,20526308304,44896338480,36649933608,182420585520,403558592808,960000000240,18943076200,148039521360,335465576480,-82477300752,131120643552,252418841432,20332145712,473576905]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r21,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r217,lp05e29c3bc5r210],[2,823111632,1710525692,27420206790,1681607916,5730177360,33629882734,80000000020,12336626780,43741361540,-6873108396,10926720296,1988809020,1694345476,4735769050,473576905]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r157,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r217,lp05e29c3bc5r212],[2,823111632,1710525692,687200406,14207307950,33629882734,80000000020,11839423025,994407510,24798285340,-6873108396,10429516541,30403423320,1694345476,4735769050,473576905]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r114,lp05e29c3bc5r186,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r211,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r214],[50,20577790800,42763142300,7186601540,437443319120,26140197270,840747068350,2000000000500,308415669500,654810729860,-171827709900,273168007400,5484041358,690378390280,42358636900,6355381267]⟩]
private theorem lp05e29c3bc5k11:FQ.allOk 15 lp05e29c3bc5c11=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c12:List FQ.C:=[⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r21,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r217,lp05e29c3bc5r215],[12,4938669792,10263154152,3505093040,618109396,91210292760,201779296404,480000000120,74019760680,148789712040,-41238650376,65560321776,182420539920,10166072856,18943076200,473576905]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r177,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r206,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r217,lp05e29c3bc5r216],[24,9877339584,20526308304,173567156816,403558592808,960000000240,148039521360,290569238000,13594740536,-82477300752,131120643552,8853428704,378861452000,20332145712,50244674144,473576905]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r47,lp05e29c3bc5r195,lp05e29c3bc5r193,lp05e29c3bc5r166,lp05e29c3bc5r157,lp05e29c3bc5r169,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r211,lp05e29c3bc5r30,lp05e29c3bc5r163,lp05e29c3bc5r164],[4,1646223264,3421051384,67259765468,28414614300,22304447638,11152223819,27042059482,14207305550,11710418280,-13746216792,8332410851,947153810,122371845890,160000000040,3388690952]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r179,lp05e29c3bc5r211,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r113,lp05e29c3bc5r181],[2,823111632,1710525692,26479893256,33629882734,80000000020,1409906484,-6873108396,473576905,79999994000,14207307150,24673253560,37632115475,58943077000,5855209140,1694345476]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r155,lp05e29c3bc5r179,lp05e29c3bc5r211,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r113,lp05e29c3bc5r163,lp05e29c3bc5r164],[2,823111632,1710525692,26479893256,33629882734,1409906484,-6873108396,473576905,79999994000,14207307150,24673253560,37632115475,58943077000,5855209140,80000000020,1694345476]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r188,lp05e29c3bc5r169,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r206,lp05e29c3bc5r218,lp05e29c3bc5r181],[2,823111632,1710525692,3894962092,33629882734,80000000020,4238564895,1681600316,840799358,5575661411,31215654706,-6873108396,2828658411,6262853417,473576905,1694345476]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r166,lp05e29c3bc5r188,lp05e29c3bc5r169,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r206,lp05e29c3bc5r218,lp05e29c3bc5r163,lp05e29c3bc5r164],[2,823111632,1710525692,3894962092,33629882734,4238564895,1681600316,840799358,5575661411,31215654706,-6873108396,2828658411,6262853417,473576905,80000000020,1694345476]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r169,lp05e29c3bc5r159,lp05e29c3bc5r178,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r204],[2,823111632,1710525692,5730177360,33629882734,80000000020,4735769050,12336626780,3054161134,13266993616,30474367924,-6873108396,10926720296,59883383734,1694345476,473576905]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r169,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r205],[2,823111632,1710525692,2059753624,15201715460,33629882734,80000000020,4735769050,12336626780,994407510,24798285340,-6873108396,10926720296,27349262186,1694345476,473576905]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r219,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r207],[22,9054227952,18815782612,67201706715,19388465324,167218870060,369928710074,880000000220,135702894580,310667291140,-75604192356,120193923256,1420730715,239276886396,18637800236,3788615240]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r157,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r212,lp05e29c3bc5r203],[2,823111632,1710525692,687200406,23678846050,33629882734,80000000020,11839423025,994407510,24798285340,-6873108396,10429516541,30403423320,1694345476,473576905,4735769050]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r219,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r214],[22,9054227952,18815782612,67201706715,19388465324,167218870060,369928710074,880000000220,135702894580,310667291140,-75604192356,120193923256,1420730715,239276886396,18637800236,3788615240]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r157,lp05e29c3bc5r169,lp05e29c3bc5r179,lp05e29c3bc5r194,lp05e29c3bc5r196,lp05e29c3bc5r219,lp05e29c3bc5r30,lp05e29c3bc5r163,lp05e29c3bc5r164],[15,6173337240,12828942690,39015476030,252224120505,195803040345,35518267875,114012865950,130848507465,-48276346205,654393353,24943969245,2570236758,469151447535,600000000150,12707591070]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r179,lp05e29c3bc5r219,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r181,lp05e29c3bc5r210],[12,4938669792,10263154152,185055093656,201779296404,480000000120,8459438904,-41238650376,2187068077,493087831060,181509379690,148039521360,196344991965,441141185080,10166072856,654393353]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r179,lp05e29c3bc5r219,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r181,lp05e29c3bc5r212],[8,3292446528,6842102768,105919573024,134519530936,320000000080,5639625936,-27492433584,1239914267,319999976000,105737074890,98693014240,134168628075,272281011620,6777381904,654393353]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r179,lp05e29c3bc5r219,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r181,lp05e29c3bc5r214],[12,4938669792,10263154152,158879359536,201779296404,480000000120,8459438904,-41238650376,2187068077,479999964000,155333645570,148039521360,196344991965,401877583900,10166072856,654393353]⟩]
private theorem lp05e29c3bc5k12:FQ.allOk 15 lp05e29c3bc5c12=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c13:List FQ.C:=[⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r179,lp05e29c3bc5r219,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r181,lp05e29c3bc5r215],[48,19754679168,41052616608,622429571084,807117185616,1920000000480,33837755616,-164954601504,7439485602,1919999856000,621334582280,592158085440,791923901390,1607510335600,40664291424,654393353]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r179,lp05e29c3bc5r219,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r181,lp05e29c3bc5r216],[104,42801804864,88947335984,1376954449312,1748753902168,4160000001040,73315137168,-357401636592,16773278824,4159999688000,1368038040040,1283009185120,1734376264680,3526565284000,88105964752,654393353]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r155,lp05e29c3bc5r179,lp05e29c3bc5r194,lp05e29c3bc5r219,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r163,lp05e29c3bc5r164],[15,6173337240,12828942690,178967398830,252224120505,10574298630,-48276346205,654393353,2570236758,599999955000,195803040345,185049401700,283876849445,505618946640,600000000150,12707591070]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r193,lp05e29c3bc5r166,lp05e29c3bc5r169,lp05e29c3bc5r159,lp05e29c3bc5r178,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r204],[2,823111632,1710525692,33629882734,80000000020,4735769050,5730177360,12336626780,3054161134,7536816256,36204545284,-6873108396,10926720296,71343738454,1694345476,473576905]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r220,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r207],[4,1646223264,3421051384,13639222845,6108322268,30403430920,67259765468,160000000040,24673253560,59068108780,-13746216792,21853440592,284146143,35755448172,3388690952,663007667]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r179,lp05e29c3bc5r196,lp05e29c3bc5r220,lp05e29c3bc5r30,lp05e29c3bc5r181,lp05e29c3bc5r214],[4,1646223264,3421051384,13639222845,6108322268,30403430920,67259765468,160000000040,24673253560,59068108780,-13746216792,21853440592,284146143,35755448172,3388690952,663007667]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r157,lp05e29c3bc5r169,lp05e29c3bc5r179,lp05e29c3bc5r194,lp05e29c3bc5r196,lp05e29c3bc5r220,lp05e29c3bc5r30,lp05e29c3bc5r163,lp05e29c3bc5r164],[6,2469334896,5131577076,10037344103,100889648202,88602163170,14207307150,45605146380,57479876502,-20167284068,90408224,9977587698,1285118379,182520105498,240000000060,5083036428]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r179,lp05e29c3bc5r220,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r181,lp05e29c3bc5r210],[10,4115558160,8552628460,139632124200,168149413670,400000000100,7049532420,-34365541980,2187068077,403616298960,154902929870,123366267800,180023837215,382198108080,8471727380,180816448]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r179,lp05e29c3bc5r220,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r181,lp05e29c3bc5r212],[6,2469334896,5131577076,79439679768,100889648202,240000000060,4229719452,-20619325188,1239914267,239999982000,88602163170,74019760680,108375935225,222809472720,5083036428,180816448]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r179,lp05e29c3bc5r220,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r181,lp05e29c3bc5r214],[10,4115558160,8552628460,132399466280,168149413670,400000000100,7049532420,-34365541980,2187068077,399999970000,147670271950,123366267800,180023837215,371349121200,8471727380,180816448]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r179,lp05e29c3bc5r220,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r181,lp05e29c3bc5r215],[18,7408004688,15394731228,236510874824,302668944606,720000000180,12689158356,-61857975564,3719742801,719999946000,263998325030,222059282040,323319641195,664812089200,15249109284,90408224]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r179,lp05e29c3bc5r220,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r181,lp05e29c3bc5r216],[10,4115558160,8552628460,132399466280,168149413670,400000000100,7049532420,-34365541980,2096659853,399999970000,147670271950,123366267800,180475878335,371349121200,8471727380,22602056]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r155,lp05e29c3bc5r179,lp05e29c3bc5r194,lp05e29c3bc5r220,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r163,lp05e29c3bc5r164],[6,2469334896,5131577076,76727433048,100889648202,4229719452,-20167284068,90408224,1285118379,239999982000,88602163170,74019760680,113122366985,222809472720,240000000060,5083036428]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r183,lp05e29c3bc5r188,lp05e29c3bc5r191,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r178,lp05e29c3bc5r221,lp05e29c3bc5r180,lp05e29c3bc5r222],[2,823111632,1710525692,1178527147,8206359150,33629882734,80000000020,594677189,2357060294,1242537447,5796115787,33025351066,10586119702,-6851459934,352476621,1694345476]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r193,lp05e29c3bc5r188,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r178,lp05e29c3bc5r221,lp05e29c3bc5r194,lp05e29c3bc5r180,lp05e29c3bc5r222],[12,4938669792,10263154152,21089280390,5326628735,201779296404,480000000120,8230894825,28414614300,20823540600,194424494055,95788835625,-45866177116,1189354378,2114859726,10166072856]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r193,lp05e29c3bc5r166,lp05e29c3bc5r157,lp05e29c3bc5r169,lp05e29c3bc5r221,lp05e29c3bc5r194,lp05e29c3bc5r196,lp05e29c3bc5r197,lp05e29c3bc5r30,lp05e29c3bc5r222],[3,1234667448,2565788538,50444824101,120000000030,44301081585,6761579756,10484443453,16040993434,34829542285,-20792961859,473576905,8369583727,51404735160,85170448715,2541518214]⟩]
private theorem lp05e29c3bc5k13:FQ.allOk 15 lp05e29c3bc5c13=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c14:List FQ.C:=[⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r221,lp05e29c3bc5r194,lp05e29c3bc5r197,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r222],[3,1234667448,2565788538,25512532734,50444824101,120000000030,2114859726,-20792961859,473576905,51404735160,119999991000,44301081585,37009880340,57632115475,111404736360,2541518214]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r90,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r221,lp05e29c3bc5r196,lp05e29c3bc5r202,lp05e29c3bc5r222],[2,823111632,1710525692,6109246065,1065352114,3054161134,5730177360,33629882734,80000000020,4735769050,12336626780,43741361540,-6873108396,10926720296,473576905,1694345476]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r193,lp05e29c3bc5r166,lp05e29c3bc5r157,lp05e29c3bc5r169,lp05e29c3bc5r159,lp05e29c3bc5r221,lp05e29c3bc5r196,lp05e29c3bc5r211,lp05e29c3bc5r30,lp05e29c3bc5r222],[4,1646223264,3421051384,67259765468,160000000040,28414614300,22304447638,11152223819,27042059482,14207305550,11710418280,-13746216792,8332410851,947153810,122371845890,3388690952]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r221,lp05e29c3bc5r211,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r113,lp05e29c3bc5r222],[2,823111632,1710525692,26479893256,33629882734,80000000020,1409906484,-6873108396,473576905,79999994000,14207307150,24673253560,37632115475,58943077000,5855209140,1694345476]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r188,lp05e29c3bc5r169,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r221,lp05e29c3bc5r196,lp05e29c3bc5r206,lp05e29c3bc5r218,lp05e29c3bc5r222],[2,823111632,1710525692,3894962092,33629882734,80000000020,4238564895,1681600316,840799358,5575661411,31215654706,-6873108396,2828658411,6262853417,473576905,1694345476]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r157,lp05e29c3bc5r169,lp05e29c3bc5r221,lp05e29c3bc5r194,lp05e29c3bc5r196,lp05e29c3bc5r219,lp05e29c3bc5r30,lp05e29c3bc5r222],[15,6173337240,12828942690,39015476030,252224120505,600000000150,195803040345,35518267875,114012865950,130848507465,-48276346205,654393353,24943969245,2570236758,469151447535,12707591070]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r221,lp05e29c3bc5r194,lp05e29c3bc5r219,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r222],[15,6173337240,12828942690,178967398830,252224120505,600000000150,10574298630,-48276346205,654393353,2570236758,599999955000,195803040345,185049401700,283876849445,505618946640,12707591070]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r157,lp05e29c3bc5r169,lp05e29c3bc5r221,lp05e29c3bc5r194,lp05e29c3bc5r196,lp05e29c3bc5r220,lp05e29c3bc5r30,lp05e29c3bc5r222],[6,2469334896,5131577076,10037344103,100889648202,240000000060,88602163170,14207307150,45605146380,57479876502,-20167284068,90408224,9977587698,1285118379,182520105498,5083036428]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r221,lp05e29c3bc5r194,lp05e29c3bc5r220,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r222],[6,2469334896,5131577076,76727433048,100889648202,240000000060,4229719452,-20167284068,90408224,1285118379,239999982000,88602163170,74019760680,113122366985,222809472720,5083036428]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r183,lp05e29c3bc5r188,lp05e29c3bc5r191,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r178,lp05e29c3bc5r223,lp05e29c3bc5r180,lp05e29c3bc5r222],[2,823111632,1710525692,1178527147,8206359150,33629882734,80000000020,594677189,2357060294,1242537447,5796115787,33025351066,10586119702,6851459934,352476621,1694345476]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r90,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r177,lp05e29c3bc5r223,lp05e29c3bc5r194,lp05e29c3bc5r180,lp05e29c3bc5r222],[6,2469334896,5131577076,36675316825,67374221325,10544640195,13882415355,100889648202,240000000060,31722731025,116692050540,14207307150,22933088558,594677189,1057429863,5083036428]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r193,lp05e29c3bc5r166,lp05e29c3bc5r157,lp05e29c3bc5r169,lp05e29c3bc5r223,lp05e29c3bc5r194,lp05e29c3bc5r196,lp05e29c3bc5r197,lp05e29c3bc5r30,lp05e29c3bc5r222],[3,1234667448,2565788538,50444824101,120000000030,44301081585,6761579756,10484443453,16040993434,34829542285,20792961859,473576905,8369583727,51404735160,85170448715,2541518214]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r223,lp05e29c3bc5r194,lp05e29c3bc5r197,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r222],[3,1234667448,2565788538,25512532734,50444824101,120000000030,2114859726,20792961859,473576905,51404735160,119999991000,44301081585,37009880340,57632115475,111404736360,2541518214]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r176,lp05e29c3bc5r90,lp05e29c3bc5r192,lp05e29c3bc5r114,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r159,lp05e29c3bc5r223,lp05e29c3bc5r196,lp05e29c3bc5r202,lp05e29c3bc5r222],[2,823111632,1710525692,6109246065,1065352114,3054161134,5730177360,33629882734,80000000020,4735769050,12336626780,43741361540,6873108396,10926720296,473576905,1694345476]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r193,lp05e29c3bc5r166,lp05e29c3bc5r157,lp05e29c3bc5r169,lp05e29c3bc5r159,lp05e29c3bc5r223,lp05e29c3bc5r196,lp05e29c3bc5r211,lp05e29c3bc5r30,lp05e29c3bc5r222],[4,1646223264,3421051384,67259765468,160000000040,28414614300,22304447638,11152223819,27042059482,14207305550,11710418280,13746216792,8332410851,947153810,122371845890,3388690952]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r223,lp05e29c3bc5r211,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r113,lp05e29c3bc5r222],[2,823111632,1710525692,26479893256,33629882734,80000000020,1409906484,6873108396,473576905,79999994000,14207307150,24673253560,37632115475,58943077000,5855209140,1694345476]⟩]
private theorem lp05e29c3bc5k14:FQ.allOk 15 lp05e29c3bc5c14=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c15:List FQ.C:=[⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r166,lp05e29c3bc5r188,lp05e29c3bc5r169,lp05e29c3bc5r158,lp05e29c3bc5r159,lp05e29c3bc5r223,lp05e29c3bc5r196,lp05e29c3bc5r206,lp05e29c3bc5r218,lp05e29c3bc5r222],[2,823111632,1710525692,3894962092,33629882734,80000000020,4238564895,1681600316,840799358,5575661411,31215654706,6873108396,2828658411,6262853417,473576905,1694345476]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r157,lp05e29c3bc5r169,lp05e29c3bc5r223,lp05e29c3bc5r194,lp05e29c3bc5r196,lp05e29c3bc5r219,lp05e29c3bc5r30,lp05e29c3bc5r222],[15,6173337240,12828942690,39015476030,252224120505,600000000150,195803040345,35518267875,114012865950,130848507465,48276346205,654393353,24943969245,2570236758,469151447535,12707591070]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r223,lp05e29c3bc5r194,lp05e29c3bc5r219,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r222],[15,6173337240,12828942690,178967398830,252224120505,600000000150,10574298630,48276346205,654393353,2570236758,599999955000,195803040345,185049401700,283876849445,505618946640,12707591070]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r195,lp05e29c3bc5r166,lp05e29c3bc5r157,lp05e29c3bc5r169,lp05e29c3bc5r223,lp05e29c3bc5r194,lp05e29c3bc5r196,lp05e29c3bc5r220,lp05e29c3bc5r30,lp05e29c3bc5r222],[6,2469334896,5131577076,10037344103,100889648202,240000000060,88602163170,14207307150,45605146380,57479876502,20167284068,90408224,9977587698,1285118379,182520105498,5083036428]⟩,⟨[lp05e29c3bc5r150,lp05e29c3bc5r151,lp05e29c3bc5r165,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r153,lp05e29c3bc5r155,lp05e29c3bc5r223,lp05e29c3bc5r194,lp05e29c3bc5r220,lp05e29c3bc5r69,lp05e29c3bc5r198,lp05e29c3bc5r199,lp05e29c3bc5r200,lp05e29c3bc5r201,lp05e29c3bc5r222],[6,2469334896,5131577076,76727433048,100889648202,240000000060,4229719452,20167284068,90408224,1285118379,239999982000,88602163170,74019760680,113122366985,222809472720,5083036428]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r226,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r167,lp05e29c3bc5r228,lp05e29c3bc5r163,lp05e29c3bc5r229,lp05e29c3bc5r230],[1,855262846,19999999880,30848411573,27663354316,7663361692,16814945343,3976,40000000010,473576905,704953242,12336626780,411555816,16580729715,12336630756,847172738]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r167,lp05e29c3bc5r228,lp05e29c3bc5r163,lp05e29c3bc5r231,lp05e29c3bc5r179,lp05e29c3bc5r229,lp05e29c3bc5r232],[3,2565788538,112336615820,54228426259,58108197721,7663373620,120000000030,1420730715,2114859726,37009880340,1234667448,65068912529,52336616180,625677791,44673253960,2541518214]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r167,lp05e29c3bc5r179,lp05e29c3bc5r229,lp05e29c3bc5r233,lp05e29c3bc5r234,lp05e29c3bc5r232],[3,2565788538,59999999640,54228426259,52336616180,58108197721,7663373620,120000000030,1420730715,2114859726,37009880340,625677791,44673253960,65068912529,-1234667448,2541518214]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r167,lp05e29c3bc5r179,lp05e29c3bc5r229,lp05e29c3bc5r235,lp05e29c3bc5r236,lp05e29c3bc5r232],[3,2565788538,59999999640,54228426259,52336616180,58108197721,7663373620,120000000030,1420730715,2114859726,37009880340,625677791,44673253960,-64657356713,411555816,2541518214]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r167,lp05e29c3bc5r179,lp05e29c3bc5r229,lp05e29c3bc5r237,lp05e29c3bc5r238,lp05e29c3bc5r232],[3,2565788538,59999999640,54228426259,52336616180,58108197721,7663373620,120000000030,1420730715,2114859726,37009880340,625677791,44673253960,63834245081,1234667448,2541518214]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r167,lp05e29c3bc5r228,lp05e29c3bc5r239,lp05e29c3bc5r240,lp05e29c3bc5r221,lp05e29c3bc5r162,lp05e29c3bc5r232],[3,39604341071,98901680219,52336616180,58108197721,7663373620,120000000030,1420730715,2114859726,37009880340,1234667448,24277595391,20395658569,625677791,2565788538,2541518214]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r156,lp05e29c3bc5r168,lp05e29c3bc5r157,lp05e29c3bc5r241,lp05e29c3bc5r242,lp05e29c3bc5r243,lp05e29c3bc5r244,lp05e29c3bc5r30,lp05e29c3bc5r113],[1,411555816,3185061233,16814941367,40000000010,473576905,704953242,7663373620,520,19999999880,-4274678172,8504087613,855262846,847172738,39999997000,7663373100]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r193,lp05e29c3bc5r245,lp05e29c3bc5r242,lp05e29c3bc5r243,lp05e29c3bc5r244,lp05e29c3bc5r30,lp05e29c3bc5r246,lp05e29c3bc5r199],[3,1234667448,46370121706,56856842139,6412018038,120000000030,1420730715,2114859726,13629877934,16773043595,25512262839,2565788538,2541518214,27259744468,46565064039,37009880340]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r168,lp05e29c3bc5r191,lp05e29c3bc5r241,lp05e29c3bc5r242,lp05e29c3bc5r243,lp05e29c3bc5r244,lp05e29c3bc5r30,lp05e29c3bc5r247,lp05e29c3bc5r248],[1,411555816,19999999880,3185061233,16814941367,40000000010,473576905,7663373620,12336626780,3388694928,8504087613,855262846,847172738,39999997000,20000000400,704953242]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r241,lp05e29c3bc5r242,lp05e29c3bc5r243,lp05e29c3bc5r244,lp05e29c3bc5r69,lp05e29c3bc5r199,lp05e29c3bc5r249,lp05e29c3bc5r250],[1,411555816,7663373100,23185061633,16814941367,40000000010,473576905,704953242,3388694928,8504087613,855262846,847172738,39999997000,12336626780,12336626780,7663373620]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r251,lp05e29c3bc5r166,lp05e29c3bc5r242,lp05e29c3bc5r252,lp05e29c3bc5r253,lp05e29c3bc5r254,lp05e29c3bc5r30],[3,1234667448,2565788538,15326745680,46565064039,58108197721,7663373620,120000000030,1420730715,32780160888,2114859726,25512262839,625677791,2541518214,44673253960,89346496520]⟩]
private theorem lp05e29c3bc5k15:FQ.allOk 15 lp05e29c3bc5c15=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c16:List FQ.C:=[⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r242,lp05e29c3bc5r255,lp05e29c3bc5r256,lp05e29c3bc5r30,lp05e29c3bc5r199,lp05e29c3bc5r257],[3,1234667448,2565788538,59999999640,46565064039,58108197721,7663373620,120000000030,1420730715,2114859726,25512262839,625677791,2541518214,89346496520,37009880340,44673253960]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r167,lp05e29c3bc5r231,lp05e29c3bc5r242,lp05e29c3bc5r255,lp05e29c3bc5r256,lp05e29c3bc5r258],[3,1234667448,2565788538,67663361860,98901680219,58108197721,7663373620,120000000030,1420730715,2114859726,37009880340,52336616180,25512262839,625677791,2541518214,44673253960]⟩]
private theorem lp05e29c3bc5k16:FQ.allOk 15 lp05e29c3bc5c16=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c17:List FQ.C:=[⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r156,lp05e29c3bc5r259,lp05e29c3bc5r228,lp05e29c3bc5r163,lp05e29c3bc5r260,lp05e29c3bc5r261,lp05e29c3bc5r230],[1,855262846,19999999880,15521684213,8934646992,22347616171,5532674804,40000000010,473576905,704953242,14467325596,8934650792,411555816,9776769787,850494991,8934650792,847172738]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r156,lp05e29c3bc5r259,lp05e29c3bc5r228,lp05e29c3bc5r163,lp05e29c3bc5r231,lp05e29c3bc5r179,lp05e29c3bc5r261,lp05e29c3bc5r232],[1,855262846,28934646872,15521684213,22347616171,5532674804,40000000010,473576905,704953242,14467325596,8934650792,411555816,9776769787,8934646992,1697667729,8934650792,847172738]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r156,lp05e29c3bc5r259,lp05e29c3bc5r179,lp05e29c3bc5r261,lp05e29c3bc5r233,lp05e29c3bc5r234,lp05e29c3bc5r232],[1,855262846,19999999880,15521684213,8934646992,22347616171,5532674804,40000000010,473576905,704953242,14467325596,8934650792,1697667729,8934650792,9776769787,-411555816,847172738]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r156,lp05e29c3bc5r259,lp05e29c3bc5r179,lp05e29c3bc5r261,lp05e29c3bc5r235,lp05e29c3bc5r236,lp05e29c3bc5r232],[1,855262846,19999999880,15521684213,8934646992,22347616171,5532674804,40000000010,473576905,704953242,14467325596,8934650792,1697667729,8934650792,-9639584515,137185272,847172738]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r156,lp05e29c3bc5r259,lp05e29c3bc5r231,lp05e29c3bc5r179,lp05e29c3bc5r261,lp05e29c3bc5r237,lp05e29c3bc5r238,lp05e29c3bc5r232],[1,855262846,28934646872,15521684213,22347616171,5532674804,40000000010,473576905,704953242,14467325596,8934650792,8934646992,1697667729,8934650792,9365213971,411555816,847172738]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r155,lp05e29c3bc5r262,lp05e29c3bc5r167,lp05e29c3bc5r259,lp05e29c3bc5r228,lp05e29c3bc5r239,lp05e29c3bc5r240,lp05e29c3bc5r263,lp05e29c3bc5r223,lp05e29c3bc5r232],[1,855262846,17176635612,37114701608,28610524030,16814941367,40000000010,704953242,473576905,10915896065,473576905,411555816,8092531797,2349787363,13346296480,2015823483,847172738]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r155,lp05e29c3bc5r262,lp05e29c3bc5r167,lp05e29c3bc5r259,lp05e29c3bc5r228,lp05e29c3bc5r239,lp05e29c3bc5r240,lp05e29c3bc5r263,lp05e29c3bc5r264,lp05e29c3bc5r232],[1,855262846,17176635612,37114701608,28610524030,16814941367,40000000010,704953242,473576905,10915896065,473576905,411555816,8092531797,2349787363,13346296480,2015823483,847172738]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r155,lp05e29c3bc5r262,lp05e29c3bc5r167,lp05e29c3bc5r259,lp05e29c3bc5r228,lp05e29c3bc5r239,lp05e29c3bc5r240,lp05e29c3bc5r263,lp05e29c3bc5r265,lp05e29c3bc5r232],[1,855262846,17176635612,37114701608,28610524030,16814941367,40000000010,704953242,473576905,10915896065,473576905,411555816,8092531797,2349787363,13346296480,2015823483,847172738]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r167,lp05e29c3bc5r163,lp05e29c3bc5r245,lp05e29c3bc5r162,lp05e29c3bc5r266,lp05e29c3bc5r267,lp05e29c3bc5r253],[3,1234667448,59999999640,54228426259,52336616180,56856842139,6412018038,120000000030,1420730715,2114859726,37009880340,63834245081,1251355582,2565788538,22336626980,22336626980,2541518214]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r167,lp05e29c3bc5r163,lp05e29c3bc5r245,lp05e29c3bc5r268,lp05e29c3bc5r266,lp05e29c3bc5r269,lp05e29c3bc5r256],[3,1234667448,59999999640,54228426259,52336616180,56856842139,6412018038,120000000030,1420730715,2114859726,37009880340,63834245081,1251355582,2565788538,22336626980,22336626980,2541518214]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r167,lp05e29c3bc5r245,lp05e29c3bc5r242,lp05e29c3bc5r268,lp05e29c3bc5r266,lp05e29c3bc5r270,lp05e29c3bc5r256],[3,1234667448,59999999640,54228426259,52336616180,56856842139,6412018038,120000000030,1420730715,2114859726,37009880340,1251355582,25512262839,2565788538,22336626980,22336626980,2541518214]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r245,lp05e29c3bc5r242,lp05e29c3bc5r243,lp05e29c3bc5r266,lp05e29c3bc5r244,lp05e29c3bc5r69,lp05e29c3bc5r199,lp05e29c3bc5r270],[3,1234667448,59999999640,1891810079,56856842139,6412018038,120000000030,1420730715,2114859726,1251355582,25512262839,2565788538,22336626980,2541518214,89346496520,37009880340,22336626980]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r166,lp05e29c3bc5r167,lp05e29c3bc5r157,lp05e29c3bc5r228,lp05e29c3bc5r241,lp05e29c3bc5r245,lp05e29c3bc5r271,lp05e29c3bc5r272,lp05e29c3bc5r233,lp05e29c3bc5r273,lp05e29c3bc5r266],[3,59271708832,30539123299,50444824101,120000000030,1420730715,2114859726,32051870080,728290808,1234667448,-12824036076,7663373620,28647313220,2565788538,6317704473,2541518214,7648824966]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r259,lp05e29c3bc5r163,lp05e29c3bc5r231,lp05e29c3bc5r274,lp05e29c3bc5r275,lp05e29c3bc5r276,lp05e29c3bc5r221,lp05e29c3bc5r162,lp05e29c3bc5r232],[15,6173337240,294324545163,454115923184,26175178293,600000000150,7103653575,10574298630,61683133900,171521577991,82182859156,87858312193,77608421065,-149541446093,40986700148,12828942690,12707591070]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r166,lp05e29c3bc5r259,lp05e29c3bc5r163,lp05e29c3bc5r274,lp05e29c3bc5r276,lp05e29c3bc5r252,lp05e29c3bc5r253,lp05e29c3bc5r277,lp05e29c3bc5r30],[8,3292446528,6842102768,124173499944,227259777468,320000000080,3788615240,3443005174,2196620762,31433257572,87574060772,46370123266,-77803380838,14635704249,6777381904,10543624170,103086225364]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r225,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r231,lp05e29c3bc5r276,lp05e29c3bc5r242,lp05e29c3bc5r252,lp05e29c3bc5r253,lp05e29c3bc5r254,lp05e29c3bc5r69,lp05e29c3bc5r278,lp05e29c3bc5r199],[1,411555816,855262846,30848435773,16814941367,40000000010,473576905,704953242,7663374140,7663373620,23830834853,-1068669673,847172738,27663374020,32336622860,7663373620,12336626780]⟩]
private theorem lp05e29c3bc5k17:FQ.allOk 16 lp05e29c3bc5c17=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c18:List FQ.C:=[⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r259,lp05e29c3bc5r163,lp05e29c3bc5r231,lp05e29c3bc5r274,lp05e29c3bc5r276,lp05e29c3bc5r279,lp05e29c3bc5r162,lp05e29c3bc5r280],[3,1234667448,86803940616,46565052639,81510174109,2130698816,120000000030,1420730715,2114859726,12336626780,28095641913,41271266572,14467325596,-26803952376,5093003187,2565788538,2541518214]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r281,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r242,lp05e29c3bc5r283,lp05e29c3bc5r162,lp05e29c3bc5r284,lp05e29c3bc5r285,lp05e29c3bc5r30,lp05e29c3bc5r286,lp05e29c3bc5r199,lp05e29c3bc5r287],[3,1234667448,15385813805,11401286595,50444824101,120000000030,37510532260,108233963760,91938061319,-17413316169,2565788538,1420730715,2541518214,119999991000,3568063134,29938699458,25218662439]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r262,lp05e29c3bc5r251,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r242,lp05e29c3bc5r283,lp05e29c3bc5r162,lp05e29c3bc5r284,lp05e29c3bc5r285,lp05e29c3bc5r30,lp05e29c3bc5r288],[2,823111632,20564947146,6379968745,33629882734,80000000020,594677189,21148487350,17077992320,43611470768,35919147482,-6851459934,1710525692,352476621,1694345476,73620025255,9979566486]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r259,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r289,lp05e29c3bc5r242,lp05e29c3bc5r283,lp05e29c3bc5r162,lp05e29c3bc5r284,lp05e29c3bc5r285,lp05e29c3bc5r30,lp05e29c3bc5r290,lp05e29c3bc5r291],[72,29632018752,701680136092,1210675778424,2880000000720,253781848200,674874063488,1834286134044,253781848200,1581370322272,-397574695077,61578924912,12689158356,60996437136,1611090543000,21408378804,774955580244]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r262,lp05e29c3bc5r156,lp05e29c3bc5r259,lp05e29c3bc5r276,lp05e29c3bc5r242,lp05e29c3bc5r283,lp05e29c3bc5r162,lp05e29c3bc5r284,lp05e29c3bc5r285,lp05e29c3bc5r30,lp05e29c3bc5r292],[2,823111632,37642939466,44854008215,33629882734,80000000020,594677189,8790212108,9979566486,-7622506192,1763162842,5957034306,1710525692,352476621,1694345476,70020427514,51233976960]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r262,lp05e29c3bc5r259,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r289,lp05e29c3bc5r242,lp05e29c3bc5r283,lp05e29c3bc5r162,lp05e29c3bc5r285,lp05e29c3bc5r30,lp05e29c3bc5r293],[3,1234667448,46169302024,24032346287,50444824101,120000000030,1420730715,10926720296,12409966901,27723911122,12314978318,31320217479,-6047470449,2565788538,2541518214,35781011145,2114859726]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r90,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r231,lp05e29c3bc5r276,lp05e29c3bc5r242,lp05e29c3bc5r283,lp05e29c3bc5r162,lp05e29c3bc5r196,lp05e29c3bc5r294,lp05e29c3bc5r295,lp05e29c3bc5r285,lp05e29c3bc5r296],[1,411555816,132628772403,229638658263,16814941367,40000000010,6168313390,217302027683,84673254760,177850597133,-33405296853,855262846,5463360148,52336627580,3233662718,847172738,5993748531]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r281,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r242,lp05e29c3bc5r283,lp05e29c3bc5r162,lp05e29c3bc5r196,lp05e29c3bc5r294,lp05e29c3bc5r295,lp05e29c3bc5r285,lp05e29c3bc5r30,lp05e29c3bc5r1],[6,2469334896,50424268910,100889648202,240000000060,37009880340,9513216400,47566078880,108103817838,-20619325188,5131577076,32780160888,55243391440,1420730715,5083036428,184756590560,59586752312]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r281,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r276,lp05e29c3bc5r242,lp05e29c3bc5r283,lp05e29c3bc5r162,lp05e29c3bc5r196,lp05e29c3bc5r297,lp05e29c3bc5r285,lp05e29c3bc5r298,lp05e29c3bc5r30,lp05e29c3bc5r287],[3,1234667448,87663373660,32336627180,50444824101,120000000030,18504940170,-4673253160,16165756519,-3206009019,2565788538,16390080444,27663374020,2541518214,1420730715,119999991000,69555184899]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r155,lp05e29c3bc5r276,lp05e29c3bc5r289,lp05e29c3bc5r242,lp05e29c3bc5r283,lp05e29c3bc5r162,lp05e29c3bc5r295,lp05e29c3bc5r285,lp05e29c3bc5r69,lp05e29c3bc5r278,lp05e29c3bc5r199],[2,823111632,39999999760,1723285176,33629882734,80000000020,1409906484,9513215360,24756608080,36034605946,-6873108396,1710525692,473576905,1694345476,-19026438320,4777446310,24673253560]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r281,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r242,lp05e29c3bc5r283,lp05e29c3bc5r162,lp05e29c3bc5r196,lp05e29c3bc5r299,lp05e29c3bc5r300,lp05e29c3bc5r30,lp05e29c3bc5r285],[2,823111632,50707877591,2865088680,33629882734,80000000020,12336626780,17114073090,43741361540,36034605946,-6873108396,1710525692,10926720296,2959624907,473576905,92431157007,1694345476]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r231,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r242,lp05e29c3bc5r283,lp05e29c3bc5r162,lp05e29c3bc5r196,lp05e29c3bc5r301,lp05e29c3bc5r302,lp05e29c3bc5r303,lp05e29c3bc5r285],[3,1234667448,34143870903,50444824101,120000000030,18504940170,115671866227,48911818855,131036536950,91938061319,-17413316169,2565788538,16390080444,22802573190,4328124773,1420730715,2541518214]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r262,lp05e29c3bc5r167,lp05e29c3bc5r259,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r289,lp05e29c3bc5r242,lp05e29c3bc5r265,lp05e29c3bc5r284,lp05e29c3bc5r232],[10,4115558160,8552628460,142230055541,7505476086,168149413670,400000000100,2973385945,74264898893,10492512619,45984641789,139246714218,78810639622,179595737410,34257299670,1762383105,8471727380]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r90,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r276,lp05e29c3bc5r289,lp05e29c3bc5r242,lp05e29c3bc5r265,lp05e29c3bc5r196,lp05e29c3bc5r294,lp05e29c3bc5r295,lp05e29c3bc5r232],[2,823111632,1710525692,30445107140,7748260524,3054161134,33629882734,80000000020,12336626780,9513215360,19979161770,36034605946,6873108396,10926720296,4777446310,473576905,1694345476]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r281,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r242,lp05e29c3bc5r265,lp05e29c3bc5r196,lp05e29c3bc5r299,lp05e29c3bc5r300,lp05e29c3bc5r30,lp05e29c3bc5r232],[2,823111632,1710525692,50707877591,2865088680,33629882734,80000000020,12336626780,17114073090,43741361540,36034605946,6873108396,10926720296,2959624907,473576905,92431157007,1694345476]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r231,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r242,lp05e29c3bc5r265,lp05e29c3bc5r196,lp05e29c3bc5r301,lp05e29c3bc5r302,lp05e29c3bc5r303,lp05e29c3bc5r232],[3,1234667448,2565788538,34143870903,50444824101,120000000030,18504940170,115671866227,48911818855,131036536950,91938061319,17413316169,16390080444,22802573190,4328124773,1420730715,2541518214]⟩]
private theorem lp05e29c3bc5k18:FQ.allOk 16 lp05e29c3bc5c18=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c19:List FQ.C:=[⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r262,lp05e29c3bc5r167,lp05e29c3bc5r259,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r289,lp05e29c3bc5r242,lp05e29c3bc5r304,lp05e29c3bc5r284,lp05e29c3bc5r232],[10,4115558160,8552628460,142230055541,7505476086,168149413670,400000000100,2973385945,74264898893,10492512619,45984641789,139246714218,78810639622,179595737410,34257299670,1762383105,8471727380]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r90,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r276,lp05e29c3bc5r289,lp05e29c3bc5r242,lp05e29c3bc5r304,lp05e29c3bc5r196,lp05e29c3bc5r294,lp05e29c3bc5r295,lp05e29c3bc5r232],[2,823111632,1710525692,30445107140,7748260524,3054161134,33629882734,80000000020,12336626780,9513215360,19979161770,36034605946,6873108396,10926720296,4777446310,473576905,1694345476]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r281,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r242,lp05e29c3bc5r304,lp05e29c3bc5r196,lp05e29c3bc5r299,lp05e29c3bc5r300,lp05e29c3bc5r30,lp05e29c3bc5r232],[2,823111632,1710525692,50707877591,2865088680,33629882734,80000000020,12336626780,17114073090,43741361540,36034605946,6873108396,10926720296,2959624907,473576905,92431157007,1694345476]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r231,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r242,lp05e29c3bc5r304,lp05e29c3bc5r196,lp05e29c3bc5r301,lp05e29c3bc5r302,lp05e29c3bc5r303,lp05e29c3bc5r232],[3,1234667448,2565788538,34143870903,50444824101,120000000030,18504940170,115671866227,48911818855,131036536950,91938061319,17413316169,16390080444,22802573190,4328124773,1420730715,2541518214]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r259,lp05e29c3bc5r231,lp05e29c3bc5r274,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r306],[3,2565788538,86803940616,46565052639,81510174109,2130698816,120000000030,1420730715,2114859726,12336626780,41271266572,14467325596,-26803952376,-29330309361,-1234667448,2541518214,5093003187]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r259,lp05e29c3bc5r231,lp05e29c3bc5r274,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r307,lp05e29c3bc5r162],[3,86803940616,46565052639,81510174109,2130698816,120000000030,1420730715,2114859726,12336626780,41271266572,14467325596,-26803952376,-29330309361,-1234667448,2541518214,5093003187,2565788538]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r289,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r308,lp05e29c3bc5r284,lp05e29c3bc5r30,lp05e29c3bc5r309,lp05e29c3bc5r199,lp05e29c3bc5r310,lp05e29c3bc5r311],[2,1710525692,33629882734,80000000020,27974005349,88657785097,7911490099,81604612392,-823111632,1694345476,17712202285,947153810,48354033604,7290225361,19959132972,2378708756,24413299356]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r284,lp05e29c3bc5r30,lp05e29c3bc5r309,lp05e29c3bc5r199,lp05e29c3bc5r310,lp05e29c3bc5r312],[1,855262846,6533808124,35424404570,16814941367,40000000010,3497449501,12860233028,19823199849,-411555816,847172738,473576905,39999997000,7600857730,9979566486,1189354378,23217754892]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r262,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r308,lp05e29c3bc5r284,lp05e29c3bc5r30,lp05e29c3bc5r199,lp05e29c3bc5r313],[2,1710525692,20564947146,6379968745,33629882734,80000000020,594677189,17077992320,43611470768,35096035850,-823111632,1694345476,6851459934,352476621,73620025255,21148487350,9979566486]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r284,lp05e29c3bc5r30,lp05e29c3bc5r314,lp05e29c3bc5r287,lp05e29c3bc5r315,lp05e29c3bc5r316],[1,855262846,6533808124,16814941367,40000000010,7297878366,28061948488,35024915309,-411555816,847172738,1233662678,39999997000,760085773,60507235079,4229697470,53621185812]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r262,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r284,lp05e29c3bc5r30,lp05e29c3bc5r309,lp05e29c3bc5r199,lp05e29c3bc5r287,lp05e29c3bc5r316],[2,1710525692,13067616248,33629882734,80000000020,594677189,4616190246,16205631032,30131564674,-823111632,1694345476,352476621,79999994000,19959132972,21148487350,31005437477,27405839736]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r308,lp05e29c3bc5r284,lp05e29c3bc5r30,lp05e29c3bc5r309,lp05e29c3bc5r199,lp05e29c3bc5r317,lp05e29c3bc5r287],[6,5131577076,16554426520,100889648202,240000000060,34712961395,109426033500,128555412202,-2469334896,5083036428,16986316668,1057429863,239999982000,63445462050,63445462050,1784031567,85728119037]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r262,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r284,lp05e29c3bc5r30,lp05e29c3bc5r309,lp05e29c3bc5r199,lp05e29c3bc5r312],[2,1710525692,13067616248,31005437477,33629882734,80000000020,594677189,4616190246,16205631032,30131564674,-823111632,1694345476,352476621,79999994000,19959132972,21148487350,27405839736]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r262,lp05e29c3bc5r251,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r318,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r308,lp05e29c3bc5r284,lp05e29c3bc5r30,lp05e29c3bc5r319],[2,1710525692,3599597741,33629882734,80000000020,594677189,21148487350,8836049738,28865209508,2949252252,50368292666,-823111632,1694345476,6851459934,352476621,79999994000,22908385224]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r281,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r196,lp05e29c3bc5r294,lp05e29c3bc5r295,lp05e29c3bc5r30,lp05e29c3bc5r312],[2,1710525692,27143361712,13623255208,10815017242,33629882734,80000000020,12336626780,349070832,16883205258,-823111632,1694345476,10926720296,6428319024,473576905,73571674976,27492433584]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r90,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r308,lp05e29c3bc5r196,lp05e29c3bc5r297,lp05e29c3bc5r294,lp05e29c3bc5r295,lp05e29c3bc5r320],[3,2565788538,434896208949,482559572489,50444824101,120000000030,18504940170,254019764280,532317123951,-1234667448,2541518214,100215890559,16390080444,84673255280,72336627460,9700988154,17981245593]⟩]
private theorem lp05e29c3bc5k19:FQ.allOk 16 lp05e29c3bc5c19=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c20:List FQ.C:=[⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r308,lp05e29c3bc5r196,lp05e29c3bc5r297,lp05e29c3bc5r294,lp05e29c3bc5r295,lp05e29c3bc5r30,lp05e29c3bc5r321,lp05e29c3bc5r1],[6,5131577076,100889648202,240000000060,37009880340,28539646080,105634482942,-2469334896,5083036428,20619325188,32780160888,9513216400,64756607840,1420730715,175243374160,59937485310,50073535912]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r308,lp05e29c3bc5r196,lp05e29c3bc5r297,lp05e29c3bc5r309,lp05e29c3bc5r30,lp05e29c3bc5r321,lp05e29c3bc5r322,lp05e29c3bc5r287],[1,855262846,22990120340,16814941367,40000000010,6168313390,8092531797,-411555816,847172738,1068669673,5463360148,7663373620,4673253160,39999997000,7663373620,473576905,23185061633]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r155,lp05e29c3bc5r231,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r308,lp05e29c3bc5r295,lp05e29c3bc5r69,lp05e29c3bc5r278,lp05e29c3bc5r199,lp05e29c3bc5r319],[2,1710525692,60749717736,33629882734,80000000020,1409906484,34269824480,34269823440,84724710474,-823111632,1694345476,6873108396,473576905,45730169520,29534054390,24673253560,74269824240]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r308,lp05e29c3bc5r196,lp05e29c3bc5r299,lp05e29c3bc5r30,lp05e29c3bc5r1,lp05e29c3bc5r323,lp05e29c3bc5r294,lp05e29c3bc5r324],[6,5131577076,100889648202,240000000060,37009880340,148414616700,345384424182,-2469334896,5083036428,20619325188,32780160888,49471539940,155264212390,90031859452,179812455930,134207309550,1420730715]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r312,lp05e29c3bc5r325,lp05e29c3bc5r326],[2,1710525692,50993147398,21573183770,33629882734,80000000020,12336626780,7949928562,16248927956,16883205258,-823111632,1694345476,10926720296,89471532100,27492433584,2865088680,473576905]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r196,lp05e29c3bc5r300,lp05e29c3bc5r30,lp05e29c3bc5r312,lp05e29c3bc5r327,lp05e29c3bc5r328],[2,1710525692,58943075960,45422969456,33629882734,80000000020,12336626780,-4735769050,6713525494,-823111632,1694345476,10926720296,473576905,89471532100,27492433584,26714874366,20984697006]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r196,lp05e29c3bc5r30,lp05e29c3bc5r312,lp05e29c3bc5r329,lp05e29c3bc5r323],[3,2565788538,44274677932,22379219775,50444824101,120000000030,18504940170,15725321708,47175965124,55728238807,-1234667448,2541518214,16390080444,119999991000,12824036076,1420730715,37009880340]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r231,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r308,lp05e29c3bc5r196,lp05e29c3bc5r301,lp05e29c3bc5r302,lp05e29c3bc5r303],[3,2565788538,34143870903,50444824101,120000000030,18504940170,81527995324,48911818855,131036536950,90703393871,-1234667448,2541518214,17413316169,16390080444,22802573190,4328124773,1420730715]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r166,lp05e29c3bc5r231,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r305,lp05e29c3bc5r234,lp05e29c3bc5r280,lp05e29c3bc5r308,lp05e29c3bc5r196,lp05e29c3bc5r301,lp05e29c3bc5r302,lp05e29c3bc5r303],[3,2565788538,34143870903,50444824101,120000000030,18504940170,115671866227,48911818855,131036536950,90703393871,-1234667448,2541518214,17413316169,16390080444,22802573190,4328124773,1420730715]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r259,lp05e29c3bc5r274,lp05e29c3bc5r276,lp05e29c3bc5r235,lp05e29c3bc5r236,lp05e29c3bc5r280,lp05e29c3bc5r330],[3,2565788538,45532674044,46565052639,41271266572,81510174109,2130698816,120000000030,1420730715,2114859726,12336626780,14467325596,-26803952376,-28918753545,411555816,2541518214,5093003187]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r166,lp05e29c3bc5r167,lp05e29c3bc5r259,lp05e29c3bc5r276,lp05e29c3bc5r289,lp05e29c3bc5r235,lp05e29c3bc5r236,lp05e29c3bc5r280,lp05e29c3bc5r331,lp05e29c3bc5r162],[1,19999999880,12790006989,17695388845,880447478,40000000010,473576905,704953242,2731677224,2731681024,-2731681024,7753712210,2766355021,137185272,847172738,-628445934,855262846]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r47,lp05e29c3bc5r161,lp05e29c3bc5r262,lp05e29c3bc5r166,lp05e29c3bc5r167,lp05e29c3bc5r259,lp05e29c3bc5r231,lp05e29c3bc5r282,lp05e29c3bc5r276,lp05e29c3bc5r289,lp05e29c3bc5r235,lp05e29c3bc5r236,lp05e29c3bc5r280,lp05e29c3bc5r332],[3,2565788538,70201648311,50444824101,120000000030,1420730715,2114859726,11927003715,6951052391,20056678382,8434298996,19772575312,20266314128,30497105847,411555816,2541518214,6047470449]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r225,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r259,lp05e29c3bc5r231,lp05e29c3bc5r274,lp05e29c3bc5r276,lp05e29c3bc5r289,lp05e29c3bc5r237,lp05e29c3bc5r238,lp05e29c3bc5r280],[3,2565788538,73222598784,46565052639,57742825903,5526034274,120000000030,1420730715,2114859726,12336626780,14108582908,885983764,-13222610544,16976677290,932958249,1234667448,2541518214]⟩]
private theorem lp05e29c3bc5k20:FQ.allOk 16 lp05e29c3bc5c20=true:=by decide +kernel
@[reducible] private noncomputable def lp05e29c3bc5c21:List FQ.C:=[⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r156,lp05e29c3bc5r259,lp05e29c3bc5r163,lp05e29c3bc5r245,lp05e29c3bc5r162,lp05e29c3bc5r333,lp05e29c3bc5r334,lp05e29c3bc5r253],[1,411555816,19999999880,15521684213,8934646992,18952280713,2137339346,40000000010,473576905,704953242,14467325596,8934650792,9365213971,3395335458,855262846,2233662698,2233662698,847172738]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r156,lp05e29c3bc5r259,lp05e29c3bc5r163,lp05e29c3bc5r245,lp05e29c3bc5r268,lp05e29c3bc5r333,lp05e29c3bc5r335,lp05e29c3bc5r256],[1,411555816,19999999880,15521684213,8934646992,18952280713,2137339346,40000000010,473576905,704953242,14467325596,8934650792,9365213971,3395335458,855262846,2233662698,2233662698,847172738]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r156,lp05e29c3bc5r259,lp05e29c3bc5r163,lp05e29c3bc5r245,lp05e29c3bc5r268,lp05e29c3bc5r333,lp05e29c3bc5r336,lp05e29c3bc5r256],[1,411555816,19999999880,15521684213,8934646992,18952280713,2137339346,40000000010,473576905,704953242,14467325596,8934650792,9365213971,3395335458,855262846,2233662698,2233662698,847172738]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r151,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r167,lp05e29c3bc5r259,lp05e29c3bc5r245,lp05e29c3bc5r271,lp05e29c3bc5r337,lp05e29c3bc5r242,lp05e29c3bc5r333,lp05e29c3bc5r244],[3,1234667448,59999999640,40344634755,4042724868,56856842139,6412018038,120000000030,1420730715,2114859726,6220417884,10263154152,4672406966,27567997040,2565788538,4985954535,2565788538,2541518214]⟩,⟨[lp05e29c3bc5r224,lp05e29c3bc5r142,lp05e29c3bc5r21,lp05e29c3bc5r192,lp05e29c3bc5r47,lp05e29c3bc5r227,lp05e29c3bc5r161,lp05e29c3bc5r154,lp05e29c3bc5r155,lp05e29c3bc5r156,lp05e29c3bc5r259,lp05e29c3bc5r228,lp05e29c3bc5r245,lp05e29c3bc5r162,lp05e29c3bc5r337,lp05e29c3bc5r233,lp05e29c3bc5r338,lp05e29c3bc5r333],[1,19999999880,15521684213,8934646992,18952280713,2137339346,40000000010,473576905,704953242,14467325596,8934650792,411555816,3395335458,315945624,539317222,9776769787,847172738,2233662698]⟩]
private theorem lp05e29c3bc5k21:FQ.allOk 17 lp05e29c3bc5c21=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x262tr2:MixRules62 .psi 512 ⟨23185061633,40000003000,-39999997000,4274678692,15725321708,-20000000000,-3388694928,0,411555816,120,473576905,704953242,-8504087613,40000000010,855262846,0,0⟩ 847172738:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have fee73:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp05e29c3bc5k9 0 ζ h.q.hc h.q.hi h.q.hs h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp05e29c3bc5k9 1 ζ h.q.hc h.q.hi h.q.hs h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp05e29c3bc5k6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp05e29c3bc5k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases step53 T (1025) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k10 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz un ezr erz az hz.hw z0x0 d1x1 d2x1 d3x0
      ·rcases splitGap53 h.modT (by decide) (256) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k10 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.floor ezr erz az z0x0 d1x1 d2x1 d3x0 d4x0
       ·rcases step53 k (127) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ezr erz z0x0 d1x1 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k10 3 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.pay.floor un av ezr erz z0x0 d1x1 d2x1 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k10 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.pay.floor av ur ezr erz hz.hw z0x0 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp05e29c3bc5k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k10 5 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz re av ezr erz hz.hw z0x0 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k10 6 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 re av ezr erz hz.hw z0x0 d0x0 d2x1 d3x1 d3x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k10 7 ζ h.q.hc h.q.hL h.b0 h.cz h.limit re ut ue ez z0x0 d0x0 d1x0 d1x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k10 8 ζ h.q.hc h.q.hL h.b0 h.limit re ut ue ez z0x0 d0x0 d1x0 d1x1 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k10 9 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d0x0 d1x1 d2x0 d2x1 d2x5 ve vr d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k10 10 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pole.1 z0x0 d0x0 d1x1 d2x0 d2x1 d2x5 ve vr d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k10 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz hz.hw z0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k10 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.b0 h.cz ut ezr erz z0x0 d1x0 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k10 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ezr erz z0x0 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.limit ut erz z0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d4x0)
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d5x0)
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d6x0)
         ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d2x0 d3x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d3x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 4 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x2 d1x3 d2x0 d3x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d6x0)
         ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 8 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d2x0 d3x1 d4x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d3x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 9 ζ h.q.hc h.q.hL h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d4x0 d6x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x2 d1x3 d2x0 d3x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 10 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d6x0)
         ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d2x0 d3x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d3x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 9 ζ h.q.hc h.q.hL h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d4x0 d6x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x2 d1x3 d2x0 d3x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 14 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.b0 h.cz ut ue erz z0x0 d1x0 d2x0 d3x1 d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 15 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.q.ha h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 1 ζ h.q.hc h.q.hL h.q.hr h.b0 h.cz ut erz az z0x0 d1x0 d1x2 d2x0 d3x1 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 2 ζ h.q.hc h.q.hL h.b0 h.limit re ut ue ez erz z0x0 d1x0 d1x3 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 3 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr vw d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 4 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr vw d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 5 ζ h.q.hc h.q.hL h.q.hv.2 h.b0 h.cz ut av ez ezr erz z0x0 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 6 ζ h.q.hc h.q.hL h.q.hv.2 h.b0 ut av ez ezr erz z0x0 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 7 ζ h.q.hc h.q.hL h.q.hr h.b0 h.cz h.limit ut ez erz hz.hw z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 8 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 10 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.b0 h.cz ut ue erz z0x0 d1x0 d2x0 d3x1 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 8 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 8 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 12 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.limit ut ue ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 13 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 14 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 15 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 0 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 1 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d3x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 3 ζ h.q.hc h.q.hL h.b0 h.cz h.limit re ut ez erz hz.hw z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 8 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 10 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.b0 h.cz ut ue erz z0x0 d1x0 d2x0 d3x1 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 8 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k12 8 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 6 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.limit ut ue ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp05e29c3bc5k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp05e29c3bc5k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 7 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 9 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 10 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 11 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 12 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d3x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp05e29c3bc5k6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp05e29c3bc5k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.pay.floor av ur ezr erz hz.hw z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp05e29c3bc5k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 14 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz re av ezr erz hz.hw z0x0 d0x0 d2x1 d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k13 15 ζ h.q.hc h.q.hL h.b0 h.cz h.limit re ut ue ez z0x0 d0x0 d1x0 d1x1 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k14 0 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d0x0 d1x1 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k14 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k14 2 ζ h.q.hc h.q.hL h.b0 h.cz h.limit re ut ue ez erz z0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k14 3 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr vw d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k14 4 ζ h.q.hc h.q.hL h.q.hv.2 h.b0 h.cz ut av ez ezr erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k14 5 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit ut ue ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k14 6 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k14 7 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit ut ue ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k14 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp05e29c3bc5k6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp05e29c3bc5k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k14 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.pay.floor av ur ezr erz hz.hw z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp05e29c3bc5k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k14 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ezr erz az z0x0 d0x0 d2x1 d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k14 11 ζ h.q.hc h.q.hL h.b0 h.cz h.limit re ut ue ez z0x0 d0x0 d1x0 d1x1 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k14 12 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d0x0 d1x1 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k14 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k14 14 ζ h.q.hc h.q.hL h.b0 h.cz h.limit re ut ue ez erz z0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k14 15 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr vw d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k15 0 ζ h.q.hc h.q.hL h.q.hv.2 h.b0 h.cz ut av ez ezr erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k15 1 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit ut ue ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k15 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k15 3 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit ut ue ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k15 4 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp05e29c3bc5k9 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x0 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp05e29c3bc5k9 3 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos ut uv uk ez kz kwz z0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp05e29c3bc5k9 4 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz d0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·have fee73:=LocalBands73.low mix z0x0
   rcases hf with d0x0|d0x0
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k15 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k17 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k15 6 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg ie z0x0 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp05e29c3bc5k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k15 7 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k15 8 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k15 9 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k17 1 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp05e29c3bc5k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k17 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k17 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k17 4 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie z0x0 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp05e29c3bc5k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k15 10 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm gr her d0x0 d0x1 d1x2
    ·exact False.elim (FQ.f3 lp05e29c3bc5k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp05e29c3bc5k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k17 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k17 6 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k17 7 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp05e29c3bc5k21 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs hL d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k17 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hg hs hL d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp05e29c3bc5k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp05e29c3bc5k21 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs wax1 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k17 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hg hs wax1 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp05e29c3bc5k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp05e29c3bc5k21 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs wax1 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k17 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hs g0x0 wax1 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp05e29c3bc5k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp05e29c3bc5k21 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv av hs rv lmu g0x0 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 w (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k15 11 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uk ue hk g0x0 wax0 d2x2 d3x0 d4x0
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k15 12 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax0 d2x2 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k15 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk ur hk g0x0 wax0 d2x2 d3x0 d5x0 d5x1
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k17 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 d0x0 d2x2 d3x0 d3x5 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 lp05e29c3bc5k1 3 h.q.he.2 vr d5x0)
       ·rcases step53 k (2) with d6x0|d6x0
        ·exact False.elim (FQ.f6 lp05e29c3bc5k4 0 h.q.hi ie hk d3x0 d3x3 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k15 14 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 d2x2 d3x0 d3x5 d5x0 d6x0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp05e29c3bc5k21 4 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs hL lmu2 g0x0 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k17 12 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut uv ue cm hk hs rv lmu2 g0x0 y2 d0x0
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
  ·have both73:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 lp05e29c3bc5k6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp05e29c3bc5k6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k17 13 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (230) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k17 14 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 d0x1 d1x0 d2x0
      ·exact False.elim (FQ.f6 lp05e29c3bc5k4 1 h.q.he.2 hg high.eq wax0 d1x0 d2x1 d2x3)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k15 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut g0x0 wax0 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k17 15 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 d0x1 d1x0 d2x0 d2x1 d2x5
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 0 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la high.eq wax0 wax1 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (179) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 r (358) with d4x0|d4x0
        ·rcases splitGap53 h.q.hp (by decide) (178) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lp05e29c3bc5k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d5x0)
         ·exact False.elim (FQ.f9 lp05e29c3bc5k7 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d4x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k16 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 d0x2 d2x0 d3x0 d4x0
       ·exact False.elim (FQ.f9 lp05e29c3bc5k7 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d1x0 d3x2)
      ·exact False.elim (FQ.f6 lp05e29c3bc5k4 2 h.q.he.2 hg high.eq wax0 d1x0 d2x1 d2x3)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp05e29c3bc5k16 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv ie g0x0 wax0 d0x2 d1x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp05e29c3bc5k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.modT (by decide) (174) with d4x0|d4x0
        ·rcases step53 p (621) with d5x0|d5x0
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 i (0) with d7x0|d7x0
           ·exact False.elim (FQ.f8 lp05e29c3bc5k6 5 h.q.he.1 h.q.ha h.pay.floor high.eq high.w5 g0x0 wax0 d5x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 1 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 2 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d6x2
         ·rcases step53 k (426) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 3 ζ h.q.hc h.q.he.2 h.b0 h.cz av lm high.eq high.w2 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.floor un av high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 d2x2 d3x0 d4x0
       ·exact False.elim (FQ.f1 lp05e29c3bc5k0 0 d0x0 d3x4)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases step53 p (1653) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d1x2 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 7 ζ h.q.hc h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d1x2 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 8 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 9 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 d0x3 d1x2 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 10 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x0 d2x2
     ·exact False.elim (FQ.f6 lp05e29c3bc5k4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 11 ζ h.q.hc h.q.he.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 11 ζ h.q.hc h.q.he.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp05e29c3bc5k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz ut high.eq high.w2 g0x0 wax0 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lp05e29c3bc5k4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 15 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k18 15 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x2 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp05e29c3bc5k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz ut high.eq high.w2 g0x0 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.ha h.b0 h.cz ut lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lp05e29c3bc5k4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 3 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 3 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x2 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 4 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ie la high.eq g0x0 g0x1 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ie la high.eq g0x0 g0x1 y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp05e29c3bc5k0 0 d1x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp05e29c3bc5k4 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d4x0)
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (86) with d6x0|d6x0
         ·rcases step53 k (725) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 6 ζ h.q.hL h.b0 h.cz lm high.eq high.w2 g0x0 g0x1 y2 d0x0 d2x1 d3x0 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 7 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz lm high.eq g0x0 g0x1 y2 d2x1 d3x0 d4x0 d5x0 d6x0 d7x0
         ·rcases step53 k (725) with d7x0|d7x0
          ·rcases step53 p (283) with d8x0|d8x0
           ·rcases step53 i (0) with d9x0|d9x0
            ·exact False.elim (FQ.f8 lp05e29c3bc5k6 6 h.q.he.1 h.q.ha h.pay.floor high.eq high.w5 g0x0 d0x0 d8x0 d9x0)
            ·rcases step53 T (355) with d10x0|d10x0
             ·rcases step53 p (271) with d11x0|d11x0
              ·rcases step53 a (1) with d12x0|d12x0
               ·exact False.elim (FQ.f11 lp05e29c3bc5k8 0 h.q.hv.1 un ie high.eq g0x0 d0x0 d2x1 d4x0 d9x0 d10x0 d11x0 d12x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 8 ζ h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor lm high.eq g0x0 g0x1 y2 d0x0 d2x1 d3x0 d5x0 d12x0
              ·rcases step53 k (724) with d12x0|d12x0
               ·exact False.elim (FQ.f8 lp05e29c3bc5k6 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 d0x0 d12x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 9 ζ h.q.hL h.q.he.2 h.b0 h.cz lm high.eq g0x0 g0x1 y2 d2x1 d3x0 d8x0 d9x0 d10x0 d12x0
             ·rcases step53 k (724) with d11x0|d11x0
              ·exact False.elim (FQ.f8 lp05e29c3bc5k6 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 d0x0 d11x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 10 ζ h.q.hL h.q.he.2 h.b0 h.cz h.pay.floor lm high.eq g0x0 g0x1 y2 d2x1 d3x0 d4x0 d5x0 d9x0 d11x0
           ·rcases step53 i (0) with d9x0|d9x0
            ·exact False.elim (FQ.f7 lp05e29c3bc5k5 0 h.q.he.1 lm high.eq g0x0 d0x0 d7x0 d9x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 11 ζ h.q.hL h.q.he.2 h.b0 h.cz lm high.eq g0x0 g0x1 y2 d0x0 d2x1 d3x0 d4x0 d5x0 d8x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 12 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.floor lm high.eq g0x0 g0x1 y2 d2x1 d3x0 d4x0 d5x0 d7x0
        ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
         ·exact False.elim (FQ.f6 lp05e29c3bc5k4 5 h.q.he.2 h.q.hv.1 h.q.hv.2 lm g0x0 d5x2 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 13 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor um lm high.eq high.w5 g0x0 g0x1 y2 d0x0 d2x1 d3x0 d6x0
      ·exact False.elim (FQ.f1 lp05e29c3bc5k0 0 d1x0 d3x4)
    ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp05e29c3bc5k4 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·rcases step53 k (725) with d5x0|d5x0
        ·rcases step53 r (682) with d6x0|d6x0
         ·exact False.elim (FQ.f5 lp05e29c3bc5k3 0 h.q.ha high.eq g0x0 d1x1 d2x0 d6x0)
         ·exact False.elim (FQ.f5 lp05e29c3bc5k3 1 high.eq g0x0 d0x0 d4x0 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 14 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut high.eq g0x0 g0x1 y2 d1x0 d1x2 d1x3 d3x0 d5x0
       ·rcases step53 p (798) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k19 15 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.b0 h.cz ut high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x2 d1x3 d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k20 0 ζ h.q.hL h.b0 h.cz ut high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x2 d1x3 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k20 1 ζ h.q.hL h.q.he.2 h.b0 h.cz ut g0x0 g0x1 y2 d0x0 d1x0 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (341) with d4x0|d4x0
       ·exact False.elim (FQ.f7 lp05e29c3bc5k5 1 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d3x0 d3x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k20 2 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 g0x1 y2 d0x0 d1x3 d3x0 d3x1 d3x5 d4x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 i (0) with d3x0|d3x0
      ·rcases step53 k (725) with d4x0|d4x0
       ·exact False.elim (FQ.f8 lp05e29c3bc5k6 8 lm high.eq g0x0 d0x0 d1x1 d2x0 d3x0 d4x0)
       ·rcases step53 p (832) with d5x0|d5x0
        ·rcases step53 w (1365) with d6x0|d6x0
         ·exact False.elim (FQ.f9 lp05e29c3bc5k7 3 h.q.he.2 high.eq g0x0 d0x0 d1x3 d2x0 d3x0 d4x0 d5x0 d6x0)
         ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
          ·exact False.elim (FQ.f11 lp05e29c3bc5k8 1 un ie high.eq high.w5 g0x0 d0x0 d1x0 d1x1 d3x0 d4x0 d5x0 d7x1)
          ·exact False.elim (FQ.f7 lp05e29c3bc5k5 2 lm high.eq g0x0 d1x1 d2x0 d3x0 d6x0 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k20 3 ζ h.q.hL h.b0 h.cz ut high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d2x0 d3x0 d6x0 d7x2 d7x3
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k20 4 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz ut lm high.eq g0x0 g0x1 y2 d1x0 d2x0 d4x0 d7x1 d7x3
        ·rcases step53 r (682) with d6x0|d6x0
         ·exact False.elim (FQ.f7 lp05e29c3bc5k5 3 h.q.ha lm high.eq high.w2 g0x0 d1x1 d3x0 d6x0)
         ·rcases step53 w (1365) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k20 5 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz ut high.eq g0x0 g0x1 y2 d1x0 d1x3 d2x0 d4x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k20 6 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz ut lm high.eq g0x0 g0x1 y2 d1x0 d2x0 d4x0 d5x0 d7x0
      ·exact False.elim (FQ.f3 lp05e29c3bc5k2 4 h.q.he.2 d1x1 d2x0 d3x0)
     ·exact False.elim (FQ.f6 lp05e29c3bc5k4 3 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k20 7 ζ h.q.hL h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k20 8 ζ h.q.hL h.q.he.2 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x2 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k20 9 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k20 10 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv av high.eq high.w2 g0x0 g0x1 y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k20 11 ζ h.q.hL h.q.he.2 h.b0 h.cz h.pay.floor ut uv av ie lm high.eq high.w2 g0x0 g0x1 y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp05e29c3bc5k20 12 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ie la high.eq high.w2 g0x0 g0x1 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x262tr2

section ProofsLocalPay71PriceProofG25663x142
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpc4d57c1b01r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpc4d57c1b01r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpc4d57c1b01r2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lpc4d57c1b01r3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lpc4d57c1b01r4:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def lpc4d57c1b01r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lpc4d57c1b01r6:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def lpc4d57c1b01r7:FQ.R:=.le (.v 1) (.mul (2) (.k 256))
private noncomputable def lpc4d57c1b01r8:FQ.R:=.le (.v 1) (.mul (3) (.k 256))
private noncomputable def lpc4d57c1b01r9:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lpc4d57c1b01r10:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def lpc4d57c1b01r11:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpc4d57c1b01r12:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpc4d57c1b01r13:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpc4d57c1b01r14:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lpc4d57c1b01r15:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lpc4d57c1b01r16:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpc4d57c1b01r17:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpc4d57c1b01r18:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpc4d57c1b01r19:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def lpc4d57c1b01r20:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 256))
private noncomputable def lpc4d57c1b01r21:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpc4d57c1b01r22:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def lpc4d57c1b01r23:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def lpc4d57c1b01r24:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def lpc4d57c1b01r25:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 4)
private noncomputable def lpc4d57c1b01r26:FQ.R:=.le (.v 3) (.k 172)
private noncomputable def lpc4d57c1b01r27:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpc4d57c1b01r28:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lpc4d57c1b01r29:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpc4d57c1b01r30:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def lpc4d57c1b01r31:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpc4d57c1b01r32:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lpc4d57c1b01r33:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 115))
private noncomputable def lpc4d57c1b01r34:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpc4d57c1b01r35:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpc4d57c1b01r36:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lpc4d57c1b01r37:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lpc4d57c1b01r38:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lpc4d57c1b01r39:FQ.R:=.le (.v 5) (.k 170)
private noncomputable def lpc4d57c1b01r40:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpc4d57c1b01r41:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpc4d57c1b01r42:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lpc4d57c1b01r43:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpc4d57c1b01r44:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lpc4d57c1b01r45:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpc4d57c1b01r46:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpc4d57c1b01r47:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpc4d57c1b01r48:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpc4d57c1b01r49:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lpc4d57c1b01r50:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def lpc4d57c1b01r51:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def lpc4d57c1b01r52:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lpc4d57c1b01r53:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lpc4d57c1b01r54:FQ.R:=.le (.v 6) (.k 172)
private noncomputable def lpc4d57c1b01r55:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lpc4d57c1b01r56:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lpc4d57c1b01r57:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lpc4d57c1b01r58:FQ.R:=.le (.v 4) (.k 170)
private noncomputable def lpc4d57c1b01r59:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lpc4d57c1b01r60:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lpc4d57c1b01r61:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lpc4d57c1b01r62:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpc4d57c1b01r63:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpc4d57c1b01r64:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpc4d57c1b01r65:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpc4d57c1b01r66:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lpc4d57c1b01r67:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lpc4d57c1b01r68:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def lpc4d57c1b01r69:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpc4d57c1b01r70:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 256))
private noncomputable def lpc4d57c1b01r71:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lpc4d57c1b01r72:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpc4d57c1b01r73:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lpc4d57c1b01r74:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpc4d57c1b01r75:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpc4d57c1b01r76:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lpc4d57c1b01r77:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lpc4d57c1b01r78:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def lpc4d57c1b01r79:FQ.R:=.le (.v 4) (.k 165)
private noncomputable def lpc4d57c1b01r80:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lpc4d57c1b01r81:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lpc4d57c1b01r82:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lpc4d57c1b01r83:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def lpc4d57c1b01r84:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 7)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def lpc4d57c1b01r85:FQ.R:=.le (.sub (.v 7) (.v 4)) (.mul (2) (.k 85))
private noncomputable def lpc4d57c1b01r86:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 7)
private noncomputable def lpc4d57c1b01r87:FQ.R:=.le (.v 5) (.k 286)
private noncomputable def lpc4d57c1b01r88:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpc4d57c1b01r89:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lpc4d57c1b01r90:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lpc4d57c1b01r91:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lpc4d57c1b01r92:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lpc4d57c1b01r93:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 256))
private noncomputable def lpc4d57c1b01r94:FQ.R:=.le (.v 7) (.k 212)
private noncomputable def lpc4d57c1b01r95:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lpc4d57c1b01r96:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lpc4d57c1b01r97:FQ.R:=.eq (.v 2) (.k 256)
private noncomputable def lpc4d57c1b01r98:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul (6) (.k 256))
private noncomputable def lpc4d57c1b01r99:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def lpc4d57c1b01r100:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpc4d57c1b01r101:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def lpc4d57c1b01r102:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpc4d57c1b01r103:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpc4d57c1b01r104:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def lpc4d57c1b01r105:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpc4d57c1b01r106:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 256))
private noncomputable def lpc4d57c1b01r107:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 114))
private noncomputable def lpc4d57c1b01r108:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpc4d57c1b01r109:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lpc4d57c1b01r110:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lpc4d57c1b01r111:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 256))
private noncomputable def lpc4d57c1b01r112:FQ.R:=.le (.v 8) (.k 230)
private noncomputable def lpc4d57c1b01r113:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lpc4d57c1b01r114:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lpc4d57c1b01r115:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lpc4d57c1b01r116:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lpc4d57c1b01r117:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lpc4d57c1b01r118:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpc4d57c1b01r119:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lpc4d57c1b01r120:FQ.R:=.le (.v 8) (.k 213)
private noncomputable def lpc4d57c1b01r121:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lpc4d57c1b01r122:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lpc4d57c1b01r123:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 256))
private noncomputable def lpc4d57c1b01r124:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lpc4d57c1b01r125:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lpc4d57c1b01r126:FQ.R:=.le (.v 8) (.k 798)
private noncomputable def lpc4d57c1b01r127:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def lpc4d57c1b01r128:FQ.R:=.eq (.v 3) (.k 256)
private noncomputable def lpc4d57c1b01r129:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 2))) (.mul (6) (.k 256))
private noncomputable def lpc4d57c1b01r130:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 2))) (.v 4)) (.v 0))) (.mul (4) (.v 7))) (.mul (10) (.v 1))) (.mul (48) (.v 8))) (.k 28)) (.v 9)
private noncomputable def lpc4d57c1b01r131:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpc4d57c1b01r132:FQ.R:=.le (.v 9) (.k 286)
private noncomputable def lpc4d57c1b01r133:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 8)
private noncomputable def lpc4d57c1b01r134:FQ.R:=.le (.v 7) (.k 355)
private noncomputable def lpc4d57c1b01r135:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 6)
private noncomputable def lpc4d57c1b01r136:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lpc4d57c1b01r137:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def lpc4d57c1b01r138:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def lpc4d57c1b01r139:FQ.R:=.eq (.v 5) (.k 256)
private noncomputable def lpc4d57c1b01r140:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpc4d57c1b01r141:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lpc4d57c1b01r142:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 85))
private noncomputable def lpc4d57c1b01r143:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lpc4d57c1b01r144:FQ.R:=.le (.v 9) (.k 355)
private noncomputable def lpc4d57c1b01r145:FQ.R:=.le (.v 10) (.k 271)
private noncomputable def lpc4d57c1b01r146:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 4))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lpc4d57c1b01r147:FQ.R:=.le (.v 10) (.k 304)
private noncomputable def lpc4d57c1b01r148:FQ.R:=.le (.v 9) (.k 340)
private noncomputable def lpc4d57c1b01r149:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (21223826706) (.sub (.v 0) (.v 1))) (.mul (24838620075) (.v 1))) (.mul (-22008419001) (.v 2))) (.mul (3917844281) (.v 3))) (.mul (14641846895) (.sub (.v 4) (.v 5)))) (.mul (-18559675175) (.v 6))) (.mul (-3201514070) (.sub (.v 7) (.v 5)))) (.mul (508032173) (.v 8))) (.mul (454983511) (.v 9))) (.mul (677250827) (.v 10))) (.mul (100) (.v 11))) (.mul (776815704) (.v 12))) (.mul (800378499) (.v 13))) (.k 0)
private noncomputable def lpc4d57c1b01r150:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpc4d57c1b01r151:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpc4d57c1b01r152:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpc4d57c1b01r153:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpc4d57c1b01r154:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpc4d57c1b01r155:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpc4d57c1b01r156:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpc4d57c1b01r157:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpc4d57c1b01r158:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpc4d57c1b01r159:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpc4d57c1b01r160:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpc4d57c1b01r161:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpc4d57c1b01r162:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lpc4d57c1b01r163:FQ.R:=.le (.mul (0) (.k 256)) (.v 13)
private noncomputable def lpc4d57c1b01r164:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lpc4d57c1b01r165:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpc4d57c1b01r166:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpc4d57c1b01r167:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpc4d57c1b01r168:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpc4d57c1b01r169:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpc4d57c1b01r170:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lpc4d57c1b01r171:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def lpc4d57c1b01r172:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def lpc4d57c1b01r173:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def lpc4d57c1b01r174:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpc4d57c1b01r175:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpc4d57c1b01r176:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def lpc4d57c1b01r177:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def lpc4d57c1b01r178:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpc4d57c1b01r179:FQ.R:=.le (.mul (-3) (.k 256)) (.v 13)
private noncomputable def lpc4d57c1b01r180:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpc4d57c1b01r181:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def lpc4d57c1b01r182:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 14))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpc4d57c1b01r183:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpc4d57c1b01r184:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpc4d57c1b01r185:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def lpc4d57c1b01r186:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpc4d57c1b01r187:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpc4d57c1b01r188:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def lpc4d57c1b01r189:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpc4d57c1b01r190:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpc4d57c1b01r191:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpc4d57c1b01r192:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lpc4d57c1b01r193:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpc4d57c1b01r194:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpc4d57c1b01r195:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpc4d57c1b01r196:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpc4d57c1b01r197:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.v 14) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpc4d57c1b01r198:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpc4d57c1b01r199:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpc4d57c1b01r200:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpc4d57c1b01r201:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpc4d57c1b01r202:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpc4d57c1b01r203:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpc4d57c1b01r204:FQ.R:=.le (.v 14) (.mul (2) (.v 4))
private noncomputable def lpc4d57c1b01r205:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpc4d57c1b01r206:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpc4d57c1b01r207:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpc4d57c1b01r208:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpc4d57c1b01r209:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpc4d57c1b01r210:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lpc4d57c1b01r211:FQ.R:=.le (.mul (-6) (.k 256)) (.v 13)
private noncomputable def lpc4d57c1b01r212:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpc4d57c1b01r213:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (21223826706) (.sub (.v 0) (.v 1))) (.mul (24838620075) (.v 1))) (.mul (-22008419001) (.v 2))) (.mul (3917844281) (.v 3))) (.mul (14641846895) (.sub (.v 4) (.v 5)))) (.mul (-18559675175) (.v 6))) (.mul (-3201514070) (.sub (.v 7) (.v 5)))) (.mul (508032173) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (454983511) (.v 9))) (.mul (677250827) (.v 10))) (.mul (-7909527807) (.v 11))) (.mul (100) (.v 12))) (.mul (776815704) (.v 13))) (.mul (800378499) (.v 14))) (.k 0)
private noncomputable def lpc4d57c1b01r214:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lpc4d57c1b01r215:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpc4d57c1b01r216:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpc4d57c1b01r217:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lpc4d57c1b01r218:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpc4d57c1b01r219:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpc4d57c1b01r220:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lpc4d57c1b01r221:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpc4d57c1b01r222:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def lpc4d57c1b01r223:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lpc4d57c1b01r224:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpc4d57c1b01r225:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lpc4d57c1b01r226:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpc4d57c1b01r227:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lpc4d57c1b01r228:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lpc4d57c1b01r229:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lpc4d57c1b01r230:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpc4d57c1b01r231:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def lpc4d57c1b01r232:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpc4d57c1b01r233:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpc4d57c1b01r234:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lpc4d57c1b01r235:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lpc4d57c1b01r236:FQ.R:=.le (.mul (6) (.k 256)) (.v 14)
private noncomputable def lpc4d57c1b01r237:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lpc4d57c1b01r238:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def lpc4d57c1b01r239:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def lpc4d57c1b01r240:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpc4d57c1b01r241:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 115))
private noncomputable def lpc4d57c1b01r242:FQ.R:=.le (.mul (2) (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpc4d57c1b01r243:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lpc4d57c1b01r244:FQ.R:=.le (.mul (0) (.k 256)) (.v 14)
private noncomputable def lpc4d57c1b01r245:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpc4d57c1b01r246:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpc4d57c1b01r247:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpc4d57c1b01r248:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpc4d57c1b01r249:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def lpc4d57c1b01r250:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpc4d57c1b01r251:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpc4d57c1b01r252:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpc4d57c1b01r253:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpc4d57c1b01r254:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpc4d57c1b01r255:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lpc4d57c1b01r256:FQ.R:=.le (.v 15) (.k 256)
private noncomputable def lpc4d57c1b01r257:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lpc4d57c1b01r258:FQ.R:=.le (.v 15) (.mul (2) (.k 256))
private noncomputable def lpc4d57c1b01r259:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lpc4d57c1b01r260:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpc4d57c1b01r261:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpc4d57c1b01r262:FQ.R:=.le (.sub (.v 15) (.k 256)) (.v 13)
private noncomputable def lpc4d57c1b01r263:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 15))) (.v 14)
private noncomputable def lpc4d57c1b01r264:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lpc4d57c1b01r265:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpc4d57c1b01r266:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def lpc4d57c1b01r267:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lpc4d57c1b01r268:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpc4d57c1b01r269:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpc4d57c1b01r270:FQ.R:=.le (.v 3) (.k 141)
private noncomputable def lpc4d57c1b01r271:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpc4d57c1b01r272:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 3)
private noncomputable def lpc4d57c1b01r273:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lpc4d57c1b01r274:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lpc4d57c1b01r275:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 89))
private noncomputable def lpc4d57c1b01r276:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def lpc4d57c1b01r277:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpc4d57c1b01r278:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def lpc4d57c1b01r279:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpc4d57c1b01r280:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lpc4d57c1b01r281:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpc4d57c1b01r282:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpc4d57c1b01r283:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def lpc4d57c1b01r284:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def lpc4d57c1b01r285:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 86))
private noncomputable def lpc4d57c1b01r286:FQ.R:=.le (.v 9) (.k 322)
private noncomputable def lpc4d57c1b01r287:FQ.R:=.le (.add (.k 322) (.k 1)) (.v 9)
private noncomputable def lpc4d57c1b01r288:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def lpc4d57c1b01r289:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lpc4d57c1b01r290:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 87))
private noncomputable def lpc4d57c1b01r291:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def lpc4d57c1b01r292:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def lpc4d57c1b01r293:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpc4d57c1b01r294:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 3)
private noncomputable def lpc4d57c1b01r295:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpc4d57c1b01r296:FQ.R:=.le (.add (.k 286) (.k 1)) (.v 9)
private noncomputable def lpc4d57c1b01r297:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpc4d57c1b01r298:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpc4d57c1b01r299:FQ.R:=.le (.v 9) (.k 304)
private noncomputable def lpc4d57c1b01r300:FQ.R:=.le (.add (.k 304) (.k 1)) (.v 9)
private noncomputable def lpc4d57c1b01r301:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def lpc4d57c1b01r302:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 86))
private noncomputable def lpc4d57c1b01r303:FQ.R:=.le (.mul (2) (.add (.k 86) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpc4d57c1b01r304:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lpc4d57c1b01r305:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lpc4d57c1b01r306:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lpc4d57c1b01r307:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lpc4d57c1b01r308:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lpc4d57c1b01r309:FQ.R:=.le (.v 9) (.k 829)
private noncomputable def lpc4d57c1b01r310:FQ.R:=.le (.add (.k 829) (.k 1)) (.v 9)
private noncomputable def lpc4d57c1b01r311:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpc4d57c1b01r312:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpc4d57c1b01r313:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lpc4d57c1b01r314:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpc4d57c1b01r315:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpc4d57c1b01r316:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 215))
private noncomputable def lpc4d57c1b01r317:FQ.R:=.le (.mul (4) (.add (.k 215) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpc4d57c1b01r318:FQ.R:=.le (.v 3) (.k 277)
private noncomputable def lpc4d57c1b01r319:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.k 256))
private noncomputable def lpc4d57c1b01r320:FQ.R:=.le (.add (.k 277) (.k 1)) (.v 3)
private noncomputable def lpc4d57c1b01r321:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpc4d57c1b01r322:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpc4d57c1b01r323:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lpc4d57c1b01r324:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 256))
private noncomputable def lpc4d57c1b01r325:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 256))
private noncomputable def lpc4d57c1b01r326:FQ.R:=.le (.mul (11) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpc4d57c1b01r327:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 256))
private noncomputable def lpc4d57c1b01r328:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 256))
private noncomputable def lpc4d57c1b01r329:FQ.R:=.le (.mul (17) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpc4d57c1b01r330:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lpc4d57c1b01r331:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def lpc4d57c1b01r332:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def lpc4d57c1b01r333:FQ.R:=.le (.v 16) (.mul (3) (.k 256))
private noncomputable def lpc4d57c1b01r334:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def lpc4d57c1b01r335:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 16))) (.v 14)
private noncomputable def lpc4d57c1b01r336:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lpc4d57c1b01r337:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lpc4d57c1b01r338:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def lpc4d57c1b01r339:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def lpc4d57c1b01r340:FQ.R:=.le (.v 10) (.k 347)
private noncomputable def lpc4d57c1b01r341:FQ.R:=.le (.add (.k 347) (.k 1)) (.v 10)
@[reducible] private noncomputable def lpc4d57c1b01c0:List FQ.C:=[⟨[lpc4d57c1b01r0,lpc4d57c1b01r1],[1,1]⟩,⟨[lpc4d57c1b01r1,lpc4d57c1b01r0],[1,1]⟩,⟨[lpc4d57c1b01r2,lpc4d57c1b01r3],[1,1]⟩]
private theorem lpc4d57c1b01k0:FQ.allOk 1 lpc4d57c1b01c0=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c1:List FQ.C:=[⟨[lpc4d57c1b01r4,lpc4d57c1b01r5,lpc4d57c1b01r6],[4,1,1]⟩,⟨[lpc4d57c1b01r4,lpc4d57c1b01r5,lpc4d57c1b01r7],[4,1,1]⟩,⟨[lpc4d57c1b01r4,lpc4d57c1b01r5,lpc4d57c1b01r8],[4,1,1]⟩,⟨[lpc4d57c1b01r1,lpc4d57c1b01r9,lpc4d57c1b01r10],[2,1,1]⟩,⟨[lpc4d57c1b01r11,lpc4d57c1b01r12,lpc4d57c1b01r13],[2,1,1]⟩,⟨[lpc4d57c1b01r14,lpc4d57c1b01r0,lpc4d57c1b01r15],[1,1,1]⟩]
private theorem lpc4d57c1b01k1:FQ.allOk 2 lpc4d57c1b01c1=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c2:List FQ.C:=[⟨[lpc4d57c1b01r16,lpc4d57c1b01r17],[1,1]⟩,⟨[lpc4d57c1b01r18,lpc4d57c1b01r19],[1,1]⟩,⟨[lpc4d57c1b01r20,lpc4d57c1b01r21],[1,1]⟩,⟨[lpc4d57c1b01r21,lpc4d57c1b01r20],[1,1]⟩]
private theorem lpc4d57c1b01k2:FQ.allOk 3 lpc4d57c1b01c2=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c3:List FQ.C:=[⟨[lpc4d57c1b01r4,lpc4d57c1b01r22,lpc4d57c1b01r23,lpc4d57c1b01r24,lpc4d57c1b01r25,lpc4d57c1b01r26],[8,-4,1,4,4,8]⟩]
private theorem lpc4d57c1b01k3:FQ.allOk 5 lpc4d57c1b01c3=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c4:List FQ.C:=[⟨[lpc4d57c1b01r27,lpc4d57c1b01r28,lpc4d57c1b01r29,lpc4d57c1b01r30,lpc4d57c1b01r31,lpc4d57c1b01r32,lpc4d57c1b01r33],[10,12,-6,1,-6,2,10]⟩,⟨[lpc4d57c1b01r11,lpc4d57c1b01r34,lpc4d57c1b01r35,lpc4d57c1b01r36,lpc4d57c1b01r37,lpc4d57c1b01r38,lpc4d57c1b01r39],[3,2,3,4,1,1,6]⟩,⟨[lpc4d57c1b01r27,lpc4d57c1b01r40,lpc4d57c1b01r41,lpc4d57c1b01r36,lpc4d57c1b01r42,lpc4d57c1b01r43,lpc4d57c1b01r44],[5,3,3,4,1,6,3]⟩,⟨[lpc4d57c1b01r27,lpc4d57c1b01r40,lpc4d57c1b01r45,lpc4d57c1b01r46,lpc4d57c1b01r47,lpc4d57c1b01r48],[2,1,1,1,-3,1]⟩]
private theorem lpc4d57c1b01k4:FQ.allOk 6 lpc4d57c1b01c4=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c5:List FQ.C:=[⟨[lpc4d57c1b01r11,lpc4d57c1b01r49,lpc4d57c1b01r36,lpc4d57c1b01r50,lpc4d57c1b01r51,lpc4d57c1b01r52,lpc4d57c1b01r53,lpc4d57c1b01r54],[3,3,4,3,1,2,3,8]⟩,⟨[lpc4d57c1b01r11,lpc4d57c1b01r34,lpc4d57c1b01r35,lpc4d57c1b01r36,lpc4d57c1b01r55,lpc4d57c1b01r56,lpc4d57c1b01r57,lpc4d57c1b01r58],[3,3,5,6,1,-1,1,9]⟩,⟨[lpc4d57c1b01r27,lpc4d57c1b01r59,lpc4d57c1b01r36,lpc4d57c1b01r60,lpc4d57c1b01r61,lpc4d57c1b01r62,lpc4d57c1b01r63,lpc4d57c1b01r48],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem lpc4d57c1b01k5:FQ.allOk 7 lpc4d57c1b01c5=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c6:List FQ.C:=[⟨[lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r41,lpc4d57c1b01r64,lpc4d57c1b01r65,lpc4d57c1b01r66,lpc4d57c1b01r67,lpc4d57c1b01r68,lpc4d57c1b01r69],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r41,lpc4d57c1b01r64,lpc4d57c1b01r65,lpc4d57c1b01r66,lpc4d57c1b01r67,lpc4d57c1b01r70,lpc4d57c1b01r69],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r41,lpc4d57c1b01r64,lpc4d57c1b01r65,lpc4d57c1b01r66,lpc4d57c1b01r67,lpc4d57c1b01r71,lpc4d57c1b01r69],[1,51,43,2,2,1,4,1,1]⟩,⟨[lpc4d57c1b01r11,lpc4d57c1b01r34,lpc4d57c1b01r35,lpc4d57c1b01r64,lpc4d57c1b01r72,lpc4d57c1b01r73,lpc4d57c1b01r74,lpc4d57c1b01r75,lpc4d57c1b01r76],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpc4d57c1b01r11,lpc4d57c1b01r34,lpc4d57c1b01r35,lpc4d57c1b01r64,lpc4d57c1b01r72,lpc4d57c1b01r73,lpc4d57c1b01r74,lpc4d57c1b01r75,lpc4d57c1b01r77],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpc4d57c1b01r11,lpc4d57c1b01r34,lpc4d57c1b01r35,lpc4d57c1b01r64,lpc4d57c1b01r72,lpc4d57c1b01r73,lpc4d57c1b01r75,lpc4d57c1b01r78,lpc4d57c1b01r79],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[lpc4d57c1b01r80,lpc4d57c1b01r81,lpc4d57c1b01r82,lpc4d57c1b01r83,lpc4d57c1b01r84,lpc4d57c1b01r85,lpc4d57c1b01r86,lpc4d57c1b01r87,lpc4d57c1b01r88],[5,5,11,54,-10,27,28,5,210]⟩,⟨[lpc4d57c1b01r11,lpc4d57c1b01r34,lpc4d57c1b01r89,lpc4d57c1b01r90,lpc4d57c1b01r91,lpc4d57c1b01r92,lpc4d57c1b01r93,lpc4d57c1b01r94],[12,8,4,4,12,8,-3,12]⟩,⟨[lpc4d57c1b01r27,lpc4d57c1b01r95,lpc4d57c1b01r96,lpc4d57c1b01r97,lpc4d57c1b01r98,lpc4d57c1b01r99,lpc4d57c1b01r100,lpc4d57c1b01r101],[14,4,12,8,-3,6,6,12]⟩]
private theorem lpc4d57c1b01k6:FQ.allOk 8 lpc4d57c1b01c6=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c7:List FQ.C:=[⟨[lpc4d57c1b01r27,lpc4d57c1b01r40,lpc4d57c1b01r41,lpc4d57c1b01r64,lpc4d57c1b01r102,lpc4d57c1b01r103,lpc4d57c1b01r104,lpc4d57c1b01r105,lpc4d57c1b01r106,lpc4d57c1b01r107],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r35,lpc4d57c1b01r108,lpc4d57c1b01r73,lpc4d57c1b01r109,lpc4d57c1b01r110,lpc4d57c1b01r111,lpc4d57c1b01r112,lpc4d57c1b01r113],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lpc4d57c1b01r11,lpc4d57c1b01r114,lpc4d57c1b01r115,lpc4d57c1b01r116,lpc4d57c1b01r117,lpc4d57c1b01r83,lpc4d57c1b01r118,lpc4d57c1b01r119,lpc4d57c1b01r120,lpc4d57c1b01r121],[3,1,3,1,4,4,-1,2,4,1]⟩,⟨[lpc4d57c1b01r27,lpc4d57c1b01r40,lpc4d57c1b01r41,lpc4d57c1b01r122,lpc4d57c1b01r92,lpc4d57c1b01r123,lpc4d57c1b01r124,lpc4d57c1b01r125,lpc4d57c1b01r62,lpc4d57c1b01r126],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lpc4d57c1b01k7:FQ.allOk 9 lpc4d57c1b01c7=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c8:List FQ.C:=[⟨[lpc4d57c1b01r27,lpc4d57c1b01r40,lpc4d57c1b01r127,lpc4d57c1b01r128,lpc4d57c1b01r129,lpc4d57c1b01r130,lpc4d57c1b01r131,lpc4d57c1b01r132,lpc4d57c1b01r133,lpc4d57c1b01r134,lpc4d57c1b01r135],[20,40,20,40,15,4,40,4,192,16,220]⟩]
private theorem lpc4d57c1b01k8:FQ.allOk 10 lpc4d57c1b01c8=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c9:List FQ.C:=[⟨[lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r136,lpc4d57c1b01r137,lpc4d57c1b01r138,lpc4d57c1b01r139,lpc4d57c1b01r140,lpc4d57c1b01r141,lpc4d57c1b01r142,lpc4d57c1b01r143,lpc4d57c1b01r144,lpc4d57c1b01r145],[21,30,21,55,180,140,-30,3,49,19,12,3]⟩,⟨[lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r136,lpc4d57c1b01r137,lpc4d57c1b01r138,lpc4d57c1b01r146,lpc4d57c1b01r139,lpc4d57c1b01r140,lpc4d57c1b01r141,lpc4d57c1b01r147,lpc4d57c1b01r148,lpc4d57c1b01r120],[292,80,292,92,316,80,584,-139,8,8,32,236]⟩]
private theorem lpc4d57c1b01k9:FQ.allOk 11 lpc4d57c1b01c9=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c10:List FQ.C:=[⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r155,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r158,lpc4d57c1b01r159,lpc4d57c1b01r160,lpc4d57c1b01r161],[2,1016064346,13097973359,7229586738,200,909967022,1354501654,7769670297,15110931349,7769702299,14238716702,32002,-7835656560,1553631408,1600756998]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r155,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r158,lpc4d57c1b01r159,lpc4d57c1b01r160,lpc4d57c1b01r162,lpc4d57c1b01r163],[2,1016064346,13097973359,7229586738,909967022,1354501654,7769670297,15110931349,7769702299,14238716702,32002,-7835656560,1553631408,200,1600756998]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r152,lpc4d57c1b01r165,lpc4d57c1b01r166,lpc4d57c1b01r167,lpc4d57c1b01r168,lpc4d57c1b01r169,lpc4d57c1b01r158,lpc4d57c1b01r170,lpc4d57c1b01r171],[4,2032128692,3107262816,84895242820,14459173476,400,1819934044,2709003308,12508919288,27834405396,74238700700,643028008,45761331300,14641846895,3201513996]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r152,lpc4d57c1b01r165,lpc4d57c1b01r166,lpc4d57c1b01r167,lpc4d57c1b01r168,lpc4d57c1b01r169,lpc4d57c1b01r158,lpc4d57c1b01r170,lpc4d57c1b01r162,lpc4d57c1b01r163],[4,2032128692,3107262816,84895242820,14459173476,1819934044,2709003308,12508919288,27834405396,74238700700,643028008,45761331300,14641846895,400,3201513996]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r152,lpc4d57c1b01r165,lpc4d57c1b01r166,lpc4d57c1b01r167,lpc4d57c1b01r168,lpc4d57c1b01r169,lpc4d57c1b01r158,lpc4d57c1b01r172,lpc4d57c1b01r173],[4,2032128692,3107262816,84895242820,14459173476,400,1819934044,2709003308,12508919288,27834405396,74238700700,643028008,45761331300,11440332899,3201513996]⟩]
private theorem lpc4d57c1b01k10:FQ.allOk 14 lpc4d57c1b01c10=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c11:List FQ.C:=[⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r175,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r176,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r178,lpc4d57c1b01r179],[4,2032128692,3107262816,33453844630,117449025117,8151170377,4528937352,14459173476,400,1142683217,844514835,19494411515,82824681628,-12975718985,677250827,3201513996]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r175,lpc4d57c1b01r40,lpc4d57c1b01r176,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r178,lpc4d57c1b01r162,lpc4d57c1b01r163],[4,2032128692,3107262816,33453844630,117449025117,8151170377,4528937352,14459173476,1142683217,844514835,19494411515,82824681628,-12975718985,677250827,400,3201513996]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r175,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r181,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r182,lpc4d57c1b01r178,lpc4d57c1b01r179],[12,6096386076,9321788448,97142469742,394093222595,29957941713,7035488470,43377520428,1200,20263522190,28087951260,275898442092,-43497889823,1142683217,2031752481,9604541988]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r175,lpc4d57c1b01r40,lpc4d57c1b01r181,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r182,lpc4d57c1b01r178,lpc4d57c1b01r162,lpc4d57c1b01r163],[12,6096386076,9321788448,97142469742,394093222595,29957941713,7035488470,43377520428,20263522190,28087951260,275898442092,-43497889823,1142683217,2031752481,1200,9604541988]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r183,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r177,lpc4d57c1b01r182,lpc4d57c1b01r185,lpc4d57c1b01r179],[3,1524096519,2330447112,8050344112,4207951260,10844380107,300,41832333048,2031752481,7021987815,24682270713,20671493145,-19652489749,454983511,48657085713,2401135497]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r183,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r177,lpc4d57c1b01r182,lpc4d57c1b01r185,lpc4d57c1b01r162,lpc4d57c1b01r163],[3,1524096519,2330447112,8050344112,4207951260,10844380107,41832333048,2031752481,7021987815,24682270713,20671493145,-19652489749,454983511,48657085713,300,2401135497]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r187,lpc4d57c1b01r179,lpc4d57c1b01r188],[4,2032128692,3107262816,13386589134,59917974948,81944,27561990860,14459173476,400,22880665650,83075454724,-13017514501,20171662342,909967022,3201513996,9099670220]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r165,lpc4d57c1b01r168,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r179,lpc4d57c1b01r189],[4,2032128692,3107262816,63434857288,69017645168,9362650420,14459173476,400,9099670220,22880665650,9099752164,83075454724,-13017514501,20171662342,3201513996,909967022]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r179,lpc4d57c1b01r190,lpc4d57c1b01r191],[20,10160643460,15536314080,90996612500,211221745380,72295867380,2000,90997111920,13545016540,137810773740,183308715120,142386347580,-65087572505,16007569980,2274938041,2274897069]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r192,lpc4d57c1b01r179,lpc4d57c1b01r193],[4,2032128692,3107262816,27036094464,32618964288,9099752164,13912485530,14459173476,400,22880665650,55776444064,-13017514501,20171662342,13649505330,3201513996,909967022]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r179,lpc4d57c1b01r194],[12,6096386076,9321788448,90996894212,208630816704,27299256492,43377520428,1200,18199340440,8127009924,28087951260,82685972580,140030321532,-39052543503,9604541988,454983511]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r179,lpc4d57c1b01r195],[24,12192772152,18643576896,53020524144,159315104848,54598512984,165371945160,86755040856,2400,18199340440,137283993900,316459323944,-78105087006,121029974052,19209083976,454983511]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r40,lpc4d57c1b01r184,lpc4d57c1b01r165,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r187,lpc4d57c1b01r162,lpc4d57c1b01r163],[4,2032128692,3107262816,22749239554,87742946008,9099752164,14459173476,9099670220,13518015230,9362650420,83075454724,-13017514501,10809011922,909967022,400,3201513996]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r196,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r197,lpc4d57c1b01r179,lpc4d57c1b01r198,lpc4d57c1b01r188],[20,10160643460,15536314080,121880229745,137810773740,72295867380,2000,114403328250,265582438680,149794015500,-65087572505,100858311710,10243,16007569980,4549824867,45498555960]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r196,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r179,lpc4d57c1b01r189],[4,2032128692,3107262816,19826282540,9099752164,9362650420,14459173476,400,9099670220,22880665650,48566632140,34508822584,-13017514501,20171662342,3201513996,909967022]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r165,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r179,lpc4d57c1b01r199,lpc4d57c1b01r190,lpc4d57c1b01r191],[20,10160643460,15536314080,105610872690,72295867380,2000,90997111920,36705485820,77697842430,142386347580,-65087572505,23160469280,16007569980,14614260190,2274938041,2274897069]⟩]
private theorem lpc4d57c1b01k11:FQ.allOk 15 lpc4d57c1b01c11=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c12:List FQ.C:=[⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r197,lpc4d57c1b01r179,lpc4d57c1b01r199,lpc4d57c1b01r193],[4,2032128692,3107262816,5319953628,81944,36661661080,14459173476,400,22880665650,46676773844,-13017514501,20171662342,454983511,3201513996,2537833751,454983511]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r179,lpc4d57c1b01r194],[12,6096386076,9321788448,8310921632,43258871544,27299256492,82685972580,43377520428,1200,18199340440,68641996950,140030321532,-39052543503,60514987026,9604541988,454983511]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r197,lpc4d57c1b01r179,lpc4d57c1b01r199,lpc4d57c1b01r200,lpc4d57c1b01r188],[20,10160643460,15536314080,26598538980,228807271080,72295867380,2000,114403328250,233383459500,-65087572505,100858311710,10243,16007569980,1315246775,4549824867,45498555960]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r179,lpc4d57c1b01r189],[4,2032128692,3107262816,54335105124,69017645168,9099752164,9362650420,14459173476,400,9099670220,22880665650,83075454724,-13017514501,20171662342,3201513996,909967022]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r179,lpc4d57c1b01r199,lpc4d57c1b01r190,lpc4d57c1b01r191],[100,50803217300,77681570400,155395684860,761147890740,361479336900,10000,299589874740,572016641250,1022723107620,-325437862525,504291558550,80037849900,150769143380,3604905962,19144269588]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r196,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r197,lpc4d57c1b01r179,lpc4d57c1b01r199,lpc4d57c1b01r201],[4,2032128692,3107262816,81944,36661661080,14459173476,400,22880665650,44016797030,2659976814,-13017514501,20171662342,454983511,3201513996,5197810565,454983511]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r197,lpc4d57c1b01r179,lpc4d57c1b01r199,lpc4d57c1b01r202,lpc4d57c1b01r188],[260,132088364980,201972083040,2874395535390,939846275940,26000,1478140775940,9102491310,2851991978820,-846138442565,1302055560920,4549958026,208098409740,121741338440,9099649734,500484730140]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r197,lpc4d57c1b01r179,lpc4d57c1b01r199,lpc4d57c1b01r203,lpc4d57c1b01r188],[40,20321286920,31072628160,53197077960,431615542920,144591734760,4000,228806656500,466766919000,-130175145010,201716623420,1299970448,32015139960,9130243360,649974981,64998112680]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r179,lpc4d57c1b01r199,lpc4d57c1b01r191],[4,2032128692,3107262816,14419623848,9099752164,27561990860,14459173476,400,9099670220,22880665650,46676773844,-13017514501,20171662342,3201513996,262916196,909967022]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r196,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r197,lpc4d57c1b01r179,lpc4d57c1b01r204,lpc4d57c1b01r198],[20,10160643460,15536314080,121880229745,72295867380,2000,67589666430,46813661820,218768776860,196607677320,-65087572505,54044649890,10243,16007569980,45498555960,4549824867]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r197,lpc4d57c1b01r179,lpc4d57c1b01r204,lpc4d57c1b01r200],[20,10160643460,15536314080,136494912385,302218857300,72295867380,2000,13545016540,46813661820,137810159160,233383459500,-65087572505,10243,16007569980,45498555960,4549824867]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r196,lpc4d57c1b01r177,lpc4d57c1b01r197,lpc4d57c1b01r179,lpc4d57c1b01r204,lpc4d57c1b01r201],[40,20321286920,31072628160,103956313730,144591734760,4000,27090033080,275620318320,366616815660,125529721225,341237197775,-130175145010,4549845353,32015139960,614580,4549824867]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r197,lpc4d57c1b01r179,lpc4d57c1b01r204,lpc4d57c1b01r202],[260,132088364980,201972083040,1751684736670,3746852150220,939846275940,26000,176085215020,790570598340,1882528566420,2851991978820,-846138442565,4549958026,208098409740,500484730140,9099649734]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r192,lpc4d57c1b01r179,lpc4d57c1b01r204,lpc4d57c1b01r203],[24,12192772152,18643576896,16621351600,31918246776,147172358888,86755040856,2400,137283993900,280060151400,-78105087006,121029974052,18199586272,19209083976,54598512984,454983511]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r183,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r197,lpc4d57c1b01r162,lpc4d57c1b01r163],[4,2032128692,3107262816,13649441326,9099588276,24045172524,14459173476,27299010660,2709003308,45761331300,45761331300,10278092964,-13017514501,909967022,400,3201513996]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r205,lpc4d57c1b01r165,lpc4d57c1b01r168,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r192,lpc4d57c1b01r206,lpc4d57c1b01r179],[4,2032128692,3107262816,32618964288,9099816168,14459173476,400,4812669362,22880665650,9099752164,55776444064,-13017514501,20171662342,13649505330,909967022,3201513996]⟩]
private theorem lpc4d57c1b01k12:FQ.allOk 15 lpc4d57c1b01c12=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c13:List FQ.C:=[⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r205,lpc4d57c1b01r165,lpc4d57c1b01r168,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r192,lpc4d57c1b01r206,lpc4d57c1b01r162,lpc4d57c1b01r163],[4,2032128692,3107262816,32618964288,9099816168,14459173476,4812669362,22880665650,9099752164,55776444064,-13017514501,20171662342,13649505330,909967022,400,3201513996]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r207,lpc4d57c1b01r179,lpc4d57c1b01r198,lpc4d57c1b01r188],[40,20321286920,31072628160,543349361145,599176676580,275621547480,144591734760,4000,228806656500,830753318080,-130175145010,201716623420,10243,32015139960,9099659977,90997419210]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r196,lpc4d57c1b01r177,lpc4d57c1b01r179,lpc4d57c1b01r191],[4,2032128692,3107262816,1627024044,14459173476,400,9099670220,2709003308,9362650420,9099752164,27561990860,11904971060,34771802784,-13017514501,3201513996,909967022]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r196,lpc4d57c1b01r177,lpc4d57c1b01r207,lpc4d57c1b01r179,lpc4d57c1b01r193],[44,22353415612,34179890976,81594956024,159050908236,4400,29799036388,102989154620,72798263144,303181899460,144604186990,441637687054,-143192659511,2729901066,35216653956,7279736176]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r196,lpc4d57c1b01r177,lpc4d57c1b01r179,lpc4d57c1b01r194],[12,6096386076,9321788448,13980742352,43377520428,1200,18199340440,8127009924,28087951260,27299256492,82685972580,35714913180,104315408352,-39052543503,9604541988,454983511]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r196,lpc4d57c1b01r177,lpc4d57c1b01r179,lpc4d57c1b01r195],[24,12192772152,18643576896,27961484704,86755040856,2400,18199340440,16254019848,56175902520,54598512984,165371945160,71429826360,245029497584,-78105087006,19209083976,454983511]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r205,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r179,lpc4d57c1b01r208,lpc4d57c1b01r200,lpc4d57c1b01r188],[20,10160643460,15536314080,26598538980,227492280380,72295867380,2000,1314990700,114403328250,233383459500,-65087572505,100858311710,16007569980,10243,4549824867,45498555960]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r165,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r196,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r179,lpc4d57c1b01r189],[4,2032128692,3107262816,28926034704,14459173476,400,9099670220,13518015230,9099752164,9362650420,39203981720,43871473004,-13017514501,10809011922,3201513996,909967022]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r165,lpc4d57c1b01r168,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r179,lpc4d57c1b01r191],[4,2032128692,3107262816,14419623848,8836835968,27561990860,14459173476,400,9099670220,22880665650,262916196,46676773844,-13017514501,20171662342,3201513996,909967022]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r196,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r207,lpc4d57c1b01r179,lpc4d57c1b01r193],[44,22353415612,34179890976,8796692880,72798263144,303181899460,159050908236,4400,251687322150,447786086450,138455787594,-143192659511,221888285762,2729901066,35216653956,7279736176]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r196,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r179,lpc4d57c1b01r194],[12,6096386076,9321788448,26637028280,27299256492,82685972580,43377520428,1200,18199340440,68641996950,131719399900,8310921632,-39052543503,60514987026,9604541988,454983511]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r165,lpc4d57c1b01r168,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r179,lpc4d57c1b01r195],[24,12192772152,18643576896,107619037128,159315104848,165371945160,86755040856,2400,18199340440,137283993900,54598512984,316459323944,-78105087006,121029974052,19209083976,454983511]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r196,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r207,lpc4d57c1b01r179,lpc4d57c1b01r201],[44,22353415612,34179890976,8796692880,72798263144,303181899460,159050908236,4400,251687322150,447786086450,138455787594,-143192659511,221888285762,2729901066,35216653956,7279736176]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r205,lpc4d57c1b01r165,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r207,lpc4d57c1b01r179,lpc4d57c1b01r202,lpc4d57c1b01r188],[500,254016086500,388407852000,5482564019830,1807396684500,50000,115119056320,2828578544420,31504661830,5470600088420,-1627189312625,2489953130920,4549958026,400189249500,18199319954,1091969440240]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r207,lpc4d57c1b01r179,lpc4d57c1b01r203,lpc4d57c1b01r188],[520,264176729960,403944166080,102301812480,691562013480,5766998511720,1879692551880,52000,2974486534500,6067969947000,-1692276885130,2622316104460,9099793136,416196819480,9099659977,1091969849960]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r165,lpc4d57c1b01r168,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r179,lpc4d57c1b01r190,lpc4d57c1b01r191],[100,50803217300,77681570400,4626541480,761147890740,361479336900,10000,299589874740,572016641250,155395684860,1022723107620,-325437862525,504291558550,80037849900,3604905962,19144269588]⟩]
private theorem lpc4d57c1b01k13:FQ.allOk 15 lpc4d57c1b01c13=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c14:List FQ.C:=[⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r207,lpc4d57c1b01r179,lpc4d57c1b01r193],[44,22353415612,34179890976,147252480474,276911575188,72798263144,303181899460,159050908236,4400,251687322150,586241874044,-143192659511,221888285762,2729901066,35216653956,7279736176]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r183,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r177,lpc4d57c1b01r182,lpc4d57c1b01r207,lpc4d57c1b01r162,lpc4d57c1b01r163],[300,152409651900,233044711200,723939268345,1880507697390,1084438010700,3696662447670,203175248100,702198781500,2468227071300,2067149314500,-911012117785,13060293958,48657085713,30000,240113549700]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r209,lpc4d57c1b01r179,lpc4d57c1b01r198,lpc4d57c1b01r188],[60,30481930380,46608942240,815023606390,898764707580,413432730940,216887602140,6000,343209984750,1246129772260,-195262717515,302574935130,20486,48022709940,13649484844,136496282460]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r196,lpc4d57c1b01r177,lpc4d57c1b01r209,lpc4d57c1b01r179,lpc4d57c1b01r193],[20,10160643460,15536314080,37709048435,72295867380,2000,13545016540,46813252100,45498760820,137809954300,59524855300,219357365020,-65087572505,1364950533,16007569980,3184884577]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r205,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r209,lpc4d57c1b01r179,lpc4d57c1b01r200,lpc4d57c1b01r188],[60,30481930380,46608942240,79795616940,682476943570,216887602140,6000,3945484250,343209984750,700150378500,-195262717515,302574935130,20486,48022709940,13649484844,136496282460]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r209,lpc4d57c1b01r179,lpc4d57c1b01r193],[20,10160643460,15536314080,73757698335,163094821440,45498760820,137809954300,72295867380,2000,114403328250,278882220320,-65087572505,100858311710,1364950533,16007569980,3184884577]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r209,lpc4d57c1b01r179,lpc4d57c1b01r201],[20,10160643460,15536314080,73757698335,163094821440,45498760820,137809954300,72295867380,2000,114403328250,278882220320,-65087572505,100858311710,1364950533,16007569980,3184884577]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r205,lpc4d57c1b01r165,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r209,lpc4d57c1b01r179,lpc4d57c1b01r202,lpc4d57c1b01r188],[380,193052225740,295189967520,4208608268910,1373621480220,38000,118430197380,2153359660180,20303576570,4161296033620,-1236663877595,1896004345920,4549958026,304143829620,13649484844,864476455580]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r177,lpc4d57c1b01r186,lpc4d57c1b01r209,lpc4d57c1b01r179,lpc4d57c1b01r203,lpc4d57c1b01r188],[200,101606434600,155363140800,9597527240,265985389800,2288074759400,722958673800,20000,1144033282500,2333834595000,-650875725050,1008583117100,4549896568,160075699800,3412371211,454987608200]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r183,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r177,lpc4d57c1b01r182,lpc4d57c1b01r209,lpc4d57c1b01r162,lpc4d57c1b01r163],[240,121927721520,186435768960,562932386105,1309777815060,867550408560,3346586643840,162540198480,561759025200,1974581657040,1653719451600,-761247751370,3960623738,48657085713,24000,192090839760]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r176,lpc4d57c1b01r181,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r210,lpc4d57c1b01r178,lpc4d57c1b01r211],[4,2032128692,3107262816,26660438602,108391150413,14944576405,14459173476,400,1142683217,4528937352,844514835,12701005487,82824681628,-12975718985,677250827,3201513996]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r181,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r210,lpc4d57c1b01r182,lpc4d57c1b01r178,lpc4d57c1b01r211],[12,6096386076,9321788448,86589237037,380022245655,29957941713,10553232705,43377520428,1200,27299010660,17534718555,275898442092,-43497889823,1142683217,2031752481,9604541988]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r183,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r210,lpc4d57c1b01r182,lpc4d57c1b01r185,lpc4d57c1b01r211],[3,1524096519,2330447112,8050344112,4207951260,10844380107,300,41832333048,2031752481,7021987815,24682270713,20671493145,-19652489749,454983511,48657085713,2401135497]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r165,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r210,lpc4d57c1b01r186,lpc4d57c1b01r187,lpc4d57c1b01r211],[4,2032128692,3107262816,22749239554,87742946008,9099752164,14459173476,400,9099670220,13518015230,9362650420,83075454724,-13017514501,10809011922,909967022,3201513996]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r183,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r210,lpc4d57c1b01r197,lpc4d57c1b01r211],[4,2032128692,3107262816,13649441326,9099588276,24045172524,14459173476,400,27299010660,2709003308,45761331300,45761331300,10278092964,-13017514501,909967022,3201513996]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r205,lpc4d57c1b01r165,lpc4d57c1b01r168,lpc4d57c1b01r157,lpc4d57c1b01r210,lpc4d57c1b01r186,lpc4d57c1b01r192,lpc4d57c1b01r206,lpc4d57c1b01r211],[4,2032128692,3107262816,32618964288,9099816168,14459173476,400,4812669362,22880665650,9099752164,55776444064,-13017514501,20171662342,13649505330,909967022,3201513996]⟩]
private theorem lpc4d57c1b01k14:FQ.allOk 15 lpc4d57c1b01c14=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c15:List FQ.C:=[⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r183,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r210,lpc4d57c1b01r182,lpc4d57c1b01r207,lpc4d57c1b01r211],[300,152409651900,233044711200,723939268345,1880507697390,1084438010700,30000,3696662447670,203175248100,702198781500,2468227071300,2067149314500,-911012117785,13060293958,48657085713,240113549700]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r183,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r210,lpc4d57c1b01r182,lpc4d57c1b01r209,lpc4d57c1b01r211],[240,121927721520,186435768960,562932386105,1309777815060,867550408560,24000,3346586643840,162540198480,561759025200,1974581657040,1653719451600,-761247751370,3960623738,48657085713,192090839760]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r102,lpc4d57c1b01r175,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r176,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r212,lpc4d57c1b01r178,lpc4d57c1b01r211],[4,2032128692,3107262816,33453844630,117449025117,8151170377,4528937352,14459173476,400,1142683217,844514835,19494411515,82824681628,12975718985,677250827,3201513996]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r175,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r181,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r212,lpc4d57c1b01r182,lpc4d57c1b01r178,lpc4d57c1b01r211],[12,6096386076,9321788448,97142469742,394093222595,29957941713,7035488470,43377520428,1200,20263522190,28087951260,275898442092,43497889823,1142683217,2031752481,9604541988]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r183,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r212,lpc4d57c1b01r182,lpc4d57c1b01r185,lpc4d57c1b01r211],[3,1524096519,2330447112,8050344112,4207951260,10844380107,300,41832333048,2031752481,7021987815,24682270713,20671493145,19652489749,454983511,48657085713,2401135497]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r165,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r212,lpc4d57c1b01r186,lpc4d57c1b01r187,lpc4d57c1b01r211],[4,2032128692,3107262816,22749239554,87742946008,9099752164,14459173476,400,9099670220,13518015230,9362650420,83075454724,13017514501,10809011922,909967022,3201513996]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r183,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r156,lpc4d57c1b01r157,lpc4d57c1b01r212,lpc4d57c1b01r197,lpc4d57c1b01r211],[4,2032128692,3107262816,13649441326,9099588276,24045172524,14459173476,400,27299010660,2709003308,45761331300,45761331300,10278092964,13017514501,909967022,3201513996]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r35,lpc4d57c1b01r180,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r205,lpc4d57c1b01r165,lpc4d57c1b01r157,lpc4d57c1b01r212,lpc4d57c1b01r186,lpc4d57c1b01r192,lpc4d57c1b01r206,lpc4d57c1b01r211],[4,2032128692,3107262816,32618964288,9099752164,64004,14459173476,400,13912421526,22880665650,55776444064,13017514501,20171662342,13649505330,909967022,3201513996]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r183,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r212,lpc4d57c1b01r182,lpc4d57c1b01r207,lpc4d57c1b01r211],[300,152409651900,233044711200,723939268345,1880507697390,1084438010700,30000,3696662447670,203175248100,702198781500,2468227071300,2067149314500,911012117785,13060293958,48657085713,240113549700]⟩,⟨[lpc4d57c1b01r149,lpc4d57c1b01r150,lpc4d57c1b01r164,lpc4d57c1b01r183,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r151,lpc4d57c1b01r184,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r168,lpc4d57c1b01r156,lpc4d57c1b01r212,lpc4d57c1b01r182,lpc4d57c1b01r209,lpc4d57c1b01r211],[240,121927721520,186435768960,562932386105,1309777815060,867550408560,24000,3346586643840,162540198480,561759025200,1974581657040,1653719451600,761247751370,3960623738,48657085713,192090839760]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r11,lpc4d57c1b01r215,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r166,lpc4d57c1b01r167,lpc4d57c1b01r217,lpc4d57c1b01r162,lpc4d57c1b01r218,lpc4d57c1b01r219,lpc4d57c1b01r220],[1,776815704,14104465281,6247114184,3614793443,74,100,454983511,677250827,10568088880,872243945,508032173,15479170164,11440329825,11440332899,800378499]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r221,lpc4d57c1b01r165,lpc4d57c1b01r166,lpc4d57c1b01r217,lpc4d57c1b01r162,lpc4d57c1b01r218,lpc4d57c1b01r177,lpc4d57c1b01r219,lpc4d57c1b01r222],[12,9321788448,140776150856,71854953832,28477433404,1200,5459802132,108122637556,8127009924,12907336496,6096386076,242704907000,137283957900,2485183859,165761427304,9604541988]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r221,lpc4d57c1b01r165,lpc4d57c1b01r166,lpc4d57c1b01r218,lpc4d57c1b01r177,lpc4d57c1b01r219,lpc4d57c1b01r223,lpc4d57c1b01r224,lpc4d57c1b01r222],[12,9321788448,140776150856,71854953832,28477433404,1200,5459802132,108122637556,8127009924,12907336496,137283957900,2485183859,165761427304,242704907000,-6096386076,9604541988]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r221,lpc4d57c1b01r165,lpc4d57c1b01r166,lpc4d57c1b01r218,lpc4d57c1b01r177,lpc4d57c1b01r219,lpc4d57c1b01r225,lpc4d57c1b01r226,lpc4d57c1b01r222],[12,9321788448,140776150856,71854953832,28477433404,1200,5459802132,108122637556,8127009924,12907336496,137283957900,2485183859,165761427304,-240672778308,2032128692,9604541988]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r221,lpc4d57c1b01r165,lpc4d57c1b01r166,lpc4d57c1b01r218,lpc4d57c1b01r177,lpc4d57c1b01r219,lpc4d57c1b01r227,lpc4d57c1b01r228,lpc4d57c1b01r222],[12,9321788448,140776150856,71854953832,28477433404,1200,5459802132,108122637556,8127009924,12907336496,137283957900,2485183859,165761427304,236608520924,6096386076,9604541988]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r221,lpc4d57c1b01r165,lpc4d57c1b01r217,lpc4d57c1b01r162,lpc4d57c1b01r218,lpc4d57c1b01r229,lpc4d57c1b01r230,lpc4d57c1b01r231,lpc4d57c1b01r232,lpc4d57c1b01r161,lpc4d57c1b01r222],[8,231948232040,43157063654,800,3639868088,80686649368,5418006616,4064257384,33198284332,119112485200,14238716702,92410249404,13351129898,716330211,6214525632,6403027992]⟩]
private theorem lpc4d57c1b01k15:FQ.allOk 15 lpc4d57c1b01c15=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c16:List FQ.C:=[⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r102,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r155,lpc4d57c1b01r218,lpc4d57c1b01r233,lpc4d57c1b01r234,lpc4d57c1b01r235,lpc4d57c1b01r236],[6,3048193038,62188328702,91080460378,14238716702,33442293057,11753532843,600,2729901066,4063504962,68641996950,75095647198,2485183859,47457166842,4660894224,4802270994]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r234,lpc4d57c1b01r237,lpc4d57c1b01r238,lpc4d57c1b01r239,lpc4d57c1b01r240,lpc4d57c1b01r88,lpc4d57c1b01r241],[12,6096386076,9321788448,169253620260,71854953832,28477433404,1200,5459802132,8127009924,94914333684,2485183859,9604541988,303045385204,137283993900,150191294396,137283957900]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r234,lpc4d57c1b01r237,lpc4d57c1b01r238,lpc4d57c1b01r240,lpc4d57c1b01r88,lpc4d57c1b01r242],[12,6096386076,9321788448,303045385204,169253620260,71854953832,28477433404,1200,5459802132,8127009924,94914333684,2485183859,9604541988,137283993900,150191294396,165761427304]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r218,lpc4d57c1b01r234,lpc4d57c1b01r243,lpc4d57c1b01r244,lpc4d57c1b01r245,lpc4d57c1b01r240,lpc4d57c1b01r246],[12,6096386076,9321788448,152854090808,319444914656,71854953832,28477433404,1200,5459802132,150191294396,94914333684,2485183859,9604541988,165761427304,121029974052,8127009924]⟩]
private theorem lpc4d57c1b01k16:FQ.allOk 15 lpc4d57c1b01c16=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c17:List FQ.C:=[⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r247,lpc4d57c1b01r217,lpc4d57c1b01r162,lpc4d57c1b01r248,lpc4d57c1b01r249,lpc4d57c1b01r220],[20,15536314080,228806596500,116327939796,136457839716,175012065488,102716198108,2000,9099670220,13545016540,268477625412,165761427304,10160643460,183492941928,15761307669,165761427304,16007569980]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r250,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r247,lpc4d57c1b01r217,lpc4d57c1b01r162,lpc4d57c1b01r177,lpc4d57c1b01r249,lpc4d57c1b01r222],[20,15536314080,228806596500,116327939796,46965297912,89492541804,175012065488,102716198108,2000,9099670220,13545016540,76268885500,10160643460,183492941928,31768877649,165761427304,16007569980]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r250,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r247,lpc4d57c1b01r177,lpc4d57c1b01r249,lpc4d57c1b01r223,lpc4d57c1b01r224,lpc4d57c1b01r222],[20,15536314080,228806596500,116327939796,46965297912,89492541804,175012065488,102716198108,2000,9099670220,13545016540,76268885500,31768877649,165761427304,183492941928,-10160643460,16007569980]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r250,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r247,lpc4d57c1b01r177,lpc4d57c1b01r249,lpc4d57c1b01r225,lpc4d57c1b01r226,lpc4d57c1b01r222],[60,46608942240,686419789500,348983819388,140895893736,268477625412,525036196464,308148594324,6000,27299010660,40635049620,228806656500,95306632947,497284281912,-540318182324,10160643460,48022709940]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r250,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r247,lpc4d57c1b01r177,lpc4d57c1b01r249,lpc4d57c1b01r227,lpc4d57c1b01r228,lpc4d57c1b01r222],[20,15536314080,228806596500,116327939796,46965297912,89492541804,175012065488,102716198108,2000,9099670220,13545016540,76268885500,31768877649,165761427304,173332298468,10160643460,16007569980]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r221,lpc4d57c1b01r165,lpc4d57c1b01r166,lpc4d57c1b01r247,lpc4d57c1b01r217,lpc4d57c1b01r218,lpc4d57c1b01r230,lpc4d57c1b01r231,lpc4d57c1b01r252,lpc4d57c1b01r212,lpc4d57c1b01r222],[4,3107262816,84934217392,14459173476,400,1819934044,5126646524,2709003308,29756876028,1819934044,2032128692,56456865932,29605982536,8875612588,50316641932,7557712369,3201513996]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r221,lpc4d57c1b01r165,lpc4d57c1b01r166,lpc4d57c1b01r247,lpc4d57c1b01r217,lpc4d57c1b01r218,lpc4d57c1b01r230,lpc4d57c1b01r231,lpc4d57c1b01r252,lpc4d57c1b01r253,lpc4d57c1b01r222],[4,3107262816,84934217392,14459173476,400,1819934044,5126646524,2709003308,29756876028,1819934044,2032128692,56456865932,29605982536,8875612588,50316641932,7557712369,3201513996]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r221,lpc4d57c1b01r165,lpc4d57c1b01r166,lpc4d57c1b01r247,lpc4d57c1b01r217,lpc4d57c1b01r218,lpc4d57c1b01r230,lpc4d57c1b01r231,lpc4d57c1b01r252,lpc4d57c1b01r254,lpc4d57c1b01r222],[4,3107262816,84934217392,14459173476,400,1819934044,5126646524,2709003308,29756876028,1819934044,2032128692,56456865932,29605982536,8875612588,50316641932,7557712369,3201513996]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r221,lpc4d57c1b01r165,lpc4d57c1b01r166,lpc4d57c1b01r162,lpc4d57c1b01r218,lpc4d57c1b01r233,lpc4d57c1b01r161,lpc4d57c1b01r255,lpc4d57c1b01r256,lpc4d57c1b01r238],[6,3048193038,70388075428,33442293057,11753532843,600,2729901066,54061318778,4063504962,6453668248,118304260462,68641978950,2485183859,4660894224,41440356826,41440356826,4802270994]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r221,lpc4d57c1b01r165,lpc4d57c1b01r166,lpc4d57c1b01r162,lpc4d57c1b01r218,lpc4d57c1b01r233,lpc4d57c1b01r257,lpc4d57c1b01r255,lpc4d57c1b01r258,lpc4d57c1b01r244],[6,3048193038,70388075428,33442293057,11753532843,600,2729901066,54061318778,4063504962,6453668248,118304260462,68641978950,2485183859,4660894224,41440356826,41440356826,4802270994]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r221,lpc4d57c1b01r165,lpc4d57c1b01r166,lpc4d57c1b01r218,lpc4d57c1b01r233,lpc4d57c1b01r234,lpc4d57c1b01r257,lpc4d57c1b01r255,lpc4d57c1b01r259,lpc4d57c1b01r244],[6,3048193038,70388075428,33442293057,11753532843,600,2729901066,54061318778,4063504962,6453668248,68641978950,2485183859,47457166842,4660894224,41440356826,41440356826,4802270994]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r260,lpc4d57c1b01r217,lpc4d57c1b01r218,lpc4d57c1b01r233,lpc4d57c1b01r261,lpc4d57c1b01r262,lpc4d57c1b01r223,lpc4d57c1b01r263,lpc4d57c1b01r255],[6,33604017258,56812900923,33442293057,11753532843,600,2729901066,4063504962,34320998475,3048193038,35037961692,2485183859,20028842753,4660894224,12652771044,4802270994,14265436212]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r247,lpc4d57c1b01r162,lpc4d57c1b01r218,lpc4d57c1b01r264,lpc4d57c1b01r265,lpc4d57c1b01r266,lpc4d57c1b01r210,lpc4d57c1b01r161,lpc4d57c1b01r222],[4,2032128692,176593248132,87414375088,14149215804,400,1819934044,2709003308,15253777100,57675428780,75164312204,29402992904,57522422716,-44656770004,17858260073,3107262816,3201513996]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r153,lpc4d57c1b01r251,lpc4d57c1b01r218,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r237,lpc4d57c1b01r238,lpc4d57c1b01r240,lpc4d57c1b01r63,lpc4d57c1b01r267,lpc4d57c1b01r242],[4,2032128692,3107262816,215173483792,14459173476,400,2709003308,1819934044,186696132332,50316641932,132271395092,-7557712369,3201513996,45761331300,-98662456328,48496707888,139114878988]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r221,lpc4d57c1b01r162,lpc4d57c1b01r218,lpc4d57c1b01r266,lpc4d57c1b01r237,lpc4d57c1b01r238,lpc4d57c1b01r268,lpc4d57c1b01r269,lpc4d57c1b01r270],[2,1016064346,1553631408,65968239064,29005691092,21776104354,200,909967022,22880665650,28837714390,22880659650,-22328385002,1738827197,1600756998,1354501654,22328385002,28761211358]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r166,lpc4d57c1b01r162,lpc4d57c1b01r266,lpc4d57c1b01r237,lpc4d57c1b01r238,lpc4d57c1b01r271,lpc4d57c1b01r268,lpc4d57c1b01r269,lpc4d57c1b01r272],[8,4064257384,6214525632,91522638600,169790613648,28918346952,800,3639868088,176067352008,28246440144,-45761331300,17843360965,6403027992,84544689408,5418006616,45761331300,102716198108]⟩]
private theorem lpc4d57c1b01k17:FQ.allOk 16 lpc4d57c1b01c17=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c18:List FQ.C:=[⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r247,lpc4d57c1b01r162,lpc4d57c1b01r264,lpc4d57c1b01r266,lpc4d57c1b01r273,lpc4d57c1b01r161,lpc4d57c1b01r274],[20,10160643460,318299138304,26835397992,46965297912,264504607292,13223656304,2000,9099670220,13545016540,76268885500,173332298468,89492541804,-165761427304,31768877649,15536314080,16007569980]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r247,lpc4d57c1b01r162,lpc4d57c1b01r264,lpc4d57c1b01r266,lpc4d57c1b01r243,lpc4d57c1b01r244,lpc4d57c1b01r275,lpc4d57c1b01r276],[4,2032128692,3107262816,42622956120,56906826888,400,1819934044,2709003308,91522644600,45761325300,102332192784,21223826706,-66985152006,14641845395,3201513996,66985146006,31791105292]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r218,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r243,lpc4d57c1b01r244,lpc4d57c1b01r245,lpc4d57c1b01r240,lpc4d57c1b01r277],[4,2032128692,3107262816,60443841404,172928982828,14459173476,400,1819934044,2709003308,88033676004,28477433404,88592978036,-3917844281,3201513996,102716198108,45761331300,28477433404]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r162,lpc4d57c1b01r218,lpc4d57c1b01r266,lpc4d57c1b01r243,lpc4d57c1b01r244,lpc4d57c1b01r240,lpc4d57c1b01r278],[20,10160643460,15536314080,199503008912,145631527384,175012065488,102716198108,2000,9099670220,13545016540,173332298468,29303587588,-165761427304,31768877649,16007569980,228806656500,165761427304]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r183,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r153,lpc4d57c1b01r251,lpc4d57c1b01r162,lpc4d57c1b01r218,lpc4d57c1b01r266,lpc4d57c1b01r243,lpc4d57c1b01r244,lpc4d57c1b01r240,lpc4d57c1b01r279],[4,2032128692,3107262816,322160298132,288083120148,147198807788,132739634312,400,2709003308,1819934044,314444215732,20019356428,-173041163480,58812104787,3201513996,45761331300,174861097524]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r221,lpc4d57c1b01r166,lpc4d57c1b01r162,lpc4d57c1b01r266,lpc4d57c1b01r243,lpc4d57c1b01r244,lpc4d57c1b01r268,lpc4d57c1b01r269],[20,10160643460,15536314080,228806596500,116327939796,175012065488,102716198108,2000,9099670220,199503068912,29303587588,173332298468,-165761427304,31768877649,16007569980,13545016540,165761427304]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r280,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r282,lpc4d57c1b01r283,lpc4d57c1b01r284,lpc4d57c1b01r143,lpc4d57c1b01r88,lpc4d57c1b01r240,lpc4d57c1b01r285,lpc4d57c1b01r286],[28,14224900844,101214214332,2800,1100775023976,3584414439028,2987195560748,-591603644167,21750839712,56417873420,22410597972,1703193626176,1459344211076,616235732028,169567525948,206708470524,43678335112]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r280,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r282,lpc4d57c1b01r283,lpc4d57c1b01r284,lpc4d57c1b01r143,lpc4d57c1b01r88,lpc4d57c1b01r240,lpc4d57c1b01r287,lpc4d57c1b01r288],[16,8128514768,57836693904,1600,156537795360,483158402620,466718068712,-94438527835,12429051264,2709003308,12806055984,353128089100,509083381220,352134704016,155955292120,4570732868,206708470524]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r11,lpc4d57c1b01r250,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r234,lpc4d57c1b01r161,lpc4d57c1b01r282,lpc4d57c1b01r281,lpc4d57c1b01r283,lpc4d57c1b01r284,lpc4d57c1b01r143,lpc4d57c1b01r88,lpc4d57c1b01r240,lpc4d57c1b01r285,lpc4d57c1b01r289],[2,1016064346,86126070468,4549835110,7229586738,200,15819055614,1553631408,909967022,6150592145,1600756998,27430494760,32111819970,44016838002,18351728298,2285366434,68836738022]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r161,lpc4d57c1b01r282,lpc4d57c1b01r281,lpc4d57c1b01r283,lpc4d57c1b01r284,lpc4d57c1b01r290,lpc4d57c1b01r143,lpc4d57c1b01r88,lpc4d57c1b01r240,lpc4d57c1b01r291],[4,2032128692,172252140936,14459173476,400,137673476044,306985063316,3107262816,1819934044,-22117184721,3201513996,54860989520,4570732868,339570592028,88033676004,36703456596,128573805824]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r280,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r282,lpc4d57c1b01r283,lpc4d57c1b01r284,lpc4d57c1b01r290,lpc4d57c1b01r143,lpc4d57c1b01r88,lpc4d57c1b01r240,lpc4d57c1b01r292],[4,2032128692,14459173476,400,57417380312,137673476044,77315542068,-22117184721,3107262816,1819934044,3201513996,112278369832,4570732868,52483690468,88033676004,36703456596,43678335112]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r218,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r282,lpc4d57c1b01r283,lpc4d57c1b01r143,lpc4d57c1b01r88,lpc4d57c1b01r240,lpc4d57c1b01r293,lpc4d57c1b01r294],[4,2032128692,14459173476,400,1142683217,50290256652,4528937352,40695985932,6598217084,3107262816,677250827,3201513996,36703456596,37743419352,38988823030,132270423445,78295744276]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r280,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r283,lpc4d57c1b01r284,lpc4d57c1b01r295,lpc4d57c1b01r143,lpc4d57c1b01r88,lpc4d57c1b01r240,lpc4d57c1b01r1],[4,2032128692,14459173476,400,1819934044,16165569296,50316641932,67609117908,-7557712369,3107262816,3201513996,63746822640,2709003308,105868285852,88033676004,40343324684,20019356428]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r218,lpc4d57c1b01r280,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r283,lpc4d57c1b01r295,lpc4d57c1b01r143,lpc4d57c1b01r88,lpc4d57c1b01r240,lpc4d57c1b01r296,lpc4d57c1b01r293],[12,6096386076,43377520428,1200,165761391304,28477433404,85432300212,151869200492,-11753532843,9321788448,9604541988,8127009924,137283993900,98339636708,121029974052,5459802132,335015011564]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r218,lpc4d57c1b01r266,lpc4d57c1b01r297,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r282,lpc4d57c1b01r283,lpc4d57c1b01r298,lpc4d57c1b01r240,lpc4d57c1b01r288],[32,16257029536,2019366858444,115673387808,3200,9141465736,2723636266476,36231498816,675895520164,3029149968112,-792083663533,24858102528,5418006616,25612111968,969523172932,311910584240,2753111646612]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r183,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r218,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r282,lpc4d57c1b01r283,lpc4d57c1b01r298,lpc4d57c1b01r240,lpc4d57c1b01r299,lpc4d57c1b01r289],[496,251983957808,809010752932,1792937511024,49600,821748090096,10916175824496,1241643602836,6406412997944,1328220446807,385300589184,83979102548,396987735504,3191117875528,4834614055720,680055371188,17189281373292]⟩]
private theorem lpc4d57c1b01k18:FQ.allOk 16 lpc4d57c1b01c18=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c19:List FQ.C:=[⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r218,lpc4d57c1b01r266,lpc4d57c1b01r297,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r282,lpc4d57c1b01r283,lpc4d57c1b01r298,lpc4d57c1b01r240,lpc4d57c1b01r300,lpc4d57c1b01r288],[32,16257029536,2467298679508,115673387808,3200,3171568087540,27090033080,822158971940,3595920843744,-981769077555,24858102528,5418006616,25612111968,1134069556180,311910584240,9141465736,3584985028588]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r221,lpc4d57c1b01r218,lpc4d57c1b01r266,lpc4d57c1b01r297,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r282,lpc4d57c1b01r283,lpc4d57c1b01r288,lpc4d57c1b01r301],[48,24385544304,605242355336,173510081712,4800,13712198604,467865876360,1661646467384,54347248224,529081693780,2604678606304,-582173512217,37287153792,8127009924,38418167952,1705859537588,969523172932]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r166,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r282,lpc4d57c1b01r283,lpc4d57c1b01r271,lpc4d57c1b01r289,lpc4d57c1b01r301,lpc4d57c1b01r302],[4,2032128692,81980166793,14459173476,400,1142683217,88033676004,4528937352,40695985932,6598217084,3107262816,677250827,3201513996,49044852974,78295744276,86993713248,50290256652]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r166,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r282,lpc4d57c1b01r283,lpc4d57c1b01r271,lpc4d57c1b01r289,lpc4d57c1b01r303],[4,2032128692,86993713248,81980166793,14459173476,400,1142683217,88033676004,4528937352,40695985932,6598217084,3107262816,677250827,3201513996,49044852974,78295744276,36703456596]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r186,lpc4d57c1b01r304,lpc4d57c1b01r283,lpc4d57c1b01r284,lpc4d57c1b01r143,lpc4d57c1b01r88,lpc4d57c1b01r305,lpc4d57c1b01r288],[2,1016064346,7229586738,200,11440332825,21223826706,58266709026,-9011156318,1553631408,10085831171,21223826706,1600756998,65328313062,109432805418,22793011296,909967022,28208936710]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r11,lpc4d57c1b01r250,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r234,lpc4d57c1b01r161,lpc4d57c1b01r186,lpc4d57c1b01r306,lpc4d57c1b01r281,lpc4d57c1b01r283,lpc4d57c1b01r284,lpc4d57c1b01r143,lpc4d57c1b01r88,lpc4d57c1b01r289],[2,1016064346,23338345950,4549835110,7229586738,200,11440332825,15819055614,1553631408,10085831171,454983511,1600757035,1600756998,22880659650,27561984860,44016838002,32438057142]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r186,lpc4d57c1b01r306,lpc4d57c1b01r283,lpc4d57c1b01r298,lpc4d57c1b01r88,lpc4d57c1b01r277],[4,2032128692,184876198288,46676691900,14459173476,400,22880665650,64876114284,161390339796,-13017514501,3107262816,20171662342,909967022,3201513996,139114878988,88033676004,55776444064]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r218,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r186,lpc4d57c1b01r307,lpc4d57c1b01r283,lpc4d57c1b01r298,lpc4d57c1b01r88,lpc4d57c1b01r308,lpc4d57c1b01r309],[124,62995989452,448234377756,12400,709300635150,1073022594360,2646624685562,6274030819192,-1003542959831,96325147296,625321532602,1764534898442,99246933876,1418956594502,1656021361764,88208978712,120000002060]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r186,lpc4d57c1b01r307,lpc4d57c1b01r283,lpc4d57c1b01r88,lpc4d57c1b01r278,lpc4d57c1b01r310],[12,6096386076,34567759792,254685920472,43377520428,1200,68641996950,-17283897896,60346537892,-11753532843,9321788448,60514987026,102716198108,9604541988,264101028012,120000096004,5459802132]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r186,lpc4d57c1b01r307,lpc4d57c1b01r283,lpc4d57c1b01r298,lpc4d57c1b01r88,lpc4d57c1b01r279,lpc4d57c1b01r311],[12,6096386076,286676696020,43377520428,1200,68641996950,110963676756,316841687196,-39052543503,9321788448,60514987026,156987976256,9604541988,166350638676,337424338172,18725288840,2729901066]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r153,lpc4d57c1b01r218,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r306,lpc4d57c1b01r283,lpc4d57c1b01r298,lpc4d57c1b01r63,lpc4d57c1b01r267,lpc4d57c1b01r240],[4,2032128692,231552890188,14459173476,400,2709003308,184876198288,64876114284,161390339796,-13017514501,3107262816,909967022,3201513996,139114878988,-96842522284,55776444064,45761331300]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r11,lpc4d57c1b01r250,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r162,lpc4d57c1b01r266,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r186,lpc4d57c1b01r279,lpc4d57c1b01r312,lpc4d57c1b01r283,lpc4d57c1b01r88,lpc4d57c1b01r289],[16,8128514768,369752044800,9362662420,57836693904,1600,91522662600,2420795368,-64486620140,51808370965,12429051264,80686649368,18725276840,3639868088,12806055984,443657342616,415513715876]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r218,lpc4d57c1b01r280,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r186,lpc4d57c1b01r313,lpc4d57c1b01r314,lpc4d57c1b01r283],[4,2032128692,70332172124,48987419640,14459173476,400,22880665650,137021095644,61232595848,165235466904,117178661644,-22117184721,3107262816,20171662342,27561990860,1819934044,3201513996]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r250,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r247,lpc4d57c1b01r218,lpc4d57c1b01r280,lpc4d57c1b01r266,lpc4d57c1b01r315,lpc4d57c1b01r234,lpc4d57c1b01r254,lpc4d57c1b01r282,lpc4d57c1b01r222,lpc4d57c1b01r284,lpc4d57c1b01r316],[28,14224900844,21750839712,301758827992,101214214332,2800,85641398724,81651880932,391727084797,851478719215,112235613093,357515877838,154820293047,12739538308,22410597972,694102130505,31995130076]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r250,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r247,lpc4d57c1b01r218,lpc4d57c1b01r280,lpc4d57c1b01r266,lpc4d57c1b01r315,lpc4d57c1b01r234,lpc4d57c1b01r254,lpc4d57c1b01r222,lpc4d57c1b01r284,lpc4d57c1b01r317],[84,42674702532,65252519136,326537457984,303642642996,8400,38218614924,282403272788,1029347215760,497710806512,922410303688,134239176884,518377717116,158711959749,67231793916,467569910976,56889069468]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r218,lpc4d57c1b01r280,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r254,lpc4d57c1b01r282,lpc4d57c1b01r222,lpc4d57c1b01r298,lpc4d57c1b01r240],[12,6096386076,9321788448,75175856008,275154295563,43377520428,1200,3428049651,264101028012,78295744276,248474044884,278679446348,38927156955,2031752481,9604541988,110110369788,116966469090]⟩]
private theorem lpc4d57c1b01k19:FQ.allOk 16 lpc4d57c1b01c19=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c20:List FQ.C:=[⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r221,lpc4d57c1b01r218,lpc4d57c1b01r266,lpc4d57c1b01r297,lpc4d57c1b01r234,lpc4d57c1b01r254,lpc4d57c1b01r282,lpc4d57c1b01r222,lpc4d57c1b01r298,lpc4d57c1b01r318],[32,16257029536,24858102528,2019366858444,115673387808,3200,9141465736,311910584240,2723636266476,36231498816,675895520164,3029149968112,792083663533,5418006616,25612111968,969523172932,2753111646612]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r166,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r319,lpc4d57c1b01r282,lpc4d57c1b01r222,lpc4d57c1b01r271,lpc4d57c1b01r269,lpc4d57c1b01r320],[8,4064257384,6214525632,100580513304,163960333586,28918346952,800,2285366434,176067352008,-27645581892,7985058672,22372298317,1354501654,6403027992,98089705948,36703456596,193294945148]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r35,lpc4d57c1b01r250,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r218,lpc4d57c1b01r266,lpc4d57c1b01r315,lpc4d57c1b01r234,lpc4d57c1b01r254,lpc4d57c1b01r186,lpc4d57c1b01r306,lpc4d57c1b01r222,lpc4d57c1b01r284],[4,2032128692,3107262816,154730744831,2111778483,14459173476,400,22880665650,11211530647,6987891737,57888222547,45613894702,13017514501,20171662342,909967022,3201513996,34549788653]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r218,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r254,lpc4d57c1b01r186,lpc4d57c1b01r307,lpc4d57c1b01r304,lpc4d57c1b01r306,lpc4d57c1b01r222,lpc4d57c1b01r298],[4,2032128692,3107262816,123677593521,14459173476,400,22880665650,84356084543,36987892252,105613895732,13017514501,20171662342,24210630571,3677591461,909967022,3201513996,55450212892]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r11,lpc4d57c1b01r250,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r280,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r254,lpc4d57c1b01r186,lpc4d57c1b01r321,lpc4d57c1b01r312,lpc4d57c1b01r222,lpc4d57c1b01r88],[36,18289158228,27965365344,125859034462,42131926890,130132561284,3600,205925990850,290569350462,747679092516,617823784236,117157630509,181544961078,124944365414,8189703198,28813625964,1081041513410]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r218,lpc4d57c1b01r280,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r254,lpc4d57c1b01r186,lpc4d57c1b01r313,lpc4d57c1b01r314,lpc4d57c1b01r222],[4,2032128692,3107262816,70332172124,48987419640,14459173476,400,22880665650,137021095644,61232595848,165235466904,117178661644,22117184721,20171662342,27561990860,1819934044,3201513996]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r247,lpc4d57c1b01r218,lpc4d57c1b01r280,lpc4d57c1b01r266,lpc4d57c1b01r315,lpc4d57c1b01r234,lpc4d57c1b01r322,lpc4d57c1b01r282,lpc4d57c1b01r222],[12,6096386076,9321788448,134870570596,68645754591,43377520428,1200,3428049651,38988823030,96581310070,80581110710,216341321156,32132723728,205272533156,38927156955,2031752481,9604541988]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r266,lpc4d57c1b01r315,lpc4d57c1b01r234,lpc4d57c1b01r322,lpc4d57c1b01r186,lpc4d57c1b01r307,lpc4d57c1b01r306,lpc4d57c1b01r222],[12,6096386076,9321788448,109069504696,29129649916,179500675124,43377520428,1200,68641996950,55513463864,110900425784,205941261412,39052543503,60514987026,28214453204,2729901066,9604541988]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r218,lpc4d57c1b01r280,lpc4d57c1b01r315,lpc4d57c1b01r297,lpc4d57c1b01r234,lpc4d57c1b01r322,lpc4d57c1b01r186,lpc4d57c1b01r321,lpc4d57c1b01r312,lpc4d57c1b01r222],[12,6096386076,9321788448,70606444767,43377520428,1200,68641996950,71916324209,9099670220,64944353412,36856402152,205941261412,39052543503,60514987026,12994688525,2729901066,9604541988]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r218,lpc4d57c1b01r280,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r322,lpc4d57c1b01r186,lpc4d57c1b01r313,lpc4d57c1b01r314,lpc4d57c1b01r222],[4,2032128692,3107262816,70332172124,48987419640,14459173476,400,22880665650,137021095644,61232595848,165235466904,117178661644,22117184721,20171662342,27561990860,1819934044,3201513996]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r247,lpc4d57c1b01r264,lpc4d57c1b01r266,lpc4d57c1b01r323,lpc4d57c1b01r224,lpc4d57c1b01r274,lpc4d57c1b01r324],[20,15536314080,318299138304,26835397992,46965297912,264504607292,13223656304,2000,9099670220,13545016540,76268885500,89492541804,-165761427304,-183492941928,-10160643460,16007569980,31768877649]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r247,lpc4d57c1b01r264,lpc4d57c1b01r266,lpc4d57c1b01r323,lpc4d57c1b01r224,lpc4d57c1b01r274,lpc4d57c1b01r325,lpc4d57c1b01r161],[20,318299138304,26835397992,46965297912,264504607292,13223656304,2000,9099670220,13545016540,76268885500,89492541804,-165761427304,-183492941928,-10160643460,16007569980,31768877649,15536314080]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r247,lpc4d57c1b01r218,lpc4d57c1b01r280,lpc4d57c1b01r266,lpc4d57c1b01r315,lpc4d57c1b01r323,lpc4d57c1b01r224,lpc4d57c1b01r274,lpc4d57c1b01r326,lpc4d57c1b01r282],[12,9321788448,134870570596,68645754591,43377520428,1200,3428049651,38988823030,96581310070,80581110710,216341321156,32132723728,199176147080,-6096386076,9604541988,38927156955,2031752481]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r266,lpc4d57c1b01r315,lpc4d57c1b01r323,lpc4d57c1b01r224,lpc4d57c1b01r274,lpc4d57c1b01r326,lpc4d57c1b01r186,lpc4d57c1b01r307,lpc4d57c1b01r306],[12,9321788448,109069504696,29129649916,179500675124,43377520428,1200,68641996950,55513463864,110900425784,199844875336,-6096386076,9604541988,39052543503,60514987026,28214453204,2729901066]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r218,lpc4d57c1b01r280,lpc4d57c1b01r315,lpc4d57c1b01r297,lpc4d57c1b01r323,lpc4d57c1b01r224,lpc4d57c1b01r274,lpc4d57c1b01r326,lpc4d57c1b01r186,lpc4d57c1b01r321,lpc4d57c1b01r312],[12,9321788448,70606444767,43377520428,1200,68641996950,71916324209,9099670220,64944353412,36856402152,199844875336,-6096386076,9604541988,39052543503,60514987026,12994688525,2729901066]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r165,lpc4d57c1b01r218,lpc4d57c1b01r280,lpc4d57c1b01r266,lpc4d57c1b01r323,lpc4d57c1b01r224,lpc4d57c1b01r274,lpc4d57c1b01r326,lpc4d57c1b01r186,lpc4d57c1b01r313,lpc4d57c1b01r314],[4,3107262816,70332172124,48987419640,14459173476,400,22880665650,137021095644,61232595848,165235466904,115146532952,-2032128692,3201513996,22117184721,20171662342,27561990860,1819934044]⟩]
private theorem lpc4d57c1b01k20:FQ.allOk 16 lpc4d57c1b01c20=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c21:List FQ.C:=[⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r247,lpc4d57c1b01r264,lpc4d57c1b01r266,lpc4d57c1b01r225,lpc4d57c1b01r226,lpc4d57c1b01r274,lpc4d57c1b01r327],[60,46608942240,954897414912,80506193976,140895893736,793513821876,39670968912,6000,27299010660,40635049620,228806656500,268477625412,-497284281912,-540318182324,10160643460,48022709940,95306632947]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r247,lpc4d57c1b01r280,lpc4d57c1b01r264,lpc4d57c1b01r315,lpc4d57c1b01r225,lpc4d57c1b01r226,lpc4d57c1b01r274,lpc4d57c1b01r328,lpc4d57c1b01r161],[24,334440514208,202937011608,139626200046,8823592878,2400,10919604264,16254019848,91522662600,37848815252,22023783156,78322472322,30304891592,4064257384,19209083976,-8083377669,18643576896]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r250,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r153,lpc4d57c1b01r251,lpc4d57c1b01r247,lpc4d57c1b01r218,lpc4d57c1b01r280,lpc4d57c1b01r266,lpc4d57c1b01r315,lpc4d57c1b01r225,lpc4d57c1b01r226,lpc4d57c1b01r274,lpc4d57c1b01r329],[12,9321788448,89060935424,3835230288,43377520428,1200,8127009924,5459802132,45761331300,109654630872,55971806264,123778659336,27171266460,114520169916,2032128692,9604541988,22673137107]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r214,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r247,lpc4d57c1b01r280,lpc4d57c1b01r264,lpc4d57c1b01r266,lpc4d57c1b01r315,lpc4d57c1b01r227,lpc4d57c1b01r228,lpc4d57c1b01r274],[4,3107262816,57536391850,28433916822,28659951787,1470598813,400,1819934044,2709003308,15253777100,5409982801,6365089749,-5388918446,10359286164,779656868,2032128692,3201513996]⟩]
private theorem lpc4d57c1b01k21:FQ.allOk 16 lpc4d57c1b01c21=true:=by decide +kernel
@[reducible] private noncomputable def lpc4d57c1b01c22:List FQ.C:=[⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r250,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r247,lpc4d57c1b01r162,lpc4d57c1b01r233,lpc4d57c1b01r161,lpc4d57c1b01r330,lpc4d57c1b01r331,lpc4d57c1b01r238],[10,5080321730,114403298250,58163969898,23482648956,44746270902,55737155095,19589221405,1000,4549835110,6772508270,38134442750,86666149234,31768877649,7768157040,20720178413,20720178413,8003784990]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r250,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r247,lpc4d57c1b01r162,lpc4d57c1b01r233,lpc4d57c1b01r257,lpc4d57c1b01r330,lpc4d57c1b01r332,lpc4d57c1b01r244],[10,5080321730,114403298250,58163969898,23482648956,44746270902,55737155095,19589221405,1000,4549835110,6772508270,38134442750,86666149234,31768877649,7768157040,20720178413,20720178413,8003784990]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r250,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r247,lpc4d57c1b01r162,lpc4d57c1b01r233,lpc4d57c1b01r257,lpc4d57c1b01r330,lpc4d57c1b01r333,lpc4d57c1b01r244],[10,5080321730,114403298250,58163969898,23482648956,44746270902,55737155095,19589221405,1000,4549835110,6772508270,38134442750,86666149234,31768877649,7768157040,20720178413,20720178413,8003784990]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r154,lpc4d57c1b01r247,lpc4d57c1b01r155,lpc4d57c1b01r218,lpc4d57c1b01r233,lpc4d57c1b01r334,lpc4d57c1b01r234,lpc4d57c1b01r330,lpc4d57c1b01r236],[6,3048193038,88856096668,45769115516,33442293057,11753532843,600,2729901066,4063504962,39096819230,18643576896,51808085492,31593967774,8699709491,4660894224,10170013050,4660894224,4802270994]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r35,lpc4d57c1b01r250,lpc4d57c1b01r40,lpc4d57c1b01r216,lpc4d57c1b01r160,lpc4d57c1b01r152,lpc4d57c1b01r153,lpc4d57c1b01r247,lpc4d57c1b01r217,lpc4d57c1b01r233,lpc4d57c1b01r161,lpc4d57c1b01r334,lpc4d57c1b01r223,lpc4d57c1b01r335,lpc4d57c1b01r330],[10,114403298250,58163969898,23482648956,44746270902,55737155095,19589221405,1000,4549835110,6772508270,38134442750,5080321730,31768877649,3055548607,4712608433,91746470964,8003784990,20720178413]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r336,lpc4d57c1b01r266,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r282,lpc4d57c1b01r283,lpc4d57c1b01r298,lpc4d57c1b01r240,lpc4d57c1b01r88,lpc4d57c1b01r337],[4,2032128692,243585201800,81980166793,14459173476,400,1142683217,78295744276,82824681628,197287474484,-12975718985,3107262816,677250827,3201513996,193294945148,38988823030,88033676004,78295744276]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r338,lpc4d57c1b01r234,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r282,lpc4d57c1b01r283,lpc4d57c1b01r298,lpc4d57c1b01r240,lpc4d57c1b01r289,lpc4d57c1b01r88,lpc4d57c1b01r339,lpc4d57c1b01r340],[2,1016064346,32111819970,86126070468,7229586738,200,4549835110,15819055614,6150592145,1553631408,909967022,1600756998,4681325210,13780995430,68836738022,44016838002,4549835110,2285366434]⟩,⟨[lpc4d57c1b01r213,lpc4d57c1b01r150,lpc4d57c1b01r174,lpc4d57c1b01r11,lpc4d57c1b01r40,lpc4d57c1b01r160,lpc4d57c1b01r251,lpc4d57c1b01r338,lpc4d57c1b01r162,lpc4d57c1b01r266,lpc4d57c1b01r281,lpc4d57c1b01r161,lpc4d57c1b01r283,lpc4d57c1b01r240,lpc4d57c1b01r289,lpc4d57c1b01r88,lpc4d57c1b01r339,lpc4d57c1b01r341],[8,4064257384,95162506688,56954702920,28918346952,800,3639868088,42121463212,13686967792,-38481595124,19663295009,6214525632,6403027992,91522662600,139114878988,176067352008,42121463212,5418006616]⟩]
private theorem lpc4d57c1b01k22:FQ.allOk 17 lpc4d57c1b01c22=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x142:MixRules62 .psi 256 ⟨21223826706,24838620075,-22008419001,3917844281,14641846895,-18559675175,-3201514070,0,508032173,30000005000,454983511,677250827,-7909527807,100,776815704,0,0⟩ 800378499:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have fee73:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpc4d57c1b01k10 0 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpc4d57c1b01k10 1 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpc4d57c1b01k6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpc4d57c1b01k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ez ezr erz z0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.pay.floor ez ezr erz z0x0 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpc4d57c1b01k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.cz av ezr erz z0x0 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 av ezr erz z0x0 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 d2x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.limit ut ezr erz z0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 15 ζ h.q.hc h.q.hL h.q.hr h.b0 h.cz h.limit ut ezr erz z0x0 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 4 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 5 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 6 ζ h.q.hc h.q.hL h.q.hr h.b0 h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 4 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d5x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 9 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz ut ezr erz hz.hw z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 11 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz hz.hw z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x2 d2x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz re ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 re ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 2 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 3 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.pay.pole.1 un ez ezr erz hz.hw z0x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 4 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 5 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz re ut erz z0x0 d1x0 d2x1 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 13 ζ h.q.hc h.q.hL h.q.hr h.b0 h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 2 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 3 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.pay.pole.1 un ez ezr erz hz.hw z0x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 4 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 5 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz re ut erz z0x0 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 7 ζ h.q.hc h.q.hL h.q.hr h.b0 h.cz re ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpc4d57c1b01k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k13 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz z0x0 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz z0x0 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpc4d57c1b01k6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpc4d57c1b01k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor av ez ezr erz z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpc4d57c1b01k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz av ezr erz z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit ut ezr erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k14 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz re ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k15 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k15 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpc4d57c1b01k6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpc4d57c1b01k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k15 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ez ezr erz z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpc4d57c1b01k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k15 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.cz av ezr erz z0x0 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k15 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k15 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit ut ezr erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k15 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k15 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz re ut erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k15 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k15 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpc4d57c1b01k10 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x0 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpc4d57c1b01k10 3 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos ut uv uk ez kz kwz z0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpc4d57c1b01k10 4 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz d0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·have fee73:=LocalBands73.low mix z0x0
   rcases hf with d0x0|d0x0
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k15 10 ζ h.q.hL h.q.hi h.q.hK h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv uk cm hg ie d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k17 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k15 11 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpc4d57c1b01k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k15 12 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k15 13 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k15 14 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k17 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpc4d57c1b01k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k17 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k17 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k17 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lpc4d57c1b01k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k15 15 ζ h.q.hi h.b0 h.cz h.pay.pos um ut cm hg ie ef gr her z0x0 d0x1 d1x2
    ·exact False.elim (FQ.f3 lpc4d57c1b01k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lpc4d57c1b01k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k17 5 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor um ut uv av cm ie gr her hw d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k17 6 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k17 7 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpc4d57c1b01k22 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k17 8 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs hL d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lpc4d57c1b01k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpc4d57c1b01k22 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k17 9 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs wax1 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpc4d57c1b01k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpc4d57c1b01k22 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k17 10 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie hs g0x0 wax1 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpc4d57c1b01k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpc4d57c1b01k22 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue ie hs lmu g0x0 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k16 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ue ie hs g0x0 wax0 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc4d57c1b01k22 4 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k17 11 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur cm ie hs rv lmu2 g0x0 y2 d0x0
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
  ·have both73:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 lpc4d57c1b01k6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpc4d57c1b01k6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k17 12 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lpc4d57c1b01k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact False.elim (FQ.f9 lpc4d57c1b01k7 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k16 1 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 d0x1 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k16 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 d0x1 d2x0 d3x0 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (115) with d4x0|d4x0
        ·exact False.elim (FQ.f6 lpc4d57c1b01k4 0 h.q.he.2 hg high.eq wax0 d3x1 d3x3 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k17 13 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 d0x1 d2x0 d3x0 d3x1 d4x0
      ·rcases step53 k (141) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k17 14 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg ie high.eq wax0 d0x1 d2x1 d2x2 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k17 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos uv hg high.eq wax0 d0x1 d2x0 d2x1 d2x2 d3x0
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k18 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
     ·rcases step53 k (165) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lpc4d57c1b01k6 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k18 1 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 d0x2 d1x0 d2x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
        ·exact False.elim (FQ.f2 lpc4d57c1b01k1 3 d2x0 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpc4d57c1b01k16 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 d0x2 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k18 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 d0x2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k18 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 d0x2 d2x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k18 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg ie high.eq wax0 d0x2 d2x0 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k18 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpc4d57c1b01k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
       ·rcases splitGap53 h.modT (by decide) (87) with d4x0|d4x0
        ·rcases step53 r (170) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lpc4d57c1b01k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases splitGap53 h.modT (by decide) (86) with d8x0|d8x0
            ·rcases step53 p (322) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k18 6 ζ h.q.hc h.b0 h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d8x0 d9x0
             ·rcases step53 k (213) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k18 7 ζ h.q.hc h.b0 h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k18 8 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz g0x0 wax1 d1x1 d2x0 d2x2 d3x0 d5x0 d6x0 d7x0 d8x0 d10x0
            ·rcases step53 a (0) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k18 9 ζ h.q.hc h.q.hi h.b0 h.cz high.eq g0x0 wax1 d1x1 d2x0 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k18 10 ζ h.q.hc h.b0 h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d9x0
           ·exact False.elim (FQ.f6 lpc4d57c1b01k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
          ·exact False.elim (FQ.f1 lpc4d57c1b01k0 0 d0x0 d6x4)
        ·rcases step53 r (170) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lpc4d57c1b01k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 p (286) with d8x0|d8x0
            ·rcases step53 i (0) with d9x0|d9x0
             ·exact False.elim (FQ.f8 lpc4d57c1b01k6 6 h.pay.floor high.eq high.w5 g0x0 wax0 d3x0 d5x0 d8x0 d9x0)
             ·rcases step53 T (355) with d10x0|d10x0
              ·rcases step53 p (271) with d11x0|d11x0
               ·exact False.elim (FQ.f11 lpc4d57c1b01k9 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d1x1 d3x0 d5x0 d10x0 d11x0)
               ·rcases step53 k (212) with d12x0|d12x0
                ·exact False.elim (FQ.f8 lpc4d57c1b01k6 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d12x0)
                ·exact False.elim (FQ.f10 lpc4d57c1b01k8 0 h.q.he.2 un high.eq g0x0 wax0 d1x1 d3x0 d8x0 d9x0 d10x0 d12x0)
              ·rcases step53 k (212) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lpc4d57c1b01k6 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k18 11 ζ h.q.hc h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d5x0 d6x0 d7x0 d9x0 d11x0
            ·rcases step53 i (0) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k18 12 ζ h.q.hc h.b0 h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k18 13 ζ h.q.hc h.b0 h.cz ie lm high.eq g0x0 wax0 wax1 d2x2 d4x0 d5x0 d6x0 d7x0 d8x0 d9x0
           ·exact False.elim (FQ.f6 lpc4d57c1b01k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
          ·exact False.elim (FQ.f2 lpc4d57c1b01k1 4 un d4x0 d6x4)
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 p (304) with d5x0|d5x0
         ·rcases step53 T (340) with d6x0|d6x0
          ·rcases step53 k (213) with d7x0|d7x0
           ·exact False.elim (FQ.f11 lpc4d57c1b01k9 1 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d5x0 d6x0 d7x0)
           ·linarith only[h.q.hc,h.b0,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d6x0,d7x0]
          ·rcases step53 k (213) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k18 14 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k18 15 ζ h.q.hc h.q.he.2 h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0
         ·rcases step53 k (213) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 0 ζ h.q.hc h.q.hv.1 h.b0 h.cz ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc4d57c1b01k22 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ay high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d7x0 d8x0
            ·rcases step53 T (347) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc4d57c1b01k22 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ya g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d6x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpc4d57c1b01k22 7 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ya hg high.eq wax0 wax1 d2x2 d4x0 d6x0 d7x0 d8x0 d9x0
           ·exact False.elim (FQ.f1 lpc4d57c1b01k0 0 d0x0 d7x4)
        ·rcases step53 k (213) with d5x0|d5x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
          ·exact False.elim (FQ.f9 lpc4d57c1b01k7 2 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d3x0 d5x0 d6x0)
          ·rcases step53 r (172) with d7x0|d7x0
           ·exact False.elim (FQ.f7 lpc4d57c1b01k5 0 h.q.hv.1 ya hg ie lm d3x0 d6x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 1 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d5x0 d7x0
         ·rcases step53 r (172) with d6x0|d6x0
          ·exact False.elim (FQ.f5 lpc4d57c1b01k3 0 hg high.eq wax0 d4x2 d5x0 d6x0)
          ·rcases splitGap53 h.q.hp (by decide) (86) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 2 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d5x0 d7x0
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·rcases step53 r (170) with d3x0|d3x0
       ·exact False.elim (FQ.f7 lpc4d57c1b01k5 1 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 p (798) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lpc4d57c1b01k7 3 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d2x0 d5x0)
         ·rcases step53 k (213) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 4 ζ h.q.hc h.b0 h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x2 d1x2 d2x0 d3x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 5 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz ut g0x0 wax1 d0x0 d0x3 d1x0 d1x2 d2x0 d3x0 d4x0 d6x0
        ·exact False.elim (FQ.f7 lpc4d57c1b01k5 2 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d2x0 d4x0 d4x1)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·exact False.elim (FQ.f1 lpc4d57c1b01k0 1 d0x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x3 d1x2 d2x0 d3x0 d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
         ·exact False.elim (FQ.f2 lpc4d57c1b01k1 5 ay d4x1 d5x0)
         ·rcases step53 p (829) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 7 ζ h.q.hc h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x2 d2x0 d3x0 d4x3 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x2 d3x0 d4x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 9 ζ h.q.hc h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x2 d2x0 d3x0 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 10 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x3 d1x2 d2x0 d3x0 d3x1 d3x5
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (213) with d3x0|d3x0
       ·exact False.elim (FQ.f8 lpc4d57c1b01k6 8 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 11 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz ut hg high.eq wax0 wax1 d0x0 d0x2 d0x3 d1x2 d2x0 d3x0
      ·exact False.elim (FQ.f6 lpc4d57c1b01k4 3 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 12 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 12 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpc4d57c1b01k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
        ·rcases splitGap53 h.modT (by decide) (215) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 13 ζ h.q.hc h.q.hL h.q.ha h.b0 h.cz av ie lm high.eq high.w2 g0x0 wax0 d1x1 d2x1 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 14 ζ h.q.hc h.q.hL h.q.ha h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 d2x1 d3x0 d4x0
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k19 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ie lm high.eq g0x0 wax0 d1x1 d2x1 d3x0 d4x0
         ·rcases step53 k (277) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 0 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 d1x1 d2x1 d3x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 eq7 d1x1 d2x1 d4x0 d4x2 d5x0
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz ut ie high.eq high.w2 g0x0 wax0 d0x0 d0x3 d1x1 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 3 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie high.eq g0x0 wax0 d0x0 d0x1 d0x2 d0x3 d1x1 d2x0
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 4 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1 d2x0
       ·exact False.elim (FQ.f6 lpc4d57c1b01k4 3 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpc4d57c1b01k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 10 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 11 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpc4d57c1b01k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 12 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y2 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 13 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 14 ζ h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 15 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k20 15 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k21 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k21 1 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.w2 g0x0 g0x1 y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k21 2 ζ h.q.hL h.q.he.1 h.q.ha h.b0 h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpc4d57c1b01k21 3 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x142

section ProofsLocalPay71PriceProofG25663x70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp71a3043495r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp71a3043495r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp71a3043495r2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lp71a3043495r3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lp71a3043495r4:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def lp71a3043495r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp71a3043495r6:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def lp71a3043495r7:FQ.R:=.le (.v 1) (.mul (2) (.k 256))
private noncomputable def lp71a3043495r8:FQ.R:=.le (.v 1) (.mul (3) (.k 256))
private noncomputable def lp71a3043495r9:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp71a3043495r10:FQ.R:=.le (.v 1) (.k 355)
private noncomputable def lp71a3043495r11:FQ.R:=.le (.mul (4) (.add (.k 88) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp71a3043495r12:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp71a3043495r13:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp71a3043495r14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp71a3043495r15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp71a3043495r16:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp71a3043495r17:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def lp71a3043495r18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 256))
private noncomputable def lp71a3043495r19:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp71a3043495r20:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp71a3043495r21:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp71a3043495r22:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp71a3043495r23:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lp71a3043495r24:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lp71a3043495r25:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def lp71a3043495r26:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lp71a3043495r27:FQ.R:=.le (.v 3) (.k 170)
private noncomputable def lp71a3043495r28:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp71a3043495r29:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def lp71a3043495r30:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp71a3043495r31:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp71a3043495r32:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 115))
private noncomputable def lp71a3043495r33:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp71a3043495r34:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp71a3043495r35:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lp71a3043495r36:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lp71a3043495r37:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lp71a3043495r38:FQ.R:=.le (.v 5) (.k 170)
private noncomputable def lp71a3043495r39:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp71a3043495r40:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp71a3043495r41:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lp71a3043495r42:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lp71a3043495r43:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp71a3043495r44:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp71a3043495r45:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def lp71a3043495r46:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp71a3043495r47:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 84))
private noncomputable def lp71a3043495r48:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp71a3043495r49:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp71a3043495r50:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp71a3043495r51:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp71a3043495r52:FQ.R:=.le (.neg (.v 1)) (.v 3)
private noncomputable def lp71a3043495r53:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.k 34)) (.mul (31) (.v 1))) (.v 2)) (.v 5)) (.v 6)
private noncomputable def lp71a3043495r54:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def lp71a3043495r55:FQ.R:=.le (.v 6) (.k 10189)
private noncomputable def lp71a3043495r56:FQ.R:=.le (.v 4) (.neg (.k 2566))
private noncomputable def lp71a3043495r57:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lp71a3043495r58:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def lp71a3043495r59:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def lp71a3043495r60:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lp71a3043495r61:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp71a3043495r62:FQ.R:=.le (.v 6) (.k 172)
private noncomputable def lp71a3043495r63:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp71a3043495r64:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp71a3043495r65:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp71a3043495r66:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def lp71a3043495r67:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp71a3043495r68:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 256))
private noncomputable def lp71a3043495r69:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp71a3043495r70:FQ.R:=.le (.mul (2) (.v 2)) (.v 3)
private noncomputable def lp71a3043495r71:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.k 34)) (.mul (31) (.v 1)))) (.mul (40) (.v 6))) (.k 66)) (.mul (3) (.add (.add (.v 7) (.mul (8) (.v 3))) (.mul (4) (.v 2))))
private noncomputable def lp71a3043495r72:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp71a3043495r73:FQ.R:=.le (.v 5) (.neg (.k 2566))
private noncomputable def lp71a3043495r74:FQ.R:=.le (.v 7) (.k 10193)
private noncomputable def lp71a3043495r75:FQ.R:=.le (.mul (256) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 4) (.v 6)) (.v 5)))
private noncomputable def lp71a3043495r76:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp71a3043495r77:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lp71a3043495r78:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp71a3043495r79:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp71a3043495r80:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lp71a3043495r81:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lp71a3043495r82:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def lp71a3043495r83:FQ.R:=.le (.v 4) (.k 165)
private noncomputable def lp71a3043495r84:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp71a3043495r85:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lp71a3043495r86:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lp71a3043495r87:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lp71a3043495r88:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 256))
private noncomputable def lp71a3043495r89:FQ.R:=.le (.v 7) (.k 212)
private noncomputable def lp71a3043495r90:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lp71a3043495r91:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lp71a3043495r92:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp71a3043495r93:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def lp71a3043495r94:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 7)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def lp71a3043495r95:FQ.R:=.le (.sub (.v 7) (.v 4)) (.mul (2) (.k 85))
private noncomputable def lp71a3043495r96:FQ.R:=.le (.v 5) (.k 283)
private noncomputable def lp71a3043495r97:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 0)
private noncomputable def lp71a3043495r98:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp71a3043495r99:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 7)
private noncomputable def lp71a3043495r100:FQ.R:=.le (.v 5) (.k 286)
private noncomputable def lp71a3043495r101:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp71a3043495r102:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp71a3043495r103:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def lp71a3043495r104:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp71a3043495r105:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 256))
private noncomputable def lp71a3043495r106:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 114))
private noncomputable def lp71a3043495r107:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp71a3043495r108:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp71a3043495r109:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp71a3043495r110:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 256))
private noncomputable def lp71a3043495r111:FQ.R:=.le (.v 8) (.k 230)
private noncomputable def lp71a3043495r112:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp71a3043495r113:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 7))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def lp71a3043495r114:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 8))
private noncomputable def lp71a3043495r115:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 256))
private noncomputable def lp71a3043495r116:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 89))
private noncomputable def lp71a3043495r117:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp71a3043495r118:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lp71a3043495r119:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lp71a3043495r120:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lp71a3043495r121:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lp71a3043495r122:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lp71a3043495r123:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lp71a3043495r124:FQ.R:=.le (.v 8) (.k 213)
private noncomputable def lp71a3043495r125:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lp71a3043495r126:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lp71a3043495r127:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def lp71a3043495r128:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def lp71a3043495r129:FQ.R:=.eq (.v 5) (.k 256)
private noncomputable def lp71a3043495r130:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lp71a3043495r131:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lp71a3043495r132:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 85))
private noncomputable def lp71a3043495r133:FQ.R:=.le (.v 10) (.k 283)
private noncomputable def lp71a3043495r134:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lp71a3043495r135:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 1))) (.mul (4) (.k 88))
private noncomputable def lp71a3043495r136:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (-1574756684) (.v 3))) (.mul (27771392263) (.sub (.v 4) (.v 5)))) (.mul (-26196619579) (.v 6))) (.mul (-1574764684) (.sub (.v 7) (.v 5)))) (.mul (919057829) (.v 8))) (.mul (1296757304) (.v 9))) (.mul (1910228523) (.v 10))) (.mul (100) (.v 11))) (.mul (1483879326) (.v 12))) (.mul (334531139) (.v 13))) (.mul (1003477568) (.v 14))) (.k 0)
private noncomputable def lp71a3043495r137:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp71a3043495r138:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp71a3043495r139:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp71a3043495r140:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp71a3043495r141:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp71a3043495r142:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp71a3043495r143:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp71a3043495r144:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp71a3043495r145:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp71a3043495r146:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp71a3043495r147:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp71a3043495r148:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp71a3043495r149:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp71a3043495r150:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lp71a3043495r151:FQ.R:=.le (.mul (0) (.k 256)) (.v 14)
private noncomputable def lp71a3043495r152:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lp71a3043495r153:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp71a3043495r154:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp71a3043495r155:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp71a3043495r156:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp71a3043495r157:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp71a3043495r158:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp71a3043495r159:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lp71a3043495r160:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lp71a3043495r161:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lp71a3043495r162:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def lp71a3043495r163:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp71a3043495r164:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp71a3043495r165:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp71a3043495r166:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp71a3043495r167:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def lp71a3043495r168:FQ.R:=.le (.mul (-4) (.k 256)) (.v 13)
private noncomputable def lp71a3043495r169:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp71a3043495r170:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def lp71a3043495r171:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 130))
private noncomputable def lp71a3043495r172:FQ.R:=.le (.v 3) (.k 63)
private noncomputable def lp71a3043495r173:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp71a3043495r174:FQ.R:=.le (.add (.k 63) (.k 1)) (.v 3)
private noncomputable def lp71a3043495r175:FQ.R:=.le (.mul (4) (.add (.k 130) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp71a3043495r176:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp71a3043495r177:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp71a3043495r178:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp71a3043495r179:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp71a3043495r180:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp71a3043495r181:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp71a3043495r182:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp71a3043495r183:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp71a3043495r184:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp71a3043495r185:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp71a3043495r186:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp71a3043495r187:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp71a3043495r188:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp71a3043495r189:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp71a3043495r190:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp71a3043495r191:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp71a3043495r192:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp71a3043495r193:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp71a3043495r194:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp71a3043495r195:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp71a3043495r196:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp71a3043495r197:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp71a3043495r198:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp71a3043495r199:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp71a3043495r200:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp71a3043495r201:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp71a3043495r202:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lp71a3043495r203:FQ.R:=.le (.mul (-8) (.k 256)) (.v 13)
private noncomputable def lp71a3043495r204:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def lp71a3043495r205:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp71a3043495r206:FQ.R:=.le (.mul (-12) (.k 256)) (.v 13)
private noncomputable def lp71a3043495r207:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (-1574756684) (.v 3))) (.mul (27771392263) (.sub (.v 4) (.v 5)))) (.mul (-26196619579) (.v 6))) (.mul (-1574764684) (.sub (.v 7) (.v 5)))) (.mul (919057829) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (1296757304) (.v 9))) (.mul (1910228523) (.v 10))) (.mul (-14967156960) (.v 11))) (.mul (100) (.v 12))) (.mul (1483879326) (.v 13))) (.mul (334531139) (.v 14))) (.mul (1003477568) (.v 15))) (.k 0)
private noncomputable def lp71a3043495r208:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lp71a3043495r209:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp71a3043495r210:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp71a3043495r211:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp71a3043495r212:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp71a3043495r213:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp71a3043495r214:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp71a3043495r215:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lp71a3043495r216:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.neg (.k 49)))
private noncomputable def lp71a3043495r217:FQ.R:=.le (.v 7) (.neg (.k 2566))
private noncomputable def lp71a3043495r218:FQ.R:=.le (.mul (256) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp71a3043495r219:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp71a3043495r220:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lp71a3043495r221:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def lp71a3043495r222:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def lp71a3043495r223:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lp71a3043495r224:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp71a3043495r225:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lp71a3043495r226:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp71a3043495r227:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lp71a3043495r228:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lp71a3043495r229:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lp71a3043495r230:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp71a3043495r231:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def lp71a3043495r232:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp71a3043495r233:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 14)
private noncomputable def lp71a3043495r234:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp71a3043495r235:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp71a3043495r236:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp71a3043495r237:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lp71a3043495r238:FQ.R:=.le (.mul (9) (.k 256)) (.v 14)
private noncomputable def lp71a3043495r239:FQ.R:=.le (.mul (6) (.k 256)) (.v 15)
private noncomputable def lp71a3043495r240:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lp71a3043495r241:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def lp71a3043495r242:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def lp71a3043495r243:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp71a3043495r244:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 115))
private noncomputable def lp71a3043495r245:FQ.R:=.le (.mul (2) (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp71a3043495r246:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lp71a3043495r247:FQ.R:=.le (.mul (0) (.k 256)) (.v 15)
private noncomputable def lp71a3043495r248:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp71a3043495r249:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp71a3043495r250:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp71a3043495r251:FQ.R:=.le (.add (.neg (.k 2566)) (.k 1)) (.v 7)
private noncomputable def lp71a3043495r252:FQ.R:=.le (.v 9) (.k 10193)
private noncomputable def lp71a3043495r253:FQ.R:=.le (.add (.k 10189) (.k 1)) (.v 9)
private noncomputable def lp71a3043495r254:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp71a3043495r255:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp71a3043495r256:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lp71a3043495r257:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp71a3043495r258:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp71a3043495r259:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp71a3043495r260:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp71a3043495r261:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp71a3043495r262:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp71a3043495r263:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp71a3043495r264:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def lp71a3043495r265:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp71a3043495r266:FQ.R:=.le (.mul (-5) (.k 256)) (.v 14)
private noncomputable def lp71a3043495r267:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp71a3043495r268:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def lp71a3043495r269:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lp71a3043495r270:FQ.R:=.le (.mul (2) (.k 256)) (.v 14)
private noncomputable def lp71a3043495r271:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def lp71a3043495r272:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lp71a3043495r273:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp71a3043495r274:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp71a3043495r275:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp71a3043495r276:FQ.R:=.le (.mul (-9) (.k 256)) (.v 14)
private noncomputable def lp71a3043495r277:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp71a3043495r278:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp71a3043495r279:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lp71a3043495r280:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def lp71a3043495r281:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def lp71a3043495r282:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp71a3043495r283:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp71a3043495r284:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lp71a3043495r285:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def lp71a3043495r286:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def lp71a3043495r287:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 87))
private noncomputable def lp71a3043495r288:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def lp71a3043495r289:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp71a3043495r290:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lp71a3043495r291:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 3)
private noncomputable def lp71a3043495r292:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp71a3043495r293:FQ.R:=.le (.add (.k 283) (.k 1)) (.v 9)
private noncomputable def lp71a3043495r294:FQ.R:=.le (.add (.k 286) (.k 1)) (.v 9)
private noncomputable def lp71a3043495r295:FQ.R:=.le (.add (.k 352) (.k 1)) (.v 10)
private noncomputable def lp71a3043495r296:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp71a3043495r297:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp71a3043495r298:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def lp71a3043495r299:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def lp71a3043495r300:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp71a3043495r301:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lp71a3043495r302:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp71a3043495r303:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp71a3043495r304:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp71a3043495r305:FQ.R:=.le (.v 9) (.k 798)
private noncomputable def lp71a3043495r306:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lp71a3043495r307:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp71a3043495r308:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp71a3043495r309:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp71a3043495r310:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp71a3043495r311:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def lp71a3043495r312:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp71a3043495r313:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 256))
private noncomputable def lp71a3043495r314:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 256))
private noncomputable def lp71a3043495r315:FQ.R:=.le (.mul (11) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp71a3043495r316:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 170))
private noncomputable def lp71a3043495r317:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp71a3043495r318:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def lp71a3043495r319:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp71a3043495r320:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lp71a3043495r321:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp71a3043495r322:FQ.R:=.le (.v 3) (.k 362)
private noncomputable def lp71a3043495r323:FQ.R:=.le (.add (.k 362) (.k 1)) (.v 3)
private noncomputable def lp71a3043495r324:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp71a3043495r325:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 256))
private noncomputable def lp71a3043495r326:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 256))
private noncomputable def lp71a3043495r327:FQ.R:=.le (.mul (17) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp71a3043495r328:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp71a3043495r329:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def lp71a3043495r330:FQ.R:=.le (.v 17) (.mul (2) (.k 256))
private noncomputable def lp71a3043495r331:FQ.R:=.le (.v 17) (.mul (3) (.k 256))
private noncomputable def lp71a3043495r332:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def lp71a3043495r333:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def lp71a3043495r334:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lp71a3043495r335:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 17))) (.v 14)
private noncomputable def lp71a3043495r336:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp71a3043495r337:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp71a3043495r338:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp71a3043495r339:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 17))) (.v 15)
private noncomputable def lp71a3043495r340:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 18))) (.v 14)
private noncomputable def lp71a3043495r341:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp71a3043495r342:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lp71a3043495r343:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 18))) (.v 15)
private noncomputable def lp71a3043495r344:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 256))
@[reducible] private noncomputable def lp71a3043495c0:List FQ.C:=[⟨[lp71a3043495r0,lp71a3043495r1],[1,1]⟩,⟨[lp71a3043495r1,lp71a3043495r0],[1,1]⟩,⟨[lp71a3043495r2,lp71a3043495r3],[1,1]⟩]
private theorem lp71a3043495k0:FQ.allOk 1 lp71a3043495c0=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c1:List FQ.C:=[⟨[lp71a3043495r4,lp71a3043495r5,lp71a3043495r6],[4,1,1]⟩,⟨[lp71a3043495r4,lp71a3043495r5,lp71a3043495r7],[4,1,1]⟩,⟨[lp71a3043495r4,lp71a3043495r5,lp71a3043495r8],[4,1,1]⟩,⟨[lp71a3043495r9,lp71a3043495r10,lp71a3043495r11],[2,1,1]⟩,⟨[lp71a3043495r9,lp71a3043495r12,lp71a3043495r13],[2,1,1]⟩]
private theorem lp71a3043495k1:FQ.allOk 2 lp71a3043495c1=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c2:List FQ.C:=[⟨[lp71a3043495r14,lp71a3043495r15],[1,1]⟩,⟨[lp71a3043495r16,lp71a3043495r17],[1,1]⟩,⟨[lp71a3043495r18,lp71a3043495r19],[1,1]⟩,⟨[lp71a3043495r19,lp71a3043495r18],[1,1]⟩,⟨[lp71a3043495r20,lp71a3043495r21,lp71a3043495r13,lp71a3043495r22],[3,1,1,2]⟩]
private theorem lp71a3043495k2:FQ.allOk 3 lp71a3043495c2=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c3:List FQ.C:=[⟨[lp71a3043495r9,lp71a3043495r23,lp71a3043495r24,lp71a3043495r25,lp71a3043495r26,lp71a3043495r27],[2,2,-1,1,1,4]⟩]
private theorem lp71a3043495k3:FQ.allOk 5 lp71a3043495c3=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c4:List FQ.C:=[⟨[lp71a3043495r20,lp71a3043495r23,lp71a3043495r28,lp71a3043495r29,lp71a3043495r30,lp71a3043495r31,lp71a3043495r32],[10,12,-6,1,-6,2,10]⟩,⟨[lp71a3043495r9,lp71a3043495r33,lp71a3043495r34,lp71a3043495r35,lp71a3043495r36,lp71a3043495r37,lp71a3043495r38],[3,2,3,4,1,1,6]⟩,⟨[lp71a3043495r20,lp71a3043495r39,lp71a3043495r40,lp71a3043495r35,lp71a3043495r41,lp71a3043495r42,lp71a3043495r43],[5,3,3,4,1,6,3]⟩,⟨[lp71a3043495r20,lp71a3043495r39,lp71a3043495r40,lp71a3043495r44,lp71a3043495r45,lp71a3043495r46,lp71a3043495r47],[5,3,3,3,4,1,6]⟩,⟨[lp71a3043495r20,lp71a3043495r39,lp71a3043495r48,lp71a3043495r49,lp71a3043495r50,lp71a3043495r51],[2,1,1,1,-3,1]⟩]
private theorem lp71a3043495k4:FQ.allOk 6 lp71a3043495c4=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c5:List FQ.C:=[⟨[lp71a3043495r9,lp71a3043495r33,lp71a3043495r34,lp71a3043495r52,lp71a3043495r53,lp71a3043495r54,lp71a3043495r55,lp71a3043495r56],[39,38,1,8,1,1,1,4]⟩,⟨[lp71a3043495r9,lp71a3043495r57,lp71a3043495r35,lp71a3043495r58,lp71a3043495r59,lp71a3043495r60,lp71a3043495r61,lp71a3043495r62],[3,3,4,3,1,2,3,8]⟩]
private theorem lp71a3043495k5:FQ.allOk 7 lp71a3043495c5=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c6:List FQ.C:=[⟨[lp71a3043495r9,lp71a3043495r39,lp71a3043495r40,lp71a3043495r44,lp71a3043495r63,lp71a3043495r64,lp71a3043495r65,lp71a3043495r66,lp71a3043495r67],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp71a3043495r9,lp71a3043495r39,lp71a3043495r40,lp71a3043495r44,lp71a3043495r63,lp71a3043495r64,lp71a3043495r65,lp71a3043495r68,lp71a3043495r67],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp71a3043495r9,lp71a3043495r39,lp71a3043495r40,lp71a3043495r44,lp71a3043495r63,lp71a3043495r64,lp71a3043495r65,lp71a3043495r69,lp71a3043495r67],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp71a3043495r9,lp71a3043495r33,lp71a3043495r70,lp71a3043495r71,lp71a3043495r72,lp71a3043495r73,lp71a3043495r74,lp71a3043495r75],[155,155,6,1,30,60,3,10]⟩,⟨[lp71a3043495r9,lp71a3043495r33,lp71a3043495r34,lp71a3043495r44,lp71a3043495r76,lp71a3043495r77,lp71a3043495r78,lp71a3043495r79,lp71a3043495r80],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp71a3043495r9,lp71a3043495r33,lp71a3043495r34,lp71a3043495r44,lp71a3043495r76,lp71a3043495r77,lp71a3043495r78,lp71a3043495r79,lp71a3043495r81],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp71a3043495r9,lp71a3043495r33,lp71a3043495r34,lp71a3043495r44,lp71a3043495r76,lp71a3043495r77,lp71a3043495r79,lp71a3043495r82,lp71a3043495r83],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[lp71a3043495r9,lp71a3043495r33,lp71a3043495r84,lp71a3043495r85,lp71a3043495r86,lp71a3043495r87,lp71a3043495r88,lp71a3043495r89],[12,8,4,4,12,8,-3,12]⟩,⟨[lp71a3043495r90,lp71a3043495r91,lp71a3043495r92,lp71a3043495r93,lp71a3043495r94,lp71a3043495r95,lp71a3043495r96,lp71a3043495r97,lp71a3043495r98],[3,3,1,10,1,5,3,28,98]⟩,⟨[lp71a3043495r90,lp71a3043495r91,lp71a3043495r92,lp71a3043495r93,lp71a3043495r94,lp71a3043495r95,lp71a3043495r99,lp71a3043495r100,lp71a3043495r98],[5,5,11,54,-10,27,28,5,210]⟩]
private theorem lp71a3043495k6:FQ.allOk 8 lp71a3043495c6=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c7:List FQ.C:=[⟨[lp71a3043495r20,lp71a3043495r39,lp71a3043495r40,lp71a3043495r44,lp71a3043495r101,lp71a3043495r102,lp71a3043495r103,lp71a3043495r104,lp71a3043495r105,lp71a3043495r106],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp71a3043495r9,lp71a3043495r39,lp71a3043495r34,lp71a3043495r107,lp71a3043495r77,lp71a3043495r108,lp71a3043495r109,lp71a3043495r110,lp71a3043495r111,lp71a3043495r112],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lp71a3043495r20,lp71a3043495r39,lp71a3043495r34,lp71a3043495r44,lp71a3043495r45,lp71a3043495r113,lp71a3043495r114,lp71a3043495r115,lp71a3043495r116,lp71a3043495r117],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[lp71a3043495r9,lp71a3043495r118,lp71a3043495r119,lp71a3043495r120,lp71a3043495r121,lp71a3043495r93,lp71a3043495r122,lp71a3043495r123,lp71a3043495r124,lp71a3043495r125],[3,1,3,1,4,4,-1,2,4,1]⟩]
private theorem lp71a3043495k7:FQ.allOk 9 lp71a3043495c7=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c8:List FQ.C:=[⟨[lp71a3043495r9,lp71a3043495r39,lp71a3043495r126,lp71a3043495r127,lp71a3043495r128,lp71a3043495r129,lp71a3043495r130,lp71a3043495r131,lp71a3043495r132,lp71a3043495r133,lp71a3043495r134,lp71a3043495r135],[21,6,21,55,180,140,-30,3,49,3,19,12]⟩]
private theorem lp71a3043495k8:FQ.allOk 11 lp71a3043495c8=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c9:List FQ.C:=[⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r9,lp71a3043495r138,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r142,lp71a3043495r143,lp71a3043495r144,lp71a3043495r145,lp71a3043495r146,lp71a3043495r147,lp71a3043495r148,lp71a3043495r149],[1,919057829,18803357921,100,1296757304,1910228523,14999998500,8000,11196629079,14999990500,8000,1574764684,1483879326,334531139,1003477568]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r9,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r142,lp71a3043495r143,lp71a3043495r144,lp71a3043495r145,lp71a3043495r146,lp71a3043495r147,lp71a3043495r148,lp71a3043495r150,lp71a3043495r151],[1,919057829,18803357921,1296757304,1910228523,14999998500,8000,11196629079,14999990500,8000,1574764684,1483879326,334531139,100,1003477568]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r153,lp71a3043495r9,lp71a3043495r138,lp71a3043495r139,lp71a3043495r154,lp71a3043495r155,lp71a3043495r156,lp71a3043495r157,lp71a3043495r158,lp71a3043495r159,lp71a3043495r160,lp71a3043495r161],[4,3676231316,5935517304,74291140448,45708807552,400,5187029216,7640914092,89504650132,32000,30495337868,104786510316,23757018595,1338124556,4013910272]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r153,lp71a3043495r9,lp71a3043495r139,lp71a3043495r154,lp71a3043495r155,lp71a3043495r156,lp71a3043495r157,lp71a3043495r158,lp71a3043495r159,lp71a3043495r160,lp71a3043495r150,lp71a3043495r151],[4,3676231316,5935517304,74291140448,45708807552,5187029216,7640914092,89504650132,32000,30495337868,104786510316,23757018595,1338124556,400,4013910272]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r153,lp71a3043495r9,lp71a3043495r138,lp71a3043495r139,lp71a3043495r154,lp71a3043495r155,lp71a3043495r156,lp71a3043495r157,lp71a3043495r158,lp71a3043495r160,lp71a3043495r162,lp71a3043495r163],[4,3676231316,5935517304,74291140448,45708807552,400,5187029216,7640914092,89504650132,32000,30495337868,104786510316,1338124556,19743108323,4013910272]⟩]
private theorem lp71a3043495k9:FQ.allOk 15 lp71a3043495c9=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c10:List FQ.C:=[⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r101,lp71a3043495r138,lp71a3043495r165,lp71a3043495r144,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r169,lp71a3043495r170,lp71a3043495r171,lp71a3043495r172],[2,1838115658,2967758652,145394337431,322607586138,191666633,200,12967573040,331296365,184488707184,-32367221414,669062278,2593514608,2006955136,6553601386,28877814704]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r9,lp71a3043495r34,lp71a3043495r138,lp71a3043495r173,lp71a3043495r141,lp71a3043495r165,lp71a3043495r144,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r169,lp71a3043495r170,lp71a3043495r174],[4,3676231316,5935517304,71626361697,76745025324,400,3276800693,59749079006,12827943308,53474737084,38483797924,4781758511,1338124556,1910228523,4013910272,115451553772]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r101,lp71a3043495r138,lp71a3043495r173,lp71a3043495r165,lp71a3043495r157,lp71a3043495r144,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r170,lp71a3043495r175],[2,1838115658,2967758652,51329503511,93330838586,23533298105,200,2593514608,2593514608,51521138144,18485898621,31122191296,-4399650874,669062278,2006955136,3820457046]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r177,lp71a3043495r173,lp71a3043495r144,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r169,lp71a3043495r150,lp71a3043495r151],[4,3676231316,5935517304,104818929231,317380132553,43825192075,10632624541,12827943308,3276800693,42842112543,153935351696,-24081129932,1338124556,1910228523,400,4013910272]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r138,lp71a3043495r165,lp71a3043495r157,lp71a3043495r144,lp71a3043495r166,lp71a3043495r178,lp71a3043495r167,lp71a3043495r168,lp71a3043495r179,lp71a3043495r169,lp71a3043495r170],[12,11028693948,17806551912,484383838927,997737561951,1200,60444633678,210118792857,37859387112,505727662596,17360804562,-85350592568,4014373668,3276800693,5730685569,12041730816]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r165,lp71a3043495r157,lp71a3043495r144,lp71a3043495r166,lp71a3043495r178,lp71a3043495r167,lp71a3043495r168,lp71a3043495r179,lp71a3043495r169,lp71a3043495r150,lp71a3043495r151],[12,11028693948,17806551912,484383838927,997737561951,60444633678,210118792857,37859387112,505727662596,17360804562,-85350592568,4014373668,3276800693,5730685569,1200,12041730816]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r157,lp71a3043495r144,lp71a3043495r167,lp71a3043495r168,lp71a3043495r179,lp71a3043495r181,lp71a3043495r182,lp71a3043495r170],[6,5514346974,8903275956,34740369518,78326859186,600,116708205360,77542414689,177905045904,1047468048,-62475742174,2007186834,2593514608,66081043551,155610924480,6020865408]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r180,lp71a3043495r154,lp71a3043495r157,lp71a3043495r144,lp71a3043495r167,lp71a3043495r168,lp71a3043495r179,lp71a3043495r181,lp71a3043495r182,lp71a3043495r150,lp71a3043495r151],[6,5514346974,8903275956,34740369518,78326859186,116708205360,77542414689,177905045904,1047468048,-62475742174,2007186834,2593514608,66081043551,155610924480,600,6020865408]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r101,lp71a3043495r138,lp71a3043495r154,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r183,lp71a3043495r184,lp71a3043495r170,lp71a3043495r185],[2,1838115658,2967758652,11497038754,28877842704,57056553350,200,26196627579,57406491392,-12180194698,669062278,22376170533,10199481424,1296757304,2006955136,33366535888]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r157,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r170,lp71a3043495r186],[2,1838115658,2967758652,123616616170,103042304288,522962998,200,12967573040,26196627579,33366535888,77805454240,-12180194698,669062278,22376170533,2006955136,1296757304]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r157,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r170,lp71a3043495r187],[2,1838115658,2967758652,45811177930,25236866048,26458109078,200,12967573040,26196627579,33366535888,25935162080,-12180194698,669062278,22376170533,2006955136,1296757304]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r154,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r183,lp71a3043495r170,lp71a3043495r188],[2,1838115658,2967758652,51347361162,51172012128,33366535888,7006749518,200,26196627579,38902735120,-12180194698,669062278,22376170533,19451359560,2006955136,1296757304]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r157,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r170,lp71a3043495r189],[6,5514346974,8903275956,150401106830,75710598144,79374327234,600,25935146080,78589882737,100099607664,77805486240,-36540584094,2007186834,67128511599,6020865408,648378652]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r157,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r170,lp71a3043495r190],[6,5514346974,8903275956,176336252910,127580890304,79374327234,600,12967573040,78589882737,100099607664,103740632320,-36540584094,2007186834,67128511599,6020865408,324189326]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r101,lp71a3043495r180,lp71a3043495r154,lp71a3043495r157,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r184,lp71a3043495r150,lp71a3043495r151],[2,1838115658,2967758652,65262537490,103042304288,522962998,12967573040,26196627579,33366535888,77805454240,-12180194698,669062278,22376170533,1296757304,200,2006955136]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r154,lp71a3043495r144,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r191,lp71a3043495r170,lp71a3043495r192,lp71a3043495r185],[10,9190578290,14838793260,136818110830,331978669950,1000,126681633975,4301503920,185037642720,-60900973490,3345311390,107579348745,2549870356,10034775680,3933916164,115835272320]⟩]
private theorem lp71a3043495k10:FQ.allOk 16 lp71a3043495c10=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c11:List FQ.C:=[⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r157,lp71a3043495r144,lp71a3043495r193,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r170,lp71a3043495r187],[2,1838115658,2967758652,33192744906,13141380022,200,12967573040,12879898523,33366535888,13316729056,25935162080,-12180194698,669062278,9059441477,2006955136,1296757304]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r101,lp71a3043495r138,lp71a3043495r154,lp71a3043495r157,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r191,lp71a3043495r170,lp71a3043495r188],[2,1838115658,2967758652,29601711630,12269293008,39425682118,200,26196627579,20398962848,25935162080,-12180194698,669062278,22376170533,648378652,2006955136,648378652]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r157,lp71a3043495r144,lp71a3043495r193,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r170,lp71a3043495r189],[6,5514346974,8903275956,112545807758,39424140066,600,25935146080,38639695569,100099607664,39950187168,77805486240,-36540584094,2007186834,27178324431,6020865408,648378652]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r157,lp71a3043495r144,lp71a3043495r193,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r170,lp71a3043495r190],[6,5514346974,8903275956,112545807758,39424140066,600,12967573040,38639695569,100099607664,39950187168,103740632320,-36540584094,2007186834,27178324431,6020865408,324189326]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r140,lp71a3043495r154,lp71a3043495r144,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r191,lp71a3043495r170,lp71a3043495r194,lp71a3043495r185],[10,9190578290,14838793260,18800625910,292639508310,1000,10438136175,8664149055,122318988840,27680996160,-60900973490,3345311390,2549870356,10034775680,3933916164,115835272320]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r157,lp71a3043495r144,lp71a3043495r166,lp71a3043495r193,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r170,lp71a3043495r186],[2,1838115658,2967758652,72095464026,200,12967573040,25673664581,33366535888,522962998,25761339098,52044115142,-12180194698,669062278,21853207535,2006955136,1296757304]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r154,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r191,lp71a3043495r170,lp71a3043495r195],[2,1838115658,2967758652,9202748782,12269293008,20398962848,39425682118,200,26196627579,25935162080,-12180194698,669062278,22376170533,648378652,2006955136,648378652]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r140,lp71a3043495r141,lp71a3043495r144,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r191,lp71a3043495r170,lp71a3043495r196,lp71a3043495r185],[65,59738758885,96452156190,151708439645,1784139319095,6500,124164853995,44722708845,873751750740,101248151760,-395856327685,21744524035,18541115396,65226041920,3933916164,713590108440]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r140,lp71a3043495r154,lp71a3043495r144,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r191,lp71a3043495r170,lp71a3043495r197,lp71a3043495r185],[70,64334048030,103871552820,111934800550,1969798234890,7000,73066953225,60649043385,856232921880,193766973120,-426306814430,23417179730,21783008656,70243429760,1966958082,732168582960]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r34,lp71a3043495r176,lp71a3043495r180,lp71a3043495r140,lp71a3043495r141,lp71a3043495r157,lp71a3043495r144,lp71a3043495r167,lp71a3043495r168,lp71a3043495r179,lp71a3043495r191,lp71a3043495r150,lp71a3043495r151],[1,919057829,1483879326,26108953062,10919907704,10806316200,1910228523,17551584219,1440830560,21874105899,-5369677069,334531139,144084056,432252568,100,1003477568]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r154,lp71a3043495r157,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r183,lp71a3043495r198,lp71a3043495r170],[2,1838115658,2967758652,51172012128,26359818370,7006749518,200,26196627579,7006717518,38902735120,-12180194698,669062278,22376170533,19451359560,1296757304,2006955136]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r154,lp71a3043495r157,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r183,lp71a3043495r198,lp71a3043495r150,lp71a3043495r151],[2,1838115658,2967758652,51172012128,26359818370,7006749518,26196627579,7006717518,38902735120,-12180194698,669062278,22376170533,19451359560,1296757304,200,2006955136]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r101,lp71a3043495r138,lp71a3043495r154,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r199,lp71a3043495r170,lp71a3043495r192,lp71a3043495r185],[10,9190578290,14838793260,240886097040,67893102840,336280173870,1000,130983137895,236035049840,-60900973490,3345311390,111880852665,1274935178,10034775680,5208851342,154083327660]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r170,lp71a3043495r186],[2,1838115658,2967758652,90250080282,103042304288,33366535888,522962998,200,12967573040,26196627579,77805454240,-12180194698,669062278,22376170533,2006955136,1296757304]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r157,lp71a3043495r144,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r170,lp71a3043495r200,lp71a3043495r187],[2,1838115658,2967758652,26708954386,19625170542,200,25935154080,6396108003,20398954848,19800519576,-12180194698,669062278,2575650957,2006955136,648379052,648378252]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r154,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r199,lp71a3043495r170,lp71a3043495r188],[22,20219272238,32645345172,350856017622,446183976048,328129175648,291039199858,2200,288162903369,389027367200,-133982141678,7359685058,246137875863,3890271912,22076506496,10374058432]⟩]
private theorem lp71a3043495k11:FQ.allOk 16 lp71a3043495c11=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c12:List FQ.C:=[⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r140,lp71a3043495r154,lp71a3043495r144,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r199,lp71a3043495r170,lp71a3043495r194,lp71a3043495r185],[10,9190578290,14838793260,50674005360,318138211870,1000,10438136175,8664149055,122318988840,27680996160,-60900973490,3345311390,1274935178,10034775680,5208851342,154083327660]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r170,lp71a3043495r187],[2,1838115658,2967758652,12444642042,25236866048,33366535888,26458109078,200,12967573040,26196627579,25935162080,-12180194698,669062278,22376170533,2006955136,1296757304]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r170,lp71a3043495r189],[6,5514346974,8903275956,50301499166,75710598144,100099607664,79374327234,600,25935146080,78589882737,77805486240,-36540584094,2007186834,67128511599,6020865408,648378652]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r170,lp71a3043495r190],[6,5514346974,8903275956,76236645246,127580890304,100099607664,79374327234,600,12967573040,78589882737,103740632320,-36540584094,2007186834,67128511599,6020865408,324189326]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r154,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r199,lp71a3043495r170,lp71a3043495r195],[22,20219272238,32645345172,350856017622,446183976048,328129175648,291039199858,2200,288162903369,389027367200,-133982141678,7359685058,246137875863,3890271912,22076506496,10374058432]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r140,lp71a3043495r141,lp71a3043495r144,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r199,lp71a3043495r170,lp71a3043495r196,lp71a3043495r185],[125,114882228625,185484915750,776668478905,3716285081275,12500,238778565375,200104380985,1737341414180,137658398320,-761262168625,41816392375,18541115396,125434696000,10417702684,1899997339040]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r140,lp71a3043495r154,lp71a3043495r144,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r199,lp71a3043495r170,lp71a3043495r197,lp71a3043495r185],[130,119477517770,192904312380,736894839810,4031619727470,13000,135695770275,112633937715,1590146854920,359852950080,-791712655370,43489048070,21783008656,130452083840,5208851342,1950994746160]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r34,lp71a3043495r176,lp71a3043495r180,lp71a3043495r140,lp71a3043495r141,lp71a3043495r157,lp71a3043495r144,lp71a3043495r167,lp71a3043495r168,lp71a3043495r179,lp71a3043495r199,lp71a3043495r150,lp71a3043495r151],[15,13785867435,22258189890,274926102570,172443666920,252867782280,28653427845,3922222485,155610754480,198435818085,-71900104675,5017967085,3890271112,3890273112,1500,15052163520]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r101,lp71a3043495r138,lp71a3043495r154,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r201,lp71a3043495r170,lp71a3043495r192,lp71a3043495r185],[30,27571734870,44516379780,614288800990,127183197840,1110835335850,3000,392949413685,657107742400,-182702920470,10035934170,335642557995,5099740712,30104327040,14351618848,500498038320]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r154,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r201,lp71a3043495r170,lp71a3043495r188],[10,9190578290,14838793260,169205687790,255860060640,166832679440,132290545390,1000,130983137895,194513675600,-60900973490,3345311390,111880852665,1945135956,10034775680,4538650564]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r140,lp71a3043495r154,lp71a3043495r144,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r201,lp71a3043495r170,lp71a3043495r194,lp71a3043495r185],[30,27571734870,44516379780,120148636630,1030910746290,3000,31314408525,25992447165,366956966520,83042988480,-182702920470,10035934170,5099740712,30104327040,14351618848,500498038320]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r154,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r181,lp71a3043495r201,lp71a3043495r170,lp71a3043495r195],[10,9190578290,14838793260,169205687790,255860060640,166832679440,132290545390,1000,130983137895,194513675600,-60900973490,3345311390,111880852665,1945135956,10034775680,4538650564]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r140,lp71a3043495r141,lp71a3043495r144,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r201,lp71a3043495r170,lp71a3043495r196,lp71a3043495r185],[95,87310493755,140968535970,464188459275,3121034508105,9500,181471709685,122413544915,1305546582460,119453275040,-578559248155,31780458205,18541115396,95330368960,7175809424,1584910454680]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r140,lp71a3043495r154,lp71a3043495r144,lp71a3043495r166,lp71a3043495r167,lp71a3043495r168,lp71a3043495r201,lp71a3043495r170,lp71a3043495r197,lp71a3043495r185],[50,45952891450,74193966300,212207410090,1718184577150,5000,52190680875,43320745275,611594944200,138404980800,-304504867450,16726556950,10891504328,50173878400,1793952356,834163397200]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r34,lp71a3043495r176,lp71a3043495r180,lp71a3043495r140,lp71a3043495r141,lp71a3043495r157,lp71a3043495r144,lp71a3043495r167,lp71a3043495r168,lp71a3043495r179,lp71a3043495r201,lp71a3043495r150,lp71a3043495r151],[3,2757173487,4451637978,58875493626,38703195922,58354102680,5730685569,784444497,30797961470,39687163617,-15028399787,1003593417,648378452,972568278,300,3010432704]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r101,lp71a3043495r177,lp71a3043495r138,lp71a3043495r173,lp71a3043495r157,lp71a3043495r144,lp71a3043495r166,lp71a3043495r202,lp71a3043495r203,lp71a3043495r169,lp71a3043495r204],[4,3676231316,5935517304,148644121306,317380132553,10632624541,12827943308,400,3276800693,43825192075,42842112543,153935351696,-24081129932,1338124556,1910228523,4013910272]⟩]
private theorem lp71a3043495k12:FQ.allOk 16 lp71a3043495c12=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c13:List FQ.C:=[⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r138,lp71a3043495r165,lp71a3043495r157,lp71a3043495r144,lp71a3043495r166,lp71a3043495r178,lp71a3043495r202,lp71a3043495r203,lp71a3043495r179,lp71a3043495r169,lp71a3043495r204],[12,11028693948,17806551912,484383838927,997737561951,1200,60444633678,210118792857,37859387112,505727662596,17360804562,-85350592568,4014373668,3276800693,5730685569,12041730816]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r157,lp71a3043495r144,lp71a3043495r202,lp71a3043495r203,lp71a3043495r179,lp71a3043495r181,lp71a3043495r182,lp71a3043495r204],[6,5514346974,8903275956,34740369518,78326859186,600,116708205360,77542414689,177905045904,1047468048,-62475742174,2007186834,2593514608,66081043551,155610924480,6020865408]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r157,lp71a3043495r166,lp71a3043495r202,lp71a3043495r203,lp71a3043495r181,lp71a3043495r184,lp71a3043495r204],[2,1838115658,2967758652,65262537490,103042304288,522962998,200,12967573040,26196627579,33366535888,77805454240,-12180194698,669062278,22376170533,1296757304,2006955136]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r34,lp71a3043495r176,lp71a3043495r138,lp71a3043495r180,lp71a3043495r140,lp71a3043495r141,lp71a3043495r157,lp71a3043495r144,lp71a3043495r202,lp71a3043495r203,lp71a3043495r179,lp71a3043495r191,lp71a3043495r204],[1,919057829,1483879326,26108953062,10919907704,100,10806316200,1910228523,17551584219,1440830560,21874105899,-5369677069,334531139,144084056,432252568,1003477568]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r154,lp71a3043495r157,lp71a3043495r166,lp71a3043495r202,lp71a3043495r203,lp71a3043495r181,lp71a3043495r183,lp71a3043495r198,lp71a3043495r204],[2,1838115658,2967758652,51172012128,26359818370,7006749518,200,26196627579,7006717518,38902735120,-12180194698,669062278,22376170533,19451359560,1296757304,2006955136]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r166,lp71a3043495r202,lp71a3043495r203,lp71a3043495r181,lp71a3043495r204,lp71a3043495r192],[2,1838115658,2967758652,90250080282,103042304288,33366535888,522962998,200,12967573040,26196627579,77805454240,-12180194698,669062278,22376170533,2006955136,1296757304]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r166,lp71a3043495r202,lp71a3043495r203,lp71a3043495r181,lp71a3043495r204,lp71a3043495r194],[2,1838115658,2967758652,12444642042,25236866048,33366535888,26458109078,200,12967573040,26196627579,25935162080,-12180194698,669062278,22376170533,2006955136,1296757304]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r154,lp71a3043495r166,lp71a3043495r202,lp71a3043495r203,lp71a3043495r181,lp71a3043495r199,lp71a3043495r204,lp71a3043495r195],[22,20219272238,32645345172,350856017622,446183976048,328129175648,291039199858,2200,288162903369,389027367200,-133982141678,7359685058,246137875863,3890271912,22076506496,10374058432]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r166,lp71a3043495r202,lp71a3043495r203,lp71a3043495r181,lp71a3043495r204,lp71a3043495r196],[6,5514346974,8903275956,50301499166,75710598144,100099607664,79374327234,600,25935146080,78589882737,77805486240,-36540584094,2007186834,67128511599,6020865408,648378652]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r166,lp71a3043495r202,lp71a3043495r203,lp71a3043495r181,lp71a3043495r204,lp71a3043495r197],[6,5514346974,8903275956,76236645246,127580890304,100099607664,79374327234,600,12967573040,78589882737,103740632320,-36540584094,2007186834,67128511599,6020865408,324189326]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r154,lp71a3043495r166,lp71a3043495r202,lp71a3043495r203,lp71a3043495r181,lp71a3043495r201,lp71a3043495r204,lp71a3043495r195],[10,9190578290,14838793260,169205687790,255860060640,166832679440,132290545390,1000,130983137895,194513675600,-60900973490,3345311390,111880852665,1945135956,10034775680,4538650564]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r176,lp71a3043495r101,lp71a3043495r138,lp71a3043495r173,lp71a3043495r165,lp71a3043495r144,lp71a3043495r166,lp71a3043495r205,lp71a3043495r206,lp71a3043495r169,lp71a3043495r204],[4,3676231316,5935517304,85577014269,291724245937,43825192075,29874539503,400,3276800693,12827943308,23600197581,153935351696,24081129932,1338124556,1910228523,4013910272]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r138,lp71a3043495r165,lp71a3043495r157,lp71a3043495r144,lp71a3043495r166,lp71a3043495r178,lp71a3043495r205,lp71a3043495r206,lp71a3043495r179,lp71a3043495r169,lp71a3043495r204],[12,11028693948,17806551912,484383838927,997737561951,1200,60444633678,210118792857,37859387112,505727662596,17360804562,85350592568,4014373668,3276800693,5730685569,12041730816]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r157,lp71a3043495r144,lp71a3043495r205,lp71a3043495r206,lp71a3043495r179,lp71a3043495r181,lp71a3043495r182,lp71a3043495r204],[6,5514346974,8903275956,34740369518,78326859186,600,116708205360,77542414689,177905045904,1047468048,62475742174,2007186834,2593514608,66081043551,155610924480,6020865408]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r164,lp71a3043495r34,lp71a3043495r101,lp71a3043495r138,lp71a3043495r180,lp71a3043495r154,lp71a3043495r157,lp71a3043495r166,lp71a3043495r205,lp71a3043495r206,lp71a3043495r181,lp71a3043495r184,lp71a3043495r204],[2,1838115658,2967758652,65262537490,103042304288,522962998,200,12967573040,26196627579,33366535888,77805454240,12180194698,669062278,22376170533,1296757304,2006955136]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r34,lp71a3043495r176,lp71a3043495r138,lp71a3043495r180,lp71a3043495r140,lp71a3043495r141,lp71a3043495r157,lp71a3043495r144,lp71a3043495r205,lp71a3043495r206,lp71a3043495r179,lp71a3043495r191,lp71a3043495r204],[1,919057829,1483879326,26108953062,10919907704,100,10806316200,1910228523,17551584219,1440830560,21874105899,5369677069,334531139,144084056,432252568,1003477568]⟩]
private theorem lp71a3043495k13:FQ.allOk 16 lp71a3043495c13=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c14:List FQ.C:=[⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r34,lp71a3043495r176,lp71a3043495r138,lp71a3043495r154,lp71a3043495r144,lp71a3043495r166,lp71a3043495r193,lp71a3043495r205,lp71a3043495r206,lp71a3043495r181,lp71a3043495r183,lp71a3043495r198,lp71a3043495r204],[2,1838115658,2967758652,65185447164,33366535888,200,19189878061,7006749518,38902703120,32000,12180194698,669062278,15369421015,19451359560,1296757304,2006955136]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r34,lp71a3043495r176,lp71a3043495r138,lp71a3043495r180,lp71a3043495r140,lp71a3043495r141,lp71a3043495r157,lp71a3043495r144,lp71a3043495r205,lp71a3043495r206,lp71a3043495r179,lp71a3043495r199,lp71a3043495r204],[15,13785867435,22258189890,274926102570,172443666920,1500,252867782280,28653427845,3922222485,155610754480,198435818085,71900104675,5017967085,3890271112,3890273112,15052163520]⟩,⟨[lp71a3043495r136,lp71a3043495r137,lp71a3043495r152,lp71a3043495r34,lp71a3043495r176,lp71a3043495r138,lp71a3043495r180,lp71a3043495r140,lp71a3043495r141,lp71a3043495r157,lp71a3043495r144,lp71a3043495r205,lp71a3043495r206,lp71a3043495r179,lp71a3043495r201,lp71a3043495r204],[3,2757173487,4451637978,58875493626,38703195922,300,58354102680,5730685569,784444497,30797961470,39687163617,15028399787,1003593417,648378452,972568278,3010432704]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r153,lp71a3043495r34,lp71a3043495r209,lp71a3043495r147,lp71a3043495r154,lp71a3043495r210,lp71a3043495r211,lp71a3043495r212,lp71a3043495r213,lp71a3043495r214,lp71a3043495r181,lp71a3043495r215,lp71a3043495r216],[6,5514346974,8903275956,356354247188,199174577714,155610924480,600,94150970385,379174559714,2593514608,2007186834,1568888994,6020865408,144933949839,86665163772,3287294156]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r153,lp71a3043495r34,lp71a3043495r147,lp71a3043495r154,lp71a3043495r150,lp71a3043495r210,lp71a3043495r211,lp71a3043495r212,lp71a3043495r213,lp71a3043495r214,lp71a3043495r181,lp71a3043495r217,lp71a3043495r218],[6,5514346974,8903275956,356354247188,199174577714,600,94150970385,224556685188,379174559714,2593514608,2007186834,157179813474,6020865408,144933949839,155610924480,35615436964]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r9,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r154,lp71a3043495r155,lp71a3043495r220,lp71a3043495r150,lp71a3043495r210,lp71a3043495r167,lp71a3043495r221,lp71a3043495r213,lp71a3043495r222],[3,4451637978,22820250526,8000,8000,300,3890271912,5730645569,40000,78589802737,2757173487,115035484081,11410156263,1181071513,1003593417,78589890737,3010432704]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r9,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r154,lp71a3043495r155,lp71a3043495r210,lp71a3043495r167,lp71a3043495r221,lp71a3043495r213,lp71a3043495r223,lp71a3043495r224,lp71a3043495r222],[3,4451637978,22820250526,8000,8000,300,3890271912,5730645569,40000,78589802737,11410156263,1181071513,1003593417,78589890737,115035484081,-2757173487,3010432704]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r9,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r154,lp71a3043495r155,lp71a3043495r210,lp71a3043495r167,lp71a3043495r221,lp71a3043495r213,lp71a3043495r225,lp71a3043495r226,lp71a3043495r222],[3,4451637978,22820250526,8000,8000,300,3890271912,5730645569,40000,78589802737,11410156263,1181071513,1003593417,78589890737,-114116426252,919057829,3010432704]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r9,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r154,lp71a3043495r155,lp71a3043495r210,lp71a3043495r167,lp71a3043495r221,lp71a3043495r213,lp71a3043495r227,lp71a3043495r228,lp71a3043495r222],[3,4451637978,22820250526,8000,8000,300,3890271912,5730645569,40000,78589802737,11410156263,1181071513,1003593417,78589890737,112278310594,2757173487,3010432704]⟩,⟨[lp71a3043495r207,lp71a3043495r9,lp71a3043495r39,lp71a3043495r147,lp71a3043495r139,lp71a3043495r154,lp71a3043495r155,lp71a3043495r220,lp71a3043495r150,lp71a3043495r210,lp71a3043495r229,lp71a3043495r230,lp71a3043495r231,lp71a3043495r232,lp71a3043495r233,lp71a3043495r148,lp71a3043495r222],[1,37623813467,2000,100,1296757304,1910228523,22376170533,919057829,8328099402,7623818467,2000,22376198533,3820431046,609903246,334531139,1483879326,1003477568]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r164,lp71a3043495r9,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r142,lp71a3043495r210,lp71a3043495r234,lp71a3043495r235,lp71a3043495r236,lp71a3043495r215,lp71a3043495r237,lp71a3043495r238,lp71a3043495r239],[6,5514346974,192000,124230207789,600,7780543824,11461371138,78589882737,22820120526,9448540104,16000,78589898737,89802941760,8903275956,2007186834,6020865408]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r9,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r215,lp71a3043495r240,lp71a3043495r204,lp71a3043495r241,lp71a3043495r242,lp71a3043495r98,lp71a3043495r243,lp71a3043495r244],[3,2757173487,4451637978,89999985000,8000,8000,300,3890271912,5730685569,44901470880,1181071513,1003593417,3010432704,90000047000,89999959000,78589882737,11410156263]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r164,lp71a3043495r9,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r215,lp71a3043495r240,lp71a3043495r204,lp71a3043495r241,lp71a3043495r98,lp71a3043495r243,lp71a3043495r245],[3,2757173487,4451637978,90000047000,89999985000,8000,8000,300,3890271912,5730685569,44901470880,1181071513,1003593417,3010432704,89999959000,78589882737,78589890737]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r9,lp71a3043495r34,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r210,lp71a3043495r215,lp71a3043495r246,lp71a3043495r151,lp71a3043495r247,lp71a3043495r248,lp71a3043495r243],[3,2757173487,4451637978,180000032000,88000,8000,8000,300,3890271912,5730685569,90000047000,44901470880,1181071513,1003593417,3010432704,78589890737,78589882737]⟩]
private theorem lp71a3043495k14:FQ.allOk 16 lp71a3043495c14=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c15:List FQ.C:=[⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r153,lp71a3043495r34,lp71a3043495r249,lp71a3043495r209,lp71a3043495r147,lp71a3043495r250,lp71a3043495r154,lp71a3043495r220,lp71a3043495r210,lp71a3043495r212,lp71a3043495r213,lp71a3043495r214,lp71a3043495r181,lp71a3043495r251,lp71a3043495r216],[8,11871034608,333360197680,134161363480,10374058432,236373155564,800,10374058432,104786510316,7352462632,374161339480,2676249112,56192396524,8027820544,89504682132,111884390380,25438117515]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r153,lp71a3043495r34,lp71a3043495r249,lp71a3043495r209,lp71a3043495r147,lp71a3043495r250,lp71a3043495r154,lp71a3043495r220,lp71a3043495r150,lp71a3043495r210,lp71a3043495r212,lp71a3043495r213,lp71a3043495r214,lp71a3043495r181,lp71a3043495r218],[2,2967758652,83340049420,33540340870,2593514608,31122191296,200,2593514608,26196627579,1838115658,55942195190,93540334870,669062278,42019196726,2006955136,22376170533,633245020]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r153,lp71a3043495r34,lp71a3043495r249,lp71a3043495r209,lp71a3043495r147,lp71a3043495r250,lp71a3043495r154,lp71a3043495r210,lp71a3043495r212,lp71a3043495r214,lp71a3043495r181,lp71a3043495r215,lp71a3043495r252,lp71a3043495r216],[4,3676231316,5935517304,965044836634,886455017897,26196627579,314359562948,400,26196627579,52393255158,1006455005897,1338124556,4013910272,44752341066,59868627840,21009598363,19743108323]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r249,lp71a3043495r209,lp71a3043495r147,lp71a3043495r250,lp71a3043495r154,lp71a3043495r210,lp71a3043495r212,lp71a3043495r214,lp71a3043495r181,lp71a3043495r253,lp71a3043495r215,lp71a3043495r251,lp71a3043495r98,lp71a3043495r216],[76,69848395004,112774828776,15213505684,2112652349476,7600,15213505684,995471848002,304270797680,25424366564,76264295168,850294480254,83340049420,1137503928960,1930089673268,1975728974320,375119058137]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r249,lp71a3043495r209,lp71a3043495r147,lp71a3043495r250,lp71a3043495r154,lp71a3043495r150,lp71a3043495r210,lp71a3043495r212,lp71a3043495r213,lp71a3043495r214,lp71a3043495r181,lp71a3043495r253,lp71a3043495r98,lp71a3043495r218],[38,34924197502,56387414388,7606752842,91281338104,3800,7606752842,497735924001,1361337708788,152135398840,12712183282,965044836634,38132147584,425147240127,41670024710,987864487160,53701680090]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r176,lp71a3043495r147,lp71a3043495r250,lp71a3043495r156,lp71a3043495r150,lp71a3043495r210,lp71a3043495r211,lp71a3043495r212,lp71a3043495r213,lp71a3043495r214,lp71a3043495r181,lp71a3043495r254,lp71a3043495r255,lp71a3043495r243],[1,919057829,1483879326,48160786165,100,821823539,19360565768,11854159286,4625208960,158311255,334531139,13410658123,1003477568,1889241597,-22785998125,-821823539,8735796871]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r34,lp71a3043495r176,lp71a3043495r249,lp71a3043495r209,lp71a3043495r147,lp71a3043495r250,lp71a3043495r154,lp71a3043495r210,lp71a3043495r211,lp71a3043495r212,lp71a3043495r213,lp71a3043495r214,lp71a3043495r181,lp71a3043495r256,lp71a3043495r224],[2,2967758652,45571996250,96321572330,1643647078,38721131536,200,1643647078,28096362639,9250417920,316622510,669062278,26821316246,2006955136,31874845833,-25546434230,-1838115658]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r34,lp71a3043495r176,lp71a3043495r249,lp71a3043495r209,lp71a3043495r147,lp71a3043495r250,lp71a3043495r154,lp71a3043495r210,lp71a3043495r211,lp71a3043495r212,lp71a3043495r213,lp71a3043495r214,lp71a3043495r181,lp71a3043495r225,lp71a3043495r226],[6,8903275956,136715988750,288964716990,4930941234,116163394608,600,4930941234,84289087917,27751253760,949867530,2007186834,80463948738,6020865408,95624537499,-74801187032,1838115658]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r153,lp71a3043495r34,lp71a3043495r249,lp71a3043495r209,lp71a3043495r147,lp71a3043495r250,lp71a3043495r154,lp71a3043495r210,lp71a3043495r211,lp71a3043495r212,lp71a3043495r213,lp71a3043495r214,lp71a3043495r181,lp71a3043495r227,lp71a3043495r228],[2,2967758652,96321572330,45571996250,1643647078,38721131536,200,1643647078,28096362639,105571990250,316622510,669062278,26821316246,2006955136,31874845833,23708318572,1838115658]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r34,lp71a3043495r176,lp71a3043495r147,lp71a3043495r139,lp71a3043495r250,lp71a3043495r257,lp71a3043495r258,lp71a3043495r156,lp71a3043495r220,lp71a3043495r150,lp71a3043495r210,lp71a3043495r212,lp71a3043495r213,lp71a3043495r214,lp71a3043495r259],[6,8903275956,85695828479,223514940185,600,647236304,6496564679,5608105804,9680278884,116163394608,5514346974,152628705090,32500591410,2007186834,118458649938,6020865408,636742841]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r164,lp71a3043495r9,lp71a3043495r249,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r258,lp71a3043495r220,lp71a3043495r150,lp71a3043495r260,lp71a3043495r212,lp71a3043495r261,lp71a3043495r214],[10,14838793260,38033854210,142820168526,66752960106,52393287158,52393287158,1000,12967573040,19102285230,9314188314,90426821368,9190578290,173878571638,10062825439,3345311390,157179781474,10034775680]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r164,lp71a3043495r9,lp71a3043495r249,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r258,lp71a3043495r220,lp71a3043495r150,lp71a3043495r167,lp71a3043495r221,lp71a3043495r261,lp71a3043495r222],[10,14838793260,38033854210,142820168526,66752960106,52393287158,52393287158,1000,12967573040,19102285230,9314188314,90426821368,9190578290,173878571638,30133535289,3345311390,157179781474,10034775680]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r164,lp71a3043495r9,lp71a3043495r249,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r258,lp71a3043495r167,lp71a3043495r221,lp71a3043495r261,lp71a3043495r223,lp71a3043495r224,lp71a3043495r222],[10,14838793260,38033854210,142820168526,66752960106,52393287158,52393287158,1000,12967573040,19102285230,9314188314,90426821368,30133535289,3345311390,157179781474,173878571638,-9190578290,10034775680]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r164,lp71a3043495r9,lp71a3043495r249,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r258,lp71a3043495r167,lp71a3043495r221,lp71a3043495r261,lp71a3043495r225,lp71a3043495r226,lp71a3043495r222],[30,44516379780,114101562630,428460505578,200258880318,157179861474,157179861474,3000,38902719120,57306855690,27942564942,271280464104,90400605867,10035934170,471539344422,-512445136624,9190578290,30104327040]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r164,lp71a3043495r9,lp71a3043495r249,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r258,lp71a3043495r167,lp71a3043495r221,lp71a3043495r261,lp71a3043495r227,lp71a3043495r228,lp71a3043495r222],[10,14838793260,38033854210,142820168526,66752960106,52393287158,52393287158,1000,12967573040,19102285230,9314188314,90426821368,30133535289,3345311390,157179781474,164687993348,9190578290,10034775680]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r9,lp71a3043495r147,lp71a3043495r250,lp71a3043495r154,lp71a3043495r155,lp71a3043495r258,lp71a3043495r220,lp71a3043495r150,lp71a3043495r210,lp71a3043495r230,lp71a3043495r231,lp71a3043495r262,lp71a3043495r233,lp71a3043495r205,lp71a3043495r222],[1,1483879326,17867651,100,1296757304,1910228523,18485898621,1296757304,919057829,1844300882,10217341075,15892400013,5117198350,15561095648,334531139,3203418854,1003477568]⟩]
private theorem lp71a3043495k15:FQ.allOk 17 lp71a3043495c15=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c16:List FQ.C:=[⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r9,lp71a3043495r147,lp71a3043495r250,lp71a3043495r154,lp71a3043495r155,lp71a3043495r258,lp71a3043495r220,lp71a3043495r150,lp71a3043495r210,lp71a3043495r230,lp71a3043495r231,lp71a3043495r262,lp71a3043495r263,lp71a3043495r264,lp71a3043495r222],[1,1483879326,17867651,100,1296757304,1910228523,18485898621,1296757304,919057829,1844300882,10217341075,15892400013,5117198350,15561095648,2199825437,334531139,1003477568]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r9,lp71a3043495r147,lp71a3043495r250,lp71a3043495r154,lp71a3043495r155,lp71a3043495r258,lp71a3043495r220,lp71a3043495r150,lp71a3043495r210,lp71a3043495r230,lp71a3043495r231,lp71a3043495r262,lp71a3043495r265,lp71a3043495r221,lp71a3043495r222],[1,1483879326,17867651,100,1296757304,1910228523,18485898621,1296757304,919057829,1844300882,10217341075,15892400013,5117198350,15561095648,2199825437,334531139,1003477568]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r9,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r154,lp71a3043495r155,lp71a3043495r150,lp71a3043495r210,lp71a3043495r234,lp71a3043495r235,lp71a3043495r148,lp71a3043495r266,lp71a3043495r267,lp71a3043495r268,lp71a3043495r241],[6,5514346974,45640501052,600,7780543824,11461291138,80000,157179605474,224556621188,22820312526,9448540104,16000,8903275956,2007186834,78589890737,78589890737,6020865408]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r9,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r154,lp71a3043495r155,lp71a3043495r150,lp71a3043495r210,lp71a3043495r234,lp71a3043495r235,lp71a3043495r269,lp71a3043495r270,lp71a3043495r267,lp71a3043495r271,lp71a3043495r247],[6,5514346974,45640501052,600,7780543824,11461291138,80000,157179605474,224556621188,22820312526,9448540104,16000,8903275956,2007186834,78589890737,78589890737,6020865408]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r9,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r154,lp71a3043495r155,lp71a3043495r210,lp71a3043495r234,lp71a3043495r235,lp71a3043495r215,lp71a3043495r269,lp71a3043495r238,lp71a3043495r267,lp71a3043495r272,lp71a3043495r247],[6,5514346974,45640501052,600,7780543824,11461291138,80000,157179605474,22820312526,9448540104,16000,89802941760,8903275956,2007186834,78589890737,78589890737,6020865408]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r34,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r258,lp71a3043495r150,lp71a3043495r210,lp71a3043495r273,lp71a3043495r274,lp71a3043495r275,lp71a3043495r202,lp71a3043495r148,lp71a3043495r276,lp71a3043495r222],[6,5514346974,225640709052,127606792842,7606760842,600,7780543824,11461371138,52393255158,134983600556,82820328526,60000016000,90427011368,-112393271158,36165523447,8903275956,2007186834,6020865408]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r164,lp71a3043495r9,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r257,lp71a3043495r150,lp71a3043495r275,lp71a3043495r240,lp71a3043495r204,lp71a3043495r241,lp71a3043495r98,lp71a3043495r277,lp71a3043495r278],[10,9190578290,14838793260,38033854210,142820168526,52393287158,52393287158,1000,12967573040,261966275790,164687993348,-157179781474,30133535289,3345311390,10034775680,90426821368,19102285230,157179781474]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r9,lp71a3043495r147,lp71a3043495r140,lp71a3043495r250,lp71a3043495r210,lp71a3043495r275,lp71a3043495r215,lp71a3043495r240,lp71a3043495r204,lp71a3043495r241,lp71a3043495r254,lp71a3043495r255,lp71a3043495r243,lp71a3043495r245],[1,919057829,1483879326,47032458960,100,1910228523,1296757304,57231932384,15561095648,46089348256,-2199825437,334531139,1003477568,-27231935384,14264338344,26196627579,52131789659]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r164,lp71a3043495r9,lp71a3043495r249,lp71a3043495r39,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r258,lp71a3043495r150,lp71a3043495r273,lp71a3043495r275,lp71a3043495r279,lp71a3043495r148,lp71a3043495r170,lp71a3043495r280],[10,9190578290,90427141368,90426881368,14359672948,104786574316,1000,12967573040,19102285230,9314188314,90426821368,164687993348,52393287158,-157179781474,30133535289,14838793260,3345311390,10034775680]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r176,lp71a3043495r249,lp71a3043495r147,lp71a3043495r139,lp71a3043495r154,lp71a3043495r258,lp71a3043495r150,lp71a3043495r210,lp71a3043495r275,lp71a3043495r246,lp71a3043495r151,lp71a3043495r247,lp71a3043495r281,lp71a3043495r282],[8,7352462632,11871034608,149903104544,45116722228,800,10374058432,15281828184,59669788088,89835764952,30427083368,-104786510316,29346156947,2676249112,8027820544,104786574316,420330211912]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r164,lp71a3043495r9,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r257,lp71a3043495r155,lp71a3043495r150,lp71a3043495r275,lp71a3043495r246,lp71a3043495r151,lp71a3043495r247,lp71a3043495r277,lp71a3043495r278],[10,9190578290,14838793260,38033854210,142820168526,52393287158,52393287158,1000,12967573040,171539454422,90426821368,164687993348,-157179781474,30133535289,3345311390,10034775680,19102285230,157179781474]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r9,lp71a3043495r147,lp71a3043495r275,lp71a3043495r215,lp71a3043495r148,lp71a3043495r264,lp71a3043495r283,lp71a3043495r284,lp71a3043495r285,lp71a3043495r286,lp71a3043495r287,lp71a3043495r134,lp71a3043495r98,lp71a3043495r243,lp71a3043495r288],[1,919057829,92244353592,100,77805446240,170578049440,1483879326,334531139,1296757304,-12573883869,1003477568,10287171941,3276800693,166159545920,29999997000,19782655925,71321659720]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r147,lp71a3043495r289,lp71a3043495r275,lp71a3043495r215,lp71a3043495r284,lp71a3043495r148,lp71a3043495r264,lp71a3043495r283,lp71a3043495r285,lp71a3043495r286,lp71a3043495r287,lp71a3043495r134,lp71a3043495r98,lp71a3043495r243,lp71a3043495r290],[1,919057829,100,30748117864,77805446240,47585577984,-12573883869,1483879326,334531139,1296757304,1003477568,41035289805,3276800693,12418956600,29999997000,19782655925,20922693872]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r147,lp71a3043495r250,lp71a3043495r210,lp71a3043495r275,lp71a3043495r215,lp71a3043495r284,lp71a3043495r148,lp71a3043495r264,lp71a3043495r283,lp71a3043495r285,lp71a3043495r134,lp71a3043495r98,lp71a3043495r243,lp71a3043495r291,lp71a3043495r282],[4,3676231316,400,3276800693,28041484992,12827943308,85524514456,11195722165,5935517304,1338124556,1910228523,4013910272,79130623700,91958503008,85684225086,141107408388,138151644613]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r147,lp71a3043495r210,lp71a3043495r289,lp71a3043495r275,lp71a3043495r215,lp71a3043495r284,lp71a3043495r148,lp71a3043495r264,lp71a3043495r285,lp71a3043495r292,lp71a3043495r293,lp71a3043495r134,lp71a3043495r98,lp71a3043495r243,lp71a3043495r282],[3,2757173487,300,11410164263,8000,24000,44901486880,1181067513,4451637978,1003593417,3010432704,5730685569,3890271912,78589882737,78589826737,67128511599,101410149263]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r147,lp71a3043495r250,lp71a3043495r289,lp71a3043495r275,lp71a3043495r215,lp71a3043495r284,lp71a3043495r148,lp71a3043495r264,lp71a3043495r285,lp71a3043495r286,lp71a3043495r292,lp71a3043495r134,lp71a3043495r98,lp71a3043495r243,lp71a3043495r1],[1,919057829,100,1296757304,4754779448,15561095648,27070230464,-2199825437,1483879326,334531139,1003477568,9854922173,1910228523,33458035144,29999997000,22376170533,24463811768]⟩]
private theorem lp71a3043495k16:FQ.allOk 17 lp71a3043495c16=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c17:List FQ.C:=[⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r147,lp71a3043495r210,lp71a3043495r289,lp71a3043495r275,lp71a3043495r215,lp71a3043495r284,lp71a3043495r148,lp71a3043495r264,lp71a3043495r285,lp71a3043495r292,lp71a3043495r134,lp71a3043495r98,lp71a3043495r243,lp71a3043495r294,lp71a3043495r282],[3,2757173487,300,11410164263,8000,24000,44901486880,1181067513,4451637978,1003593417,3010432704,5730685569,78589882737,78589826737,67128511599,3890271912,101410149263]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r147,lp71a3043495r250,lp71a3043495r289,lp71a3043495r275,lp71a3043495r215,lp71a3043495r284,lp71a3043495r148,lp71a3043495r264,lp71a3043495r285,lp71a3043495r286,lp71a3043495r134,lp71a3043495r98,lp71a3043495r243,lp71a3043495r295,lp71a3043495r1],[1,919057829,100,1296757304,4754779448,15561095648,27070230464,-2199825437,1483879326,334531139,1003477568,9854922173,33458035144,29999997000,26196627579,1910228523,24463811768]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r147,lp71a3043495r210,lp71a3043495r289,lp71a3043495r275,lp71a3043495r215,lp71a3043495r284,lp71a3043495r148,lp71a3043495r264,lp71a3043495r285,lp71a3043495r293,lp71a3043495r134,lp71a3043495r98,lp71a3043495r243,lp71a3043495r295,lp71a3043495r282],[3,2757173487,300,11410164263,8000,24000,44901486880,1181067513,4451637978,1003593417,3010432704,3890271912,78589882737,78589826737,78589882737,5730685569,101410149263]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r164,lp71a3043495r9,lp71a3043495r147,lp71a3043495r250,lp71a3043495r210,lp71a3043495r289,lp71a3043495r275,lp71a3043495r215,lp71a3043495r284,lp71a3043495r148,lp71a3043495r264,lp71a3043495r283,lp71a3043495r285,lp71a3043495r296,lp71a3043495r243],[4,3676231316,34207923488,89002739233,400,3276800693,119999988000,47035802796,153935351696,179596120048,-24081129932,5935517304,1338124556,1910228523,4013910272,79130623700,85684225086]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r34,lp71a3043495r147,lp71a3043495r250,lp71a3043495r257,lp71a3043495r210,lp71a3043495r275,lp71a3043495r297,lp71a3043495r215,lp71a3043495r284,lp71a3043495r148,lp71a3043495r264,lp71a3043495r283,lp71a3043495r285,lp71a3043495r298,lp71a3043495r299],[48,44114775792,1711120808,4800,39321608316,1028210701032,1441710976808,153935319696,552606578452,3236720487280,-556409557085,71226207648,16057494672,22922742276,48166923264,1069743991604,1502174062852]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r164,lp71a3043495r9,lp71a3043495r147,lp71a3043495r250,lp71a3043495r155,lp71a3043495r275,lp71a3043495r215,lp71a3043495r284,lp71a3043495r148,lp71a3043495r264,lp71a3043495r283,lp71a3043495r285,lp71a3043495r300,lp71a3043495r278,lp71a3043495r301],[8,7352462632,56082969984,220220319242,800,6553601386,239999976000,-53474737084,12787781512,42174100255,11871034608,2676249112,3820457046,8027820544,68631525828,79130623700,361345440476]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r34,lp71a3043495r176,lp71a3043495r147,lp71a3043495r154,lp71a3043495r275,lp71a3043495r215,lp71a3043495r284,lp71a3043495r148,lp71a3043495r264,lp71a3043495r181,lp71a3043495r302,lp71a3043495r303,lp71a3043495r304,lp71a3043495r285,lp71a3043495r305],[10,9190578290,2348382185796,2399093778076,1000,130983137895,1309831618950,2769334807500,-519995739870,14838793260,3345311390,111880852665,536610609650,249288377720,52393263158,10034775680,91818953276]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r147,lp71a3043495r154,lp71a3043495r289,lp71a3043495r275,lp71a3043495r215,lp71a3043495r284,lp71a3043495r148,lp71a3043495r264,lp71a3043495r181,lp71a3043495r302,lp71a3043495r304,lp71a3043495r285,lp71a3043495r134,lp71a3043495r98,lp71a3043495r1],[10,9190578290,1000,130983137895,23689193436,197628493154,450171782164,-60900973490,14838793260,3345311390,111880852665,61723047646,6483786520,10034775680,194013593036,299999970000,43386584148]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r147,lp71a3043495r154,lp71a3043495r210,lp71a3043495r275,lp71a3043495r215,lp71a3043495r284,lp71a3043495r148,lp71a3043495r264,lp71a3043495r181,lp71a3043495r302,lp71a3043495r285,lp71a3043495r134,lp71a3043495r98,lp71a3043495r306,lp71a3043495r282],[2,1838115658,200,26196627579,7606762842,8000,29934329920,787378342,2967758652,669062278,22376170533,8000,2006955136,52393263158,52393231158,2593514608,67606768842]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r176,lp71a3043495r147,lp71a3043495r140,lp71a3043495r210,lp71a3043495r275,lp71a3043495r307,lp71a3043495r215,lp71a3043495r284,lp71a3043495r148,lp71a3043495r264,lp71a3043495r304,lp71a3043495r285,lp71a3043495r254,lp71a3043495r255,lp71a3043495r243],[3,2757173487,32417334548,300,5730685569,11410156263,25673672581,52131789659,96248816042,-18270292047,4451637978,1003593417,1945135956,3010432704,-162354658447,6222313021,78589882737]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r153,lp71a3043495r249,lp71a3043495r147,lp71a3043495r154,lp71a3043495r289,lp71a3043495r275,lp71a3043495r215,lp71a3043495r284,lp71a3043495r148,lp71a3043495r264,lp71a3043495r181,lp71a3043495r308,lp71a3043495r285,lp71a3043495r98,lp71a3043495r1],[6,5514346974,41756055175,784444497,600,78589882737,91034508779,233416362720,192497632084,-36540584094,8903275956,2007186834,67128511599,3890271912,6020865408,257805420240,100884052161]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r164,lp71a3043495r34,lp71a3043495r147,lp71a3043495r154,lp71a3043495r210,lp71a3043495r289,lp71a3043495r275,lp71a3043495r215,lp71a3043495r284,lp71a3043495r148,lp71a3043495r264,lp71a3043495r181,lp71a3043495r309,lp71a3043495r310,lp71a3043495r285],[2,1838115658,12968638408,130023344364,200,26196627579,190023338364,65186512532,182069001558,133326266908,-25147767738,2967758652,669062278,22376170533,26458109078,2593514608,2006955136]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r164,lp71a3043495r249,lp71a3043495r147,lp71a3043495r250,lp71a3043495r258,lp71a3043495r210,lp71a3043495r289,lp71a3043495r275,lp71a3043495r307,lp71a3043495r215,lp71a3043495r265,lp71a3043495r311,lp71a3043495r283,lp71a3043495r222],[84,77200857636,124645863384,371766453541,168453916185,8400,68812814553,599789575602,1419185715894,1202080984603,3107386271490,125256114126,2663689789208,505703728572,28100615676,40114798983,84292115712]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r34,lp71a3043495r176,lp71a3043495r147,lp71a3043495r154,lp71a3043495r210,lp71a3043495r275,lp71a3043495r307,lp71a3043495r215,lp71a3043495r265,lp71a3043495r311,lp71a3043495r181,lp71a3043495r303,lp71a3043495r304,lp71a3043495r222],[6,5514346974,8903275956,299820064810,52390043054,600,78589882737,47709564610,51347345162,91818953276,192497632084,36540584094,2007186834,67128511599,12444626042,3890271912,6020865408]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r153,lp71a3043495r147,lp71a3043495r154,lp71a3043495r210,lp71a3043495r289,lp71a3043495r275,lp71a3043495r307,lp71a3043495r297,lp71a3043495r215,lp71a3043495r265,lp71a3043495r311,lp71a3043495r181,lp71a3043495r308,lp71a3043495r222],[6,5514346974,8903275956,142640107336,600,78589882737,100099607664,14534935982,4702088826,39426453144,37857564150,192497632084,36540584094,2007186834,67128511599,3890271912,6020865408]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r164,lp71a3043495r34,lp71a3043495r147,lp71a3043495r154,lp71a3043495r210,lp71a3043495r289,lp71a3043495r275,lp71a3043495r215,lp71a3043495r265,lp71a3043495r311,lp71a3043495r181,lp71a3043495r309,lp71a3043495r310,lp71a3043495r222],[2,1838115658,2967758652,12968638408,130023344364,200,26196627579,190023338364,65186512532,182069001558,133326266908,25147767738,669062278,22376170533,26458109078,2593514608,2006955136]⟩]
private theorem lp71a3043495k17:FQ.allOk 17 lp71a3043495c17=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c18:List FQ.C:=[⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r164,lp71a3043495r249,lp71a3043495r147,lp71a3043495r250,lp71a3043495r258,lp71a3043495r210,lp71a3043495r289,lp71a3043495r275,lp71a3043495r307,lp71a3043495r215,lp71a3043495r221,lp71a3043495r312,lp71a3043495r283,lp71a3043495r222],[84,77200857636,124645863384,371766453541,168453916185,8400,68812814553,599789575602,1419185715894,1202080984603,3107386271490,125256114126,2663689789208,28100615676,505703728572,40114798983,84292115712]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r34,lp71a3043495r176,lp71a3043495r147,lp71a3043495r154,lp71a3043495r210,lp71a3043495r275,lp71a3043495r307,lp71a3043495r215,lp71a3043495r221,lp71a3043495r312,lp71a3043495r181,lp71a3043495r302,lp71a3043495r304,lp71a3043495r222],[6,5514346974,8903275956,262486186684,64834669096,600,78589882737,10375686484,51347345162,91818953276,192497632084,2007186834,36540584094,67128511599,12444626042,3890271912,6020865408]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r153,lp71a3043495r147,lp71a3043495r154,lp71a3043495r210,lp71a3043495r289,lp71a3043495r275,lp71a3043495r307,lp71a3043495r297,lp71a3043495r215,lp71a3043495r221,lp71a3043495r312,lp71a3043495r181,lp71a3043495r308,lp71a3043495r222],[6,5514346974,8903275956,142640107336,600,78589882737,100099607664,14534935982,4702088826,39426453144,37857564150,192497632084,2007186834,36540584094,67128511599,3890271912,6020865408]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r208,lp71a3043495r164,lp71a3043495r34,lp71a3043495r147,lp71a3043495r154,lp71a3043495r210,lp71a3043495r289,lp71a3043495r275,lp71a3043495r215,lp71a3043495r221,lp71a3043495r312,lp71a3043495r181,lp71a3043495r309,lp71a3043495r310,lp71a3043495r222],[2,1838115658,2967758652,12968638408,130023344364,200,26196627579,190023338364,65186512532,182069001558,133326266908,669062278,25147767738,22376170533,26458109078,2593514608,2006955136]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r164,lp71a3043495r9,lp71a3043495r249,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r258,lp71a3043495r275,lp71a3043495r256,lp71a3043495r224,lp71a3043495r170,lp71a3043495r280,lp71a3043495r313],[10,14838793260,38033854210,142820168526,66752960106,52393287158,52393287158,1000,12967573040,19102285230,9314188314,90426821368,-157179781474,-173878571638,-9190578290,3345311390,10034775680,30133535289]⟩,⟨[lp71a3043495r207,lp71a3043495r164,lp71a3043495r9,lp71a3043495r249,lp71a3043495r39,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r258,lp71a3043495r273,lp71a3043495r275,lp71a3043495r256,lp71a3043495r224,lp71a3043495r170,lp71a3043495r280,lp71a3043495r314,lp71a3043495r148],[10,90427141368,90426881368,14359672948,104786574316,1000,12967573040,19102285230,9314188314,90426821368,52393287158,-157179781474,-173878571638,-9190578290,3345311390,10034775680,30133535289,14838793260]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r249,lp71a3043495r147,lp71a3043495r250,lp71a3043495r258,lp71a3043495r210,lp71a3043495r289,lp71a3043495r275,lp71a3043495r307,lp71a3043495r256,lp71a3043495r224,lp71a3043495r170,lp71a3043495r280,lp71a3043495r315,lp71a3043495r283,lp71a3043495r316],[112,166194484512,437043195032,11200,91750419404,799719434136,2104685594644,1691290468409,4196291188683,113898658805,3200807606402,-102934476848,37467487568,112389487616,674271638096,53486398644,371766453541]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r164,lp71a3043495r9,lp71a3043495r147,lp71a3043495r250,lp71a3043495r210,lp71a3043495r289,lp71a3043495r275,lp71a3043495r256,lp71a3043495r224,lp71a3043495r170,lp71a3043495r280,lp71a3043495r315,lp71a3043495r283,lp71a3043495r317,lp71a3043495r243],[4,5935517304,34207923488,89002739233,400,3276800693,119999988000,47035802796,153935351696,175919888732,-3676231316,1338124556,4013910272,24081129932,1910228523,79130623700,85684225086]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r164,lp71a3043495r147,lp71a3043495r250,lp71a3043495r257,lp71a3043495r155,lp71a3043495r210,lp71a3043495r289,lp71a3043495r275,lp71a3043495r256,lp71a3043495r224,lp71a3043495r170,lp71a3043495r280,lp71a3043495r315,lp71a3043495r283,lp71a3043495r278],[12,17806551912,53109493363,1200,9830402079,108740393109,148312282149,211687681851,180672720238,461806055088,369498418796,-11028693948,4014373668,12041730816,72243389796,5730685569,118695935550]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r34,lp71a3043495r176,lp71a3043495r147,lp71a3043495r154,lp71a3043495r275,lp71a3043495r256,lp71a3043495r224,lp71a3043495r170,lp71a3043495r280,lp71a3043495r315,lp71a3043495r181,lp71a3043495r302,lp71a3043495r303,lp71a3043495r304,lp71a3043495r318],[10,14838793260,2348382185796,2399093778076,1000,130983137895,1309831618950,2760144229210,-9190578290,3345311390,10034775680,519995739870,111880852665,536610609650,249288377720,52393263158,91818953276]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r9,lp71a3043495r249,lp71a3043495r147,lp71a3043495r154,lp71a3043495r210,lp71a3043495r275,lp71a3043495r256,lp71a3043495r224,lp71a3043495r170,lp71a3043495r280,lp71a3043495r315,lp71a3043495r181,lp71a3043495r302,lp71a3043495r304,lp71a3043495r319],[6,8903275956,196608579696,91818953276,600,78589882737,179999982000,51347345162,186983285110,-5514346974,2007186834,6020865408,36540584094,67128511599,104263579318,3890271912,261443248792]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r249,lp71a3043495r147,lp71a3043495r154,lp71a3043495r289,lp71a3043495r275,lp71a3043495r256,lp71a3043495r224,lp71a3043495r170,lp71a3043495r280,lp71a3043495r315,lp71a3043495r181,lp71a3043495r320,lp71a3043495r321,lp71a3043495r98,lp71a3043495r322],[8,11871034608,104786510316,800,104786510316,80000008000,135213513684,62811788416,-7352462632,2676249112,8027820544,30653849053,89504682132,10374058432,110427091368,239999976000,135213449684]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r249,lp71a3043495r147,lp71a3043495r154,lp71a3043495r275,lp71a3043495r256,lp71a3043495r224,lp71a3043495r170,lp71a3043495r280,lp71a3043495r315,lp71a3043495r181,lp71a3043495r303,lp71a3043495r304,lp71a3043495r321,lp71a3043495r98,lp71a3043495r323],[8,11871034608,58452417388,800,104786510316,4490273236,121365339520,-7352462632,2676249112,8027820544,741138557,89504682132,11072398464,5187029216,52571880296,228927577536,191918560940]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r153,lp71a3043495r147,lp71a3043495r140,lp71a3043495r210,lp71a3043495r275,lp71a3043495r307,lp71a3043495r256,lp71a3043495r224,lp71a3043495r170,lp71a3043495r280,lp71a3043495r315,lp71a3043495r304,lp71a3043495r254,lp71a3043495r255,lp71a3043495r243],[3,4451637978,32417334548,300,5730685569,43827490811,25673672581,52131789659,93491642555,-2757173487,1003593417,3010432704,18270292047,1945135956,-162354658447,6222313021,78589882737]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r153,lp71a3043495r249,lp71a3043495r147,lp71a3043495r154,lp71a3043495r289,lp71a3043495r275,lp71a3043495r256,lp71a3043495r224,lp71a3043495r170,lp71a3043495r280,lp71a3043495r315,lp71a3043495r181,lp71a3043495r324,lp71a3043495r308,lp71a3043495r98],[12,17806551912,386164266833,1568888994,1200,157179765474,182069017558,466832725440,373966570220,-11028693948,4014373668,12041730816,73081168188,134257023198,100884052161,7780543824,616494892641]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r164,lp71a3043495r34,lp71a3043495r147,lp71a3043495r154,lp71a3043495r210,lp71a3043495r289,lp71a3043495r275,lp71a3043495r256,lp71a3043495r224,lp71a3043495r170,lp71a3043495r280,lp71a3043495r315,lp71a3043495r181,lp71a3043495r309,lp71a3043495r310],[2,2967758652,12968638408,130023344364,200,26196627579,190023338364,65186512532,182069001558,131488151250,-1838115658,669062278,2006955136,25147767738,22376170533,26458109078,2593514608]⟩]
private theorem lp71a3043495k18:FQ.allOk 17 lp71a3043495c18=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c19:List FQ.C:=[⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r164,lp71a3043495r9,lp71a3043495r249,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r258,lp71a3043495r275,lp71a3043495r225,lp71a3043495r226,lp71a3043495r170,lp71a3043495r280,lp71a3043495r325],[30,44516379780,114101562630,428460505578,200258880318,157179861474,157179861474,3000,38902719120,57306855690,27942564942,271280464104,-471539344422,-512445136624,9190578290,10035934170,30104327040,90400605867]⟩,⟨[lp71a3043495r207,lp71a3043495r164,lp71a3043495r9,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r258,lp71a3043495r289,lp71a3043495r275,lp71a3043495r307,lp71a3043495r225,lp71a3043495r226,lp71a3043495r170,lp71a3043495r280,lp71a3043495r326,lp71a3043495r148],[21,120854296736,405640355052,2100,27231903384,40114798983,122949440685,224359539948,40983202895,-101409931263,101410099263,-65309187552,6433404803,7025153919,21073028928,8267472591,31161465846]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r34,lp71a3043495r176,lp71a3043495r249,lp71a3043495r147,lp71a3043495r140,lp71a3043495r250,lp71a3043495r258,lp71a3043495r210,lp71a3043495r289,lp71a3043495r275,lp71a3043495r225,lp71a3043495r226,lp71a3043495r170,lp71a3043495r280,lp71a3043495r327],[6,8903275956,89985482679,134859563512,18416083755,600,11461371138,7780543824,52393255158,82732646009,52131789659,93366573888,64332699584,1838115658,2007186834,6020865408,13198952622]⟩,⟨[lp71a3043495r207,lp71a3043495r208,lp71a3043495r164,lp71a3043495r9,lp71a3043495r34,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r250,lp71a3043495r154,lp71a3043495r258,lp71a3043495r275,lp71a3043495r307,lp71a3043495r227,lp71a3043495r228,lp71a3043495r170,lp71a3043495r280],[4,5935517304,16000920026,55413236346,72229053498,400,4399650874,2522938869,787378342,5117975223,31516853290,-30729474948,40178047052,1590322056,3676231316,1338124556,4013910272]⟩]
private theorem lp71a3043495k19:FQ.allOk 17 lp71a3043495c19=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c20:List FQ.C:=[⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r164,lp71a3043495r9,lp71a3043495r249,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r258,lp71a3043495r150,lp71a3043495r234,lp71a3043495r235,lp71a3043495r148,lp71a3043495r266,lp71a3043495r328,lp71a3043495r329,lp71a3043495r241],[20,18381156580,76067708420,285640337052,133505920212,2000,25935146080,38204570460,18628376628,180853642736,329375986696,31495133680,104786574316,29677586520,6690622780,78589890737,78589890737,20069551360]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r164,lp71a3043495r9,lp71a3043495r249,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r258,lp71a3043495r150,lp71a3043495r234,lp71a3043495r235,lp71a3043495r269,lp71a3043495r270,lp71a3043495r328,lp71a3043495r330,lp71a3043495r247],[20,18381156580,76067708420,285640337052,133505920212,2000,25935146080,38204570460,18628376628,180853642736,329375986696,31495133680,104786574316,29677586520,6690622780,78589890737,78589890737,20069551360]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r164,lp71a3043495r9,lp71a3043495r249,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r258,lp71a3043495r150,lp71a3043495r234,lp71a3043495r235,lp71a3043495r269,lp71a3043495r238,lp71a3043495r328,lp71a3043495r331,lp71a3043495r247],[20,18381156580,76067708420,285640337052,133505920212,2000,25935146080,38204570460,18628376628,180853642736,329375986696,31495133680,104786574316,29677586520,6690622780,78589890737,78589890737,20069551360]⟩,⟨[lp71a3043495r207,lp71a3043495r137,lp71a3043495r164,lp71a3043495r9,lp71a3043495r101,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r258,lp71a3043495r142,lp71a3043495r234,lp71a3043495r235,lp71a3043495r236,lp71a3043495r332,lp71a3043495r215,lp71a3043495r238,lp71a3043495r328,lp71a3043495r239],[6,5514346974,22820312526,119216639175,24203043561,600,7780543824,11461371138,35613103824,25170227001,9448540104,11871050608,48451337872,8903275956,18576734112,2007186834,8903275956,6020865408]⟩,⟨[lp71a3043495r207,lp71a3043495r9,lp71a3043495r39,lp71a3043495r219,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r154,lp71a3043495r155,lp71a3043495r220,lp71a3043495r210,lp71a3043495r234,lp71a3043495r333,lp71a3043495r223,lp71a3043495r334,lp71a3043495r335,lp71a3043495r267,lp71a3043495r272,lp71a3043495r336],[6,45640501052,16000,16000,600,7780543824,11461291138,80000,157179605474,5514346974,22820312526,9448572104,8903275956,23577674310,6020865408,2007186834,72568330235,51623323463,6021560502]⟩,⟨[lp71a3043495r207,lp71a3043495r9,lp71a3043495r147,lp71a3043495r139,lp71a3043495r154,lp71a3043495r155,lp71a3043495r142,lp71a3043495r220,lp71a3043495r210,lp71a3043495r234,lp71a3043495r235,lp71a3043495r236,lp71a3043495r223,lp71a3043495r334,lp71a3043495r335,lp71a3043495r337,lp71a3043495r338,lp71a3043495r336],[3,61969738428,300,3890271912,5730685569,290826933,33418842333,2757173487,11410156263,4724270052,8000,39149487902,11788837155,3010432704,1003593417,4451637978,6020865408,3010780251]⟩]
private theorem lp71a3043495k20:FQ.allOk 18 lp71a3043495c20=true:=by decide +kernel
@[reducible] private noncomputable def lp71a3043495c21:List FQ.C:=[⟨[lp71a3043495r207,lp71a3043495r164,lp71a3043495r9,lp71a3043495r249,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r258,lp71a3043495r220,lp71a3043495r210,lp71a3043495r234,lp71a3043495r235,lp71a3043495r148,lp71a3043495r332,lp71a3043495r223,lp71a3043495r339,lp71a3043495r340,lp71a3043495r328,lp71a3043495r341],[20,69858249544,291849795928,139715379088,2000,25935146080,38204570460,174644183860,18381156580,6209458876,31495133680,104786574316,11298666843,18378919677,347757143276,20069551360,6690622780,58518022397,20071868340]⟩,⟨[lp71a3043495r207,lp71a3043495r164,lp71a3043495r9,lp71a3043495r249,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r258,lp71a3043495r142,lp71a3043495r220,lp71a3043495r234,lp71a3043495r235,lp71a3043495r332,lp71a3043495r223,lp71a3043495r339,lp71a3043495r340,lp71a3043495r328,lp71a3043495r342],[1,3803385421,13112256653,2581135312,100,1296757304,1910228523,9784407359,11382202536,917213665,919057829,1574756684,4654448616,1483879326,17892950233,1003477568,334531139,3490834462,1003593417]⟩,⟨[lp71a3043495r207,lp71a3043495r9,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r141,lp71a3043495r155,lp71a3043495r258,lp71a3043495r220,lp71a3043495r210,lp71a3043495r234,lp71a3043495r235,lp71a3043495r332,lp71a3043495r223,lp71a3043495r343,lp71a3043495r335,lp71a3043495r342,lp71a3043495r344,lp71a3043495r328],[6,85440064940,600,7780543824,11461371138,39799403888,17881131866,59699345832,5514346974,22820312526,9448540104,19899797944,8903275956,83277020142,6020865408,2007186834,28840435877,16798705061,14924836458]⟩,⟨[lp71a3043495r207,lp71a3043495r164,lp71a3043495r9,lp71a3043495r249,lp71a3043495r147,lp71a3043495r139,lp71a3043495r140,lp71a3043495r258,lp71a3043495r142,lp71a3043495r220,lp71a3043495r234,lp71a3043495r235,lp71a3043495r236,lp71a3043495r332,lp71a3043495r223,lp71a3043495r343,lp71a3043495r335,lp71a3043495r342,lp71a3043495r328],[24,91281250104,356087722377,48411647874,2400,31122175296,45845484552,190385735454,28780927767,22057387896,37794160416,79599191776,105608712721,35613103824,333108080568,24083461632,8028747336,48166923264,59699345832]⟩]
private theorem lp71a3043495k21:FQ.allOk 19 lp71a3043495c21=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x70:MixRules62 .psi 256 ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have fee73:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp71a3043495k9 0 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 un ur ue ezr kz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp71a3043495k9 1 ζ h.q.hc h.q.hi h.pay.pos h.pay.pole.1 un ur ue ezr kz z0x0 z0x1 z0x3 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp71a3043495k6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp71a3043495k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (130) with d3x0|d3x0
      ·rcases step53 k (63) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz av ezr erz z0x0 z0x1 d1x1 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 1 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.cz h.pay.floor un av ezr erz z0x0 z0x1 d1x1 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.pay.floor av ez ezr erz z0x0 z0x1 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.pay.floor ezr erz z0x0 z0x1 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp71a3043495k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz av ez ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 av ez ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.limit ut ez ezr z0x0 z0x1 d0x0 d1x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr hz.hw z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 5 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k10 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp71a3043495k6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp71a3043495k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k12 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.cz h.pay.floor ez ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp71a3043495k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz av ez ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp71a3043495k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp71a3043495k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp71a3043495k6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp71a3043495k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp71a3043495k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz av ez ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez ezr z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k13 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k14 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz ut ezr erz hz.hw z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k14 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k14 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp71a3043495k9 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos ut uv uk ez kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp71a3043495k9 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.pay.pos ut uv uk ez kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp71a3043495k9 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos ut uv uk ez kwz z0x1 d0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·have fee73:=LocalBands73.low mix z0x0
   rcases hf with d0x0|d0x0
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases step53 p (10189) with d3x0|d3x0
      ·rcases step53 w (-2566) with d4x0|d4x0
       ·exact False.elim (FQ.f7 lp71a3043495k5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.pay.floor ie d3x0 d4x0)
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k15 0 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.q.hK h.cz h.pay.floor ut cm ie z0x1 d0x0 d1x1 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k15 1 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.q.hK h.cz h.pay.floor ut cm hg ie z0x1 d0x0 d1x1 d2x0 d5x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases step53 w (-2566) with d5x0|d5x0
        ·rcases step53 p (10193) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k15 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.q.hK h.cz h.pay.floor ut ie z0x1 d1x1 d2x0 d4x0 d6x0 d7x0
          ·exact False.elim (FQ.f8 lp71a3043495k6 3 h.q.hv.1 h.q.hv.2 ut lf d2x0 d5x0 d6x0 d7x0)
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k14 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hK h.cz ut ie lf z0x1 d0x0 d1x1 d2x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k14 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz ut hg ie lf z0x1 d0x0 d1x1 d2x0 d5x0 d7x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k15 3 ζ h.q.hc h.q.hL h.q.ha h.q.hK h.cz h.pay.floor ut ie z0x1 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k15 4 ζ h.q.hc h.q.hL h.q.ha h.q.hK h.cz h.pay.floor ut hg ie z0x1 d0x0 d1x1 d2x0 d3x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k15 5 ζ h.q.hc h.q.hL h.q.hv.2 h.cz h.pay.floor uk hg ie lf z0x1 d0x0 d1x1 d2x0 d6x0 d6x1 d6x5
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k15 6 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.floor ut ie lf z0x1 d0x0 d1x1 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k15 7 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.cz h.pay.floor ut ie lf z0x1 d0x0 d1x1 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k15 8 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.q.hK h.cz h.pay.floor ut ie lf z0x1 d0x0 d1x1 d2x0 d4x0 d4x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k15 9 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.cz h.pay.pos h.pay.floor um av uk cm hg ie z0x1 d0x0 d1x1 d2x2
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k15 10 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k14 5 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp71a3043495k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k14 6 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k14 7 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k14 8 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k15 11 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp71a3043495k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k15 12 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k15 13 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k15 14 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp71a3043495k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k14 9 ζ h.q.hi h.b0 h.cz h.pay.pos ut uv cm hg ie ef gr her z0x0 z0x2 d0x1 d1x2
    ·exact False.elim (FQ.f3 lp71a3043495k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp71a3043495k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k15 15 ζ h.q.hL h.q.hi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x2 d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k16 0 ζ h.q.hL h.q.hi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x2 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k16 1 ζ h.q.hL h.q.hi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x1 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp71a3043495k20 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av hg hk hs hL wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k16 2 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs hL wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp71a3043495k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp71a3043495k20 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av hg hk hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k16 3 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs wax1 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp71a3043495k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp71a3043495k20 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av hg hk hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k16 4 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 ut uv ie hk hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp71a3043495k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp71a3043495k20 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.cz h.pay.pos h.pay.pole.1 av ur hk hs rv lmu g0x0 wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k14 10 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 ur ie hk hs rv g0x0 wax0 wax2 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp71a3043495k21 0 ζ h.q.he.1 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 av cm ie hk hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp71a3043495k21 1 ζ h.q.he.1 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av ur cm hk hs lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp71a3043495k21 2 ζ h.q.hi h.cz h.pay.pos h.pay.pole.1 un uv av cm ie hk hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp71a3043495k20 4 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm ie hk lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp71a3043495k21 3 ζ h.q.he.1 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 av ur cm hk hs rv lmu g0x0 y2 y d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp71a3043495k20 5 ζ h.q.hi h.cz h.pay.pos ut uv ur cm ie hk hs rv g0x0 y2 y d1x0 d1x1 d2x0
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
  ·have both73:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 lp71a3043495k6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp71a3043495k6 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k16 5 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp71a3043495k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact False.elim (FQ.f9 lp71a3043495k7 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k14 11 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k14 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k16 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d0x1 d2x0 d3x1 d3x2
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lp71a3043495k4 0 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k16 7 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 d0x1 d2x0 d2x1 d2x5 d3x0
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k16 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax3 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
     ·rcases step53 k (165) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp71a3043495k6 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp71a3043495k7 2 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d1x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k16 9 ζ h.q.hc h.q.hL h.q.hv.2 h.q.ha h.cz h.pay.pos ut av hg ie high.eq wax0 wax2 d0x2 d2x0 d3x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp71a3043495k14 13 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k16 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax2 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp71a3043495k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
       ·rcases splitGap53 h.modT (by decide) (87) with d4x0|d4x0
        ·rcases step53 r (170) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lp71a3043495k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 a (0) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k16 11 ζ h.q.hc h.q.hi h.cz high.eq g0x0 wax1 wax2 d1x1 d2x0 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k16 12 ζ h.q.hc h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
           ·exact False.elim (FQ.f6 lp71a3043495k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
          ·exact False.elim (FQ.f1 lp71a3043495k0 0 d0x0 d6x4)
        ·rcases step53 p (283) with d5x0|d5x0
         ·rcases step53 r (170) with d6x0|d6x0
          ·exact False.elim (FQ.f6 lp71a3043495k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d6x0)
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
            ·rcases step53 T (355) with d9x0|d9x0
             ·rcases splitGap53 h.modT (by decide) (88) with d10x0|d10x0
              ·exact False.elim (FQ.f11 lp71a3043495k8 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d1x1 d3x0 d5x0 d6x0 d10x0)
              ·exact False.elim (FQ.f2 lp71a3043495k1 3 un d9x0 d10x0)
             ·rcases step53 k (212) with d10x0|d10x0
              ·exact False.elim (FQ.f8 lp71a3043495k6 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d10x0)
              ·rcases step53 i (0) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lp71a3043495k6 8 h.pay.floor high.eq high.w5 g0x0 wax0 d3x0 d5x0 d10x0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k16 13 ζ h.q.hc h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d6x0 d7x0 d8x0 d10x0 d11x0
            ·exact False.elim (FQ.f6 lp71a3043495k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d8x2)
           ·exact False.elim (FQ.f2 lp71a3043495k1 4 un d4x0 d7x4)
         ·rcases step53 r (170) with d6x0|d6x0
          ·exact False.elim (FQ.f6 lp71a3043495k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d6x0)
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
            ·rcases step53 T (352) with d9x0|d9x0
             ·rcases step53 p (286) with d10x0|d10x0
              ·rcases step53 i (0) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lp71a3043495k6 9 h.pay.floor high.eq high.w5 g0x0 wax0 d3x0 d6x0 d10x0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k16 14 ζ h.q.hc h.cz ie lm high.eq g0x0 wax0 wax1 wax2 d2x2 d4x0 d5x0 d6x0 d7x0 d8x0 d11x0
              ·rcases step53 i (0) with d11x0|d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k16 15 ζ h.q.hc h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d2x2 d3x0 d4x0 d6x0 d7x0 d8x0 d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 0 ζ h.q.hc h.cz ie lm high.eq g0x0 wax0 wax1 wax2 d2x2 d4x0 d6x0 d7x0 d8x0 d10x0 d11x0
             ·rcases step53 i (0) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 1 ζ h.q.hc h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0 d7x0 d8x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 2 ζ h.q.hc h.cz ie lm high.eq g0x0 wax0 wax1 wax2 d2x2 d5x0 d6x0 d7x0 d8x0 d9x0 d10x0
            ·exact False.elim (FQ.f6 lp71a3043495k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d8x2)
           ·exact False.elim (FQ.f2 lp71a3043495k1 4 un d4x0 d7x4)
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 3 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0
        ·rcases step53 k (213) with d5x0|d5x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
          ·exact False.elim (FQ.f9 lp71a3043495k7 3 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d3x0 d5x0 d6x0)
          ·rcases step53 r (172) with d7x0|d7x0
           ·exact False.elim (FQ.f7 lp71a3043495k5 1 h.q.hv.1 ya hg ie lm d3x0 d6x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 4 ζ h.q.hc h.q.hv.1 h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 5 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d4x2 d5x0
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp71a3043495k4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
      ·rcases step53 r (170) with d3x0|d3x0
       ·exact False.elim (FQ.f5 lp71a3043495k3 0 h.q.ha hg high.eq d0x1 d2x0 d3x0)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 p (798) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 6 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d5x0
         ·rcases step53 i (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 7 ζ h.q.hc h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d3x0 d4x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 8 ζ h.q.hc h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 9 ζ h.q.hc h.q.hv.2 h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d4x0 d4x1 d4x5
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 10 ζ h.q.hc h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d2x0 d3x0
       ·exact False.elim (FQ.f3 lp71a3043495k2 4 h.q.he.2 d0x1 d2x0 d3x0)
      ·exact False.elim (FQ.f6 lp71a3043495k4 4 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 11 ζ h.q.hc h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 11 ζ h.q.hc h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp71a3043495k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.ha h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz ut ie high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 14 ζ h.q.hc h.q.hL h.q.he.2 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k17 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp71a3043495k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.ha h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz ut ie high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 2 ζ h.q.hc h.q.hL h.q.he.2 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 5 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp71a3043495k0 0 d1x0 d2x0)
     ·rcases splitGap53 h.q.hp (by decide) (170) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 6 ζ h.q.hL h.q.ha h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x1 d3x0
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 7 ζ h.q.hL h.q.he.1 h.q.hi h.cz h.pay.floor ie lm high.eq g0x0 g0x1 y y2 d0x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 8 ζ h.q.hL h.q.he.1 h.cz h.pay.floor um uv ie lm high.eq g0x0 g0x1 y y2 d0x0 d2x1 d4x2
    ·rcases step53 p (373) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 9 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.cz ut high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x2 d1x3 d2x0
     ·rcases step53 e (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 10 ζ h.q.hL h.q.hi h.q.ha h.cz ut ie high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 k (362) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 11 ζ h.q.hL h.q.ha h.cz ut lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 12 ζ h.q.hL h.q.ha h.cz ut high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x2 d1x3 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 13 ζ h.q.hL h.q.he.2 h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x3 d4x0 d4x1 d4x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 14 ζ h.q.hL h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3 d2x0
     ·exact False.elim (FQ.f6 lp71a3043495k4 4 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 15 ζ h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k18 15 ζ h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k19 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k19 1 ζ h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k19 2 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp71a3043495k19 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.cz h.pay.pos h.pay.pole.1 h.pay.floor ut av high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x70

section ProofsLocalPay71PriceProofG25663x262
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp5d532072aer0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp5d532072aer1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp5d532072aer2:FQ.R:=.le (.mul (2) (.k 1024)) (.v 0)
private noncomputable def lp5d532072aer3:FQ.R:=.eq (.v 0) (.k 1024)
private noncomputable def lp5d532072aer4:FQ.R:=.le (.k 1024) (.v 0)
private noncomputable def lp5d532072aer5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp5d532072aer6:FQ.R:=.le (.v 1) (.k 1024)
private noncomputable def lp5d532072aer7:FQ.R:=.le (.v 1) (.mul (2) (.k 1024))
private noncomputable def lp5d532072aer8:FQ.R:=.le (.v 1) (.mul (3) (.k 1024))
private noncomputable def lp5d532072aer9:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def lp5d532072aer10:FQ.R:=.le (.v 1) (.k 7)
private noncomputable def lp5d532072aer11:FQ.R:=.le (.mul (4) (.add (.k 1) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp5d532072aer12:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp5d532072aer13:FQ.R:=.le (.add (.k 7) (.k 1)) (.v 1)
private noncomputable def lp5d532072aer14:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 1))
private noncomputable def lp5d532072aer15:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp5d532072aer16:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp5d532072aer17:FQ.R:=.le (.mul (2) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp5d532072aer18:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 1024)
private noncomputable def lp5d532072aer19:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 1024))
private noncomputable def lp5d532072aer20:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp5d532072aer21:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp5d532072aer22:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 3)) (.add (.v 1) (.v 2))
private noncomputable def lp5d532072aer23:FQ.R:=.le (.k 3) (.v 3)
private noncomputable def lp5d532072aer24:FQ.R:=.le (.v 2) (.k 1025)
private noncomputable def lp5d532072aer25:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mul (2) (.k 1024))
private noncomputable def lp5d532072aer26:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 4)) (.add (.v 3) (.v 2))
private noncomputable def lp5d532072aer27:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp5d532072aer28:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def lp5d532072aer29:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp5d532072aer30:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp5d532072aer31:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp5d532072aer32:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 1024))
private noncomputable def lp5d532072aer33:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 127))
private noncomputable def lp5d532072aer34:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp5d532072aer35:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp5d532072aer36:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp5d532072aer37:FQ.R:=.le (.k 1024) (.v 4)
private noncomputable def lp5d532072aer38:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp5d532072aer39:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 340))
private noncomputable def lp5d532072aer40:FQ.R:=.le (.k 1024) (.v 3)
private noncomputable def lp5d532072aer41:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lp5d532072aer42:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp5d532072aer43:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lp5d532072aer44:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp5d532072aer45:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp5d532072aer46:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp5d532072aer47:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp5d532072aer48:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp5d532072aer49:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp5d532072aer50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 1024)
private noncomputable def lp5d532072aer51:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp5d532072aer52:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 1024))
private noncomputable def lp5d532072aer53:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp5d532072aer54:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp5d532072aer55:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp5d532072aer56:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp5d532072aer57:FQ.R:=.le (.k 1024) (.v 6)
private noncomputable def lp5d532072aer58:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp5d532072aer59:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp5d532072aer60:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 1024))
private noncomputable def lp5d532072aer61:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 1024))
private noncomputable def lp5d532072aer62:FQ.R:=.le (.v 7) (.k 1023)
private noncomputable def lp5d532072aer63:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp5d532072aer64:FQ.R:=.le (.k 1024) (.v 5)
private noncomputable def lp5d532072aer65:FQ.R:=.le (.add (.v 6) (.k 1)) (.v 4)
private noncomputable def lp5d532072aer66:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 6))
private noncomputable def lp5d532072aer67:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 6)) (.v 4))) (.mul (2) (.k 1024))
private noncomputable def lp5d532072aer68:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp5d532072aer69:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 1024))
private noncomputable def lp5d532072aer70:FQ.R:=.le (.v 7) (.k 716)
private noncomputable def lp5d532072aer71:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (4629935420) (.v 3))) (.mul (30000008000) (.sub (.v 4) (.v 5)))) (.mul (-30000000000) (.v 6))) (.mul (4629927420) (.sub (.v 7) (.v 5)))) (.mul (7047605905) (.v 8))) (.mul (1731496871) (.v 9))) (.mul (2597250556) (.v 10))) (.mul (4210821647) (.v 11))) (.mul (2001197222) (.v 12))) (.mul (1940062516) (.v 13))) (.mul (250324856) (.v 14))) (.mul (701803591) (.v 15))) (.k 0)
private noncomputable def lp5d532072aer72:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp5d532072aer73:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp5d532072aer74:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp5d532072aer75:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp5d532072aer76:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp5d532072aer77:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp5d532072aer78:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp5d532072aer79:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp5d532072aer80:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp5d532072aer81:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp5d532072aer82:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp5d532072aer83:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp5d532072aer84:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp5d532072aer85:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp5d532072aer86:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp5d532072aer87:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp5d532072aer88:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp5d532072aer89:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp5d532072aer90:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lp5d532072aer91:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp5d532072aer92:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp5d532072aer93:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lp5d532072aer94:FQ.R:=.le (.k 1024) (.v 11)
private noncomputable def lp5d532072aer95:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 15)
private noncomputable def lp5d532072aer96:FQ.R:=.le (.neg (.k 1024)) (.v 12)
private noncomputable def lp5d532072aer97:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp5d532072aer98:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp5d532072aer99:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 1024))
private noncomputable def lp5d532072aer100:FQ.R:=.le (.neg (.k 1024)) (.v 13)
private noncomputable def lp5d532072aer101:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 15)
private noncomputable def lp5d532072aer102:FQ.R:=.le (.mul (2) (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp5d532072aer103:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp5d532072aer104:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 1024))
private noncomputable def lp5d532072aer105:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp5d532072aer106:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp5d532072aer107:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp5d532072aer108:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp5d532072aer109:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp5d532072aer110:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp5d532072aer111:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp5d532072aer112:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp5d532072aer113:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp5d532072aer114:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp5d532072aer115:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp5d532072aer116:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 13)
private noncomputable def lp5d532072aer117:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp5d532072aer118:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 1024))
private noncomputable def lp5d532072aer119:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp5d532072aer120:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp5d532072aer121:FQ.R:=.le (.add (.sub (.v 16) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp5d532072aer122:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def lp5d532072aer123:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp5d532072aer124:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp5d532072aer125:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp5d532072aer126:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp5d532072aer127:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 1024)
private noncomputable def lp5d532072aer128:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 14)
private noncomputable def lp5d532072aer129:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp5d532072aer130:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def lp5d532072aer131:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 16))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp5d532072aer132:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp5d532072aer133:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp5d532072aer134:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def lp5d532072aer135:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp5d532072aer136:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp5d532072aer137:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp5d532072aer138:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp5d532072aer139:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp5d532072aer140:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp5d532072aer141:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp5d532072aer142:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp5d532072aer143:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp5d532072aer144:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp5d532072aer145:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp5d532072aer146:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.v 16) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp5d532072aer147:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp5d532072aer148:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp5d532072aer149:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp5d532072aer150:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp5d532072aer151:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp5d532072aer152:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 1024))
private noncomputable def lp5d532072aer153:FQ.R:=.le (.mul (-8) (.k 1024)) (.v 14)
private noncomputable def lp5d532072aer154:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp5d532072aer155:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 14)
private noncomputable def lp5d532072aer156:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp5d532072aer157:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp5d532072aer158:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp5d532072aer159:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 2))
private noncomputable def lp5d532072aer160:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (4629935420) (.v 3))) (.mul (30000008000) (.sub (.v 4) (.v 5)))) (.mul (-30000000000) (.v 6))) (.mul (4629927420) (.sub (.v 7) (.v 5)))) (.mul (7047605905) (.v 8))) (.mul (5000) (.v 6))) (.mul (1731496871) (.v 9))) (.mul (2597250556) (.v 10))) (.mul (-26601014847) (.v 11))) (.mul (4210821647) (.v 12))) (.mul (2001197222) (.v 13))) (.mul (1940062516) (.v 14))) (.mul (250324856) (.v 15))) (.mul (701803591) (.v 16))) (.k 0)
private noncomputable def lp5d532072aer161:FQ.R:=.le (.sub (.v 11) (.k 1024)) (.v 8)
private noncomputable def lp5d532072aer162:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 15)
private noncomputable def lp5d532072aer163:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp5d532072aer164:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 16)
private noncomputable def lp5d532072aer165:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 14)
private noncomputable def lp5d532072aer166:FQ.R:=.le (.mul (2) (.k 1024)) (.v 11)
private noncomputable def lp5d532072aer167:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp5d532072aer168:FQ.R:=.eq (.v 11) (.mul (3) (.k 1024))
private noncomputable def lp5d532072aer169:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp5d532072aer170:FQ.R:=.le (.mul (4) (.k 1024)) (.v 11)
private noncomputable def lp5d532072aer171:FQ.R:=.le (.mul (4) (.k 1024)) (.v 8)
private noncomputable def lp5d532072aer172:FQ.R:=.le (.mul (2) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp5d532072aer173:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 1024))) (.v 15)
private noncomputable def lp5d532072aer174:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp5d532072aer175:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lp5d532072aer176:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp5d532072aer177:FQ.R:=.le (.add (.k 1024) (.v 6)) (.v 4)
private noncomputable def lp5d532072aer178:FQ.R:=.eq (.v 11) (.k 1024)
private noncomputable def lp5d532072aer179:FQ.R:=.le (.add (.k 1025) (.k 1)) (.v 4)
private noncomputable def lp5d532072aer180:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp5d532072aer181:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp5d532072aer182:FQ.R:=.le (.mul (4) (.k 1024)) (.v 13)
private noncomputable def lp5d532072aer183:FQ.R:=.le (.mul (3) (.k 1024)) (.v 14)
private noncomputable def lp5d532072aer184:FQ.R:=.le (.mul (9) (.k 1024)) (.v 15)
private noncomputable def lp5d532072aer185:FQ.R:=.le (.mul (15) (.k 1024)) (.v 16)
private noncomputable def lp5d532072aer186:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp5d532072aer187:FQ.R:=.le (.mul (4) (.add (.k 1) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp5d532072aer188:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp5d532072aer189:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp5d532072aer190:FQ.R:=.le (.mul (-9) (.k 1024)) (.v 15)
private noncomputable def lp5d532072aer191:FQ.R:=.le (.add (.k 1023) (.k 1)) (.v 4)
private noncomputable def lp5d532072aer192:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def lp5d532072aer193:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def lp5d532072aer194:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp5d532072aer195:FQ.R:=.le (.add (.mul (-12) (.k 1024)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp5d532072aer196:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def lp5d532072aer197:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def lp5d532072aer198:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp5d532072aer199:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def lp5d532072aer200:FQ.R:=.eq (.v 11) (.mul (2) (.k 1024))
private noncomputable def lp5d532072aer201:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def lp5d532072aer202:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp5d532072aer203:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def lp5d532072aer204:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp5d532072aer205:FQ.R:=.le (.mul (5) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp5d532072aer206:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp5d532072aer207:FQ.R:=.le (.neg (.k 1024)) (.v 14)
private noncomputable def lp5d532072aer208:FQ.R:=.le (.mul (-5) (.k 1024)) (.v 15)
private noncomputable def lp5d532072aer209:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp5d532072aer210:FQ.R:=.le (.v 17) (.k 1024)
private noncomputable def lp5d532072aer211:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 16)
private noncomputable def lp5d532072aer212:FQ.R:=.le (.mul (2) (.k 1024)) (.v 13)
private noncomputable def lp5d532072aer213:FQ.R:=.le (.mul (2) (.k 1024)) (.v 15)
private noncomputable def lp5d532072aer214:FQ.R:=.le (.v 17) (.mul (2) (.k 1024))
private noncomputable def lp5d532072aer215:FQ.R:=.le (.mul (0) (.k 1024)) (.v 16)
private noncomputable def lp5d532072aer216:FQ.R:=.le (.k 1024) (.v 14)
private noncomputable def lp5d532072aer217:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 11)) (.k 1024))
private noncomputable def lp5d532072aer218:FQ.R:=.le (.mul (3) (.k 1024)) (.v 16)
private noncomputable def lp5d532072aer219:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 1))
private noncomputable def lp5d532072aer220:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def lp5d532072aer221:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 17)) (.v 4))
private noncomputable def lp5d532072aer222:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 1024))
private noncomputable def lp5d532072aer223:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 1024))
private noncomputable def lp5d532072aer224:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 15)
private noncomputable def lp5d532072aer225:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 1024))
private noncomputable def lp5d532072aer226:FQ.R:=.le (.mul (0) (.k 1024)) (.v 15)
private noncomputable def lp5d532072aer227:FQ.R:=.le (.add (.k 716) (.k 1)) (.v 4)
private noncomputable def lp5d532072aer228:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def lp5d532072aer229:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def lp5d532072aer230:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp5d532072aer231:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp5d532072aer232:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp5d532072aer233:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def lp5d532072aer234:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def lp5d532072aer235:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def lp5d532072aer236:FQ.R:=.le (.v 9) (.k 3358)
private noncomputable def lp5d532072aer237:FQ.R:=.le (.v 17) (.k 0)
private noncomputable def lp5d532072aer238:FQ.R:=.le (.add (.k 3358) (.k 1)) (.v 9)
private noncomputable def lp5d532072aer239:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 17)
private noncomputable def lp5d532072aer240:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp5d532072aer241:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp5d532072aer242:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp5d532072aer243:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def lp5d532072aer244:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp5d532072aer245:FQ.R:=.le (.mul (-8) (.k 1024)) (.v 15)
private noncomputable def lp5d532072aer246:FQ.R:=.le (.mul (8) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp5d532072aer247:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 16)
private noncomputable def lp5d532072aer248:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp5d532072aer249:FQ.R:=.le (.v 18) (.k 1024)
private noncomputable def lp5d532072aer250:FQ.R:=.le (.v 18) (.mul (2) (.k 1024))
private noncomputable def lp5d532072aer251:FQ.R:=.le (.v 18) (.mul (3) (.k 1024))
private noncomputable def lp5d532072aer252:FQ.R:=.le (.sub (.v 18) (.k 1024)) (.v 13)
private noncomputable def lp5d532072aer253:FQ.R:=.le (.sub (.v 18) (.mul (2) (.k 1024))) (.v 14)
private noncomputable def lp5d532072aer254:FQ.R:=.le (.sub (.v 17) (.k 1024)) (.v 13)
private noncomputable def lp5d532072aer255:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 1024))) (.v 14)
private noncomputable def lp5d532072aer256:FQ.R:=.le (.add (.mul (-4) (.k 1024)) (.mul (2) (.v 17))) (.v 16)
private noncomputable def lp5d532072aer257:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) (.v 18))) (.v 15)
private noncomputable def lp5d532072aer258:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lp5d532072aer259:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp5d532072aer260:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp5d532072aer261:FQ.R:=.le (.mul (4) (.v 11)) (.v 17)
private noncomputable def lp5d532072aer262:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 1024))
private noncomputable def lp5d532072aer263:FQ.R:=.le (.add (.mul (-4) (.k 1024)) (.mul (2) (.v 18))) (.v 16)
private noncomputable def lp5d532072aer264:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) (.v 17))) (.v 15)
private noncomputable def lp5d532072aer265:FQ.R:=.le (.mul (4) (.v 11)) (.v 18)
private noncomputable def lp5d532072aer266:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) (.v 19))) (.v 15)
private noncomputable def lp5d532072aer267:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def lp5d532072aer268:FQ.R:=.le (.sub (.v 19) (.k 1024)) (.v 13)
private noncomputable def lp5d532072aer269:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def lp5d532072aer270:FQ.R:=.le (.add (.mul (-4) (.k 1024)) (.mul (2) (.v 19))) (.v 16)
private noncomputable def lp5d532072aer271:FQ.R:=.le (.v 19) (.sub (.mul (4) (.v 11)) (.k 1024))
private noncomputable def lp5d532072aer272:FQ.R:=.le (.mul (4) (.v 11)) (.v 19)
private noncomputable def lp5d532072aer273:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 19)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp5d532072aer274:FQ.R:=.le (.k 3) (.v 19)
@[reducible] private noncomputable def lp5d532072aec0:List FQ.C:=[⟨[lp5d532072aer0,lp5d532072aer1],[1,1]⟩,⟨[lp5d532072aer1,lp5d532072aer0],[1,1]⟩,⟨[lp5d532072aer2,lp5d532072aer3],[1,1]⟩]
private theorem lp5d532072aek0:FQ.allOk 1 lp5d532072aec0=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec1:List FQ.C:=[⟨[lp5d532072aer4,lp5d532072aer5,lp5d532072aer6],[4,1,1]⟩,⟨[lp5d532072aer4,lp5d532072aer5,lp5d532072aer7],[4,1,1]⟩,⟨[lp5d532072aer4,lp5d532072aer5,lp5d532072aer8],[4,1,1]⟩,⟨[lp5d532072aer9,lp5d532072aer10,lp5d532072aer11],[2,1,1]⟩,⟨[lp5d532072aer12,lp5d532072aer13,lp5d532072aer14],[2,1,1]⟩]
private theorem lp5d532072aek1:FQ.allOk 2 lp5d532072aec1=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec2:List FQ.C:=[⟨[lp5d532072aer15,lp5d532072aer16],[1,1]⟩,⟨[lp5d532072aer17,lp5d532072aer18],[1,1]⟩,⟨[lp5d532072aer19,lp5d532072aer20],[1,1]⟩,⟨[lp5d532072aer20,lp5d532072aer19],[1,1]⟩]
private theorem lp5d532072aek2:FQ.allOk 3 lp5d532072aec2=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec3:List FQ.C:=[⟨[lp5d532072aer4,lp5d532072aer21,lp5d532072aer22,lp5d532072aer23,lp5d532072aer24],[2,1,1,1,2]⟩]
private theorem lp5d532072aek3:FQ.allOk 4 lp5d532072aec3=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec4:List FQ.C:=[⟨[lp5d532072aer4,lp5d532072aer25,lp5d532072aer26,lp5d532072aer27,lp5d532072aer28,lp5d532072aer24],[12,1,6,-6,2,10]⟩]
private theorem lp5d532072aek4:FQ.allOk 5 lp5d532072aec4=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec5:List FQ.C:=[⟨[lp5d532072aer29,lp5d532072aer30,lp5d532072aer31,lp5d532072aer32,lp5d532072aer33],[4,4,4,1,4]⟩,⟨[lp5d532072aer12,lp5d532072aer34,lp5d532072aer35,lp5d532072aer36,lp5d532072aer37,lp5d532072aer38,lp5d532072aer39],[5,3,3,3,4,1,6]⟩,⟨[lp5d532072aer12,lp5d532072aer34,lp5d532072aer35,lp5d532072aer40,lp5d532072aer41,lp5d532072aer42,lp5d532072aer43],[5,3,3,4,1,3,6]⟩,⟨[lp5d532072aer12,lp5d532072aer34,lp5d532072aer44,lp5d532072aer45,lp5d532072aer27,lp5d532072aer46],[2,1,1,1,-3,1]⟩]
private theorem lp5d532072aek5:FQ.allOk 6 lp5d532072aec5=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec6:List FQ.C:=[⟨[lp5d532072aer29,lp5d532072aer34,lp5d532072aer35,lp5d532072aer36,lp5d532072aer47,lp5d532072aer48,lp5d532072aer49,lp5d532072aer50,lp5d532072aer51],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp5d532072aer29,lp5d532072aer34,lp5d532072aer35,lp5d532072aer36,lp5d532072aer47,lp5d532072aer48,lp5d532072aer49,lp5d532072aer52,lp5d532072aer51],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp5d532072aer29,lp5d532072aer34,lp5d532072aer35,lp5d532072aer36,lp5d532072aer47,lp5d532072aer48,lp5d532072aer49,lp5d532072aer53,lp5d532072aer51],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp5d532072aer29,lp5d532072aer54,lp5d532072aer55,lp5d532072aer36,lp5d532072aer56,lp5d532072aer57,lp5d532072aer58,lp5d532072aer59,lp5d532072aer60],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp5d532072aer29,lp5d532072aer54,lp5d532072aer55,lp5d532072aer36,lp5d532072aer56,lp5d532072aer57,lp5d532072aer58,lp5d532072aer59,lp5d532072aer61],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp5d532072aer29,lp5d532072aer54,lp5d532072aer55,lp5d532072aer36,lp5d532072aer56,lp5d532072aer57,lp5d532072aer59,lp5d532072aer52,lp5d532072aer62],[14,6,6,2,2,12,-6,1,10]⟩,⟨[lp5d532072aer29,lp5d532072aer54,lp5d532072aer55,lp5d532072aer63,lp5d532072aer64,lp5d532072aer65,lp5d532072aer66,lp5d532072aer67,lp5d532072aer68],[14,6,2,2,2,5,-1,1,1]⟩,⟨[lp5d532072aer29,lp5d532072aer54,lp5d532072aer55,lp5d532072aer36,lp5d532072aer56,lp5d532072aer57,lp5d532072aer59,lp5d532072aer69,lp5d532072aer70],[14,6,6,2,2,12,-6,1,10]⟩]
private theorem lp5d532072aek6:FQ.allOk 8 lp5d532072aec6=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec7:List FQ.C:=[⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer76,lp5d532072aer77,lp5d532072aer78,lp5d532072aer79,lp5d532072aer80,lp5d532072aer81,lp5d532072aer82,lp5d532072aer83,lp5d532072aer84,lp5d532072aer85,lp5d532072aer86],[3,21142817715,90000048000,7000,13889814260,89999992000,8000,12632464941,5194490613,76110193740,90000000000,-13889790260,6003591666,5820187548,750974568,2105410773,7791751668]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer76,lp5d532072aer77,lp5d532072aer78,lp5d532072aer87,lp5d532072aer88,lp5d532072aer81,lp5d532072aer82,lp5d532072aer83,lp5d532072aer84,lp5d532072aer85,lp5d532072aer89,lp5d532072aer90],[1,7047605905,150000000000,29999997000,64629935420,30000000000,4210821647,1731496871,17314967710,30000000000,-34629927420,2001197222,1940062516,250324856,701803591,14717717154,89999992000]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer55,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer78,lp5d532072aer91,lp5d532072aer79,lp5d532072aer80,lp5d532072aer92,lp5d532072aer81,lp5d532072aer82,lp5d532072aer83,lp5d532072aer84,lp5d532072aer85,lp5d532072aer93],[1,7047605905,30000003000,4629932420,30000000000,4210821647,1731496871,2597250556,25370064580,30000000000,3000,-4629924420,2001197222,1940062516,250324856,701803591,8000]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer76,lp5d532072aer78,lp5d532072aer91,lp5d532072aer79,lp5d532072aer80,lp5d532072aer81,lp5d532072aer82,lp5d532072aer83,lp5d532072aer84,lp5d532072aer94,lp5d532072aer95],[3,21142817715,90000048000,7000,13889814260,89999992000,8000,5194490613,7791751668,76110193740,90000000000,-13889790260,6003591666,5820187548,750974568,12632464941,2105410773]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer97,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer77,lp5d532072aer78,lp5d532072aer87,lp5d532072aer98,lp5d532072aer99,lp5d532072aer100,lp5d532072aer101,lp5d532072aer89,lp5d532072aer102,lp5d532072aer103],[3,21142817715,6003591666,13889814260,7000,89999992000,8000,12632464941,5194490613,51944903130,750974568,-5725371269,5820187548,2105410773,44153151462,103889814260,89999952000]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer29,lp5d532072aer75,lp5d532072aer77,lp5d532072aer78,lp5d532072aer91,lp5d532072aer104,lp5d532072aer98,lp5d532072aer100,lp5d532072aer101,lp5d532072aer105,lp5d532072aer106,lp5d532072aer107,lp5d532072aer108,lp5d532072aer109],[1,7047605905,2001197222,3000,30000000000,4210821647,1731496871,2597250556,6749027432,250324856,1940062516,701803591,51944907130,29999997000,17314971710,34629935420,30000000000]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer97,lp5d532072aer29,lp5d532072aer75,lp5d532072aer77,lp5d532072aer78,lp5d532072aer87,lp5d532072aer98,lp5d532072aer99,lp5d532072aer100,lp5d532072aer101,lp5d532072aer89,lp5d532072aer102,lp5d532072aer110,lp5d532072aer103],[1,7047605905,2001197222,4629943420,3000,30000000000,4210821647,1731496871,17314967710,250324856,-1908458423,1940062516,701803591,14717717154,34629943420,8000,29999997000]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer73,lp5d532072aer75,lp5d532072aer77,lp5d532072aer78,lp5d532072aer91,lp5d532072aer111,lp5d532072aer104,lp5d532072aer98,lp5d532072aer100,lp5d532072aer101,lp5d532072aer112,lp5d532072aer106,lp5d532072aer108,lp5d532072aer109],[1,7047605905,2001197222,5000,30000000000,4210821647,1731496871,2597250556,8000,6749027432,250324856,1940062516,701803591,34629935420,-4629959420,34629935420,30000000000]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer97,lp5d532072aer75,lp5d532072aer76,lp5d532072aer77,lp5d532072aer78,lp5d532072aer88,lp5d532072aer98,lp5d532072aer99,lp5d532072aer100,lp5d532072aer101,lp5d532072aer86,lp5d532072aer108,lp5d532072aer102,lp5d532072aer103],[3,21142817715,6003591666,13889821260,89999992000,8000,12632464941,5194490613,7000,750974568,-5725371269,5820187548,2105410773,7791751668,103889806260,103889814260,89999952000]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer77,lp5d532072aer78,lp5d532072aer113,lp5d532072aer88,lp5d532072aer104,lp5d532072aer98,lp5d532072aer100,lp5d532072aer101,lp5d532072aer114,lp5d532072aer105,lp5d532072aer115],[1,7047605905,2001197222,4629943420,4629940420,30000000000,4210821647,1731496871,34629943420,30000000000,6749027432,250324856,1940062516,701803591,5194509112,34629935420,2597250556]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer78,lp5d532072aer117,lp5d532072aer87,lp5d532072aer113,lp5d532072aer88,lp5d532072aer92,lp5d532072aer104,lp5d532072aer98,lp5d532072aer94,lp5d532072aer95],[1,7047605905,2001197222,1940062516,4629943420,4629940420,30000000000,1731496871,29435426308,2597250556,8000,30000000000,34629935420,6749027432,250324856,4210821647,701803591]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer77,lp5d532072aer78,lp5d532072aer117,lp5d532072aer87,lp5d532072aer113,lp5d532072aer88,lp5d532072aer92,lp5d532072aer98,lp5d532072aer118,lp5d532072aer119],[1,7047605905,2001197222,1940062516,4629943420,4629940420,30000000000,4210821647,1731496871,29435426308,2597250556,8000,30000000000,34629935420,250324856,6749027432,701803591]⟩]
private theorem lp5d532072aek7:FQ.allOk 16 lp5d532072aec7=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec8:List FQ.C:=[⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer29,lp5d532072aer55,lp5d532072aer75,lp5d532072aer77,lp5d532072aer78,lp5d532072aer87,lp5d532072aer88,lp5d532072aer120,lp5d532072aer81,lp5d532072aer82,lp5d532072aer83,lp5d532072aer84,lp5d532072aer85,lp5d532072aer89,lp5d532072aer121,lp5d532072aer122],[1,7047605905,29999987000,11000,30000000000,4210821647,1731496871,17314967710,29999992000,8000,64629935420,2001197222,1940062516,250324856,701803591,14717717154,69259870840,34629935420]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer55,lp5d532072aer75,lp5d532072aer77,lp5d532072aer78,lp5d532072aer87,lp5d532072aer88,lp5d532072aer120,lp5d532072aer81,lp5d532072aer82,lp5d532072aer83,lp5d532072aer84,lp5d532072aer85,lp5d532072aer89,lp5d532072aer121,lp5d532072aer122,lp5d532072aer123],[87,613141713735,450000762000,2610000000000,366341483289,90640253777,1506402190770,1859999629000,600000436000,5622804381540,174104158314,168785438892,21778262472,61056912417,1280441392398,7225608243080,2412804641540,29999987000]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer55,lp5d532072aer75,lp5d532072aer76,lp5d532072aer77,lp5d532072aer78,lp5d532072aer87,lp5d532072aer88,lp5d532072aer81,lp5d532072aer82,lp5d532072aer83,lp5d532072aer84,lp5d532072aer85,lp5d532072aer89,lp5d532072aer121,lp5d532072aer122,lp5d532072aer124],[201,1416568786905,3150002502000,5129999534000,900000466000,846375151047,168030885071,3480308509710,5580000035000,15690618953420,402240641622,389952565716,50315296056,141062521791,2958261147954,18421234760840,6060617625420,89999993000]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer125,lp5d532072aer126,lp5d532072aer80,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer129,lp5d532072aer101],[2,14095211810,4002394444,3880125032,67698015851,295389900136,108651357288,19479324675,60000000000,8421643294,2164368464,8657494854,15150566749,103889954248,-19629957418,500649712,1298625278,1403607182]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer125,lp5d532072aer126,lp5d532072aer80,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer129,lp5d532072aer94,lp5d532072aer95],[2,14095211810,4002394444,3880125032,67698015851,295389900136,108651357288,19479324675,60000000000,2164368464,8657494854,15150566749,103889954248,-19629957418,500649712,1298625278,8421643294,1403607182]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer77,lp5d532072aer126,lp5d532072aer80,lp5d532072aer120,lp5d532072aer130,lp5d532072aer127,lp5d532072aer128,lp5d532072aer131,lp5d532072aer129,lp5d532072aer101],[3,21142817715,6003591666,5820187548,106957957685,482043533550,188949457500,90000000000,12632464941,19479373170,12986153790,168821193150,6493079895,-33773673055,750974568,1082184232,1947937917,2105410773]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer126,lp5d532072aer80,lp5d532072aer120,lp5d532072aer130,lp5d532072aer127,lp5d532072aer128,lp5d532072aer131,lp5d532072aer129,lp5d532072aer94,lp5d532072aer95],[3,21142817715,6003591666,5820187548,106957957685,482043533550,188949457500,90000000000,19479373170,12986153790,168821193150,6493079895,-33773673055,750974568,1082184232,1947937917,12632464941,2105410773]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer133,lp5d532072aer87,lp5d532072aer88,lp5d532072aer127,lp5d532072aer128,lp5d532072aer131,lp5d532072aer89,lp5d532072aer134,lp5d532072aer101],[3,21142817715,6003591666,5820187548,148946592198,209548967683,90000000000,12632464941,77917383195,51944900130,51944903130,29397615515,-46759879340,750974568,1731496871,44153151462,103889836260,2105410773]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer132,lp5d532072aer133,lp5d532072aer87,lp5d532072aer88,lp5d532072aer127,lp5d532072aer128,lp5d532072aer131,lp5d532072aer89,lp5d532072aer134,lp5d532072aer94,lp5d532072aer95],[3,21142817715,6003591666,5820187548,148946592198,209548967683,90000000000,77917383195,51944900130,51944903130,29397615515,-46759879340,750974568,1731496871,44153151462,103889836260,12632464941,2105410773]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer91,lp5d532072aer79,lp5d532072aer80,lp5d532072aer127,lp5d532072aer128,lp5d532072aer122,lp5d532072aer135,lp5d532072aer101,lp5d532072aer136],[2,14095211810,4002394444,3880125032,11518087612,3462987742,139122160165,60000000000,8421643294,5194501112,33425160450,51342515645,-19629936420,500649712,51944914130,1731496871,1403607182,121204796970]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer125,lp5d532072aer87,lp5d532072aer88,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer101,lp5d532072aer137],[18,126856906290,36021549996,34921125288,2296192036698,2140357548308,540000000000,75794789646,155834706390,2000,311669418780,1122010074408,935008418340,-176669421780,4505847408,264918908772,12632464638,15583470839]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer133,lp5d532072aer87,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer101,lp5d532072aer138,lp5d532072aer139],[4,28190423620,8004788888,7760250064,94705628004,214705616004,87779632520,120000000000,16843286588,69259890840,16110187740,69259870840,-39259872840,1001299424,58870868616,2807214364,1731497671,1731496071]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer122,lp5d532072aer101,lp5d532072aer140],[2,14095211810,4002394444,3880125032,78519765680,168557634972,124667784712,8657480355,60000000000,8421643294,34629935420,51944922130,-19629936420,500649712,29435434308,25972453065,1403607182,1731496871]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer101,lp5d532072aer141],[12,84571270860,24014366664,23280750192,194079094720,803566185312,748006708272,207779600520,360000000000,50529859764,69259874840,207779612520,207779720520,-117779618520,3003898272,176612605848,8421643092,1731496871]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer101,lp5d532072aer142],[24,169142541720,48028733328,46561500384,526677939120,1884171869984,1496013416544,415559201040,720000000000,101059719528,69259874840,415559225040,554079190720,-235559237040,6007796544,353225211696,16843286184,1731496871]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer132,lp5d532072aer87,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer131,lp5d532072aer89,lp5d532072aer135,lp5d532072aer94,lp5d532072aer95],[6,42285635430,12007183332,11640375096,157641924845,713452529436,374003366136,180000000000,51944894130,103889806260,311669472780,-58889807260,1501949136,400,88306302924,5194490013,25264929882,4210821546]⟩]
private theorem lp5d532072aek8:FQ.allOk 17 lp5d532072aec8=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec9:List FQ.C:=[⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer88,lp5d532072aer80,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer143,lp5d532072aer101,lp5d532072aer144,lp5d532072aer136],[8,56380847240,16009577776,15520500128,120678013069,527579901754,240000000000,33686573176,112020596714,221631607488,26499144966,-78519745680,2002598848,91242592266,5194491413,5614428728,1731496071,173149703100]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer143,lp5d532072aer101,lp5d532072aer137],[2,14095211810,4002394444,3880125032,255132442022,237817493812,60000000000,8421643294,17314970710,34629935420,124667782712,103889820260,-19629936420,500649712,29435434308,100,1403607182,1731496771]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer101,lp5d532072aer138,lp5d532072aer139],[4,28190423620,8004788888,7760250064,198595428264,94705628004,103889820260,120000000000,16843286588,69259890840,69259870840,214705616004,-39259872840,1001299424,58870868616,2807214364,1731497671,1731496071]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer88,lp5d532072aer145,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer143,lp5d532072aer101,lp5d532072aer140],[4,28190423620,8004788888,7760250064,189937959909,94705644004,103889804260,120000000000,16843286588,69259870840,214705632004,69259906840,-39259872840,1001299424,58870868616,1731496871,2807214364,1731496871]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer145,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer101,lp5d532072aer141],[12,84571270860,24014366664,23280750192,734306082472,388006744272,207779600520,360000000000,50529859764,69259874840,207779612520,748006708272,207779720520,-117779618520,3003898272,176612605848,8421643092,1731496871]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer101,lp5d532072aer142],[24,169142541720,48028733328,46561500384,2022691355664,1884171869984,415559201040,720000000000,101059719528,69259874840,415559225040,1496013416544,554079190720,-235559237040,6007796544,353225211696,16843286184,1731496871]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer88,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer101,lp5d532072aer146,lp5d532072aer147,lp5d532072aer136],[4,28190423620,8004788888,7760250064,25445737164,129335537424,242409601940,120000000000,16843286588,69259870840,16110187740,-39259872840,1001299424,58870868616,2807214364,1731497671,1731496071,69259890840]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer101,lp5d532072aer146,lp5d532072aer137],[2,14095211810,4002394444,3880125032,255132444522,237817493812,60000000000,8421643294,17314970710,34629935420,124667782712,103889820260,-19629936420,500649712,29435434308,1403607182,100,1731496771]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer101,lp5d532072aer139],[2,14095211810,4002394444,3880125032,26574859550,133927697552,124667784712,34629933420,60000000000,8421643294,17314968710,34629935420,34629953420,-19629936420,500649712,29435434308,1403607182,1731496871]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer143,lp5d532072aer101,lp5d532072aer140],[4,28190423620,8004788888,7760250064,44492234745,233225457684,214705632004,103889804260,120000000000,16843286588,69259870840,69259906840,-39259872840,1001299424,58870868616,1731496871,2807214364,1731496871]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer143,lp5d532072aer101,lp5d532072aer148],[4,28190423620,8004788888,7760250064,44492234745,233225457684,214705632004,103889804260,120000000000,16843286588,69259870840,69259906840,-39259872840,1001299424,58870868616,1731496871,2807214364,1731496871]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer88,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer143,lp5d532072aer101,lp5d532072aer149,lp5d532072aer136],[8,56380847240,16009577776,15520500128,62434781468,195182805578,461732589600,240000000000,33686573176,138519741680,107251951890,-78519745680,2002598848,117741737232,3462995342,5614428728,577165357,126976474540]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer88,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer143,lp5d532072aer101,lp5d532072aer150,lp5d532072aer136],[56,394665930680,112067044432,108643500896,356240320296,1187358378376,3324474584320,1680000000000,235806012232,969638191760,848881773920,-549638219760,14018191936,824192160624,27703959536,39301001096,1731496071,900378628920]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer101,lp5d532072aer150,lp5d532072aer137],[6,42285635430,12007183332,11640375096,765397339566,713452501436,180000000000,25264929882,51944902130,103889806260,374003354136,311669464780,-58889809260,1501949136,88306302924,4210821546,50,5194490013]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer127,lp5d532072aer128,lp5d532072aer131,lp5d532072aer89,lp5d532072aer143,lp5d532072aer94,lp5d532072aer95],[3,21142817715,6003591666,5820187548,79686701358,91230005498,86574845550,90000000000,43287437775,51944903130,78456686860,-26559077845,750974568,577165357,44153151462,1731497271,12632464941,2105410773]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer122,lp5d532072aer151,lp5d532072aer101],[2,14095211810,4002394444,3880125032,602406485,168557634972,124667784712,8657480355,60000000000,8421643294,34629935420,51944922130,-19629936420,500649712,29435434308,25972453065,1731496871,1403607182]⟩]
private theorem lp5d532072aek9:FQ.allOk 17 lp5d532072aec9=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec10:List FQ.C:=[⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer87,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer122,lp5d532072aer151,lp5d532072aer94,lp5d532072aer95],[2,14095211810,4002394444,3880125032,602406485,168557634972,124667784712,8657480355,60000000000,34629935420,51944922130,-19629936420,500649712,29435434308,25972453065,1731496871,8421643294,1403607182]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer88,lp5d532072aer80,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer123,lp5d532072aer101,lp5d532072aer144,lp5d532072aer136],[12,84571270860,24014366664,23280750192,271920619331,921232137956,360000000000,50529859764,90113523876,228557582972,117666088644,-117779618520,3003898272,58946517204,5194491413,8421643092,5194489813,467504211170]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer123,lp5d532072aer101,lp5d532072aer137],[2,14095211810,4002394444,3880125032,255132421522,237817463812,60000000000,8421643294,17314982710,34629935420,124667782712,103889804260,-19629936420,500649712,29435434308,200,1403607182,1731496671]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer88,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer123,lp5d532072aer101,lp5d532072aer140],[22,155047329910,44026338884,42681375352,1897421164467,1698299266302,380929267620,660000000000,92638076234,380929289620,1319400725702,519449237300,-215929300620,5507146832,323789777388,5194490613,15439679002,13851974968]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer101,lp5d532072aer141],[12,84571270860,24014366664,23280750192,942085802992,803566185312,207779600520,360000000000,50529859764,69259874840,207779612520,748006708272,207779720520,-117779618520,3003898272,176612605848,8421643092,1731496871]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer88,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer123,lp5d532072aer101,lp5d532072aer147,lp5d532072aer136],[8,56380847240,16009577776,15520500128,50891474328,215383633073,519449157300,240000000000,33686573176,138519741680,75507817255,-78519745680,2002598848,117741737232,1731497671,5614428728,5194489813,190464711810]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer145,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer101,lp5d532072aer139],[2,14095211810,4002394444,3880125032,64667790712,116612690842,34629933420,60000000000,8421643294,17314968710,34629935420,8055093870,34629953420,-19629936420,500649712,29435434308,1403607182,1731496871]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer145,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer123,lp5d532072aer101,lp5d532072aer140],[22,155047329910,44026338884,42681375352,58571201465,659400791702,1319400725702,380929267620,660000000000,92638076234,380929289620,519449237300,-215929300620,5507146832,323789777388,5194490613,15439679002,13851974968]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer145,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer101,lp5d532072aer141],[12,84571270860,24014366664,23280750192,388006744272,734306082472,207779600520,360000000000,50529859764,69259874840,207779612520,13700625800,207779720520,-117779618520,3003898272,176612605848,8421643092,1731496871]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer145,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer123,lp5d532072aer101,lp5d532072aer148],[22,155047329910,44026338884,42681375352,58571201465,659400791702,1319400725702,380929267620,660000000000,92638076234,380929289620,519449237300,-215929300620,5507146832,323789777388,5194490613,15439679002,13851974968]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer88,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer123,lp5d532072aer101,lp5d532072aer149,lp5d532072aer136],[48,338285083440,96057466656,93123000768,409238642228,1500081390958,2908915351280,1440000000000,202119439056,831118450080,349157107270,-471118474080,12015593088,706450423392,10388986026,33686572368,5194489813,1038898474600]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer101,lp5d532072aer149,lp5d532072aer137],[6,42285635430,12007183332,11640375096,765397335566,713452493436,180000000000,25264929882,51944904130,103889806260,374003354136,311669460780,-58889809260,1501949136,88306302924,4210821546,100,5194490013]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer88,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer123,lp5d532072aer101,lp5d532072aer150,lp5d532072aer136],[104,732951014120,208124511088,201766501664,661589166264,2877904577144,6648949248640,3120000000000,437925451288,1800756641840,903684277120,-1020756693840,26033785024,1530642584016,27703959536,72987573464,5194489813,2424096355400]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer101,lp5d532072aer138,lp5d532072aer139],[4,28190423620,8004788888,7760250064,94705628004,198595428264,103889820260,120000000000,16843286588,69259890840,69259870840,16110187740,-39259872840,1001299424,58870868616,2807214364,1731497671,1731496071]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer123,lp5d532072aer101,lp5d532072aer140],[22,155047329910,44026338884,42681375352,578020438765,1698299266302,1319400725702,380929267620,660000000000,92638076234,380929289620,519449237300,-215929300620,5507146832,323789777388,5194490613,15439679002,13851974968]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer127,lp5d532072aer128,lp5d532072aer131,lp5d532072aer89,lp5d532072aer123,lp5d532072aer94,lp5d532072aer95],[15,105714088575,30017958330,29100937740,588898206600,640843069730,259724500650,450000000000,337641997845,259724515650,398055091870,-121252074085,3754872840,5194489813,220765757310,5194491813,63162324705,10527053865]⟩]
private theorem lp5d532072aek10:FQ.allOk 17 lp5d532072aec10=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec11:List FQ.C:=[⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer88,lp5d532072aer80,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer124,lp5d532072aer101,lp5d532072aer144,lp5d532072aer136],[10,70476059050,20011972220,19400625160,196299316200,828295848115,300000000000,42108216470,101067060295,225094595230,72082616805,-98149682100,2503248560,75094554735,5194491413,7018035910,3462992942,398244328330]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer124,lp5d532072aer101,lp5d532072aer137],[2,14095211810,4002394444,3880125032,255132427522,237817473812,60000000000,8421643294,17314980710,34629935420,124667784712,103889808260,-19629936420,500649712,29435434308,200,1403607182,1731496671]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer88,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer124,lp5d532072aer101,lp5d532072aer140],[20,140952118100,40023944440,38801250320,1798123426335,1685576349720,346299334200,600000000000,84216432940,346299354200,1246677847120,519449221300,-196299364200,5006497120,294354343080,5194490613,14036071820,12120478097]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer88,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer124,lp5d532072aer101,lp5d532072aer147,lp5d532072aer136],[6,42285635430,12007183332,11640375096,38168605746,150715864361,415559333040,180000000000,25264929882,103889806260,67452723385,-58889809260,1501949136,88306302924,1731497671,4210821546,3462992942,155834766390]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer124,lp5d532072aer101,lp5d532072aer140],[20,140952118100,40023944440,38801250320,551445579215,1685576349720,1246677847120,346299334200,600000000000,84216432940,346299354200,519449221300,-196299364200,5006497120,294354343080,5194490613,14036071820,12120478097]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer120,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer124,lp5d532072aer101,lp5d532072aer148],[20,140952118100,40023944440,38801250320,551445579215,1685576349720,1246677847120,346299334200,600000000000,84216432940,346299354200,519449221300,-196299364200,5006497120,294354343080,5194490613,14036071820,12120478097]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer88,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer124,lp5d532072aer101,lp5d532072aer149,lp5d532072aer136],[18,126856906290,36021549996,34921125288,149135746658,521407451923,1177418140280,540000000000,75794789646,311669418780,167728240735,-176669427780,4505847408,264918908772,5194493013,12632464638,1731496471,432874369750]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer88,lp5d532072aer127,lp5d532072aer128,lp5d532072aer89,lp5d532072aer124,lp5d532072aer101,lp5d532072aer150,lp5d532072aer136],[40,281904236200,80047888880,77602500640,254457371640,1016315738880,2770395553600,1200000000000,168432865880,692598708400,438141512760,-392598728400,10012994240,588708686160,13851979768,28072143640,1731496471,1038898442600]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer127,lp5d532072aer128,lp5d532072aer131,lp5d532072aer89,lp5d532072aer124,lp5d532072aer94,lp5d532072aer95],[12,84571270860,24014366664,23280750192,491896532532,535183920307,207779600520,360000000000,311669532780,207779612520,316712576225,-100464653810,3003898272,3462992942,176612605848,5194491813,50529859764,8421643092]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer125,lp5d532072aer126,lp5d532072aer80,lp5d532072aer120,lp5d532072aer152,lp5d532072aer153,lp5d532072aer129,lp5d532072aer95],[2,14095211810,4002394444,3880125032,67698015851,295389900136,108651357288,19479324675,60000000000,8421643294,2164368464,8657494854,15150566749,103889954248,-19629957418,500649712,1298625278,1403607182]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer77,lp5d532072aer126,lp5d532072aer80,lp5d532072aer120,lp5d532072aer130,lp5d532072aer152,lp5d532072aer153,lp5d532072aer131,lp5d532072aer129,lp5d532072aer95],[3,21142817715,6003591666,5820187548,106957957685,482043533550,188949457500,90000000000,12632464941,19479373170,12986153790,168821193150,6493079895,-33773673055,750974568,1082184232,1947937917,2105410773]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer133,lp5d532072aer87,lp5d532072aer88,lp5d532072aer152,lp5d532072aer153,lp5d532072aer131,lp5d532072aer89,lp5d532072aer134,lp5d532072aer95],[3,21142817715,6003591666,5820187548,148946592198,209548967683,90000000000,12632464941,77917383195,51944900130,51944903130,29397615515,-46759879340,750974568,1731496871,44153151462,103889836260,2105410773]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer120,lp5d532072aer152,lp5d532072aer153,lp5d532072aer131,lp5d532072aer89,lp5d532072aer135,lp5d532072aer95],[6,42285635430,12007183332,11640375096,157641924845,713452529436,374003366136,180000000000,25264929882,51944894130,103889806260,311669472780,-58889807260,1501949136,400,88306302924,5194490013,4210821546]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer152,lp5d532072aer153,lp5d532072aer131,lp5d532072aer89,lp5d532072aer143,lp5d532072aer95],[3,21142817715,6003591666,5820187548,79686701358,91230005498,86574845550,90000000000,12632464941,43287437775,51944903130,78456686860,-26559077845,750974568,577165357,44153151462,1731497271,2105410773]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer120,lp5d532072aer152,lp5d532072aer153,lp5d532072aer89,lp5d532072aer122,lp5d532072aer151,lp5d532072aer95],[2,14095211810,4002394444,3880125032,602406485,168557634972,124667784712,8657480355,60000000000,8421643294,34629935420,51944922130,-19629936420,500649712,29435434308,25972453065,1731496871,1403607182]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer152,lp5d532072aer153,lp5d532072aer131,lp5d532072aer89,lp5d532072aer123,lp5d532072aer95],[15,105714088575,30017958330,29100937740,588898206600,640843069730,259724500650,450000000000,63162324705,337641997845,259724515650,398055091870,-121252074085,3754872840,5194489813,220765757310,5194491813,10527053865]⟩]
private theorem lp5d532072aek11:FQ.allOk 17 lp5d532072aec11=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec12:List FQ.C:=[⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer152,lp5d532072aer153,lp5d532072aer131,lp5d532072aer89,lp5d532072aer124,lp5d532072aer95],[12,84571270860,24014366664,23280750192,491896532532,535183920307,207779600520,360000000000,50529859764,311669532780,207779612520,316712576225,-100464653810,3003898272,3462992942,176612605848,5194491813,8421643092]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer125,lp5d532072aer126,lp5d532072aer80,lp5d532072aer120,lp5d532072aer154,lp5d532072aer155,lp5d532072aer129,lp5d532072aer95],[2,14095211810,4002394444,3880125032,67698015851,295389900136,108651357288,19479324675,60000000000,8421643294,2164368464,8657494854,15150566749,103889954248,19629957418,500649712,1298625278,1403607182]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer77,lp5d532072aer126,lp5d532072aer80,lp5d532072aer120,lp5d532072aer130,lp5d532072aer154,lp5d532072aer155,lp5d532072aer131,lp5d532072aer129,lp5d532072aer95],[3,21142817715,6003591666,5820187548,106957957685,482043533550,188949457500,90000000000,12632464941,19479373170,12986153790,168821193150,6493079895,33773673055,750974568,1082184232,1947937917,2105410773]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer133,lp5d532072aer87,lp5d532072aer88,lp5d532072aer154,lp5d532072aer155,lp5d532072aer131,lp5d532072aer89,lp5d532072aer134,lp5d532072aer95],[3,21142817715,6003591666,5820187548,148946592198,209548967683,90000000000,12632464941,77917383195,51944900130,51944903130,29397615515,46759879340,750974568,1731496871,44153151462,103889836260,2105410773]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer120,lp5d532072aer154,lp5d532072aer155,lp5d532072aer131,lp5d532072aer89,lp5d532072aer135,lp5d532072aer95],[6,42285635430,12007183332,11640375096,157641924845,713452529436,374003366136,180000000000,25264929882,51944894130,103889806260,311669472780,58889807260,1501949136,400,88306302924,5194490013,4210821546]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer154,lp5d532072aer155,lp5d532072aer131,lp5d532072aer89,lp5d532072aer143,lp5d532072aer95],[3,21142817715,6003591666,5820187548,79686701358,91230005498,86574845550,90000000000,12632464941,43287437775,51944903130,78456686860,26559077845,750974568,577165357,44153151462,1731497271,2105410773]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer97,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer87,lp5d532072aer120,lp5d532072aer154,lp5d532072aer155,lp5d532072aer89,lp5d532072aer122,lp5d532072aer151,lp5d532072aer95],[2,14095211810,4002394444,3880125032,602406485,168557634972,124667784712,8657480355,60000000000,8421643294,34629935420,51944922130,19629936420,500649712,29435434308,25972453065,1731496871,1403607182]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer154,lp5d532072aer155,lp5d532072aer131,lp5d532072aer89,lp5d532072aer123,lp5d532072aer95],[15,105714088575,30017958330,29100937740,588898206600,640843069730,259724500650,450000000000,63162324705,337641997845,259724515650,398055091870,121252074085,3754872840,5194489813,220765757310,5194491813,10527053865]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer116,lp5d532072aer55,lp5d532072aer73,lp5d532072aer74,lp5d532072aer75,lp5d532072aer77,lp5d532072aer132,lp5d532072aer87,lp5d532072aer88,lp5d532072aer154,lp5d532072aer155,lp5d532072aer131,lp5d532072aer89,lp5d532072aer124,lp5d532072aer95],[12,84571270860,24014366664,23280750192,491896532532,535183920307,207779600520,360000000000,50529859764,311669532780,207779612520,316712576225,100464653810,3003898272,3462992942,176612605848,5194491813,8421643092]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer156,lp5d532072aer75,lp5d532072aer77,lp5d532072aer78,lp5d532072aer157,lp5d532072aer113,lp5d532072aer88,lp5d532072aer104,lp5d532072aer98,lp5d532072aer100,lp5d532072aer101,lp5d532072aer129,lp5d532072aer114,lp5d532072aer158,lp5d532072aer159],[1,7047605905,2001197222,564549893,30000000000,4210821647,100,9222030748,103889814260,20777966252,6749027432,250324856,1940062516,701803591,1731496771,87139404242,8657483855,4328736528]⟩,⟨[lp5d532072aer71,lp5d532072aer72,lp5d532072aer96,lp5d532072aer97,lp5d532072aer29,lp5d532072aer75,lp5d532072aer77,lp5d532072aer78,lp5d532072aer157,lp5d532072aer98,lp5d532072aer99,lp5d532072aer100,lp5d532072aer101,lp5d532072aer129,lp5d532072aer114,lp5d532072aer158,lp5d532072aer110,lp5d532072aer102],[1,7047605905,2001197222,33849012175,31167009672,30000000000,4210821647,1082184232,29999997000,250324856,-8401584813,1940062516,701803591,649312639,1863187970,3246563195,38958766340,60602448980]⟩,⟨[lp5d532072aer160,lp5d532072aer100,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer117,lp5d532072aer87,lp5d532072aer161,lp5d532072aer94,lp5d532072aer127,lp5d532072aer162,lp5d532072aer163,lp5d532072aer84,lp5d532072aer164],[3,6003591666,89999985000,13889862260,103889821260,89999992000,8000,12632464941,5194490613,88306302924,7791751668,21142817715,149119401694,-3472447565,750974568,103889814260,5820187548,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer117,lp5d532072aer87,lp5d532072aer127,lp5d532072aer162,lp5d532072aer163,lp5d532072aer166,lp5d532072aer167,lp5d532072aer164],[3,6003591666,5820187548,89999985000,13889862260,103889821260,89999992000,8000,12632464941,5194490613,88306302924,7791751668,-3472447565,750974568,103889814260,149119401694,-21142817715,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer117,lp5d532072aer87,lp5d532072aer127,lp5d532072aer162,lp5d532072aer163,lp5d532072aer168,lp5d532072aer169,lp5d532072aer164],[3,6003591666,5820187548,89999985000,13889862260,103889821260,89999992000,8000,12632464941,5194490613,88306302924,7791751668,-3472447565,750974568,103889814260,-142071795789,7047605905,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer117,lp5d532072aer87,lp5d532072aer127,lp5d532072aer162,lp5d532072aer163,lp5d532072aer170,lp5d532072aer171,lp5d532072aer164],[3,6003591666,5820187548,89999985000,13889862260,103889821260,89999992000,8000,12632464941,5194490613,88306302924,7791751668,-3472447565,750974568,103889814260,127976583979,21142817715,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer117,lp5d532072aer87,lp5d532072aer161,lp5d532072aer94,lp5d532072aer172,lp5d532072aer173,lp5d532072aer83,lp5d532072aer164,lp5d532072aer163],[3,5820187548,89999985000,13889862260,103889821260,89999992000,8000,12632464941,5194490613,88306302924,7791751668,21142817715,149119401694,5725371269,750974568,6003591666,2105410773,103889814260]⟩]
private theorem lp5d532072aek12:FQ.allOk 17 lp5d532072aec12=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec13:List FQ.C:=[⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer165,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer174,lp5d532072aer175,lp5d532072aer176,lp5d532072aer177,lp5d532072aer172,lp5d532072aer173,lp5d532072aer83,lp5d532072aer164,lp5d532072aer103,lp5d532072aer108,lp5d532072aer178],[1,7047605905,1940062516,29999998000,4210821647,1731496871,2597250556,3000,2000,4629941420,29999996000,1908457423,250324856,2001197222,701803591,29999986000,34629935420,21971073427]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer165,lp5d532072aer156,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer172,lp5d532072aer173,lp5d532072aer83,lp5d532072aer164,lp5d532072aer106,lp5d532072aer108,lp5d532072aer179,lp5d532072aer178],[3,21142817715,5820187548,89999985000,7000,89999992000,8000,12632464941,5194490613,7791751668,5725371269,750974568,6003591666,2105410773,89999952000,103889806260,103889814260,79803044541]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer74,lp5d532072aer180,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer133,lp5d532072aer87,lp5d532072aer174,lp5d532072aer181,lp5d532072aer178,lp5d532072aer182,lp5d532072aer183,lp5d532072aer184,lp5d532072aer185,lp5d532072aer103,lp5d532072aer89],[1,7047605905,4629935420,8000,30000000000,4210821647,1731496871,30000000000,17314967710,5000,-4629927420,26601014847,2001197222,1940062516,250324856,701803591,29999992000,14717717154]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer29,lp5d532072aer180,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer133,lp5d532072aer174,lp5d532072aer181,lp5d532072aer178,lp5d532072aer182,lp5d532072aer183,lp5d532072aer184,lp5d532072aer185,lp5d532072aer103,lp5d532072aer86,lp5d532072aer108],[1,7047605905,4629935420,8000,30000000000,4210821647,1731496871,34629935420,4629940420,-4629927420,26601014847,2001197222,1940062516,250324856,701803591,25370056580,2597250556,34629935420]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer113,lp5d532072aer186,lp5d532072aer181,lp5d532072aer178,lp5d532072aer182,lp5d532072aer183,lp5d532072aer184,lp5d532072aer185,lp5d532072aer114,lp5d532072aer187],[1,7047605905,29999995000,4629943420,34629940420,30000000000,4210821647,1731496871,8000,34629935420,-4629927420,26601014847,2001197222,1940062516,250324856,701803591,39824444532,2597250556]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer156,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer181,lp5d532072aer178,lp5d532072aer182,lp5d532072aer183,lp5d532072aer184,lp5d532072aer185,lp5d532072aer106,lp5d532072aer108,lp5d532072aer188],[3,21142817715,89999985000,7000,89999992000,8000,12632464941,5194490613,7791751668,-13889790260,79803044541,6003591666,5820187548,750974568,2105410773,89999952000,103889806260,103889814260]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer189,lp5d532072aer178,lp5d532072aer152,lp5d532072aer83,lp5d532072aer190,lp5d532072aer164,lp5d532072aer191,lp5d532072aer108],[1,7047605905,1940062516,29999995000,150000000000,59999997000,30000000000,4210821647,1731496871,2597250556,89999992000,26601014847,13842516145,2001197222,250324856,701803591,64629935420,34629935420]⟩]
private theorem lp5d532072aek13:FQ.allOk 17 lp5d532072aec13=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec14:List FQ.C:=[⟨[lp5d532072aer160,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer192,lp5d532072aer117,lp5d532072aer87,lp5d532072aer193,lp5d532072aer113,lp5d532072aer161,lp5d532072aer94,lp5d532072aer194,lp5d532072aer195,lp5d532072aer163,lp5d532072aer196],[1,2001197222,1940062516,28533937457,76986610420,105520549877,30000000000,4210821647,1466057543,7444563163,473735932,1466057543,22901485076,7047605905,27360428434,88479776,250324856,23456918688,701803591]⟩,⟨[lp5d532072aer160,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer193,lp5d532072aer161,lp5d532072aer94,lp5d532072aer198,lp5d532072aer195,lp5d532072aer199,lp5d532072aer196],[3,6003591666,5820187548,89999985000,69297760532,41555932704,27703953136,69222029148,20777970852,12632464941,5194490613,7791751668,34629935420,21142817715,66007550286,4663610157,750974568,62333888556,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer100,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer193,lp5d532072aer161,lp5d532072aer94,lp5d532072aer127,lp5d532072aer162,lp5d532072aer199,lp5d532072aer84,lp5d532072aer164],[3,6003591666,89999985000,69297760532,41555932704,27703953136,69222029148,20777970852,12632464941,5194490613,7791751668,34629935420,21142817715,66007550286,6916533861,750974568,62333888556,5820187548,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer193,lp5d532072aer127,lp5d532072aer162,lp5d532072aer199,lp5d532072aer166,lp5d532072aer167,lp5d532072aer164],[3,6003591666,5820187548,89999985000,69297760532,41555932704,27703953136,69222029148,20777970852,12632464941,5194490613,7791751668,34629935420,6916533861,750974568,62333888556,66007550286,-21142817715,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer193,lp5d532072aer127,lp5d532072aer162,lp5d532072aer199,lp5d532072aer168,lp5d532072aer169,lp5d532072aer164],[3,6003591666,5820187548,89999985000,69297760532,41555932704,27703953136,69222029148,20777970852,12632464941,5194490613,7791751668,34629935420,6916533861,750974568,62333888556,-58959944381,7047605905,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer193,lp5d532072aer127,lp5d532072aer162,lp5d532072aer199,lp5d532072aer170,lp5d532072aer171,lp5d532072aer164],[3,6003591666,5820187548,89999985000,69297760532,41555932704,27703953136,69222029148,20777970852,12632464941,5194490613,7791751668,34629935420,6916533861,750974568,62333888556,44864732571,21142817715,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer173,lp5d532072aer152,lp5d532072aer83,lp5d532072aer164,lp5d532072aer199,lp5d532072aer108,lp5d532072aer200,lp5d532072aer167],[1,1940062516,29999995000,11555941704,13851977568,20777962852,23074009716,6925990284,4210821647,1731496871,2597250556,250324856,1554536719,2001197222,701803591,20777962852,34629935420,-22002516762,-7047605905]⟩,⟨[lp5d532072aer160,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer173,lp5d532072aer152,lp5d532072aer83,lp5d532072aer164,lp5d532072aer199,lp5d532072aer108,lp5d532072aer168,lp5d532072aer169],[3,5820187548,89999985000,34667825112,41555932704,62333888556,69222029148,20777970852,12632464941,5194490613,7791751668,750974568,4663610157,6003591666,2105410773,62333888556,103889806260,-58959944381,7047605905]⟩,⟨[lp5d532072aer160,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer173,lp5d532072aer152,lp5d532072aer83,lp5d532072aer164,lp5d532072aer199,lp5d532072aer108,lp5d532072aer170,lp5d532072aer171],[1,1940062516,29999995000,11555941704,13851977568,20777962852,23074009716,6925990284,4210821647,1731496871,2597250556,250324856,1554536719,2001197222,701803591,20777962852,34629935420,14954910857,7047605905]⟩,⟨[lp5d532072aer160,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer117,lp5d532072aer161,lp5d532072aer172,lp5d532072aer173,lp5d532072aer83,lp5d532072aer164,lp5d532072aer199,lp5d532072aer201,lp5d532072aer202,lp5d532072aer179],[2,3880125032,53506863610,72607869900,2646608404,27509686126,32490313874,8421643294,2164368464,56273618060,14095211810,558012689,500649712,4002394444,1403607182,19553408942,26046535332,1298625278,36670861270]⟩,⟨[lp5d532072aer160,lp5d532072aer165,lp5d532072aer156,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer173,lp5d532072aer152,lp5d532072aer83,lp5d532072aer164,lp5d532072aer199,lp5d532072aer106,lp5d532072aer203,lp5d532072aer108,lp5d532072aer200,lp5d532072aer167],[1,1940062516,29999995000,13851977568,23074009716,6925990284,4210821647,1731496871,2597250556,250324856,1554536719,2001197222,701803591,20777962852,-11555941704,-20777962852,34629935420,-22002516762,-7047605905]⟩,⟨[lp5d532072aer160,lp5d532072aer165,lp5d532072aer156,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer173,lp5d532072aer152,lp5d532072aer83,lp5d532072aer164,lp5d532072aer199,lp5d532072aer106,lp5d532072aer203,lp5d532072aer108,lp5d532072aer168,lp5d532072aer169],[3,5820187548,89999985000,41555932704,69222029148,20777970852,12632464941,5194490613,7791751668,750974568,4663610157,6003591666,2105410773,62333888556,-34667825112,-62333888556,103889806260,-58959944381,7047605905]⟩,⟨[lp5d532072aer160,lp5d532072aer165,lp5d532072aer156,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer173,lp5d532072aer152,lp5d532072aer83,lp5d532072aer164,lp5d532072aer199,lp5d532072aer106,lp5d532072aer203,lp5d532072aer108,lp5d532072aer170,lp5d532072aer171],[1,1940062516,29999995000,13851977568,23074009716,6925990284,4210821647,1731496871,2597250556,250324856,1554536719,2001197222,701803591,20777962852,-11555941704,-20777962852,34629935420,14954910857,7047605905]⟩,⟨[lp5d532072aer160,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer192,lp5d532072aer117,lp5d532072aer87,lp5d532072aer193,lp5d532072aer161,lp5d532072aer176,lp5d532072aer177,lp5d532072aer204,lp5d532072aer173,lp5d532072aer154,lp5d532072aer164],[1,2001197222,1940062516,20117959135,25407899872,53676400001,30000000000,4210821647,1731496871,24240943695,2597250556,1731496871,7047605905,19553408942,8150538994,20777970452,250324856,5371452165,701803591]⟩,⟨[lp5d532072aer160,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer192,lp5d532072aer117,lp5d532072aer87,lp5d532072aer193,lp5d532072aer161,lp5d532072aer176,lp5d532072aer177,lp5d532072aer204,lp5d532072aer205,lp5d532072aer101,lp5d532072aer164],[1,2001197222,1940062516,20117959135,25407899872,53676400001,30000000000,4210821647,1731496871,24240943695,2597250556,1731496871,7047605905,19553408942,8150538994,20777970452,4620477597,250324856,701803591]⟩,⟨[lp5d532072aer160,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer192,lp5d532072aer117,lp5d532072aer87,lp5d532072aer193,lp5d532072aer161,lp5d532072aer176,lp5d532072aer177,lp5d532072aer204,lp5d532072aer206,lp5d532072aer162,lp5d532072aer164],[1,2001197222,1940062516,20117959135,25407899872,53676400001,30000000000,4210821647,1731496871,24240943695,2597250556,1731496871,7047605905,19553408942,8150538994,20777970452,4620477597,250324856,701803591]⟩]
private theorem lp5d532072aek14:FQ.allOk 18 lp5d532072aec14=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec15:List FQ.C:=[⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer117,lp5d532072aer87,lp5d532072aer94,lp5d532072aer181,lp5d532072aer83,lp5d532072aer207,lp5d532072aer208,lp5d532072aer209,lp5d532072aer210,lp5d532072aer211],[3,21142817715,89999985000,13889862260,103889821260,89999992000,8000,12632464941,5194490613,88306302924,7791751668,127976583979,-13889790260,6003591666,5820187548,750974568,51944907130,51944907130,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer117,lp5d532072aer87,lp5d532072aer94,lp5d532072aer181,lp5d532072aer212,lp5d532072aer84,lp5d532072aer213,lp5d532072aer209,lp5d532072aer214,lp5d532072aer215],[3,21142817715,89999985000,13889862260,103889821260,89999992000,8000,12632464941,5194490613,88306302924,7791751668,127976583979,-13889790260,6003591666,5820187548,750974568,51944907130,51944907130,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer117,lp5d532072aer87,lp5d532072aer181,lp5d532072aer178,lp5d532072aer212,lp5d532072aer216,lp5d532072aer184,lp5d532072aer209,lp5d532072aer217,lp5d532072aer218],[3,21142817715,89999985000,13889862260,103889821260,89999992000,8000,12632464941,5194490613,88306302924,7791751668,-13889790260,79803044541,6003591666,5820187548,750974568,51944907130,51944907130,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer117,lp5d532072aer87,lp5d532072aer181,lp5d532072aer178,lp5d532072aer182,lp5d532072aer183,lp5d532072aer184,lp5d532072aer209,lp5d532072aer185,lp5d532072aer217],[3,21142817715,89999985000,13889862260,103889821260,89999992000,8000,12632464941,5194490613,88306302924,7791751668,-13889790260,79803044541,6003591666,5820187548,750974568,51944907130,2105410773,51944907130]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer156,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer113,lp5d532072aer181,lp5d532072aer178,lp5d532072aer182,lp5d532072aer183,lp5d532072aer184,lp5d532072aer185,lp5d532072aer103,lp5d532072aer202,lp5d532072aer114,lp5d532072aer201,lp5d532072aer219],[1,7047605905,21342511145,20777966252,30000000000,4210821647,100,103889814260,30000008000,26601014847,2001197222,1940062516,250324856,701803591,9222030748,1731496771,77917373494,8657483855,4328736528]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer193,lp5d532072aer94,lp5d532072aer220,lp5d532072aer221,lp5d532072aer222,lp5d532072aer95,lp5d532072aer215],[3,21142817715,6003591666,5820187548,69222014148,69297760532,41555932704,6925982284,48444058296,12632464941,5194490613,7791751668,34629935420,44864732571,20777970852,-62333888556,6916533861,750974568,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer193,lp5d532072aer94,lp5d532072aer220,lp5d532072aer221,lp5d532072aer223,lp5d532072aer83,lp5d532072aer207,lp5d532072aer224,lp5d532072aer218],[3,21142817715,69222014148,69297760532,41555932704,6925982284,48444058296,12632464941,5194490613,7791751668,34629935420,44864732571,20777970852,-62333888556,6916533861,6003591666,5820187548,750974568,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer100,lp5d532072aer156,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer174,lp5d532072aer220,lp5d532072aer221,lp5d532072aer178,lp5d532072aer225,lp5d532072aer84,lp5d532072aer226,lp5d532072aer211,lp5d532072aer227,lp5d532072aer108,lp5d532072aer103],[1,7047605905,2001197222,29999996000,29999992000,4210821647,1731496871,2597250556,5000,4000,-4000,26601006847,-1157481855,1940062516,250324856,701803591,34629931420,34629935420,29999976000]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer100,lp5d532072aer156,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer94,lp5d532072aer221,lp5d532072aer225,lp5d532072aer84,lp5d532072aer226,lp5d532072aer211,lp5d532072aer108,lp5d532072aer106,lp5d532072aer203],[1,7047605905,2001197222,29999995000,13851977568,23074009716,6925990284,4210821647,1731496871,2597250556,14954910857,-20777962852,2305511287,1940062516,250324856,701803591,34629935420,-11555941704,-20777962852]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer100,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer117,lp5d532072aer94,lp5d532072aer221,lp5d532072aer225,lp5d532072aer84,lp5d532072aer226,lp5d532072aer211,lp5d532072aer86,lp5d532072aer201],[1,7047605905,2001197222,29999995000,11555941704,13851977568,23074009716,6925990284,4210821647,1731496871,34629935420,14954910857,-20777962852,2305511287,1940062516,250324856,701803591,2597250556,20777962852]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer165,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer192,lp5d532072aer174,lp5d532072aer228,lp5d532072aer221,lp5d532072aer178,lp5d532072aer229,lp5d532072aer83,lp5d532072aer101,lp5d532072aer202,lp5d532072aer164,lp5d532072aer230,lp5d532072aer108],[3,21142817715,5820187548,59990802651,101470984975,90000000000,12632464941,3246552696,48519808676,47616229697,155834931372,201007988497,-29444936127,6003591666,750974568,1947937917,2105410773,77917321698,84410427090]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer165,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer192,lp5d532072aer117,lp5d532072aer174,lp5d532072aer221,lp5d532072aer231,lp5d532072aer178,lp5d532072aer229,lp5d532072aer83,lp5d532072aer101,lp5d532072aer202,lp5d532072aer164,lp5d532072aer232],[5,35238029525,9700312580,99984671085,105630002029,150000000000,21054108235,5410921160,140684045150,144354654056,21643737135,47616229697,366757467293,-49074893545,10005986110,1251624280,3246563195,3509017955,177478432527]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer165,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer87,lp5d532072aer221,lp5d532072aer178,lp5d532072aer229,lp5d532072aer83,lp5d532072aer101,lp5d532072aer89,lp5d532072aer233,lp5d532072aer234,lp5d532072aer235,lp5d532072aer164,lp5d532072aer236],[3,21142817715,5820187548,1184343925164,1140454098904,90000000000,12632464941,51944903130,519449103300,1118701251141,-211252088085,6003591666,750974568,44153151462,177779649520,133889817260,20777963652,2105410773,36361436691]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer165,lp5d532072aer55,lp5d532072aer75,lp5d532072aer82,lp5d532072aer87,lp5d532072aer174,lp5d532072aer221,lp5d532072aer178,lp5d532072aer229,lp5d532072aer83,lp5d532072aer101,lp5d532072aer89,lp5d532072aer233,lp5d532072aer235,lp5d532072aer164,lp5d532072aer230,lp5d532072aer237],[4,28190423620,7760250064,25445737164,120000000000,16843286588,69259870840,145445725164,135621319131,377646697650,-39259872840,8004788888,1001299424,58870868616,2898462549,3462993742,2807214364,268344167713,98092919162]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer165,lp5d532072aer156,lp5d532072aer75,lp5d532072aer82,lp5d532072aer87,lp5d532072aer221,lp5d532072aer178,lp5d532072aer229,lp5d532072aer83,lp5d532072aer101,lp5d532072aer89,lp5d532072aer233,lp5d532072aer234,lp5d532072aer164,lp5d532072aer238,lp5d532072aer103,lp5d532072aer239],[1,7047605905,1940062516,41543307640,30000000000,4210821647,17314967710,-11543309140,3514396567,-1157483855,2001197222,250324856,14717717154,11543315640,1500,701803591,1731496871,29999995500,23086626280]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer165,lp5d532072aer156,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer91,lp5d532072aer221,lp5d532072aer240,lp5d532072aer178,lp5d532072aer229,lp5d532072aer83,lp5d532072aer101,lp5d532072aer235,lp5d532072aer164,lp5d532072aer106,lp5d532072aer203,lp5d532072aer108],[6,42285635430,11640375096,179999970000,356688365426,180000000000,25264929882,15583503336,69259894840,138519777680,298125878762,-58889809260,12007183332,1501949136,5194490613,4210821546,-730767494146,17314988710,207779612520]⟩]
private theorem lp5d532072aek15:FQ.allOk 18 lp5d532072aec15=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec16:List FQ.C:=[⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer165,lp5d532072aer156,lp5d532072aer75,lp5d532072aer82,lp5d532072aer87,lp5d532072aer228,lp5d532072aer221,lp5d532072aer231,lp5d532072aer178,lp5d532072aer229,lp5d532072aer83,lp5d532072aer101,lp5d532072aer89,lp5d532072aer241,lp5d532072aer242,lp5d532072aer164,lp5d532072aer103],[6,42285635430,11640375096,827579824754,180000000000,25264929882,103889806260,121204776970,311669424780,12000,298125878762,-58889809260,12007183332,1501949136,88306302924,187001677068,5194490613,4210821546,470891471328]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer165,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer87,lp5d532072aer174,lp5d532072aer228,lp5d532072aer221,lp5d532072aer178,lp5d532072aer229,lp5d532072aer83,lp5d532072aer101,lp5d532072aer89,lp5d532072aer243,lp5d532072aer244,lp5d532072aer164],[3,21142817715,5820187548,408671110848,199084292873,90000000000,12632464941,51944903130,299586808975,129862269325,363614360910,287582689061,-55417357695,6003591666,750974568,44153151462,51944900130,5194490613,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer75,lp5d532072aer82,lp5d532072aer87,lp5d532072aer174,lp5d532072aer228,lp5d532072aer221,lp5d532072aer178,lp5d532072aer229,lp5d532072aer83,lp5d532072aer101,lp5d532072aer89,lp5d532072aer243,lp5d532072aer244,lp5d532072aer164],[3,21142817715,5820187548,199084292873,408671110848,90000000000,12632464941,51944903130,498671101848,129862269325,363614360910,287582689061,-55417357695,6003591666,750974568,44153151462,51944900130,5194490613,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer192,lp5d532072aer193,lp5d532072aer228,lp5d532072aer221,lp5d532072aer240,lp5d532072aer178,lp5d532072aer206,lp5d532072aer245,lp5d532072aer202,lp5d532072aer164],[3,21142817715,6003591666,5820187548,27233144558,202839235263,178127602681,90000000000,12632464941,3246552696,28136809030,49780598161,134191227734,21643703638,149063107365,29444936127,750974568,1947937917,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer87,lp5d532072aer221,lp5d532072aer240,lp5d532072aer178,lp5d532072aer206,lp5d532072aer245,lp5d532072aer89,lp5d532072aer234,lp5d532072aer235,lp5d532072aer164],[6,42285635430,12007183332,11640375096,145369992580,696137516726,374003354136,180000000000,25264929882,103889806260,69259894840,121204788970,298125878762,58889809260,1501949136,88306302924,17314988710,5194490613,4210821546]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer75,lp5d532072aer82,lp5d532072aer87,lp5d532072aer174,lp5d532072aer228,lp5d532072aer221,lp5d532072aer231,lp5d532072aer178,lp5d532072aer206,lp5d532072aer245,lp5d532072aer89,lp5d532072aer241,lp5d532072aer242,lp5d532072aer164],[6,42285635430,12007183332,11640375096,670616000978,180000000000,25264929882,103889806260,313927647552,121204776970,311669424780,12000,298125878762,58889809260,1501949136,88306302924,30037853292,5194490613,4210821546]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer100,lp5d532072aer165,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer87,lp5d532072aer174,lp5d532072aer228,lp5d532072aer221,lp5d532072aer178,lp5d532072aer206,lp5d532072aer245,lp5d532072aer89,lp5d532072aer243,lp5d532072aer244,lp5d532072aer164],[3,21142817715,6003591666,5820187548,408671110848,199084292873,90000000000,12632464941,51944903130,299586808975,129862269325,363614360910,287582689061,55417357695,750974568,44153151462,51944900130,5194490613,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer75,lp5d532072aer82,lp5d532072aer87,lp5d532072aer174,lp5d532072aer228,lp5d532072aer221,lp5d532072aer178,lp5d532072aer206,lp5d532072aer245,lp5d532072aer89,lp5d532072aer243,lp5d532072aer244,lp5d532072aer164],[3,21142817715,6003591666,5820187548,199084292873,408671110848,90000000000,12632464941,51944903130,498671101848,129862269325,363614360910,287582689061,55417357695,750974568,44153151462,51944900130,5194490613,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer192,lp5d532072aer193,lp5d532072aer228,lp5d532072aer221,lp5d532072aer240,lp5d532072aer178,lp5d532072aer162,lp5d532072aer246,lp5d532072aer202,lp5d532072aer164],[3,21142817715,6003591666,5820187548,27233144558,202839235263,178127602681,90000000000,12632464941,3246552696,28136809030,49780598161,134191227734,21643703638,149063107365,750974568,29444936127,1947937917,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer87,lp5d532072aer221,lp5d532072aer240,lp5d532072aer178,lp5d532072aer162,lp5d532072aer246,lp5d532072aer89,lp5d532072aer234,lp5d532072aer235,lp5d532072aer164],[6,42285635430,12007183332,11640375096,145369992580,696137516726,374003354136,180000000000,25264929882,103889806260,69259894840,121204788970,298125878762,1501949136,58889809260,88306302924,17314988710,5194490613,4210821546]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer75,lp5d532072aer82,lp5d532072aer87,lp5d532072aer174,lp5d532072aer228,lp5d532072aer221,lp5d532072aer231,lp5d532072aer178,lp5d532072aer162,lp5d532072aer246,lp5d532072aer89,lp5d532072aer241,lp5d532072aer242,lp5d532072aer164],[6,42285635430,12007183332,11640375096,670616000978,180000000000,25264929882,103889806260,313927647552,121204776970,311669424780,12000,298125878762,1501949136,58889809260,88306302924,30037853292,5194490613,4210821546]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer100,lp5d532072aer165,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer87,lp5d532072aer174,lp5d532072aer228,lp5d532072aer221,lp5d532072aer178,lp5d532072aer162,lp5d532072aer246,lp5d532072aer89,lp5d532072aer243,lp5d532072aer244,lp5d532072aer164],[3,21142817715,6003591666,5820187548,408671110848,199084292873,90000000000,12632464941,51944903130,299586808975,129862269325,363614360910,287582689061,750974568,55417357695,44153151462,51944900130,5194490613,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer75,lp5d532072aer82,lp5d532072aer87,lp5d532072aer174,lp5d532072aer228,lp5d532072aer221,lp5d532072aer178,lp5d532072aer162,lp5d532072aer246,lp5d532072aer89,lp5d532072aer243,lp5d532072aer244,lp5d532072aer164],[3,21142817715,6003591666,5820187548,199084292873,408671110848,90000000000,12632464941,51944903130,498671101848,129862269325,363614360910,287582689061,750974568,55417357695,44153151462,51944900130,5194490613,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer193,lp5d532072aer228,lp5d532072aer220,lp5d532072aer221,lp5d532072aer200,lp5d532072aer167,lp5d532072aer224,lp5d532072aer247],[3,6003591666,5820187548,71527525435,20882023505,48472466565,13842516145,76110193740,12632464941,5194490613,7791751668,34629935420,11527556435,6944903130,-20834685390,-29119369694,-21142817715,750974568,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer193,lp5d532072aer228,lp5d532072aer220,lp5d532072aer221,lp5d532072aer168,lp5d532072aer169,lp5d532072aer224,lp5d532072aer247],[3,6003591666,5820187548,71527525435,20882023505,48472466565,13842516145,76110193740,12632464941,5194490613,7791751668,34629935420,11527556435,6944903130,-20834685390,-22071763789,7047605905,750974568,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer100,lp5d532072aer165,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer193,lp5d532072aer228,lp5d532072aer220,lp5d532072aer221,lp5d532072aer170,lp5d532072aer171,lp5d532072aer224,lp5d532072aer247],[3,6003591666,5820187548,71527525435,20882023505,48472466565,13842516145,76110193740,12632464941,5194490613,7791751668,34629935420,11527556435,6944903130,-20834685390,7976551979,21142817715,750974568,2105410773]⟩]
private theorem lp5d532072aek16:FQ.allOk 18 lp5d532072aec16=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec17:List FQ.C:=[⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer193,lp5d532072aer94,lp5d532072aer181,lp5d532072aer83,lp5d532072aer207,lp5d532072aer208,lp5d532072aer248,lp5d532072aer249,lp5d532072aer211],[3,21142817715,89999985000,69297760532,41555932704,27703953136,69222029148,20777970852,12632464941,5194490613,7791751668,34629935420,44864732571,27666135444,6003591666,5820187548,750974568,15583472139,15583472139,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer193,lp5d532072aer94,lp5d532072aer181,lp5d532072aer212,lp5d532072aer84,lp5d532072aer213,lp5d532072aer248,lp5d532072aer250,lp5d532072aer215],[3,21142817715,89999985000,69297760532,41555932704,27703953136,69222029148,20777970852,12632464941,5194490613,7791751668,34629935420,44864732571,27666135444,6003591666,5820187548,750974568,15583472139,15583472139,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer193,lp5d532072aer94,lp5d532072aer181,lp5d532072aer212,lp5d532072aer216,lp5d532072aer184,lp5d532072aer248,lp5d532072aer251,lp5d532072aer218],[3,21142817715,89999985000,69297760532,41555932704,27703953136,69222029148,20777970852,12632464941,5194490613,7791751668,34629935420,44864732571,27666135444,6003591666,5820187548,750974568,15583472139,15583472139,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer72,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer133,lp5d532072aer193,lp5d532072aer94,lp5d532072aer181,lp5d532072aer252,lp5d532072aer253,lp5d532072aer184,lp5d532072aer248,lp5d532072aer185],[3,21142817715,64935365500,39220217132,31530084904,12665181436,74234953048,15765046952,12632464941,5194490613,7791751668,25064619500,34629935420,14787189171,17640287644,6003591666,5820187548,750974568,11823779214,2105410773]⟩,⟨[lp5d532072aer160,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer117,lp5d532072aer87,lp5d532072aer161,lp5d532072aer181,lp5d532072aer254,lp5d532072aer255,lp5d532072aer166,lp5d532072aer256,lp5d532072aer257,lp5d532072aer209,lp5d532072aer217,lp5d532072aer258],[3,89999985000,13889862260,103889821260,89999992000,8000,12632464941,5194490613,88306302924,7791751668,21142817715,-13889790260,6003591666,5820187548,14489871030,2105410773,750974568,49691983426,33657382666,2252923704]⟩,⟨[lp5d532072aer160,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer133,lp5d532072aer87,lp5d532072aer113,lp5d532072aer186,lp5d532072aer259,lp5d532072aer174,lp5d532072aer181,lp5d532072aer255,lp5d532072aer166,lp5d532072aer256,lp5d532072aer257,lp5d532072aer260,lp5d532072aer261,lp5d532072aer258,lp5d532072aer167],[1,27809389160,30000000000,4210821647,1731496871,4629943420,2597250556,8000,937383444,27560659420,2190607840,-4629927420,1940062516,4829957010,701803591,250324856,2001197222,3343669698,750974568,-7047605905]⟩,⟨[lp5d532072aer160,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer117,lp5d532072aer87,lp5d532072aer181,lp5d532072aer255,lp5d532072aer256,lp5d532072aer257,lp5d532072aer260,lp5d532072aer261,lp5d532072aer258,lp5d532072aer168,lp5d532072aer169,lp5d532072aer262],[3,89999985000,13889862260,103889821260,89999992000,8000,12632464941,5194490613,88306302924,7791751668,-13889790260,5820187548,2105410773,750974568,6003591666,10031009094,51944907130,-7442265125,7047605905,49691983426]⟩,⟨[lp5d532072aer160,lp5d532072aer74,lp5d532072aer180,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer133,lp5d532072aer87,lp5d532072aer174,lp5d532072aer181,lp5d532072aer255,lp5d532072aer263,lp5d532072aer264,lp5d532072aer265,lp5d532072aer168,lp5d532072aer169,lp5d532072aer260,lp5d532072aer261,lp5d532072aer103,lp5d532072aer89],[3,13889806260,24000,90000000000,12632464941,5194490613,90000000000,51944903130,15000,-13889782260,5820187548,2105410773,750974568,4210821546,-7442265125,7047605905,6003591666,8073111252,89999976000,44153151462]⟩,⟨[lp5d532072aer160,lp5d532072aer29,lp5d532072aer180,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer133,lp5d532072aer174,lp5d532072aer181,lp5d532072aer255,lp5d532072aer263,lp5d532072aer264,lp5d532072aer265,lp5d532072aer168,lp5d532072aer169,lp5d532072aer260,lp5d532072aer261,lp5d532072aer103,lp5d532072aer86,lp5d532072aer108],[3,13889806260,24000,90000000000,12632464941,5194490613,103889806260,13889821260,-13889782260,5820187548,2105410773,750974568,4210821546,-7442265125,7047605905,6003591666,8073111252,76110169740,7791751668,103889806260]⟩,⟨[lp5d532072aer160,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer113,lp5d532072aer186,lp5d532072aer181,lp5d532072aer255,lp5d532072aer263,lp5d532072aer264,lp5d532072aer265,lp5d532072aer168,lp5d532072aer169,lp5d532072aer260,lp5d532072aer261,lp5d532072aer114,lp5d532072aer187],[3,89999985000,13889830260,103889821260,90000000000,12632464941,5194490613,24000,103889806260,-13889782260,5820187548,2105410773,750974568,4210821546,-7442265125,7047605905,6003591666,8073111252,119473333596,7791751668]⟩,⟨[lp5d532072aer160,lp5d532072aer156,lp5d532072aer73,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer181,lp5d532072aer255,lp5d532072aer263,lp5d532072aer264,lp5d532072aer265,lp5d532072aer168,lp5d532072aer169,lp5d532072aer260,lp5d532072aer261,lp5d532072aer106,lp5d532072aer108,lp5d532072aer188],[3,89999985000,7000,89999992000,8000,12632464941,5194490613,7791751668,-13889790260,5820187548,2105410773,750974568,4210821546,-7442265125,7047605905,6003591666,8073111252,89999952000,103889806260,103889814260]⟩,⟨[lp5d532072aer160,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer133,lp5d532072aer87,lp5d532072aer113,lp5d532072aer186,lp5d532072aer259,lp5d532072aer161,lp5d532072aer174,lp5d532072aer181,lp5d532072aer255,lp5d532072aer256,lp5d532072aer257,lp5d532072aer260,lp5d532072aer261,lp5d532072aer258,lp5d532072aer171],[1,27809389160,30000000000,4210821647,1731496871,4629943420,2597250556,8000,937383444,27560659420,2217648895,2190607840,-4629927420,1940062516,701803591,250324856,2001197222,3343669698,750974568,4829957010]⟩]
private theorem lp5d532072aek17:FQ.allOk 19 lp5d532072aec17=true:=by decide +kernel
@[reducible] private noncomputable def lp5d532072aec18:List FQ.C:=[⟨[lp5d532072aer160,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer193,lp5d532072aer161,lp5d532072aer181,lp5d532072aer207,lp5d532072aer252,lp5d532072aer253,lp5d532072aer166,lp5d532072aer263,lp5d532072aer266,lp5d532072aer248,lp5d532072aer267],[3,89999985000,69297760532,41555932704,27703953136,69222029148,20777970852,12632464941,5194490613,7791751668,34629935420,21142817715,27666135444,2704052325,6003591666,3116135223,66007550286,2105410773,750974568,13330548435,2252923704]⟩,⟨[lp5d532072aer160,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer193,lp5d532072aer161,lp5d532072aer181,lp5d532072aer252,lp5d532072aer253,lp5d532072aer268,lp5d532072aer166,lp5d532072aer263,lp5d532072aer266,lp5d532072aer248,lp5d532072aer269],[21,629999895000,474268114424,323340156828,161479044052,495370413336,134629586664,88427254587,36361434291,54542261676,242409547940,147999724005,172030529508,30755084340,40741312836,11270057322,505317689202,14737875411,5256821976,100972147998,27040523250]⟩,⟨[lp5d532072aer160,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer193,lp5d532072aer161,lp5d532072aer181,lp5d532072aer252,lp5d532072aer253,lp5d532072aer166,lp5d532072aer270,lp5d532072aer257,lp5d532072aer269,lp5d532072aer271,lp5d532072aer248],[3,89999985000,67288734904,47583009588,21676876252,71231054776,18768945224,12632464941,5194490613,7791751668,34629935420,21142817715,23648084188,6003591666,5820187548,70796682702,2105410773,750974568,5022564070,811742524,14076702918]⟩,⟨[lp5d532072aer160,lp5d532072aer156,lp5d532072aer55,lp5d532072aer73,lp5d532072aer197,lp5d532072aer75,lp5d532072aer76,lp5d532072aer82,lp5d532072aer78,lp5d532072aer91,lp5d532072aer133,lp5d532072aer193,lp5d532072aer161,lp5d532072aer181,lp5d532072aer252,lp5d532072aer253,lp5d532072aer166,lp5d532072aer270,lp5d532072aer257,lp5d532072aer272,lp5d532072aer248],[3,79954856860,57243606764,37537881448,21676876252,71231054776,18768945224,12632464941,5194490613,7791751668,10045128140,34629935420,21142817715,23648084188,6003591666,5820187548,70796682702,2105410773,750974568,4210821546,14076702918]⟩,⟨[lp5d532072aer160,lp5d532072aer156,lp5d532072aer73,lp5d532072aer75,lp5d532072aer82,lp5d532072aer78,lp5d532072aer113,lp5d532072aer181,lp5d532072aer255,lp5d532072aer263,lp5d532072aer264,lp5d532072aer265,lp5d532072aer168,lp5d532072aer169,lp5d532072aer260,lp5d532072aer261,lp5d532072aer103,lp5d532072aer273,lp5d532072aer114,lp5d532072aer274,lp5d532072aer219],[3,64027533435,62333898756,90000000000,12632464941,300,311669442780,90000024000,5820187548,2105410773,750974568,4210821546,-7442265125,7047605905,6003591666,8073111252,27666092244,5194490313,233752120482,25972451565,12986209584]⟩]
private theorem lp5d532072aek18:FQ.allOk 20 lp5d532072aec18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x262:MixRules62 .aux 1024 ⟨30000003000,3000,-29999997000,4629935420,30000008000,-30000000000,4629927420,0,7047605905,5000,1731496871,2597250556,-26601014847,4210821647,2001197222,1940062516,250324856⟩ 701803591:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have fee73:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp5d532072aek7 0 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.so h.cz h.pay.pos un ezr z0x0 z0x1 z0x2 z0x3 d0x3 d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp5d532072aek7 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.cz h.pay.pos ut ez z0x0 z0x1 z0x2 z0x3 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp5d532072aek7 2 ζ h.q.hc h.q.hv.1 h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 un ezr kwz z0x0 z0x1 z0x2 z0x3 d0x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz h.pay.pos ut ez erz z0x0 z0x1 z0x2 z0x3 d0x3 d1x0 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz h.pay.pos ut ez erz z0x0 z0x1 z0x2 z0x3 d0x3 d1x0 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz h.pay.pos ut ez erz z0x0 z0x1 z0x2 z0x3 d0x3 d1x0 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 1 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.pos ut ez erz z0x0 z0x1 z0x2 z0x3 d0x3 d1x0 d1x1 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 2 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pos ut ez z0x0 z0x1 z0x2 z0x3 d0x3 d1x0 d1x1 d1x2 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp5d532072aek7 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.so h.pay.pos h.pay.pole.1 un ezr z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp5d532072aek6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp5d532072aek0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp5d532072aek0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.limit re ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp5d532072aek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp5d532072aek2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.floor ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut z0x0 z0x1 d1x0 d2x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp5d532072aek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp5d532072aek2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp5d532072aek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp5d532072aek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp5d532072aek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp5d532072aek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez z0x0 z0x1 d1x0 d2x1 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp5d532072aek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp5d532072aek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp5d532072aek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp5d532072aek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp5d532072aek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp5d532072aek2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp5d532072aek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp5d532072aek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp5d532072aek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp5d532072aek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez hz.hw z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp5d532072aek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp5d532072aek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez hz.hw z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp5d532072aek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp5d532072aek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp5d532072aek0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp5d532072aek2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp5d532072aek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp5d532072aek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez ezr z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp5d532072aek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp5d532072aek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp5d532072aek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp5d532072aek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp5d532072aek0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp5d532072aek2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp5d532072aek6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp5d532072aek0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp5d532072aek0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek11 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp5d532072aek6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp5d532072aek0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp5d532072aek0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av ezr erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek12 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek12 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek12 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek12 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek12 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp5d532072aek5 0 h.q.hv.1 ez kwz z0x0 d2x0)
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp5d532072aek7 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos ut z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 lp5d532072aek7 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d3x0 d4x0 d4x3 d4x5 ve
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp5d532072aek7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 lp5d532072aek7 7 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d3x1 d4x0 d4x5 ve
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp5d532072aek5 0 h.q.hv.1 ez kwz z0x0 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp5d532072aek7 8 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.so h.cz h.pay.pos ez z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact False.elim (FQ.f1 lp5d532072aek0 0 d1x0 d4x4)
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.modT (by decide) (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek12 9 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.pay.pos uv uk ez z0x0 z0x1 d0x1 d0x2 d1x1 d2x0 d2x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp5d532072aek7 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos uk ez z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp5d532072aek5 0 h.q.hv.1 ez kwz z0x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek12 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos uv z0x1 d0x0 d0x1 d0x2 d1x1 d2x0 d2x2 d3x0 d4x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp5d532072aek7 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.pay.pos um ut uk ez kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp5d532072aek7 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos um ut uk ez kwz z0x1 d0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·have fee73:=LocalBands73.low mix z0x0
   rcases hf with d0x0|d0x0
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek14 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ut av uk cm hg lf z0x1 d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek14 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek12 11 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp5d532072aek0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek12 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek12 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek12 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek14 2 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp5d532072aek0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek14 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek14 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek14 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp5d532072aek2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek12 15 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut cm hg z0x0 z0x2 d0x1 d1x2 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek13 0 ζ h.q.hc h.q.hX h.bi h.cz h.pay.pos h.pay.pole.1 ie ef gr her z0x0 z0x2 d0x1 d1x2 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek14 6 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek14 7 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek14 8 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d5x0 d5x1
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exact False.elim (FQ.f1 lp5d532072aek0 0 d4x1 d5x0)
        ·rcases step53 r (1025) with d6x0|d6x0
         ·exact False.elim (FQ.f4 lp5d532072aek3 0 hg hw d2x0 d4x2 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek14 9 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um cm z0x0 z0x2 d0x1 d1x2 d2x0 d4x2 d5x1 d6x0
      ·rcases step53 r (1025) with d4x0|d4x0
       ·exact False.elim (FQ.f5 lp5d532072aek4 0 hg d0x0 d2x0 d3x1 d3x3 d4x0)
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek13 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d0x1 d1x2 d3x0 d3x5 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek14 10 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek14 11 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek14 12 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
    ·exact False.elim (FQ.f3 lp5d532072aek2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp5d532072aek2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek14 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ut av cm gr her hw z0x2 d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek14 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ut av cm gr her hw z0x0 z0x2 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek14 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ut av cm gr her hw z0x0 z0x1 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp5d532072aek17 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek15 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut hg hk hL hX wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp5d532072aek1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp5d532072aek17 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek15 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp5d532072aek1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp5d532072aek17 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek15 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp5d532072aek1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f19 lp5d532072aek17 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 re av hg hk lmu xmu wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek15 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d4x0
      ·have d5x0:=d4x0
       have d5x1:=d4x1
       rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek13 2 ζ h.q.hc h.q.hr h.q.hK h.bi h.cz h.pay.pos re ut ie hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0
       ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek13 3 ζ h.q.hc h.q.hi h.q.hK h.bi h.cz h.pay.pos re ie hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0 d7x0
        ·rcases step53 T (7) with d8x0|d8x0
         ·rcases splitGap53 h.modT (by decide) (1) with d9x0|d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek15 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos uk hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x1 d7x0 d7x2 d9x0
          ·exact False.elim (FQ.f2 lp5d532072aek1 3 d7x0 d8x0 d9x0)
         ·rcases splitGap53 h.modT (by decide) (1) with d9x0|d9x0
          ·exact False.elim (FQ.f2 lp5d532072aek1 4 um d8x0 d9x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek13 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d2x2 d7x0 d9x0
     ·have vr:=hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek13 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d3x5 vr
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp5d532072aek18 0 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp5d532072aek18 1 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu2 xmu2 lmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp5d532072aek18 2 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp5d532072aek17 4 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut cm hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp5d532072aek18 3 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 re av cm hk lmu xmu g0x0 y2 y d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lp5d532072aek0 2 g0x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp5d532072aek17 5 ζ h.q.hv.2 h.bi h.cz h.pay.pos re ut uk ur ue ie hk xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp5d532072aek17 6 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp5d532072aek17 7 ζ h.q.hr h.q.hK h.bi h.cz h.pay.pos re ut ie hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d4x1 d5x0 d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp5d532072aek17 8 ζ h.q.hi h.q.hK h.bi h.cz h.pay.pos re ie hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d4x1 d5x0 d6x0 d7x0
          ·rcases step53 T (7) with d8x0|d8x0
           ·rcases splitGap53 h.modT (by decide) (1) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f20 lp5d532072aek18 4 ζ h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos uk hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d4x1 d5x0 d6x1 d7x0 d7x2 d9x0
            ·exact False.elim (FQ.f2 lp5d532072aek1 3 d7x0 d8x0 d9x0)
           ·rcases splitGap53 h.modT (by decide) (1) with d9x0|d9x0
            ·exact False.elim (FQ.f2 lp5d532072aek1 4 um d8x0 d9x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp5d532072aek17 9 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos uk ur hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d4x1 d7x0 d9x0
        ·have vr:=hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f19 lp5d532072aek17 10 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d4x1 d5x0 d5x5 vr
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp5d532072aek17 11 ζ h.q.hv.2 h.bi h.cz h.pay.pos re ut uk ur ue cm ie hk xmu2 y2 y d1x0 d1x1 d2x0 d3x1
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
  ·have both73:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 lp5d532072aek6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp5d532072aek6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (1023) with d1x0|d1x0
     ·exact False.elim (FQ.f8 lp5d532072aek6 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp5d532072aek13 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pos h.pay.pole.1 hw g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0
      ·exact False.elim (FQ.f8 lp5d532072aek6 6 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d2x2)
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek15 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d0x1
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek15 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 wax3 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (716) with d1x0|d1x0
     ·exact False.elim (FQ.f8 lp5d532072aek6 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek15 7 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.pay.pos h.pay.pole.1 ie la high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek15 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d0x2 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek15 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp5d532072aek0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lp5d532072aek5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d3x0)
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek15 10 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0
        ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lp5d532072aek5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d4x2 d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek15 11 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d5x0
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp5d532072aek5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
      ·rcases step53 p (3358) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek15 12 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 a (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek15 13 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek15 14 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d1x2 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek15 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d4x0 d4x1 d4x5
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek16 0 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0
      ·exact False.elim (FQ.f6 lp5d532072aek5 3 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek16 1 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek16 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp5d532072aek0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek16 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek16 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek16 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek16 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek16 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp5d532072aek0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek16 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek16 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek16 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek16 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek16 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek16 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av lm la high.eq g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek16 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av lm la high.eq g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 lp5d532072aek16 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av lm la high.eq g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x262
