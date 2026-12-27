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
private noncomputable def fg73r2:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def fg73r3:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def fg73r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def fg73r6:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r7:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r8:FQ.R:=.le (.v 0) (.sub (.v 1) (.mul (2) (.v 2)))
private noncomputable def fg73r9:FQ.R:=.le (.add (.sub (.v 1) (.mul (2) (.v 2))) (.k 1)) (.v 0)
private noncomputable def fg73r10:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 256))
private noncomputable def fg73r11:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 256))
private noncomputable def fg73r12:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fg73r13:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 256))
private noncomputable def fg73r14:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r15:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def fg73r16:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r17:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def fg73r18:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r19:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r20:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 115))
private noncomputable def fg73r21:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 0)) (.v 3))) (.mul (3) (.k 256))
private noncomputable def fg73r22:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fg73r23:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 2)) (.v 3))
private noncomputable def fg73r24:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r25:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def fg73r26:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 5)) (.v 4)) (.v 0))
private noncomputable def fg73r27:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r28:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fg73r29:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 102))
private noncomputable def fg73r30:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r31:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 1)) (.v 2))
private noncomputable def fg73r32:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 2)) (.v 4))) (.mul (4) (.k 256))
private noncomputable def fg73r33:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r34:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r35:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def fg73r36:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r37:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r38:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r39:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 2)) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fg73r40:FQ.R:=.le (.v 2) (.k 170)
private noncomputable def fg73r41:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 4))
private noncomputable def fg73r42:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def fg73r43:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 6)) (.v 5)) (.v 2))
private noncomputable def fg73r44:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r45:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def fg73r46:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r47:FQ.R:=.le (.v 0) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.mul (4) (.v 4)))
private noncomputable def fg73r48:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def fg73r49:FQ.R:=.le (.add (.v 5) (.v 4)) (.k 1)
private noncomputable def fg73r50:FQ.R:=.le (.sub (.v 3) (.v 6)) (.mul (2) (.k 85))
private noncomputable def fg73r51:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r52:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r53:FQ.R:=.le (.v 4) (.add (.v 5) (.v 1))
private noncomputable def fg73r54:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r55:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.v 7)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 1))) (.k 1))
private noncomputable def fg73r56:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r57:FQ.R:=.le (.sub (.mul (2) (.v 4)) (.mul (2) (.v 1))) (.v 7)
private noncomputable def fg73r58:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.k 256)
private noncomputable def fg73r59:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r60:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r61:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r62:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def fg73r63:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r64:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r65:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 256))
private noncomputable def fg73r66:FQ.R:=.le (.k 256) (.v 2)
private noncomputable def fg73r67:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r68:FQ.R:=.le (.add (.v 2) (.v 0)) (.k 1)
private noncomputable def fg73r69:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def fg73r70:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fg73r71:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r72:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 4))
private noncomputable def fg73r73:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def fg73r74:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r75:FQ.R:=.le (.v 4) (.k 204)
private noncomputable def fg73r76:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 6))) (.v 0)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r77:FQ.R:=.le (.add (.v 6) (.v 5)) (.k 1)
private noncomputable def fg73r78:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 1))) (.mul (4) (.k 256))
private noncomputable def fg73r79:FQ.R:=.le (.add (.sub (.mul (4) (.v 4)) (.mul (3) (.v 5))) (.v 6)) (.sub (.mul (2) (.v 7)) (.v 0))
private noncomputable def fg73r80:FQ.R:=.le (.v 7) (.k 165)
private noncomputable def fg73r81:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 0))) (.mul (5) (.k 256))
private noncomputable def fg73r82:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def fg73r83:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r84:FQ.R:=.eq (.v 1) (.k 256)
private noncomputable def fg73r85:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fg73r86:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 5)) (.mul (2) (.v 3)))
private noncomputable def fg73r87:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def fg73r88:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def fg73r89:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def fg73r90:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 114))
private noncomputable def fg73r91:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 0))
private noncomputable def fg73r92:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 6))) (.v 7)) (.sub (.mul (2) (.v 8)) (.v 2))
private noncomputable def fg73r93:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r94:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def fg73r95:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 0)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def fg73r96:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fg73r97:FQ.R:=.le (.v 0) (.k 230)
private noncomputable def fg73r98:FQ.R:=.le (.add (.v 6) (.v 5)) (.v 1)
private noncomputable def fg73r99:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fg73r100:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul (2) (.k 102))
private noncomputable def fg73r101:FQ.R:=.le (.k 256) (.v 8)
private noncomputable def fg73r102:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 8)) (.v 5)) (.v 6))
private noncomputable def fg73r103:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fg73r104:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 6)) (.v 4))) (.mul (4) (.k 256))
private noncomputable def fg73r105:FQ.R:=.le (.add (.v 0) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 2)) (.v 3)) (.mul (3) (.v 4))) (.mul (4) (.v 5))) (.v 1)) (.v 6)) (.v 4))
private noncomputable def fg73r106:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fg73r107:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fg73r108:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 89))
private noncomputable def fg73r109:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 8)) (.v 3))) (.mul (5) (.k 256))
private noncomputable def fg73r110:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.v 2)) (.v 3))) (.mul (15) (.v 3))) (.mul (42) (.v 4))) (.k 31)) (.mul (15) (.v 2))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 1)) (.k 1)) (.v 3)) (.v 2)))) (.mul (2) (.v 6))
private noncomputable def fg73r111:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 5))
private noncomputable def fg73r112:FQ.R:=.le (.add (.v 4) (.v 8)) (.k 1)
private noncomputable def fg73r113:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r114:FQ.R:=.eq (.v 7) (.k 256)
private noncomputable def fg73r115:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 5)) (.v 1)) (.v 3)) (.v 2))
private noncomputable def fg73r116:FQ.R:=.le (.v 6) (.k 798)
private noncomputable def fg73r117:FQ.R:=.le (.sub (.v 5) (.v 3)) (.mul (2) (.k 85))
private noncomputable def fg73r118:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 5)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def fg73r119:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.v 2)) (.v 3))) (.mul (15) (.v 3))) (.mul (42) (.v 4))) (.k 31)) (.mul (15) (.v 2))) (.mul (20) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 4))))) (.mul (2) (.v 6))
private noncomputable def fg73r120:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 0)
private noncomputable def fg73r121:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def fg73r122:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r123:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 1)) (.k 1)) (.v 3)) (.v 2)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def fg73r124:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 8)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def fg73r125:FQ.R:=.le (.v 6) (.k 834)
private noncomputable def fg73r126:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (116698754058240) (.sub (.v 0) (.v 1))) (.mul (116698754058240) (.v 1))) (.mul (-163014238865408) (.v 2))) (.mul (28474327631156) (.v 3))) (.mul (75488027568844) (.sub (.v 4) (.v 5)))) (.mul (-103962355200000) (.v 6))) (.mul (-19870122995404) (.sub (.v 7) (.v 5)))) (.mul (3232439136590) (.v 8))) (.mul (1898730650880) (.add (.v 9) (.mul (25) (.v 10))))) (.mul (-5353716519424) (.v 11))) (.mul (4052732598491) (.v 12))) (.mul (1061072330544) (.v 13))) (.mul (1784313757219) (.v 14))) (.mul (1321672277925) (.v 15))) (.k 0)
private noncomputable def fg73r127:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r128:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r129:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r130:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r131:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r132:FQ.R:=.le (.sub (.v 11) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def fg73r133:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r134:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r135:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r136:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r137:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r138:FQ.R:=.le (.sub (.v 11) (.k 2)) (.v 10)
private noncomputable def fg73r139:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 11) (.mul (2) (.v 5)))
private noncomputable def fg73r140:FQ.R:=.le (.mul (0) (.k 256)) (.v 15)
private noncomputable def fg73r141:FQ.R:=.le (.mul (0) (.k 256)) (.v 14)
private noncomputable def fg73r142:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r143:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r144:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r145:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r146:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 11))) (.mul (4) (.v 5))))
private noncomputable def fg73r147:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def fg73r148:FQ.R:=.le (.mul (-4) (.k 256)) (.v 13)
private noncomputable def fg73r149:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def fg73r150:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def fg73r151:FQ.R:=.le (.mul (-12) (.k 256)) (.v 13)
private noncomputable def fg73r152:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def fg73r153:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def fg73r154:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r155:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r156:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r157:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r158:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fg73r159:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def fg73r160:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r161:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def fg73r162:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r163:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r164:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def fg73r165:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 11))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r166:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 16)
private noncomputable def fg73r167:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def fg73r168:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def fg73r169:FQ.R:=.le (.v 16) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r170:FQ.R:=.le (.v 11) (.k 0)
private noncomputable def fg73r171:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul (2) (.v 7)))
private noncomputable def fg73r172:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r173:FQ.R:=.le (.mul (2) (.v 5)) (.v 11)
private noncomputable def fg73r174:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r175:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r176:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.v 16) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r177:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r178:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r179:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r180:FQ.R:=.le (.v 16) (.mul (2) (.v 4))
private noncomputable def fg73r181:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 16))
private noncomputable def fg73r182:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 16))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r183:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 16)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r184:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fg73r185:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 16))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 16)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r186:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r187:FQ.R:=.le (.mul (-8) (.k 256)) (.v 13)
private noncomputable def fg73r188:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def fg73r189:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (116698754058240) (.sub (.v 0) (.v 1))) (.mul (116698754058240) (.v 1))) (.mul (-163014238865408) (.v 2))) (.mul (28474327631156) (.v 3))) (.mul (75488027568844) (.sub (.v 4) (.v 5)))) (.mul (-103962355200000) (.v 6))) (.mul (-19870122995404) (.sub (.v 7) (.v 5)))) (.mul (3232439136590) (.v 8))) (.mul (114669788238848) (.v 6))) (.mul (1898730650880) (.add (.v 9) (.mul (25) (.v 10))))) (.mul (-5353716519424) (.v 11))) (.mul (-41753153023874) (.v 12))) (.mul (4052732598491) (.v 13))) (.mul (1061072330544) (.v 14))) (.mul (1784313757219) (.v 15))) (.mul (1321672277925) (.v 16))) (.k 0)
private noncomputable def fg73r190:FQ.R:=.le (.sub (.mul (2) (.v 12)) (.v 0)) (.v 4)
private noncomputable def fg73r191:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r192:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r193:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def fg73r194:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r195:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fg73r196:FQ.R:=.le (.mul (-4) (.k 256)) (.v 16)
private noncomputable def fg73r197:FQ.R:=.le (.k 256) (.v 12)
private noncomputable def fg73r198:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r199:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r200:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def fg73r201:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def fg73r202:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def fg73r203:FQ.R:=.le (.v 12) (.v 4)
private noncomputable def fg73r204:FQ.R:=.le (.sub (.v 12) (.k 256)) (.v 8)
private noncomputable def fg73r205:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 14)
private noncomputable def fg73r206:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r207:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r208:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r209:FQ.R:=.eq (.v 12) (.k 256)
private noncomputable def fg73r210:FQ.R:=.le (.mul (4) (.k 256)) (.v 16)
private noncomputable def fg73r211:FQ.R:=.le (.mul (6) (.k 256)) (.v 15)
private noncomputable def fg73r212:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def fg73r213:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r214:FQ.R:=.le (.mul (9) (.k 256)) (.v 14)
private noncomputable def fg73r215:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r216:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 115))
private noncomputable def fg73r217:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def fg73r218:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def fg73r219:FQ.R:=.le (.mul (-2) (.k 256)) (.v 16)
private noncomputable def fg73r220:FQ.R:=.le (.mul (2) (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r221:FQ.R:=.le (.mul (2) (.add (.k 90) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r222:FQ.R:=.le (.mul (0) (.k 256)) (.v 16)
private noncomputable def fg73r223:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def fg73r224:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r225:FQ.R:=.le (.add (.mul (2) (.v 12)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def fg73r226:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 17)
private noncomputable def fg73r227:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r228:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def fg73r229:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def fg73r230:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r231:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r232:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r233:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def fg73r234:FQ.R:=.le (.mul (-5) (.k 256)) (.v 14)
private noncomputable def fg73r235:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def fg73r236:FQ.R:=.le (.mul (2) (.k 256)) (.v 14)
private noncomputable def fg73r237:FQ.R:=.le (.v 17) (.mul (2) (.k 256))
private noncomputable def fg73r238:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def fg73r239:FQ.R:=.le (.v 17) (.mul (3) (.k 256))
private noncomputable def fg73r240:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r241:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fg73r242:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 12)) (.v 17)) (.v 4))
private noncomputable def fg73r243:FQ.R:=.le (.mul (-9) (.k 256)) (.v 14)
private noncomputable def fg73r244:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def fg73r245:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def fg73r246:FQ.R:=.le (.add (.k 204) (.k 1)) (.v 4)
private noncomputable def fg73r247:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def fg73r248:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 102))
private noncomputable def fg73r249:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def fg73r250:FQ.R:=.le (.mul (2) (.add (.k 102) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r251:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fg73r252:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def fg73r253:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r254:FQ.R:=.le (.v 17) (.k 1)
private noncomputable def fg73r255:FQ.R:=.le (.k 2) (.v 17)
private noncomputable def fg73r256:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r257:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 90))
private noncomputable def fg73r258:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (18) (.v 11))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r259:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r260:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12)))) (.add (.mul (3) (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def fg73r261:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def fg73r262:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def fg73r263:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def fg73r264:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def fg73r265:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def fg73r266:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def fg73r267:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def fg73r268:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul (2) (.v 9))
private noncomputable def fg73r269:FQ.R:=.le (.v 9) (.k 834)
private noncomputable def fg73r270:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def fg73r271:FQ.R:=.le (.add (.k 834) (.k 1)) (.v 9)
private noncomputable def fg73r272:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def fg73r273:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r274:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 17))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r275:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 17)
private noncomputable def fg73r276:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r277:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def fg73r278:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def fg73r279:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r280:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r281:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r282:FQ.R:=.eq (.v 8) (.v 12)
private noncomputable def fg73r283:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 256))
private noncomputable def fg73r284:FQ.R:=.eq (.v 12) (.mul (2) (.k 256))
private noncomputable def fg73r285:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 256))
private noncomputable def fg73r286:FQ.R:=.le (.mul (11) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r287:FQ.R:=.le (.mul (2) (.v 12)) (.mul (3) (.v 8))
private noncomputable def fg73r288:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 256))
private noncomputable def fg73r289:FQ.R:=.eq (.v 12) (.mul (3) (.k 256))
private noncomputable def fg73r290:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 256))
private noncomputable def fg73r291:FQ.R:=.le (.mul (17) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r292:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def fg73r293:FQ.R:=.le (.mul (4) (.k 256)) (.v 12)
private noncomputable def fg73r294:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r295:FQ.R:=.le (.v 18) (.k 256)
private noncomputable def fg73r296:FQ.R:=.le (.sub (.v 18) (.k 256)) (.v 13)
private noncomputable def fg73r297:FQ.R:=.le (.v 18) (.mul (2) (.k 256))
private noncomputable def fg73r298:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 18)
private noncomputable def fg73r299:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r300:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r301:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 18))) (.v 15)
private noncomputable def fg73r302:FQ.R:=.le (.v 17) (.sub (.mul (4) (.v 12)) (.k 256))
private noncomputable def fg73r303:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 19))) (.v 14)
private noncomputable def fg73r304:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def fg73r305:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (0) (.v 17))) (.v 16)
private noncomputable def fg73r306:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fg73r307:FQ.R:=.le (.mul (2) (.k 256)) (.v 12)
private noncomputable def fg73r308:FQ.R:=.le (.mul (4) (.v 12)) (.v 13)
private noncomputable def fg73r309:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 17))) (.v 15)
private noncomputable def fg73r310:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 18))) (.v 14)
private noncomputable def fg73r311:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (0) (.v 19))) (.v 16)
private noncomputable def fg73r312:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 19))) (.v 15)
private noncomputable def fg73r313:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 20))) (.v 14)
private noncomputable def fg73r314:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 20)
private noncomputable def fg73r315:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (0) (.v 18))) (.v 16)
private noncomputable def fg73r316:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 17) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r317:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fg73r318:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 17))) (.v 14)
private noncomputable def fg73r319:FQ.R:=.le (.sub (.v 19) (.k 256)) (.v 13)
private noncomputable def fg73r320:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 20))) (.v 15)
private noncomputable def fg73r321:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 18) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 20)
private noncomputable def fg73r322:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 20)
private noncomputable def fg73r323:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (0) (.v 20))) (.v 16)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r1,fg73r0],[1,1]⟩,⟨[fg73r2,fg73r3],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r0,fg73r4,fg73r5],[1,2,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r6,fg73r7],[1,1]⟩,⟨[fg73r8,fg73r9],[1,1]⟩,⟨[fg73r10,fg73r11],[-1,1]⟩,⟨[fg73r12,fg73r13],[1,-1]⟩,⟨[fg73r12,fg73r14],[1,1]⟩,⟨[fg73r15,fg73r12],[-1,1]⟩,⟨[fg73r15,fg73r13],[1,-1]⟩,⟨[fg73r15,fg73r14],[1,1]⟩,⟨[fg73r12,fg73r16],[1,1]⟩,⟨[fg73r17,fg73r16],[1,1]⟩,⟨[fg73r12,fg73r18],[1,1]⟩,⟨[fg73r17,fg73r18],[1,1]⟩,⟨[fg73r13,fg73r18],[1,1]⟩,⟨[fg73r12,fg73r19],[1,1]⟩,⟨[fg73r17,fg73r19],[1,1]⟩,⟨[fg73r13,fg73r19],[1,1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r20,fg73r21,fg73r22,fg73r23,fg73r24,fg73r25,fg73r26],[10,1,10,2,-6,12,-6]⟩,⟨[fg73r27,fg73r28,fg73r29,fg73r30,fg73r25,fg73r31,fg73r32],[10,-6,10,2,12,-6,1]⟩,⟨[fg73r33,fg73r34,fg73r35,fg73r36,fg73r37,fg73r24],[1,1,1,2,-3,1]⟩]
private theorem fg73k3:WidePrice73.allOkay73 6 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r33,fg73r38,fg73r39,fg73r40,fg73r41,fg73r42,fg73r43,fg73r44],[3,3,1,9,1,6,-1,5]⟩,⟨[fg73r45,fg73r24,fg73r46,fg73r47,fg73r48,fg73r49,fg73r50,fg73r51],[-1,-5,-1,1,2,1,3,3]⟩]
private theorem fg73k4:WidePrice73.allOkay73 7 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r52,fg73r53,fg73r54,fg73r55,fg73r38,fg73r56,fg73r57,fg73r33,fg73r58],[2,4,1,1,43,2,1,51,-1]⟩,⟨[fg73r59,fg73r60,fg73r61,fg73r62,fg73r54,fg73r63,fg73r64,fg73r65,fg73r66],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r33,fg73r67,fg73r68,fg73r69,fg73r54,fg73r70,fg73r71,fg73r72,fg73r73],[14,1,6,1,2,5,2,-1,2]⟩,⟨[fg73r33,fg73r74,fg73r44,fg73r64,fg73r75,fg73r76,fg73r66,fg73r77,fg73r78],[2,-6,14,6,10,2,12,6,1]⟩,⟨[fg73r45,fg73r61,fg73r49,fg73r56,fg73r79,fg73r54,fg73r48,fg73r80,fg73r81],[-4,56,24,4,8,8,8,20,-1]⟩,⟨[fg73r82,fg73r83,fg73r84,fg73r85,fg73r86,fg73r87,fg73r88,fg73r89],[4,6,8,14,6,12,12,-3]⟩]
private theorem fg73k5:WidePrice73.allOkay73 8 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r90,fg73r91,fg73r22,fg73r44,fg73r61,fg73r92,fg73r93,fg73r94,fg73r77,fg73r95],[10,-6,10,14,6,2,2,12,6,1]⟩,⟨[fg73r96,fg73r91,fg73r92,fg73r61,fg73r97,fg73r93,fg73r95,fg73r94,fg73r44,fg73r98],[6,-6,2,6,16,2,1,12,14,6]⟩,⟨[fg73r52,fg73r99,fg73r100,fg73r56,fg73r33,fg73r38,fg73r101,fg73r102,fg73r103,fg73r104],[2,6,10,2,14,6,12,-6,10,1]⟩,⟨[fg73r105,fg73r67,fg73r106,fg73r27,fg73r107,fg73r54,fg73r73,fg73r108,fg73r44,fg73r109],[2,4,8,8,-6,4,12,10,8,1]⟩,⟨[fg73r110,fg73r111,fg73r112,fg73r113,fg73r114,fg73r115,fg73r36,fg73r116,fg73r117,fg73r118],[1,25,42,42,50,15,20,2,5,-10]⟩,⟨[fg73r119,fg73r120,fg73r121,fg73r122,fg73r123,fg73r114,fg73r83,fg73r36,fg73r124,fg73r125],[8,412,76,164,8,152,168,336,23,16]⟩]
private theorem fg73k6:WidePrice73.allOkay73 9 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r126,fg73r127,fg73r128,fg73r129,fg73r130,fg73r113,fg73r33,fg73r131,fg73r132,fg73r133,fg73r134,fg73r135,fg73r136,fg73r137],[1,-28474327631156,22455235767296,48344450626560,33162668806144,3232439136590,68354303431680,1898730650880,5353716519424,4052732598491,1061072330544,1784313757219,1321672277925,47468266272000]⟩,⟨[fg73r126,fg73r127,fg73r128,fg73r129,fg73r130,fg73r113,fg73r33,fg73r131,fg73r138,fg73r44,fg73r133,fg73r134,fg73r135,fg73r136,fg73r139],[1,-28474327631156,22455235767296,48344450626560,33162668806144,3232439136590,68354303431680,1898730650880,47468266272000,94936532544000,4052732598491,1061072330544,1784313757219,1321672277925,42114549752576]⟩,⟨[fg73r126,fg73r127,fg73r128,fg73r129,fg73r130,fg73r113,fg73r33,fg73r131,fg73r132,fg73r133,fg73r134,fg73r135,fg73r140,fg73r137],[1,-28474327631156,22455235767296,48344450626560,33162668806144,3232439136590,68354303431680,1898730650880,5353716519424,4052732598491,1061072330544,1784313757219,1321672277925,47468266272000]⟩,⟨[fg73r126,fg73r127,fg73r128,fg73r129,fg73r130,fg73r113,fg73r33,fg73r131,fg73r138,fg73r44,fg73r139,fg73r133,fg73r134,fg73r135,fg73r140],[1,-28474327631156,22455235767296,48344450626560,33162668806144,3232439136590,68354303431680,1898730650880,47468266272000,94936532544000,42114549752576,4052732598491,1061072330544,1784313757219,1321672277925]⟩,⟨[fg73r126,fg73r127,fg73r128,fg73r129,fg73r130,fg73r113,fg73r33,fg73r131,fg73r132,fg73r133,fg73r134,fg73r141,fg73r136,fg73r137],[1,-28474327631156,22455235767296,48344450626560,33162668806144,3232439136590,68354303431680,1898730650880,5353716519424,4052732598491,1061072330544,1784313757219,1321672277925,47468266272000]⟩,⟨[fg73r126,fg73r127,fg73r128,fg73r129,fg73r130,fg73r113,fg73r33,fg73r131,fg73r138,fg73r44,fg73r139,fg73r133,fg73r134,fg73r141,fg73r136],[1,-28474327631156,22455235767296,48344450626560,33162668806144,3232439136590,68354303431680,1898730650880,47468266272000,94936532544000,42114549752576,4052732598491,1061072330544,1784313757219,1321672277925]⟩,⟨[fg73r126,fg73r127,fg73r128,fg73r129,fg73r130,fg73r113,fg73r33,fg73r131,fg73r132,fg73r133,fg73r134,fg73r141,fg73r140,fg73r137],[1,-28474327631156,22455235767296,48344450626560,33162668806144,3232439136590,68354303431680,1898730650880,5353716519424,4052732598491,1061072330544,1784313757219,1321672277925,47468266272000]⟩,⟨[fg73r126,fg73r127,fg73r128,fg73r129,fg73r130,fg73r113,fg73r33,fg73r131,fg73r138,fg73r44,fg73r139,fg73r133,fg73r134,fg73r141,fg73r140],[1,-28474327631156,22455235767296,48344450626560,33162668806144,3232439136590,68354303431680,1898730650880,47468266272000,94936532544000,42114549752576,4052732598491,1061072330544,1784313757219,1321672277925]⟩,⟨[fg73r126,fg73r142,fg73r143,fg73r130,fg73r113,fg73r129,fg73r144,fg73r145,fg73r138,fg73r146,fg73r147,fg73r148,fg73r141,fg73r149,fg73r137,fg73r150],[1,56315932374656,56315932374656,17643291555840,3232439136590,30003131269504,11405460840064,27926244065280,20543561726464,632910216960,4052732598491,1061072330544,1784313757219,1321672277925,26924704545536,-13447684077389]⟩,⟨[fg73r126,fg73r142,fg73r143,fg73r130,fg73r113,fg73r129,fg73r144,fg73r145,fg73r138,fg73r146,fg73r147,fg73r148,fg73r141,fg73r140,fg73r137,fg73r150],[1,56315932374656,56315932374656,17643291555840,3232439136590,30003131269504,11405460840064,27926244065280,20543561726464,632910216960,4052732598491,1061072330544,1784313757219,1321672277925,26924704545536,-13447684077389]⟩,⟨[fg73r126,fg73r146,fg73r142,fg73r130,fg73r113,fg73r129,fg73r144,fg73r145,fg73r138,fg73r147,fg73r151,fg73r152,fg73r143,fg73r153,fg73r137,fg73r154],[1,632910216960,56315932374656,17643291555840,3232439136590,30003131269504,11405460840064,27926244065280,20543561726464,4052732598491,1061072330544,1784313757219,56315932374656,1321672277925,26924704545536,13447684077389]⟩,⟨[fg73r126,fg73r143,fg73r155,fg73r113,fg73r33,fg73r156,fg73r131,fg73r157,fg73r138,fg73r147,fg73r158,fg73r159,fg73r160,fg73r153,fg73r137,fg73r161],[3,311887065600000,166853713720320,9697317409770,350096262174720,93254922161152,5696191952640,73598791559168,16061149558272,12158197795473,3183216991632,5352941271657,51778429718528,3965016833775,126343649257728,47066369701737]⟩,⟨[fg73r126,fg73r143,fg73r155,fg73r113,fg73r33,fg73r156,fg73r131,fg73r157,fg73r138,fg73r147,fg73r158,fg73r159,fg73r160,fg73r140,fg73r137,fg73r161],[3,311887065600000,166853713720320,9697317409770,350096262174720,93254922161152,5696191952640,73598791559168,16061149558272,12158197795473,3183216991632,5352941271657,51778429718528,3965016833775,126343649257728,47066369701737]⟩,⟨[fg73r126,fg73r143,fg73r155,fg73r113,fg73r33,fg73r156,fg73r131,fg73r157,fg73r138,fg73r147,fg73r158,fg73r141,fg73r160,fg73r153,fg73r137,fg73r161],[3,311887065600000,166853713720320,9697317409770,350096262174720,93254922161152,5696191952640,73598791559168,16061149558272,12158197795473,3183216991632,5352941271657,51778429718528,3965016833775,126343649257728,47066369701737]⟩,⟨[fg73r126,fg73r143,fg73r155,fg73r113,fg73r33,fg73r156,fg73r131,fg73r157,fg73r138,fg73r147,fg73r158,fg73r141,fg73r160,fg73r140,fg73r137,fg73r161],[3,311887065600000,166853713720320,9697317409770,350096262174720,93254922161152,5696191952640,73598791559168,16061149558272,12158197795473,3183216991632,5352941271657,51778429718528,3965016833775,126343649257728,47066369701737]⟩,⟨[fg73r126,fg73r143,fg73r155,fg73r113,fg73r33,fg73r156,fg73r131,fg73r157,fg73r138,fg73r147,fg73r158,fg73r162,fg73r160,fg73r163,fg73r137,fg73r164],[3,311887065600000,166853713720320,9697317409770,350096262174720,93254922161152,5696191952640,73598791559168,16061149558272,12158197795473,3183216991632,5352941271657,51778429718528,3965016833775,126343649257728,41713428430080]⟩]
private theorem fg73k7:WidePrice73.allOkay73 16 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r126,fg73r165,fg73r142,fg73r56,fg73r166,fg73r61,fg73r113,fg73r129,fg73r144,fg73r138,fg73r130,fg73r147,fg73r148,fg73r167,fg73r149,fg73r168,fg73r150],[1,1898730650880,67127580257280,71492700646912,9493653254400,18315299032320,3232439136590,76153402913280,45569535621120,47468266272000,18315299032320,4052732598491,1061072330544,1784313757219,1321672277925,7937398036736,-26105888416589]⟩,⟨[fg73r126,fg73r146,fg73r169,fg73r143,fg73r130,fg73r170,fg73r113,fg73r171,fg73r157,fg73r54,fg73r147,fg73r148,fg73r167,fg73r33,fg73r149,fg73r137,fg73r150],[1,632910216960,86319063644160,99801411688448,17643291555840,20543561726464,3232439136590,86319063644160,27926244065280,13482348044288,4052732598491,1061072330544,1784313757219,32080018473728,1321672277925,47468266272000,-35027449988429]⟩,⟨[fg73r126,fg73r172,fg73r129,fg73r56,fg73r113,fg73r142,fg73r61,fg73r170,fg73r173,fg73r147,fg73r148,fg73r167,fg73r169,fg73r149,fg73r137,fg73r150],[1,949365325440,99215528572800,16429511771392,3232439136590,6090841580160,17643291555840,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,9493653254400,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r61,fg73r129,fg73r54,fg73r113,fg73r170,fg73r174,fg73r56,fg73r173,fg73r147,fg73r148,fg73r167,fg73r169,fg73r149,fg73r137,fg73r150],[1,17643291555840,105306370152960,48812281224960,3232439136590,33162668806144,949365325440,28611194931712,27808952286720,4052732598491,1061072330544,1784313757219,9493653254400,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r169,fg73r175,fg73r54,fg73r129,fg73r113,fg73r170,fg73r130,fg73r173,fg73r147,fg73r148,fg73r167,fg73r61,fg73r149,fg73r137,fg73r150],[1,9493653254400,949365325440,6025723995904,67331757135360,3232439136590,18987306508800,14175362297344,13633589989376,4052732598491,1061072330544,1784313757219,22455235767296,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r176,fg73r177,fg73r54,fg73r33,fg73r113,fg73r170,fg73r129,fg73r130,fg73r173,fg73r147,fg73r148,fg73r167,fg73r61,fg73r149,fg73r137,fg73r150],[1,474682662720,474682662720,3652310682304,9493653254400,3232439136590,18987306508800,67331757135360,14175362297344,13633589989376,4052732598491,1061072330544,1784313757219,31948889021696,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r178,fg73r129,fg73r54,fg73r113,fg73r170,fg73r169,fg73r130,fg73r173,fg73r147,fg73r148,fg73r167,fg73r61,fg73r149,fg73r137,fg73r150],[1,158227554240,67331757135360,9190275080704,3232439136590,18987306508800,6329102169600,14175362297344,13633589989376,4052732598491,1061072330544,1784313757219,22455235767296,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r179,fg73r129,fg73r169,fg73r54,fg73r113,fg73r170,fg73r130,fg73r173,fg73r147,fg73r148,fg73r167,fg73r61,fg73r149,fg73r137,fg73r150],[1,79113777120,73660859304960,3164551084800,9190275080704,3232439136590,25316408678400,7846260127744,19962692158976,4052732598491,1061072330544,1784313757219,28784337936896,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r33,fg73r170,fg73r54,fg73r56,fg73r113,fg73r180,fg73r174,fg73r61,fg73r173,fg73r147,fg73r148,fg73r167,fg73r129,fg73r149,fg73r137,fg73r150],[1,9493653254400,33162668806144,48812281224960,28611194931712,3232439136590,9493653254400,949365325440,17643291555840,27808952286720,4052732598491,1061072330544,1784313757219,105306370152960,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r33,fg73r175,fg73r54,fg73r180,fg73r61,fg73r113,fg73r170,fg73r130,fg73r56,fg73r147,fg73r148,fg73r167,fg73r129,fg73r149,fg73r137,fg73r150],[1,9493653254400,949365325440,19659313985280,9493653254400,8821645777920,3232439136590,5353716519424,27808952286720,27267179978752,4052732598491,1061072330544,1784313757219,67331757135360,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r176,fg73r177,fg73r33,fg73r61,fg73r113,fg73r170,fg73r54,fg73r130,fg73r56,fg73r147,fg73r148,fg73r167,fg73r129,fg73r149,fg73r137,fg73r150],[1,474682662720,474682662720,9493653254400,18315299032320,3232439136590,5353716519424,17285900671680,27808952286720,27267179978752,4052732598491,1061072330544,1784313757219,67331757135360,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r178,fg73r180,fg73r54,fg73r61,fg73r113,fg73r170,fg73r33,fg73r130,fg73r56,fg73r147,fg73r148,fg73r167,fg73r129,fg73r149,fg73r137,fg73r150],[1,158227554240,6329102169600,22823865070080,8821645777920,3232439136590,5353716519424,6329102169600,27808952286720,27267179978752,4052732598491,1061072330544,1784313757219,67331757135360,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r179,fg73r180,fg73r33,fg73r54,fg73r181,fg73r113,fg73r170,fg73r130,fg73r173,fg73r147,fg73r148,fg73r167,fg73r129,fg73r149,fg73r137,fg73r150],[3,237341331360,67062329128192,67062329128192,27570825242112,28784337936896,9697317409770,18380550161408,81107456257024,2319400603136,12158197795473,3183216991632,5352941271657,163413902041088,3965016833775,142404798816000,-49836705486567]⟩,⟨[fg73r126,fg73r182,fg73r173,fg73r128,fg73r129,fg73r113,fg73r181,fg73r130,fg73r170,fg73r147,fg73r148,fg73r167,fg73r149,fg73r137,fg73r150],[1,949365325440,23127243243776,17708409140096,76825410389760,3232439136590,14240479881600,4681709042944,28480959763200,4052732598491,1061072330544,1784313757219,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r169,fg73r56,fg73r61,fg73r113,fg73r174,fg73r54,fg73r170,fg73r173,fg73r147,fg73r148,fg73r167,fg73r129,fg73r149,fg73r137,fg73r150],[1,9493653254400,28611194931712,17643291555840,3232439136590,949365325440,48812281224960,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,105306370152960,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r175,fg73r129,fg73r61,fg73r54,fg73r113,fg73r169,fg73r130,fg73r170,fg73r56,fg73r147,fg73r148,fg73r167,fg73r149,fg73r137,fg73r150],[1,949365325440,67331757135360,8821645777920,19659313985280,3232439136590,9493653254400,27808952286720,5353716519424,27267179978752,4052732598491,1061072330544,1784313757219,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r183,fg73r177,fg73r54,fg73r61,fg73r113,fg73r129,fg73r33,fg73r130,fg73r170,fg73r173,fg73r147,fg73r148,fg73r167,fg73r149,fg73r137,fg73r150],[11,2848095976320,7594922603520,146979016617344,322956819475456,35556830502490,816598554524160,28480959763200,79979759235584,284809597632000,225918715918336,44580058583401,11671795635984,19627451329409,14538395057175,522150928992000,-182734586784079]⟩,⟨[fg73r126,fg73r178,fg73r54,fg73r61,fg73r113,fg73r129,fg73r169,fg73r130,fg73r170,fg73r173,fg73r147,fg73r148,fg73r167,fg73r149,fg73r137,fg73r150],[1,158227554240,9190275080704,22455235767296,3232439136590,67331757135360,6329102169600,14175362297344,18987306508800,13633589989376,4052732598491,1061072330544,1784313757219,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r179,fg73r54,fg73r129,fg73r113,fg73r169,fg73r61,fg73r130,fg73r170,fg73r173,fg73r147,fg73r148,fg73r167,fg73r149,fg73r137,fg73r150],[1,79113777120,9190275080704,73660859304960,3232439136590,3164551084800,28784337936896,7846260127744,25316408678400,19962692158976,4052732598491,1061072330544,1784313757219,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r183,fg73r146,fg73r54,fg73r33,fg73r113,fg73r46,fg73r44,fg73r170,fg73r130,fg73r147,fg73r148,fg73r167,fg73r184,fg73r149,fg73r137,fg73r150],[5,4315953182208,287248963328,366856020487680,357700147322624,16162195682950,-915104866826240,1448639550726144,33662557716992,865088030576640,20263662992455,5305361652720,8921568786095,345276254576640,6608361389625,237341331360000,-81624930994305]⟩,⟨[fg73r126,fg73r174,fg73r54,fg73r113,fg73r61,fg73r169,fg73r56,fg73r170,fg73r173,fg73r147,fg73r148,fg73r167,fg73r129,fg73r149,fg73r137,fg73r150],[1,949365325440,48812281224960,3232439136590,17643291555840,9493653254400,28611194931712,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,105306370152960,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r175,fg73r54,fg73r61,fg73r169,fg73r113,fg73r130,fg73r129,fg73r170,fg73r56,fg73r147,fg73r148,fg73r167,fg73r149,fg73r137,fg73r150],[1,949365325440,19659313985280,8821645777920,9493653254400,3232439136590,27808952286720,67331757135360,5353716519424,27267179978752,4052732598491,1061072330544,1784313757219,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r185,fg73r177,fg73r130,fg73r113,fg73r129,fg73r61,fg73r170,fg73r173,fg73r147,fg73r148,fg73r167,fg73r54,fg73r149,fg73r137,fg73r150],[1,284809597632,664555727808,4681709042944,3232439136590,76825410389760,31948889021696,28480959763200,23127243243776,4052732598491,1061072330544,1784313757219,12196598611264,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r178,fg73r61,fg73r130,fg73r169,fg73r113,fg73r129,fg73r170,fg73r173,fg73r147,fg73r148,fg73r167,fg73r54,fg73r149,fg73r137,fg73r150],[1,158227554240,22455235767296,14175362297344,6329102169600,3232439136590,67331757135360,18987306508800,13633589989376,4052732598491,1061072330544,1784313757219,9190275080704,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r179,fg73r129,fg73r54,fg73r169,fg73r113,fg73r61,fg73r170,fg73r173,fg73r147,fg73r148,fg73r167,fg73r130,fg73r149,fg73r137,fg73r150],[1,79113777120,73660859304960,9190275080704,3164551084800,3232439136590,28784337936896,25316408678400,19962692158976,4052732598491,1061072330544,1784313757219,7846260127744,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r185,fg73r129,fg73r143,fg73r186,fg73r144,fg73r113,fg73r33,fg73r173,fg73r170,fg73r147,fg73r148,fg73r167,fg73r184,fg73r149,fg73r137,fg73r150],[1,949365325440,10369837608960,88845690963840,169541743626240,53428872683648,3232439136590,208730136428288,27808952286720,33162668806144,4052732598491,1061072330544,1784313757219,66455572780800,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r142,fg73r56,fg73r166,fg73r61,fg73r113,fg73r129,fg73r144,fg73r138,fg73r130,fg73r165,fg73r147,fg73r148,fg73r167,fg73r140,fg73r168,fg73r150],[1,67127580257280,71492700646912,9493653254400,18315299032320,3232439136590,76153402913280,45569535621120,47468266272000,18315299032320,1898730650880,4052732598491,1061072330544,1784313757219,1321672277925,7937398036736,-26105888416589]⟩,⟨[fg73r126,fg73r169,fg73r143,fg73r130,fg73r170,fg73r113,fg73r171,fg73r157,fg73r54,fg73r146,fg73r147,fg73r148,fg73r167,fg73r33,fg73r140,fg73r137,fg73r150],[1,86319063644160,99801411688448,17643291555840,20543561726464,3232439136590,86319063644160,27926244065280,13482348044288,632910216960,4052732598491,1061072330544,1784313757219,32080018473728,1321672277925,47468266272000,-35027449988429]⟩,⟨[fg73r126,fg73r129,fg73r56,fg73r113,fg73r142,fg73r61,fg73r170,fg73r173,fg73r172,fg73r147,fg73r148,fg73r167,fg73r169,fg73r140,fg73r137,fg73r150],[1,99215528572800,16429511771392,3232439136590,6090841580160,17643291555840,33162668806144,27808952286720,949365325440,4052732598491,1061072330544,1784313757219,9493653254400,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r130,fg73r56,fg73r129,fg73r113,fg73r33,fg73r51,fg73r170,fg73r44,fg73r176,fg73r147,fg73r148,fg73r167,fg73r169,fg73r140,fg73r137,fg73r150],[1,55617904573440,6935858516992,29357144117760,3232439136590,18987306508800,14240479881600,5353716519424,55617904573440,949365325440,4052732598491,1061072330544,1784313757219,28480959763200,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r173,fg73r128,fg73r129,fg73r113,fg73r181,fg73r130,fg73r170,fg73r182,fg73r147,fg73r148,fg73r167,fg73r140,fg73r137,fg73r150],[1,23127243243776,17708409140096,76825410389760,3232439136590,14240479881600,4681709042944,28480959763200,949365325440,4052732598491,1061072330544,1784313757219,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r146,fg73r143,fg73r130,fg73r170,fg73r113,fg73r169,fg73r44,fg73r54,fg73r183,fg73r147,fg73r148,fg73r167,fg73r33,fg73r140,fg73r137,fg73r150],[5,287248963328,466000151480320,174535521423360,33662557716992,16162195682950,345276254576640,67534532419584,142303662814720,4315953182208,20263662992455,5305361652720,8921568786095,478424044226304,6608361389625,237341331360000,-81624930994305]⟩]
private theorem fg73k8:WidePrice73.allOkay73 17 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r126,fg73r129,fg73r143,fg73r130,fg73r170,fg73r113,fg73r169,fg73r44,fg73r54,fg73r185,fg73r147,fg73r148,fg73r167,fg73r33,fg73r140,fg73r137,fg73r150],[1,10369837608960,69013367518208,36630598064640,5353716519424,3232439136590,66455572780800,17643291555840,16798274619008,949365325440,4052732598491,1061072330544,1784313757219,69013367518208,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r165,fg73r142,fg73r56,fg73r166,fg73r61,fg73r113,fg73r129,fg73r144,fg73r138,fg73r130,fg73r147,fg73r187,fg73r152,fg73r153,fg73r168,fg73r188],[1,1898730650880,67127580257280,71492700646912,9493653254400,18315299032320,3232439136590,76153402913280,45569535621120,47468266272000,18315299032320,4052732598491,1061072330544,1784313757219,1321672277925,7937398036736,-26105888416589]⟩,⟨[fg73r126,fg73r146,fg73r169,fg73r143,fg73r130,fg73r170,fg73r113,fg73r171,fg73r157,fg73r54,fg73r147,fg73r187,fg73r152,fg73r33,fg73r153,fg73r137,fg73r188],[1,632910216960,86319063644160,99801411688448,17643291555840,20543561726464,3232439136590,86319063644160,27926244065280,13482348044288,4052732598491,1061072330544,1784313757219,32080018473728,1321672277925,47468266272000,-35027449988429]⟩,⟨[fg73r126,fg73r172,fg73r129,fg73r56,fg73r113,fg73r142,fg73r61,fg73r170,fg73r173,fg73r147,fg73r187,fg73r152,fg73r169,fg73r153,fg73r137,fg73r188],[1,949365325440,99215528572800,16429511771392,3232439136590,6090841580160,17643291555840,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,9493653254400,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r176,fg73r130,fg73r56,fg73r129,fg73r113,fg73r33,fg73r51,fg73r170,fg73r44,fg73r147,fg73r187,fg73r152,fg73r169,fg73r153,fg73r137,fg73r188],[1,949365325440,55617904573440,6935858516992,29357144117760,3232439136590,18987306508800,14240479881600,5353716519424,55617904573440,4052732598491,1061072330544,1784313757219,28480959763200,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r182,fg73r173,fg73r128,fg73r129,fg73r113,fg73r181,fg73r130,fg73r170,fg73r147,fg73r187,fg73r152,fg73r153,fg73r137,fg73r188],[1,949365325440,23127243243776,17708409140096,76825410389760,3232439136590,14240479881600,4681709042944,28480959763200,4052732598491,1061072330544,1784313757219,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r126,fg73r183,fg73r146,fg73r143,fg73r130,fg73r170,fg73r113,fg73r169,fg73r44,fg73r54,fg73r147,fg73r187,fg73r152,fg73r33,fg73r153,fg73r137,fg73r188],[5,4315953182208,287248963328,466000151480320,174535521423360,33662557716992,16162195682950,345276254576640,67534532419584,142303662814720,20263662992455,5305361652720,8921568786095,478424044226304,6608361389625,237341331360000,-81624930994305]⟩,⟨[fg73r126,fg73r185,fg73r129,fg73r143,fg73r130,fg73r170,fg73r113,fg73r169,fg73r44,fg73r54,fg73r147,fg73r187,fg73r152,fg73r33,fg73r153,fg73r137,fg73r188],[1,949365325440,10369837608960,69013367518208,36630598064640,5353716519424,3232439136590,66455572780800,17643291555840,16798274619008,4052732598491,1061072330544,1784313757219,69013367518208,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r189,fg73r33,fg73r190,fg73r191,fg73r192,fg73r113,fg73r144,fg73r131,fg73r138,fg73r193,fg73r194,fg73r195,fg73r157,fg73r196,fg73r137,fg73r197],[1,120132733150208,55617904573440,10707433038848,48344450626560,3232439136590,96688901253120,1898730650880,5353716519424,4052732598491,1061072330544,1784313757219,55617904573440,1321672277925,42114549752576,69482656123006]⟩,⟨[fg73r189,fg73r198,fg73r199,fg73r191,fg73r33,fg73r144,fg73r113,fg73r67,fg73r190,fg73r131,fg73r157,fg73r138,fg73r193,fg73r194,fg73r200,fg73r196,fg73r137,fg73r197],[1,16114816875520,2244390461661,10707433038848,39558648772608,32229633751040,3232439136590,16114816875520,71732721448960,1898730650880,55617904573440,5353716519424,4052732598491,1061072330544,1784313757219,1321672277925,42114549752576,101712289874046]⟩,⟨[fg73r189,fg73r198,fg73r150,fg73r144,fg73r33,fg73r113,fg73r67,fg73r191,fg73r190,fg73r131,fg73r157,fg73r138,fg73r193,fg73r201,fg73r200,fg73r196,fg73r137,fg73r197],[1,16114816875520,938826529971,32229633751040,39558648772608,3232439136590,16114816875520,10707433038848,71732721448960,1898730650880,55617904573440,5353716519424,4052732598491,1061072330544,1784313757219,1321672277925,42114549752576,101712289874046]⟩,⟨[fg73r189,fg73r131,fg73r198,fg73r191,fg73r202,fg73r203,fg73r67,fg73r204,fg73r33,fg73r157,fg73r138,fg73r134,fg73r205,fg73r200,fg73r113,fg73r196,fg73r137,fg73r206],[1,1898730650880,16114816875520,42937066789888,32229633751040,39503087697920,16114816875520,2250065325954,111291370221568,55617904573440,5353716519424,4052732598491,1061072330544,1784313757219,982373810636,1321672277925,42114549752576,2244390461661]⟩,⟨[fg73r189,fg73r207,fg73r208,fg73r54,fg73r122,fg73r209,fg73r61,fg73r33,fg73r131,fg73r132,fg73r210,fg73r204,fg73r211,fg73r212,fg73r213,fg73r137,fg73r214],[1,3755306119884,8057408437760,10707433038848,163014238865408,38520713887284,30512644205056,35191634625536,1898730650880,5353716519424,1321672277925,3232439136590,1784313757219,4052732598491,33162668806144,47468266272000,1061072330544]⟩,⟨[fg73r189,fg73r207,fg73r208,fg73r54,fg73r139,fg73r122,fg73r209,fg73r33,fg73r131,fg73r138,fg73r44,fg73r210,fg73r204,fg73r211,fg73r212,fg73r61,fg73r214],[1,3755306119884,8057408437760,10707433038848,42114549752576,163014238865408,38520713887284,68354303431680,1898730650880,47468266272000,28611194931712,1321672277925,3232439136590,1784313757219,4052732598491,63675313011200,1061072330544]⟩,⟨[fg73r189,fg73r198,fg73r207,fg73r209,fg73r67,fg73r33,fg73r191,fg73r131,fg73r157,fg73r170,fg73r210,fg73r204,fg73r211,fg73r212,fg73r215,fg73r46,fg73r137,fg73r214],[1,16114816875520,3755306119884,38520713887284,16114816875520,79061736470528,10707433038848,1898730650880,55617904573440,5353716519424,1321672277925,3232439136590,1784313757219,4052732598491,71732721448960,-111235809146880,47468266272000,1061072330544]⟩,⟨[fg73r189,fg73r216,fg73r131,fg73r83,fg73r217,fg73r218,fg73r209,fg73r67,fg73r122,fg73r198,fg73r204,fg73r132,fg73r193,fg73r152,fg73r153,fg73r219,fg73r137,fg73r33],[1,10707433038848,1898730650880,66325337612288,82440154487808,938826529971,38520713887284,16114816875520,98554971363328,16114816875520,3232439136590,5353716519424,4052732598491,1061072330544,1784313757219,1321672277925,47468266272000,68354303431680]⟩,⟨[fg73r189,fg73r220,fg73r54,fg73r218,fg73r131,fg73r33,fg73r209,fg73r67,fg73r122,fg73r83,fg73r204,fg73r132,fg73r193,fg73r152,fg73r153,fg73r198,fg73r219,fg73r137],[1,71732721448960,82440154487808,938826529971,1898730650880,68354303431680,38520713887284,16114816875520,98554971363328,66325337612288,3232439136590,5353716519424,4052732598491,1061072330544,1784313757219,16114816875520,1321672277925,47468266272000]⟩,⟨[fg73r189,fg73r131,fg73r54,fg73r198,fg73r122,fg73r209,fg73r221,fg73r145,fg73r67,fg73r33,fg73r132,fg73r193,fg73r141,fg73r140,fg73r204,fg73r222,fg73r137,fg73r223],[1,1898730650880,82440154487808,16114816875520,98554971363328,38520713887284,71732721448960,66325337612288,16114816875520,68354303431680,5353716519424,4052732598491,1061072330544,1784313757219,3232439136590,1321672277925,47468266272000,938826529971]⟩]
private theorem fg73k9:WidePrice73.allOkay73 17 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r189,fg73r224,fg73r225,fg73r54,fg73r198,fg73r56,fg73r113,fg73r67,fg73r33,fg73r226,fg73r131,fg73r138,fg73r44,fg73r193,fg73r194,fg73r195,fg73r196,fg73r137,fg73r197],[1,3144567926016,43039632869376,10707433038848,30461361165312,1870838665216,3232439136590,30461361165312,25314670562304,43039632869376,1898730650880,5353716519424,73500994034688,4052732598491,1061072330544,1784313757219,1321672277925,42114549752576,44326112714878]⟩,⟨[fg73r189,fg73r198,fg73r224,fg73r56,fg73r54,fg73r33,fg73r113,fg73r67,fg73r226,fg73r225,fg73r131,fg73r138,fg73r44,fg73r193,fg73r194,fg73r200,fg73r196,fg73r137,fg73r197],[1,30461361165312,4928881683235,1870838665216,10707433038848,25314670562304,3232439136590,30461361165312,43039632869376,43039632869376,1898730650880,5353716519424,73500994034688,4052732598491,1061072330544,1784313757219,1321672277925,42114549752576,44326112714878]⟩,⟨[fg73r189,fg73r198,fg73r150,fg73r56,fg73r54,fg73r33,fg73r113,fg73r67,fg73r226,fg73r225,fg73r131,fg73r138,fg73r44,fg73r193,fg73r201,fg73r200,fg73r196,fg73r137,fg73r197],[1,30461361165312,8112098674867,1870838665216,10707433038848,25314670562304,3232439136590,30461361165312,43039632869376,43039632869376,1898730650880,5353716519424,73500994034688,4052732598491,1061072330544,1784313757219,1321672277925,42114549752576,44326112714878]⟩,⟨[fg73r189,fg73r227,fg73r228,fg73r191,fg73r51,fg73r202,fg73r203,fg73r226,fg73r204,fg73r33,fg73r157,fg73r138,fg73r193,fg73r205,fg73r200,fg73r196,fg73r137,fg73r154],[1,71129218437120,1898730650880,111193795593728,89085363821364,9502268082636,38520713887284,1898730650880,3232439136590,169031899474688,49921712620800,5353716519424,4052732598491,1061072330544,1784313757219,1321672277925,42114549752576,14099260201181]⟩,⟨[fg73r189,fg73r227,fg73r228,fg73r191,fg73r226,fg73r51,fg73r202,fg73r203,fg73r138,fg73r204,fg73r157,fg73r33,fg73r193,fg73r229,fg73r200,fg73r196,fg73r137,fg73r230],[1,71129218437120,1898730650880,111193795593728,1898730650880,89085363821364,9502268082636,38520713887284,5353716519424,3232439136590,49921712620800,169031899474688,4052732598491,1061072330544,1784313757219,1321672277925,42114549752576,10916043209549]⟩,⟨[fg73r189,fg73r227,fg73r228,fg73r191,fg73r226,fg73r51,fg73r202,fg73r203,fg73r157,fg73r204,fg73r33,fg73r138,fg73r193,fg73r201,fg73r200,fg73r196,fg73r137,fg73r231],[1,71129218437120,1898730650880,111193795593728,1898730650880,89085363821364,9502268082636,38520713887284,49921712620800,3232439136590,169031899474688,5353716519424,4052732598491,1061072330544,1784313757219,1321672277925,42114549752576,10916043209549]⟩,⟨[fg73r189,fg73r198,fg73r207,fg73r144,fg73r33,fg73r232,fg73r113,fg73r67,fg73r191,fg73r131,fg73r157,fg73r138,fg73r233,fg73r234,fg73r153,fg73r196,fg73r235,fg73r137,fg73r197],[1,16114816875520,3755306119884,32229633751040,39558648772608,35866360724480,3232439136590,16114816875520,10707433038848,1898730650880,55617904573440,5353716519424,31813628125989,1061072330544,1784313757219,1321672277925,4052732598491,42114549752576,101712289874046]⟩,⟨[fg73r189,fg73r198,fg73r207,fg73r144,fg73r33,fg73r232,fg73r113,fg73r67,fg73r191,fg73r131,fg73r157,fg73r138,fg73r236,fg73r237,fg73r197,fg73r140,fg73r219,fg73r137,fg73r238],[1,16114816875520,3755306119884,32229633751040,39558648772608,35866360724480,3232439136590,16114816875520,10707433038848,1898730650880,55617904573440,5353716519424,1061072330544,35866360724480,101712289874046,1784313757219,1321672277925,42114549752576,4052732598491]⟩,⟨[fg73r189,fg73r198,fg73r207,fg73r144,fg73r33,fg73r239,fg73r113,fg73r67,fg73r191,fg73r131,fg73r157,fg73r138,fg73r197,fg73r232,fg73r140,fg73r219,fg73r235,fg73r137,fg73r214],[1,16114816875520,3755306119884,32229633751040,39558648772608,31813628125989,3232439136590,16114816875520,10707433038848,1898730650880,55617904573440,5353716519424,101712289874046,35866360724480,1784313757219,1321672277925,4052732598491,42114549752576,1061072330544]⟩,⟨[fg73r189,fg73r240,fg73r226,fg73r56,fg73r138,fg73r191,fg73r198,fg73r113,fg73r67,fg73r241,fg73r197,fg73r242,fg73r131,fg73r134,fg73r243,fg73r200,fg73r219,fg73r137,fg73r188],[3,90055259002880,55617904573440,108322235482112,16061149558272,32122299116544,127406187097088,9697317409770,127406187097088,91512045835264,169000441745786,-147129950408704,5696191952640,12158197795473,3183216991632,5352941271657,3965016833775,126343649257728,42347347825177]⟩,⟨[fg73r189,fg73r33,fg73r198,fg73r145,fg73r122,fg73r218,fg73r113,fg73r67,fg73r131,fg73r244,fg73r197,fg73r242,fg73r132,fg73r193,fg73r152,fg73r153,fg73r54,fg73r219,fg73r137],[1,25314670562304,30461361165312,66325337612288,41168794204160,8112098674867,3232439136590,30461361165312,1898730650880,43039632869376,44326112714878,-43039632869376,5353716519424,4052732598491,1061072330544,1784313757219,10707433038848,1321672277925,47468266272000]⟩,⟨[fg73r189,fg73r220,fg73r228,fg73r218,fg73r157,fg73r46,fg73r33,fg73r209,fg73r204,fg73r242,fg73r132,fg73r193,fg73r152,fg73r153,fg73r245,fg73r219,fg73r137,fg73r191],[1,190281418844160,1898730650880,-10916043209549,66325337612288,-106198681280768,260725686414848,180779150761524,3232439136590,71129218437120,5353716519424,4052732598491,1061072330544,1784313757219,69230487786240,1321672277925,47468266272000,202887582533888]⟩,⟨[fg73r189,fg73r139,fg73r242,fg73r138,fg73r198,fg73r54,fg73r33,fg73r113,fg73r67,fg73r131,fg73r197,fg73r44,fg73r56,fg73r193,fg73r152,fg73r153,fg73r219,fg73r226,fg73r218],[1,42114549752576,-43039632869376,47468266272000,30461361165312,10707433038848,25314670562304,3232439136590,30461361165312,1898730650880,44326112714878,157730093539840,1870838665216,4052732598491,1061072330544,1784313757219,1321672277925,43039632869376,8112098674867]⟩,⟨[fg73r189,fg73r246,fg73r131,fg73r226,fg73r83,fg73r247,fg73r113,fg73r67,fg73r122,fg73r248,fg73r197,fg73r242,fg73r132,fg73r134,fg73r167,fg73r149,fg73r196,fg73r137,fg73r249],[1,46315484807168,1898730650880,10004926402560,36310558404608,29174688514560,3232439136590,58349377029120,36310558404608,39882121553408,36606076810366,-39179614917120,5353716519424,4052732598491,1061072330544,1784313757219,1321672277925,47468266272000,7468762349491]⟩,⟨[fg73r189,fg73r250,fg73r242,fg73r131,fg73r113,fg73r67,fg73r226,fg73r197,fg73r157,fg73r33,fg73r191,fg73r132,fg73r134,fg73r167,fg73r149,fg73r198,fg73r196,fg73r137,fg73r249],[1,35868063779840,-21518794601472,1898730650880,3232439136590,23287748409344,21518794601472,1284436179070,1768953807872,93411005648896,46575496818688,5353716519424,4052732598491,1061072330544,1784313757219,23287748409344,1321672277925,47468266272000,4525292296883]⟩,⟨[fg73r189,fg73r67,fg73r242,fg73r198,fg73r54,fg73r33,fg73r113,fg73r139,fg73r131,fg73r197,fg73r138,fg73r44,fg73r56,fg73r134,fg73r167,fg73r149,fg73r196,fg73r226,fg73r249],[1,30461361165312,-43039632869376,30461361165312,10707433038848,25314670562304,3232439136590,42114549752576,1898730650880,44326112714878,47468266272000,157730093539840,1870838665216,4052732598491,1061072330544,1784313757219,1321672277925,43039632869376,8112098674867]⟩,⟨[fg73r189,fg73r131,fg73r251,fg73r191,fg73r242,fg73r113,fg73r252,fg73r241,fg73r197,fg73r144,fg73r226,fg73r132,fg73r193,fg73r141,fg73r140,fg73r222,fg73r137,fg73r223],[3,5696191952640,772813641158656,32122299116544,-83426856860160,9697317409770,228460208739840,17101519247872,41594254648698,390595079867392,66325337612288,16061149558272,12158197795473,3183216991632,5352941271657,3965016833775,142404798816000,35759306461593]⟩,⟨[fg73r189,fg73r242,fg73r54,fg73r131,fg73r253,fg73r33,fg73r209,fg73r83,fg73r204,fg73r122,fg73r132,fg73r193,fg73r141,fg73r140,fg73r254,fg73r222,fg73r137,fg73r223],[1,48344450626560,163014238865408,1898730650880,152306805826560,116698754058240,135209615140404,66325337612288,3232439136590,163014238865408,5353716519424,4052732598491,1061072330544,1784313757219,48344450626560,1321672277925,47468266272000,-7118581907789]⟩,⟨[fg73r189,fg73r132,fg73r242,fg73r54,fg73r198,fg73r33,fg73r113,fg73r67,fg73r197,fg73r131,fg73r83,fg73r255,fg73r193,fg73r141,fg73r140,fg73r122,fg73r222,fg73r137,fg73r223],[1,5353716519424,-43039632869376,10707433038848,30461361165312,25314670562304,3232439136590,30461361165312,44326112714878,1898730650880,66325337612288,43039632869376,4052732598491,1061072330544,1784313757219,41168794204160,1321672277925,47468266272000,8112098674867]⟩,⟨[fg73r189,fg73r228,fg73r51,fg73r242,fg73r198,fg73r144,fg73r113,fg73r67,fg73r256,fg73r197,fg73r83,fg73r132,fg73r193,fg73r141,fg73r140,fg73r56,fg73r222,fg73r137,fg73r223],[1,1898730650880,436777471512832,-222793086950400,172871374329600,11392383905280,3232439136590,172871374329600,224691817601280,403833020876926,66325337612288,5353716519424,4052732598491,1061072330544,1784313757219,315171824756992,1321672277925,47468266272000,75519643955251]⟩,⟨[fg73r189,fg73r67,fg73r242,fg73r131,fg73r244,fg73r33,fg73r113,fg73r198,fg73r257,fg73r197,fg73r145,fg73r132,fg73r193,fg73r141,fg73r140,fg73r122,fg73r222,fg73r137,fg73r223],[5,163014238865408,-247320463463424,9493653254400,247320463463424,94451053694976,16162195682950,163014238865408,53537165194240,285875161807478,331626688061440,26768582597120,20263662992455,5305361652720,8921568786095,163014238865408,6608361389625,237341331360000,45914209893759]⟩,⟨[fg73r189,fg73r204,fg73r242,fg73r253,fg73r131,fg73r191,fg73r209,fg73r245,fg73r33,fg73r157,fg73r132,fg73r193,fg73r141,fg73r140,fg73r46,fg73r222,fg73r137,fg73r223],[1,3232439136590,48344450626560,152306805826560,1898730650880,163014238865408,135209615140404,48344450626560,279712992923648,66325337612288,5353716519424,4052732598491,1061072330544,1784313757219,-66325337612288,1321672277925,47468266272000,-7118581907789]⟩,⟨[fg73r189,fg73r198,fg73r33,fg73r138,fg73r54,fg73r242,fg73r113,fg73r67,fg73r131,fg73r197,fg73r139,fg73r44,fg73r56,fg73r193,fg73r141,fg73r140,fg73r222,fg73r226,fg73r223],[1,30461361165312,25314670562304,47468266272000,10707433038848,-43039632869376,3232439136590,30461361165312,1898730650880,44326112714878,42114549752576,157730093539840,1870838665216,4052732598491,1061072330544,1784313757219,1321672277925,43039632869376,8112098674867]⟩,⟨[fg73r189,fg73r258,fg73r226,fg73r33,fg73r259,fg73r260,fg73r209,fg73r191,fg73r204,fg73r242,fg73r138,fg73r134,fg73r229,fg73r261,fg73r157,fg73r219,fg73r168,fg73r262],[9,17088575857920,79054517204480,205558950419712,171566348172800,427486632285440,1214436413726676,609296408924672,29091952229310,1288848258941440,427214396448000,36474593386419,9549650974896,16058823814971,92511830968320,11895050501325,71436582330624,-234952995749301]⟩,⟨[fg73r189,fg73r242,fg73r263,fg73r264,fg73r144,fg73r265,fg73r209,fg73r204,fg73r266,fg73r267,fg73r170,fg73r173,fg73r134,fg73r229,fg73r261,fg73r219,fg73r137,fg73r262],[3,279712992923648,591548284963840,414392633967616,209329723672576,1038114991607808,674988127509148,9697317409770,5696191952640,279712992923648,99488006418432,83426856860160,12158197795473,3183216991632,5352941271657,3965016833775,142404798816000,-124953904215271]⟩,⟨[fg73r189,fg73r268,fg73r263,fg73r269,fg73r226,fg73r51,fg73r197,fg73r113,fg73r270,fg73r242,fg73r170,fg73r44,fg73r134,fg73r229,fg73r261,fg73r219,fg73r137,fg73r262],[7,19449792343040,2281869858962432,25608470129920,1141099672057856,2206917827690496,1600931426087794,22627073956130,2063004596734976,-946601748627456,37476015635968,3033973684159488,28369128189437,7427506313808,12490196300533,9251705945475,332277863904000,271423152398821]⟩,⟨[fg73r189,fg73r242,fg73r263,fg73r226,fg73r241,fg73r267,fg73r209,fg73r204,fg73r271,fg73r265,fg73r170,fg73r122,fg73r134,fg73r229,fg73r261,fg73r219,fg73r137,fg73r262],[1,-10004926402560,127406187097088,18539301524480,49815001907200,58349377029120,18510861082164,3232439136590,1898730650880,104664861836288,5353716519424,86125560311808,4052732598491,1061072330544,1784313757219,1321672277925,47468266272000,-7118581907789]⟩,⟨[fg73r189,fg73r268,fg73r242,fg73r122,fg73r54,fg73r33,fg73r209,fg73r272,fg73r204,fg73r170,fg73r173,fg73r134,fg73r229,fg73r261,fg73r273,fg73r219,fg73r137,fg73r262],[1,949365325440,47906358449280,163014238865408,47338031103488,76825410389760,134333430785844,38412705194880,3232439136590,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,75043303259520,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r189,fg73r268,fg73r191,fg73r46,fg73r242,fg73r209,fg73r33,fg73r204,fg73r273,fg73r157,fg73r170,fg73r134,fg73r229,fg73r261,fg73r245,fg73r219,fg73r137,fg73r262],[1,949365325440,200988851883008,-93592517591040,86319063644160,211158841175604,277814262272768,3232439136590,190281418844160,55617904573440,5353716519424,4052732598491,1061072330544,1784313757219,76825410389760,1321672277925,47468266272000,-16612235162189]⟩,⟨[fg73r189,fg73r274,fg73r242,fg73r275,fg73r204,fg73r209,fg73r270,fg73r51,fg73r122,fg73r170,fg73r173,fg73r134,fg73r229,fg73r261,fg73r33,fg73r219,fg73r137,fg73r262],[1,949365325440,-18315299032320,8821645777920,3232439136590,1890115822644,123621669185280,27267179978752,182001545374208,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,114800023407360,1321672277925,47468266272000,14293182134131]⟩,⟨[fg73r189,fg73r270,fg73r197,fg73r271,fg73r33,fg73r256,fg73r113,fg73r226,fg73r241,fg73r242,fg73r170,fg73r122,fg73r134,fg73r229,fg73r261,fg73r219,fg73r137,fg73r262],[1,84183977692416,19218468068990,1898730650880,127406187097088,5353716519424,3232439136590,18539301524480,6592792502528,-30485810546432,5353716519424,149828653860352,4052732598491,1061072330544,1784313757219,1321672277925,47468266272000,13927412515315]⟩,⟨[fg73r189,fg73r276,fg73r33,fg73r54,fg73r242,fg73r260,fg73r209,fg73r277,fg73r204,fg73r170,fg73r173,fg73r134,fg73r229,fg73r261,fg73r191,fg73r219,fg73r137,fg73r262],[1,1898730650880,13803816700928,35618295791360,198898887744000,75345277518080,134937379302964,36630598064640,3232439136590,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,163014238865408,1321672277925,47468266272000,-26105888416589]⟩]
private theorem fg73k10:WidePrice73.allOkay73 18 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r189,fg73r276,fg73r54,fg73r204,fg73r277,fg73r242,fg73r209,fg73r33,fg73r260,fg73r170,fg73r173,fg73r134,fg73r229,fg73r261,fg73r191,fg73r219,fg73r137,fg73r262],[1,1898730650880,35618295791360,3232439136590,36630598064640,198898887744000,134937379302964,13803816700928,75345277518080,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,163014238865408,1321672277925,47468266272000,-26105888416589]⟩,⟨[fg73r189,fg73r258,fg73r226,fg73r33,fg73r259,fg73r191,fg73r209,fg73r260,fg73r204,fg73r242,fg73r138,fg73r193,fg73r278,fg73r200,fg73r157,fg73r196,fg73r168,fg73r231],[9,17088575857920,79054517204480,205558950419712,171566348172800,609296408924672,1214436413726676,427486632285440,29091952229310,1288848258941440,427214396448000,36474593386419,9549650974896,16058823814971,92511830968320,11895050501325,71436582330624,234952995749301]⟩,⟨[fg73r189,fg73r268,fg73r242,fg73r33,fg73r272,fg73r260,fg73r54,fg73r209,fg73r204,fg73r170,fg73r173,fg73r193,fg73r278,fg73r200,fg73r259,fg73r196,fg73r137,fg73r231],[1,949365325440,41442542276096,8245923303424,4122961651712,9275309123328,15859780510464,84304561946164,3232439136590,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,40753559716352,1321672277925,47468266272000,16612235162189]⟩,⟨[fg73r189,fg73r274,fg73r204,fg73r241,fg73r260,fg73r209,fg73r33,fg73r279,fg73r122,fg73r170,fg73r173,fg73r193,fg73r278,fg73r200,fg73r242,fg73r196,fg73r137,fg73r231],[3,2848095976320,9697317409770,26464937333760,123621669185280,252913685838492,1415148832256,13940043083008,559944679205632,99488006418432,83426856860160,12158197795473,3183216991632,5352941271657,315919110458880,3965016833775,142404798816000,49836705486567]⟩,⟨[fg73r189,fg73r276,fg73r33,fg73r54,fg73r242,fg73r260,fg73r209,fg73r277,fg73r204,fg73r170,fg73r173,fg73r193,fg73r278,fg73r200,fg73r191,fg73r196,fg73r137,fg73r231],[1,1898730650880,13803816700928,35618295791360,198898887744000,75345277518080,134937379302964,36630598064640,3232439136590,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,163014238865408,1321672277925,47468266272000,26105888416589]⟩,⟨[fg73r189,fg73r276,fg73r33,fg73r204,fg73r277,fg73r54,fg73r209,fg73r242,fg73r260,fg73r170,fg73r173,fg73r193,fg73r278,fg73r200,fg73r191,fg73r196,fg73r137,fg73r231],[1,1898730650880,13803816700928,3232439136590,36630598064640,35618295791360,134937379302964,198898887744000,75345277518080,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,163014238865408,1321672277925,47468266272000,26105888416589]⟩,⟨[fg73r189,fg73r258,fg73r226,fg73r33,fg73r259,fg73r191,fg73r209,fg73r204,fg73r242,fg73r260,fg73r138,fg73r193,fg73r201,fg73r200,fg73r157,fg73r196,fg73r168,fg73r280],[9,17088575857920,79054517204480,205558950419712,171566348172800,609296408924672,1214436413726676,29091952229310,1288848258941440,427486632285440,427214396448000,36474593386419,9549650974896,16058823814971,92511830968320,11895050501325,71436582330624,234952995749301]⟩,⟨[fg73r189,fg73r268,fg73r242,fg73r272,fg73r260,fg73r54,fg73r209,fg73r204,fg73r33,fg73r259,fg73r170,fg73r173,fg73r193,fg73r201,fg73r200,fg73r196,fg73r137,fg73r280],[1,949365325440,41442542276096,4122961651712,9275309123328,15859780510464,84304561946164,3232439136590,8245923303424,40753559716352,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,1321672277925,47468266272000,16612235162189]⟩,⟨[fg73r189,fg73r274,fg73r191,fg73r204,fg73r281,fg73r33,fg73r209,fg73r259,fg73r173,fg73r157,fg73r170,fg73r193,fg73r201,fg73r200,fg73r242,fg73r196,fg73r137,fg73r280],[1,949365325440,5118397305088,3232439136590,16192788641920,5118397305088,84304561946164,33836080197760,7039538647680,41538827278080,12393255167104,4052732598491,1061072330544,1784313757219,-9493653254400,1321672277925,47468266272000,16612235162189]⟩,⟨[fg73r189,fg73r276,fg73r260,fg73r54,fg73r242,fg73r277,fg73r209,fg73r33,fg73r204,fg73r170,fg73r173,fg73r193,fg73r201,fg73r200,fg73r191,fg73r196,fg73r137,fg73r280],[1,1898730650880,75345277518080,35618295791360,198898887744000,36630598064640,134937379302964,13803816700928,3232439136590,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,163014238865408,1321672277925,47468266272000,26105888416589]⟩,⟨[fg73r189,fg73r276,fg73r33,fg73r204,fg73r277,fg73r54,fg73r209,fg73r242,fg73r260,fg73r170,fg73r173,fg73r193,fg73r201,fg73r200,fg73r191,fg73r196,fg73r137,fg73r280],[1,1898730650880,13803816700928,3232439136590,36630598064640,35618295791360,134937379302964,198898887744000,75345277518080,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,163014238865408,1321672277925,47468266272000,26105888416589]⟩,⟨[fg73r189,fg73r226,fg73r242,fg73r247,fg73r282,fg73r33,fg73r283,fg73r67,fg73r54,fg73r198,fg73r131,fg73r138,fg73r44,fg73r193,fg73r167,fg73r149,fg73r219,fg73r137,fg73r284],[1,41168794204160,-43039632869376,1870838665216,-3232439136590,23443831897088,8112098674867,32332199830528,12578271704064,28590522500096,1898730650880,5353716519424,67888478039040,4052732598491,1061072330544,1784313757219,1321672277925,42114549752576,-47558551851468]⟩,⟨[fg73r189,fg73r198,fg73r33,fg73r226,fg73r282,fg73r242,fg73r54,fg73r67,fg73r131,fg73r284,fg73r56,fg73r138,fg73r44,fg73r134,fg73r167,fg73r149,fg73r219,fg73r137,fg73r285],[1,30461361165312,25314670562304,43039632869376,-3232439136590,-43039632869376,10707433038848,30461361165312,1898730650880,-47558551851468,1870838665216,5353716519424,73500994034688,4052732598491,1061072330544,1784313757219,1321672277925,42114549752576,8112098674867]⟩,⟨[fg73r189,fg73r258,fg73r282,fg73r33,fg73r259,fg73r260,fg73r226,fg73r191,fg73r284,fg73r242,fg73r138,fg73r193,fg73r167,fg73r149,fg73r157,fg73r219,fg73r168,fg73r286],[9,17088575857920,-29091952229310,205558950419712,171566348172800,427486632285440,79054517204480,609296408924672,1214436413726676,1288848258941440,427214396448000,36474593386419,9549650974896,16058823814971,92511830968320,11895050501325,71436582330624,234952995749301]⟩,⟨[fg73r189,fg73r268,fg73r54,fg73r33,fg73r282,fg73r260,fg73r242,fg73r272,fg73r284,fg73r170,fg73r173,fg73r193,fg73r167,fg73r149,fg73r259,fg73r219,fg73r137,fg73r286],[1,949365325440,15859780510464,8245923303424,-3232439136590,9275309123328,41442542276096,4122961651712,84304561946164,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,40753559716352,1321672277925,47468266272000,16612235162189]⟩,⟨[fg73r189,fg73r274,fg73r282,fg73r284,fg73r281,fg73r259,fg73r33,fg73r191,fg73r173,fg73r157,fg73r170,fg73r193,fg73r167,fg73r149,fg73r242,fg73r219,fg73r137,fg73r286],[1,949365325440,-3232439136590,84304561946164,16192788641920,33836080197760,5118397305088,5118397305088,7039538647680,41538827278080,12393255167104,4052732598491,1061072330544,1784313757219,-9493653254400,1321672277925,47468266272000,16612235162189]⟩,⟨[fg73r189,fg73r276,fg73r33,fg73r284,fg73r242,fg73r260,fg73r277,fg73r54,fg73r282,fg73r170,fg73r173,fg73r193,fg73r167,fg73r149,fg73r191,fg73r219,fg73r137,fg73r286],[1,1898730650880,13803816700928,134937379302964,198898887744000,75345277518080,36630598064640,35618295791360,-3232439136590,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,163014238865408,1321672277925,47468266272000,26105888416589]⟩,⟨[fg73r189,fg73r276,fg73r282,fg73r33,fg73r277,fg73r242,fg73r54,fg73r284,fg73r260,fg73r170,fg73r173,fg73r193,fg73r167,fg73r149,fg73r191,fg73r219,fg73r137,fg73r286],[1,1898730650880,-3232439136590,13803816700928,36630598064640,198898887744000,35618295791360,134937379302964,75345277518080,33162668806144,27808952286720,4052732598491,1061072330544,1784313757219,163014238865408,1321672277925,47468266272000,26105888416589]⟩,⟨[fg73r189,fg73r226,fg73r287,fg73r247,fg73r288,fg73r33,fg73r242,fg73r67,fg73r54,fg73r198,fg73r131,fg73r138,fg73r44,fg73r193,fg73r167,fg73r149,fg73r219,fg73r137,fg73r289],[3,123506382612480,3232439136590,5612515995648,24336296024601,70331495691264,-129118898608128,96996599491584,37734815112192,85771567500288,5696191952640,16061149558272,203665434117120,12158197795473,3183216991632,5352941271657,3965016833775,126343649257728,-139443216417814]⟩,⟨[fg73r189,fg73r131,fg73r287,fg73r33,fg73r226,fg73r247,fg73r242,fg73r259,fg73r67,fg73r54,fg73r289,fg73r198,fg73r138,fg73r134,fg73r167,fg73r149,fg73r219,fg73r137,fg73r290],[3,5696191952640,3232439136590,70331495691264,55617904573440,39556755015168,-95174659588608,42430298774400,105482659246464,71679054131712,-71554738378774,26369149216128,16061149558272,12158197795473,3183216991632,5352941271657,3965016833775,126343649257728,11607206392281]⟩,⟨[fg73r189,fg73r291,fg73r289,fg73r33,fg73r260,fg73r242,fg73r191,fg73r228,fg73r204,fg73r259,fg73r226,fg73r138,fg73r193,fg73r167,fg73r149,fg73r157,fg73r219,fg73r137],[9,98244388885941,485323843788756,63154151603712,170525084199680,410368877800960,283980557407232,17088575857920,29091952229310,229794088133120,118294950656000,48183448674816,36474593386419,9549650974896,16058823814971,145676289192960,11895050501325,379030947773184]⟩,⟨[fg73r189,fg73r226,fg73r242,fg73r54,fg73r259,fg73r292,fg73r260,fg73r67,fg73r33,fg73r198,fg73r131,fg73r138,fg73r44,fg73r193,fg73r167,fg73r149,fg73r219,fg73r137,fg73r293],[3,74294867122704,-44076593382168,42195057030056,60975470921646,9697317409770,10072757913512,42711491446734,130768043172336,42711491446734,5696191952640,16061149558272,56030887647792,12158197795473,3183216991632,5352941271657,3965016833775,126343649257728,3184759346762]⟩]
private theorem fg73k11:WidePrice73.allOkay73 18 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r189,fg73r207,fg73r54,fg73r198,fg73r56,fg73r294,fg73r113,fg73r67,fg73r33,fg73r226,fg73r131,fg73r138,fg73r44,fg73r295,fg73r234,fg73r153,fg73r196,fg73r296,fg73r137,fg73r197],[1,32448394699468,10707433038848,30461361165312,1870838665216,10759908217344,3232439136590,30461361165312,25314670562304,43039632869376,1898730650880,5353716519424,73500994034688,6707175618853,1061072330544,1784313757219,1321672277925,4052732598491,42114549752576,44326112714878]⟩,⟨[fg73r189,fg73r207,fg73r54,fg73r198,fg73r56,fg73r294,fg73r113,fg73r67,fg73r33,fg73r226,fg73r131,fg73r138,fg73r44,fg73r236,fg73r297,fg73r197,fg73r140,fg73r219,fg73r137,fg73r238],[1,32448394699468,10707433038848,30461361165312,1870838665216,10759908217344,3232439136590,30461361165312,25314670562304,43039632869376,1898730650880,5353716519424,73500994034688,1061072330544,10759908217344,44326112714878,1784313757219,1321672277925,42114549752576,4052732598491]⟩,⟨[fg73r189,fg73r207,fg73r54,fg73r198,fg73r56,fg73r239,fg73r113,fg73r67,fg73r33,fg73r298,fg73r131,fg73r138,fg73r44,fg73r197,fg73r299,fg73r140,fg73r219,fg73r235,fg73r137,fg73r214],[1,32448394699468,10707433038848,30461361165312,1870838665216,6707175618853,3232439136590,30461361165312,25314670562304,43039632869376,1898730650880,5353716519424,73500994034688,44326112714878,10759908217344,1784313757219,1321672277925,4052732598491,42114549752576,1061072330544]⟩,⟨[fg73r189,fg73r207,fg73r128,fg73r198,fg73r191,fg73r294,fg73r209,fg73r67,fg73r33,fg73r226,fg73r131,fg73r300,fg73r138,fg73r210,fg73r204,fg73r211,fg73r215,fg73r296,fg73r137,fg73r214],[3,43687779147580,97265582363784,64555381020524,150343221654972,12158197795473,18296559298068,64555381020524,285818000593476,48632791181892,5696191952640,20955340174644,16061149558272,3965016833775,9697317409770,5352941271657,15922589838632,12158197795473,126343649257728,3183216991632]⟩]
private theorem fg73k12:WidePrice73.allOkay73 19 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r189,fg73r198,fg73r207,fg73r144,fg73r33,fg73r232,fg73r191,fg73r67,fg73r204,fg73r131,fg73r157,fg73r138,fg73r301,fg73r302,fg73r303,fg73r235,fg73r304,fg73r305,fg73r306,fg73r137,fg73r307],[1,16114816875520,3755306119884,32229633751040,39558648772608,29114516218410,10707433038848,16114816875520,3232439136590,1898730650880,55617904573440,5353716519424,1784313757219,25061783619919,1061072330544,4052732598491,3183216991632,1321672277925,3568627514438,42114549752576,4697594530960]⟩,⟨[fg73r189,fg73r207,fg73r308,fg73r54,fg73r122,fg73r208,fg73r61,fg73r33,fg73r131,fg73r132,fg73r282,fg73r309,fg73r213,fg73r310,fg73r306,fg73r311,fg73r232,fg73r137,fg73r307],[1,3755306119884,4052732598491,10707433038848,163014238865408,8057408437760,17008955192916,21687945613396,1898730650880,5353716519424,-3232439136590,1784313757219,33162668806144,1061072330544,3183216991632,1321672277925,3568627514438,47468266272000,4697594530960]⟩,⟨[fg73r189,fg73r207,fg73r308,fg73r54,fg73r139,fg73r122,fg73r208,fg73r33,fg73r131,fg73r138,fg73r44,fg73r282,fg73r309,fg73r61,fg73r310,fg73r306,fg73r311,fg73r232,fg73r307],[1,3755306119884,4052732598491,10707433038848,42114549752576,163014238865408,8057408437760,54850614419540,1898730650880,47468266272000,28611194931712,-3232439136590,1784313757219,50171623999060,1061072330544,3183216991632,1321672277925,3568627514438,4697594530960]⟩,⟨[fg73r189,fg73r198,fg73r308,fg73r207,fg73r67,fg73r33,fg73r191,fg73r131,fg73r157,fg73r170,fg73r282,fg73r309,fg73r215,fg73r310,fg73r306,fg73r46,fg73r311,fg73r232,fg73r137,fg73r307],[1,16114816875520,4052732598491,3755306119884,16114816875520,65558047458388,10707433038848,1898730650880,55617904573440,5353716519424,-3232439136590,1784313757219,58229032436820,1061072330544,3183216991632,-84228431122600,1321672277925,3568627514438,47468266272000,4697594530960]⟩,⟨[fg73r189,fg73r198,fg73r308,fg73r33,fg73r287,fg73r67,fg73r191,fg73r131,fg73r157,fg73r138,fg73r207,fg73r309,fg73r215,fg73r310,fg73r306,fg73r213,fg73r311,fg73r232,fg73r137,fg73r289],[3,48344450626560,12158197795473,133502819033214,3232439136590,48344450626560,32122299116544,5696191952640,40511067036420,16061149558272,11265918359652,5352941271657,111515773968510,3183216991632,9549650974896,63171323341950,3965016833775,10705882543314,126343649257728,-10860344456290]⟩,⟨[fg73r189,fg73r198,fg73r308,fg73r33,fg73r292,fg73r67,fg73r191,fg73r131,fg73r157,fg73r138,fg73r207,fg73r309,fg73r215,fg73r310,fg73r306,fg73r213,fg73r311,fg73r232,fg73r137,fg73r293],[1,16114816875520,4052732598491,44500939677738,3232439136590,16114816875520,10707433038848,1898730650880,13503689012140,5353716519424,3755306119884,1784313757219,37171924656170,1061072330544,3183216991632,21057107780650,1321672277925,3568627514438,42114549752576,1465155394370]⟩]
private theorem fg73k13:WidePrice73.allOkay73 20 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r189,fg73r207,fg73r54,fg73r198,fg73r56,fg73r294,fg73r226,fg73r67,fg73r33,fg73r204,fg73r131,fg73r138,fg73r44,fg73r312,fg73r134,fg73r313,fg73r296,fg73r314,fg73r315,fg73r316,fg73r137,fg73r307],[1,32448394699468,10707433038848,30461361165312,1870838665216,4008063711274,43039632869376,30461361165312,25314670562304,3232439136590,1898730650880,5353716519424,73500994034688,1784313757219,44668887217,1061072330544,4008063711274,3183216991632,1321672277925,3568627514438,42114549752576,47558551851468]⟩,⟨[fg73r189,fg73r204,fg73r207,fg73r232,fg73r128,fg73r317,fg73r198,fg73r67,fg73r138,fg73r191,fg73r33,fg73r44,fg73r318,fg73r131,fg73r215,fg73r319,fg73r320,fg73r298,fg73r311,fg73r321,fg73r137,fg73r307],[3,9697317409770,72236799263084,9549650974896,37198788465588,12158197795473,78829891078276,78829891078276,16061149558272,69321087582132,163828374572232,107515250345124,3183216991632,5696191952640,6472871672920,12158197795473,5352941271657,91456321355148,3965016833775,10705882543314,126343649257728,105549104948028]⟩,⟨[fg73r189,fg73r204,fg73r207,fg73r232,fg73r128,fg73r317,fg73r198,fg73r67,fg73r138,fg73r191,fg73r33,fg73r44,fg73r309,fg73r131,fg73r319,fg73r215,fg73r313,fg73r298,fg73r311,fg73r321,fg73r137,fg73r307],[3,9697317409770,69153515080636,10705882543314,37198788465588,12158197795473,77288248987052,77288248987052,16061149558272,69321087582132,166140837709068,93640471524108,5352941271657,5696191952640,12158197795473,11868618992204,3183216991632,86831395081476,3965016833775,9549650974896,126343649257728,100924178674356]⟩,⟨[fg73r189,fg73r204,fg73r207,fg73r232,fg73r213,fg73r317,fg73r198,fg73r67,fg73r156,fg73r191,fg73r33,fg73r138,fg73r309,fg73r131,fg73r215,fg73r313,fg73r322,fg73r298,fg73r311,fg73r319,fg73r137,fg73r307],[1,3232439136590,16367420637076,3568627514438,785315313950,4052732598491,19713632752292,19713632752292,5414482763648,10707433038848,48561801750474,5353716519424,1784313757219,1898730650880,28620672211714,1061072330544,3183216991632,16210930393964,1321672277925,4052732598491,42114549752576,20908524924924]⟩,⟨[fg73r189,fg73r204,fg73r207,fg73r232,fg73r54,fg73r317,fg73r198,fg73r67,fg73r33,fg73r56,fg73r138,fg73r44,fg73r131,fg73r319,fg73r313,fg73r312,fg73r321,fg73r298,fg73r305,fg73r235,fg73r137,fg73r307],[7,22627073956130,226781411798540,446688872170,74952031271936,52902831918333,213050852608316,213050852608316,176845342838392,11845141814436,37476015635968,512898878303004,13291114556160,27922439317267,7427506313808,12490196300533,22282518941424,300741403439028,9251705945475,446688872170,294801848268032,333624565155748]⟩,⟨[fg73r189,fg73r204,fg73r207,fg73r128,fg73r294,fg73r198,fg73r67,fg73r138,fg73r191,fg73r33,fg73r44,fg73r303,fg73r131,fg73r215,fg73r296,fg73r301,fg73r226,fg73r323,fg73r304,fg73r137,fg73r307],[3,9697317409770,72236799263084,37198788465588,22864080338787,78829891078276,78829891078276,16061149558272,69321087582132,163828374572232,107515250345124,3183216991632,5696191952640,6472871672920,12158197795473,5352941271657,91456321355148,3965016833775,9549650974896,126343649257728,105549104948028]⟩,⟨[fg73r189,fg73r204,fg73r207,fg73r128,fg73r294,fg73r198,fg73r67,fg73r138,fg73r191,fg73r33,fg73r44,fg73r312,fg73r131,fg73r296,fg73r215,fg73r310,fg73r226,fg73r323,fg73r304,fg73r137,fg73r307],[3,9697317409770,69153515080636,37198788465588,21707848770369,77288248987052,77288248987052,16061149558272,69321087582132,166140837709068,93640471524108,5352941271657,5696191952640,12158197795473,11868618992204,3183216991632,86831395081476,3965016833775,10705882543314,126343649257728,100924178674356]⟩]
private theorem fg73k14:WidePrice73.allOkay73 21 fg73c14=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G256Psi73psiex1098a0n0R:JRulesB72 .e .psi 256 ⟨116698754058240,116698754058240,-163014238865408,28474327631156,75488027568844,-103962355200000,-19870122995404,0,3232439136590,114669788238848,1898730650880,-5353716519424,-41753153023874,0,4052732598491,0,1061072330544⟩ 1784313757219 1321672277925:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 0 ζ z0x0 re erz ezr h.q.hc h.q.hi h.pay.pos d2x0 z0x1 z0x3 d0x3 d1x3 bzero
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 1 ζ z0x0 re erz ezr h.q.hc h.q.hi h.pay.pos bone un z0x1 z0x3 d0x3 d1x3 d2x0
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 2 ζ z0x0 re erz ezr h.q.hc h.q.hi h.pay.pos d2x0 z0x1 z0x3 d0x3 d1x4 bzero
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 3 ζ z0x0 re erz ezr h.q.hc h.q.hi h.pay.pos bone un d2x0 z0x1 z0x3 d0x3 d1x4
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 4 ζ z0x0 re erz ezr h.q.hc h.q.hi h.pay.pos d2x0 z0x1 z0x3 d0x4 d1x3 bzero
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 5 ζ z0x0 re erz ezr h.q.hc h.q.hi h.pay.pos bone un d2x0 z0x1 z0x3 d0x4 d1x3
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 6 ζ z0x0 re erz ezr h.q.hc h.q.hi h.pay.pos d2x0 z0x1 z0x3 d0x4 d1x4 bzero
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 7 ζ z0x0 re erz ezr h.q.hc h.q.hi h.pay.pos bone un d2x0 z0x1 z0x3 d0x4 d1x4
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 0 ζ d2x1 hz.hw h.q.hv.1 az h.q.hr h.q.hc erz h.q.hv.2 bone ezr h.q.hL z0x1 d0x1 d1x1 d2x0 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 1 ζ rb h.limit ez ezr d2x0 h.q.hc d2x1 uv h.q.he.1 h.q.hL z0x1 d0x1 h.q.hi d1x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 2 ζ d2x3 erz h.q.hv.1 h.q.hc hz.hw h.q.hr d2x0 ut h.q.hL z0x1 d0x1 h.limit d1x1 bzero z0x0
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d2x0)
      ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d2x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 3 ζ h.q.hr erz h.q.he.1 h.q.hc d2x0 d4x0 h.q.hv.1 ut h.q.hL z0x1 d0x1 h.limit d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 4 ζ h.limit d4x1 h.q.he.1 erz h.q.hc d2x0 ezr ut h.q.hL z0x1 d0x1 h.q.hr d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 5 ζ d2x3 d4x0 h.q.he.1 h.q.hi h.q.hc d2x0 erz ezr ut h.q.hL z0x1 d0x1 h.q.hr d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 6 ζ d4x0 erz h.q.he.1 h.q.hc d2x0 h.limit ezr ut h.q.hL z0x1 d0x1 h.q.hr d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 7 ζ d4x0 erz h.limit h.q.he.1 h.q.hc d2x0 ezr ut h.q.hL z0x1 d0x1 h.q.hr d1x1 bzero z0x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d2x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 8 ζ h.q.hi d2x0 h.q.he.1 h.q.hv.1 h.q.hc d3x0 d4x0 h.q.hr ut h.q.hL z0x1 d0x1 erz d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 9 ζ h.q.hi d4x1 h.q.he.1 d3x0 h.q.hr h.q.hc d2x0 ezr h.q.hv.1 h.q.hL z0x1 d0x1 erz d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 10 ζ d2x3 d4x0 h.q.hi h.q.hr h.q.hc d2x0 h.q.he.1 ezr h.q.hv.1 h.q.hL z0x1 d0x1 erz d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 11 ζ d4x0 d3x0 h.q.he.1 h.q.hr h.q.hc d2x0 h.q.hi ezr h.q.hv.1 h.q.hL z0x1 d0x1 erz d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 12 ζ d4x0 d3x0 h.q.hi h.q.he.1 d2x2 h.q.hc d2x0 ezr ut h.q.hL z0x1 d0x1 erz d1x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 13 ζ d2x3 ut re erz h.q.hc d2x2 ezr d2x0 h.q.hL z0x1 d0x1 d1x1 bzero z0x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exact False.elim (WidePrice73.f8 fg73k5 0 h.so hz.hw h.q.he.1 d4x0 h.q.hv.2 h.b0 az h.q.hv.1 z0x0)
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d2x0)
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (WidePrice73.f1 fg73k0 0 d5x0 d2x0)
        ·exact False.elim (WidePrice73.f3 fg73k2 1 d5x0 d2x1)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 14 ζ h.limit h.q.hv.1 h.q.hr h.q.hc d5x0 h.q.he.1 d2x0 ut h.q.hL z0x1 d0x1 erz d1x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 15 ζ d5x1 erz h.q.hr h.q.he.1 h.q.hc h.limit ezr d2x0 h.q.hv.1 h.q.hL z0x1 d0x1 d1x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 16 ζ d2x3 d5x0 h.q.he.1 h.q.hr h.q.hc erz h.q.hi ezr d2x0 ut h.q.hL z0x1 d0x1 d1x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 17 ζ d5x0 h.q.he.1 h.q.hr h.q.hc erz h.limit ezr d2x0 ut h.q.hL z0x1 d0x1 d1x1 bzero z0x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 18 ζ d5x0 h.q.he.1 erz h.q.hc h.limit h.q.hr ezr d2x0 ut h.q.hL z0x1 d0x1 d1x1 bzero z0x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 19 ζ d2x3 rb h.q.he.1 h.q.hi h.q.hc d3x0 un d2x0 ezr h.q.hL z0x1 d0x1 d3x1 d1x1 bzero z0x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 1 d2x0 d4x0)
       ·exact False.elim (WidePrice73.f3 fg73k2 1 d4x0 d2x1)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 20 ζ d4x0 h.q.he.1 h.q.hc h.q.hr h.limit h.q.hv.1 d2x0 ut h.q.hL z0x1 d0x1 erz d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 21 ζ d4x1 h.q.he.1 h.q.hr h.limit h.q.hc ezr erz d2x0 h.q.hv.1 h.q.hL z0x1 d0x1 d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 22 ζ d2x3 d4x0 ezr h.q.hc erz h.q.hr d2x0 ut h.q.hL z0x1 d0x1 h.q.he.1 d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 23 ζ d4x0 h.q.hr ezr h.limit h.q.hc erz d2x0 ut h.q.hL z0x1 d0x1 h.q.he.1 d1x1 bzero z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 24 ζ d4x0 erz h.q.he.1 h.limit h.q.hc h.q.hr d2x0 ut h.q.hL z0x1 d0x1 ezr d1x1 bzero z0x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 25 ζ d2x3 erz ez vr h.q.hv.2 h.q.hc h.q.hi ut d2x0 h.q.hL z0x1 d0x1 d3x1 d1x1 bzero z0x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 26 ζ hz.hw h.q.hv.1 az h.q.hr h.q.hc erz h.q.hv.2 bone ezr d2x1 h.q.hL z0x1 d0x1 d1x2 d2x0 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 27 ζ h.limit ez ezr d2x0 h.q.hc d2x1 uv h.q.he.1 rb h.q.hL z0x1 d0x1 h.q.hi d1x2 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 28 ζ erz h.q.hv.1 h.q.hc hz.hw h.q.hr d2x0 ut d2x3 h.q.hL z0x1 d0x1 h.limit d1x2 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 29 ζ ezr h.q.hv.1 erz h.q.hc h.q.hi h.q.he.2 d2x0 un d2x3 h.q.hL z0x1 d0x1 h.limit d1x2 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 30 ζ ut re erz h.q.hc d2x2 ezr d2x0 d2x3 h.q.hL z0x1 d0x1 d1x2 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k8 31 ζ rb ez ezr d2x0 h.q.hc h.limit un h.q.he.1 d2x3 h.q.hL z0x1 d0x1 h.q.hi d1x2 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 0 ζ erz ez ezr d2x0 h.q.hc h.limit un h.q.he.1 d2x3 h.q.hL z0x1 d0x1 h.q.hi d1x2 bzero z0x0
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 8 ζ hz.hw ez ezr h.q.hc erz h.q.hv.2 um bone rb h.q.hL z0x1 d0x2 d1x1 bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 9 ζ hz.hw ez ezr h.q.hc erz h.q.hv.2 um bone rb h.q.hL z0x1 d0x2 d1x2 bzero z0x0
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 1 ζ d2x1 hz.hw h.q.hv.1 az h.q.hr h.q.hc erz h.q.hv.2 bone ezr h.q.hL z0x1 d0x1 d1x1 d2x0 z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 2 ζ rb h.limit ez ezr d2x0 h.q.hc d2x1 uv h.q.he.1 h.q.hL z0x1 d0x1 h.q.hi d1x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 3 ζ d2x3 erz h.q.hv.1 h.q.hc hz.hw h.q.hr d2x0 ut h.q.hL z0x1 d0x1 h.limit d1x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 4 ζ d2x3 ezr h.q.hv.1 erz h.q.hc h.q.hi h.q.he.2 d2x0 un h.q.hL z0x1 d0x1 h.limit d1x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 5 ζ d2x3 ut re erz h.q.hc d2x2 ezr d2x0 h.q.hL z0x1 d0x1 d1x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 6 ζ d2x3 rb ez ezr d2x0 h.q.hc h.limit un h.q.he.1 h.q.hL z0x1 d0x1 h.q.hi d1x1 bzero z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 7 ζ d2x3 erz ez ezr d2x0 h.q.hc h.limit un h.q.he.1 h.q.hL z0x1 d0x1 h.q.hi d1x1 bzero z0x0
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 10 ζ rb hz.hw ezr h.q.hc erz h.q.hv.2 um bone h.q.hL z0x1 d0x1 ez d1x1 bzero z0x0
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 11 ζ ez kwz h.q.hc h.q.hi uk h.pay.pos uv bone h.q.hL z0x1 d0x2 kz d1x2 bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 12 ζ ez kwz h.q.hc h.q.hi uk h.pay.pos uv bone h.q.hL z0x1 d0x2 kz d1x2 bzero z0x0
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d0x0 d1x0)
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 13 ζ ez kwz h.q.hc h.q.hi uk h.pay.pos uv bone h.q.hL z0x1 d0x2 kz d1x2 bzero z0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 14 ζ ez kwz h.q.hc h.q.hi uk h.pay.pos uv bone h.q.hL z0x1 d0x2 kz d1x2 bzero z0x0
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d0x0 d1x0)
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 d0x0)
    ·exact False.elim (WidePrice73.f3 fg73k2 2 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k7 15 ζ ez kwz h.q.hc h.q.hi uk h.pay.pos uv bone h.q.hL z0x1 d0x1 kz d1x1 bzero d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 8 ζ h.q.hi d1x0 ie h.q.hK h.q.hc h.q.hv.2 h.pay.pos bone h.q.hL z0x1 d0x1 uv jetCost bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 0 ζ z0x0 d1x0 h.q.he.1 h.so h.q.hv.1 h.q.hc h.b0 h.q.hi av h.pay.pos bone un h.q.hL z0x1 d0x1 jetCost bzero hg
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 9 ζ h.so d0x0 ie h.q.hi h.q.hv.2 h.q.hc h.b0 d1x0 h.pay.pos uv bone h.q.hL z0x1 d0x2 jetCost bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 1 ζ h.so z0x0 h.q.hv.1 h.q.he.1 h.q.hi h.q.hc h.b0 av d1x0 h.pay.pos bone un h.q.hL z0x1 d0x2 jetCost bzero hg
   ·exact False.elim (WidePrice73.f3 fg73k2 3 z0x0 d0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 4 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 5 z0x0 d0x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 10 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 ie d1x0 h.pay.pos uv bone h.q.hL z0x1 d0x2 jetCost bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 2 ζ h.so z0x0 h.q.hv.1 h.q.he.1 h.q.hi h.q.hc h.b0 av d1x0 h.pay.pos bone un h.q.hL z0x1 d0x2 jetCost bzero hg
   ·exact False.elim (WidePrice73.f3 fg73k2 6 z0x0 d0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 7 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 8 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 9 d0x1 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 11 ζ h.pay.pos h.so ie her gr h.b0 cm h.q.hi uv bone d0x1 z0x2 d0x2 h.q.hc jetCost bzero z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 3 ζ hw h.pay.floor ie h.q.he.2 her gr av cm h.q.hi uv bone h.q.hL z0x2 d0x1 jetCost bzero d0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 10 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 11 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 12 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 4 ζ hw h.pay.floor ie av h.q.he.2 her gr bone cm uv h.q.hi h.q.hL z0x2 d0x1 jetCost bzero z0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (WidePrice73.f3 fg73k2 13 d0x0 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 14 d0x1 z0x0)
   ·exact False.elim (WidePrice73.f3 fg73k2 15 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 5 ζ hw h.pay.floor ie av h.q.he.2 her gr uv cm h.q.hi bone h.q.hL z0x1 d0x1 jetCost bzero z0x0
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
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k12 0 ζ hk h.q.he.1 h.so h.q.hv.1 d2x0 h.q.hc h.b0 h.q.hi av h.pay.pos bone un d1x0 wax1 d0x1 d1x1 lmu bzero hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 6 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 ie h.pay.pos uv bone d1x0 wax1 d0x1 d1x1 lmu bzero hg
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k12 1 ζ hk h.q.he.1 h.so h.q.hv.1 d2x0 h.q.hc h.b0 h.q.hi av h.pay.pos bone un wax3 d1x0 hg d0x3 d1x3 bzero wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 7 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 ie h.pay.pos uv bone wax3 d1x0 hg d0x3 d1x3 bzero wax1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k12 2 ζ hk h.q.he.1 h.so h.q.hv.1 d1x0 h.q.hc h.b0 h.q.hi av h.pay.pos bone un hg d2x0 d0x3 d1x3 lmu bzero wax3
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 8 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 ie h.pay.pos uv bone hg d2x0 d0x3 d1x3 lmu bzero wax3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k12 3 ζ hk re h.so ie d2x0 g0x0 h.b0 h.q.hi av h.pay.pos ue bone d1x2 cm d0x2 rv lmu bzero wax2
    ·have d3x0:=d2x0
     have d4x0:=d2x0
     rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 12 ζ hk h.q.hs h.q.he.1 d5x0 g0x0 h.q.hr h.q.hi h.pay.pos d6x0 d1x2 cm d0x2 wax0 ur bzero wax2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 13 ζ hk h.q.hs h.q.he.1 d6x0 d5x0 g0x0 h.q.hi h.pay.pos bone un d1x2 cm d0x2 wax0 h.q.hr wax2
     ·have vr:=hv d5x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 14 ζ h.so hk g0x0 h.b0 h.q.hi ie h.pay.pos uv d5x4 d1x2 cm d0x2 wax0 rv d5x0 bzero wax2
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
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k14 0 ζ hk h.q.he.1 h.so h.q.hv.1 d0x0 av h.b0 h.q.hi cm h.pay.pos bone un y2 hL y lmu3 d2x0 y3 d1x0 bzero g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k14 1 ζ cm hk d2x0 re d0x0 h.so h.b0 bone ie h.q.hi un y h.pay.pos rv lmu3 y2 av y3 d1x0 bzero g0x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k14 2 ζ cm hk d1x0 re d0x0 h.so h.b0 bone ie h.q.hi un y2 h.pay.pos lmu3 rv y av y3 d2x0 bzero g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k14 3 ζ cm hk d1x0 ur d0x0 h.so h.b0 uk ie h.q.hi bone y2 h.pay.pos rv y d2x0 av y3 lmu3 bzero g0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k14 4 ζ cm hk d0x0 h.q.he.1 d1x0 h.so h.b0 h.q.hi h.q.hv.1 bone un h.pay.pos lmu2 y y2 d2x0 av y3 lmu3 bzero g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k14 5 ζ cm hk re d1x0 h.so h.b0 bone ie h.q.hi un y h.pay.pos rv lmu2 y2 av y3 d2x0 bzero g0x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f21 fg73k14 6 ζ cm hk re d2x0 h.so h.b0 bone ie h.q.hi un y2 h.pay.pos lmu rv y av y3 d1x0 bzero g0x0
     ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k13 0 ζ h.so hk h.q.hv.2 h.q.hi d0x0 ie h.b0 cm h.pay.pos uv bone y2 d3x0 y lmu3 d2x0 y3 d1x0 bzero g0x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exact False.elim (WidePrice73.f1 fg73k0 2 d4x0 g0x0)
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k13 1 ζ hk d3x0 h.q.he.1 d5x0 h.q.hs h.q.hr h.q.hi h.pay.pos d6x0 d4x1 y2 ur y d2x0 y3 d1x0 bzero g0x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k13 2 ζ hk d3x0 h.q.he.1 d6x0 d5x0 h.q.hs h.q.hi h.pay.pos bone un d4x1 y2 h.q.hr y d2x0 y3 d1x0 g0x0
        ·have vr:=hv d5x0
         exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k13 3 ζ h.so d3x0 hk h.b0 h.q.hi ie h.pay.pos uv d5x4 d4x1 y2 rv y d2x0 d5x0 y3 d1x0 bzero g0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k13 4 ζ h.so d3x0 h.q.hi d4x1 h.b0 ie h.pay.pos uv bone hk y2 rv y d2x0 ur y3 d1x0 bzero d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f20 fg73k13 5 ζ h.so d3x0 h.q.hi d4x1 h.b0 ie h.pay.pos uv bone hk y2 rv y d2x0 ur y3 d1x0 bzero d4x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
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
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (WidePrice73.f8 fg73k5 1 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k5 2 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 9 ζ hw av h.q.hv.1 bone ie h.so h.q.hc h.b0 h.q.ha hg high.eq h.pay.pos wax1 wax2 d0x2 d1x2 bzero wax0
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases step53 r (230) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f9 fg73k6 0 d4x0 high.eq h.q.he.2 h.q.hv.1 h.q.ha h.so h.b0 hg h.q.hv.2 wax0)
      ·exact False.elim (WidePrice73.f9 fg73k6 1 d4x0 high.eq h.so h.q.ha d3x0 h.b0 wax0 hg h.q.hv.1 ie)
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 15 ζ d6x0 h.pay.pos d5x0 d3x0 wax0 g0x0 h.b0 d4x0 h.so cm d2x0 h.q.hL wax1 d0x1 d1x1 bzero h.q.hi
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 16 ζ d6x0 h.q.he.1 wax0 h.pay.pos h.q.hi g0x0 h.b0 d4x0 d5x0 cm d2x0 h.q.hL wax1 d0x1 h.so d1x1 bzero
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 10 ζ h.q.hi h.so um d4x0 wax0 h.q.hc h.b0 h.pay.pos d5x2 hg high.eq d2x0 h.q.hL wax1 d0x1 h.q.he.1 d1x1 bzero
      ·rcases splitGap53 h.q.hp (by decide) (115) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f6 fg73k3 0 d5x0 wax0 h.q.he.2 d4x3 d4x1 hg high.eq)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 11 ζ d5x0 h.pay.floor wax0 uv d4x0 h.q.hi g0x0 cm high.eq d2x0 h.q.hL wax1 d0x1 d4x1 d1x1 bzero ie
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 12 ζ d2x0 high.eq bone h.so h.q.he.1 h.q.hi h.q.hc h.b0 h.pay.pos hg un h.q.hv.1 h.q.hL wax1 d0x1 d1x1 av wax0
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (102) with d3x0|d3x0
     ·rcases step53 r (204) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f8 fg73k5 3 h.b0 high.eq h.q.hv.1 h.q.ha d4x0 h.so hg h.q.hv.2 wax0)
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 13 ζ d4x0 h.pay.pos av d6x0 la h.q.hc h.b0 d5x0 d3x0 hg high.eq d2x0 wax1 wax3 d0x3 d1x3 bzero wax0
        ·exact False.elim (WidePrice73.f9 fg73k6 2 h.so d6x2 d3x0 h.b0 h.q.hv.1 h.q.hv.2 hg high.eq h.q.he.2 wax0)
       ·exact False.elim (WidePrice73.f6 fg73k3 1 h.q.he.2 d5x1 d3x0 d5x3 hg high.eq wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 14 ζ d3x0 high.eq h.pay.pos h.q.hc h.b0 av hg uv h.q.hi ie d2x0 wax1 wax3 d0x3 h.so d1x3 bzero wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 15 ζ h.b0 high.eq h.so h.q.he.1 h.q.hi h.q.hc d2x0 h.pay.pos hg bone un h.q.hv.1 wax1 wax3 d0x3 d1x3 av wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (89) with d3x0|d3x0
     ·rcases step53 k (165) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f8 fg73k5 4 high.eq h.q.hv.1 h.q.hv.2 h.q.ha h.so h.b0 hg d4x0 wax0)
      ·rcases step53 i (0) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f9 fg73k6 3 la h.b0 d5x0 h.q.he.2 high.eq h.q.ha hg d3x0 h.q.hv.1 wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 16 ζ h.pay.pos d5x0 ie high.eq h.q.hc d4x0 h.q.ha hg h.q.hv.2 av d2x0 h.q.hL wax2 d0x2 d1x2 bzero wax0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
        ·exact False.elim (WidePrice73.f2 fg73k1 0 d6x0 d5x0 d2x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 17 ζ high.eq h.q.he.1 h.pay.pos d3x0 h.q.hi g0x0 d5x0 cm d4x0 d2x0 h.q.hL wax2 d0x2 d6x0 d1x2 bzero wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 18 ζ d2x0 high.eq h.q.he.1 h.so h.q.hi h.q.hc h.b0 hg h.pay.pos d5x0 d6x1 h.q.hL wax2 d0x2 d4x0 d1x2 bzero wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 19 ζ h.pay.floor h.q.he.2 high.eq h.so h.q.hv.2 h.q.hc h.b0 d6x2 hg d5x0 d2x0 h.q.hL wax2 d0x2 h.q.hv.1 d1x2 bzero wax0
       ·rcases splitGap53 h.q.hp (by decide) (90) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 20 ζ h.b0 high.eq h.pay.pos d5x2 h.q.hi h.q.hc h.so d6x0 hg um d2x0 h.q.hL wax2 d0x2 d4x0 d1x2 bzero wax0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k9 17 ζ h.pay.pos h.q.he.1 h.so d4x0 g0x0 d6x0 um h.b0 h.q.hi d2x0 h.q.hL wax2 d0x2 cm d1x2 bzero wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 21 ζ cm high.eq d3x0 h.pay.pos ie g0x0 d4x1 h.q.hi uv d2x0 h.q.hL wax2 d0x2 d4x0 d1x2 bzero wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 22 ζ h.so h.q.hi bone h.q.he.1 high.eq h.q.hc h.b0 h.pay.pos hg d2x0 un h.q.hv.1 h.q.hL wax2 d0x2 d1x2 av wax0
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,_⟩:=jetCell
    rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 23 ζ d2x1 av h.q.hi high.w2 lm g0x0 ie cm high.eq bone wax1 wax2 d0x2 uv d1x2 d2x0 wax0
    ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
     ·rcases step53 r (170) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f7 fg73k4 0 h.q.hv.1 h.q.hv.2 d2x1 d4x0 lm hg high.eq h.q.ha)
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 p (798) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f9 fg73k6 4 d2x3 high.eq h.q.hv.2 h.q.hv.1 g0x0 d2x1 h.q.he.2 d6x0 d3x0 wax0)
        ·rcases step53 k (213) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 24 ζ high.eq d3x0 d7x0 h.q.hv.2 d4x0 g0x0 cm d6x0 d2x2 d2x0 ut wax1 wax2 d0x2 d1x2 bzero wax0
         ·rcases step53 p (834) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 25 ζ d2x3 d3x0 d8x0 av h.q.he.2 hg h.q.hc d7x0 high.eq d2x0 un wax1 wax2 d0x2 d1x2 bzero wax0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 26 ζ high.eq d3x0 av h.q.ha d2x2 g0x0 cm d8x0 d4x0 d2x0 d5x0 wax1 wax2 d0x2 d1x2 bzero wax0
       ·exact False.elim (WidePrice73.f7 fg73k4 1 high.eq d5x0 d5x1 high.w2 hg h.q.hv.2 d3x0 h.q.he.2)
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 27 ζ d2x3 high.eq d4x0 h.q.he.1 h.q.hi g0x0 d2x1 cm d2x0 ut wax1 wax2 d0x2 d3x0 d1x2 bzero wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 28 ζ d2x3 ie d4x0 high.eq g0x0 h.q.hi cm d3x0 uv d2x0 wax1 wax2 d0x2 d4x1 d1x2 bzero wax0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 k (213) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f8 fg73k5 5 lm d3x0 g0x0 h.q.he.2 d2x1 d4x0 high.eq wax0)
      ·rcases step53 p (834) with d5x0|d5x0
       ·rcases step53 a (0) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f9 fg73k6 5 d2x3 d4x0 high.eq d6x0 d2x2 g0x0 d3x0 h.q.he.2 wax0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 29 ζ d2x3 high.eq d6x0 cm g0x0 d4x0 h.q.he.2 d3x0 d2x0 ut wax1 wax2 d0x2 h.q.hi d1x2 bzero wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 30 ζ d4x0 hg d5x0 h.q.hi d2x2 h.q.hc av h.q.ha high.eq d2x0 d3x0 wax1 wax2 d0x2 d1x2 bzero wax0
     ·exact False.elim (WidePrice73.f6 fg73k3 2 h.q.hi d2x2 high.w2 h.q.he.2 d3x0 d3x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k10 31 ζ d2x3 h.q.hi h.q.he.1 high.eq lm g0x0 d2x1 cm d2x0 ut wax1 wax2 d0x2 ie d1x2 bzero wax0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 0 ζ d2x3 h.q.he.1 cm d2x1 high.eq g0x0 h.q.hi lm d2x0 ut wax1 wax2 d0x2 ie d1x2 bzero wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 1 ζ d2x1 av h.q.hi high.w2 ie g0x0 lm cm high.eq bone h.q.hL y7 d0x1 uv d1x1 d2x0 wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 2 ζ d2x3 high.eq h.q.hi d2x1 lm h.q.he.1 g0x0 cm d2x0 ut h.q.hL y7 d0x1 high.w2 d1x1 bzero wax0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 3 ζ d2x3 cm h.q.ha lm g0x0 h.q.hi d2x1 d3x0 d2x0 ut h.q.hL y7 d0x1 high.eq d1x1 bzero wax0
      ·exact False.elim (WidePrice73.f6 fg73k3 2 h.q.hi d2x2 high.w2 h.q.he.2 d3x0 d3x1)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 4 ζ d2x3 h.q.hi h.q.he.1 high.eq lm g0x0 d2x1 cm d2x0 ut h.q.hL y7 d0x1 ie d1x1 bzero wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 5 ζ d2x3 h.q.hi cm d2x1 h.q.he.1 g0x0 high.eq lm d2x0 ut h.q.hL y7 d0x1 ie d1x1 bzero wax0
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 6 ζ d2x1 av h.q.hi high.w2 ie g0x0 cm high.eq lm bone h.q.hL wax1 d0x1 uv d1x1 d2x0 ge8
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 7 ζ d2x3 high.eq d2x1 lm h.q.he.1 g0x0 cm h.q.hi high.w2 d2x0 ut h.q.hL wax1 d0x1 d1x1 bzero ge8
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 8 ζ d2x3 ie cm high.w5 h.q.hi g0x0 high.w2 ut uv d2x0 h.q.hL wax1 d0x1 high.eq d1x1 bzero ge8
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 9 ζ d2x3 lm h.q.he.1 high.eq d2x1 g0x0 h.q.hi cm d2x0 ut h.q.hL wax1 d0x1 ie d1x1 bzero ge8
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 10 ζ d2x3 h.q.hi cm d2x1 h.q.he.1 g0x0 high.eq lm d2x0 ut h.q.hL wax1 d0x1 ie d1x1 bzero ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 11 ζ av high.eq la g0x1 h.q.hi d0x0 h.b0 h.q.he.1 h.so h.pay.pos bone un h.q.hL y y2 y3 bzero g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 12 ζ h.so h.q.hi av g0x1 high.eq h.q.he.1 h.b0 h.pay.pos g0x0 h.q.hv.1 bone un d0x1 y y2 y3 bzero d0x0
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 13 ζ d1x1 g0x1 h.q.hi high.w2 lm av ie g0x0 high.eq bone h.q.hL y y2 uv y3 d1x0 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 14 ζ d1x3 h.q.he.1 h.q.hi g0x1 lm high.eq d1x1 g0x0 d1x0 ut h.q.hL y y2 high.w2 y3 bzero d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 15 ζ d1x3 g0x1 g0x0 high.w5 high.w2 h.q.hi ie ut uv d1x0 h.q.hL y y2 high.eq y3 bzero d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 16 ζ d1x3 h.q.hi g0x0 high.eq lm d1x1 h.q.he.1 g0x1 d1x0 ut h.q.hL y y2 ie y3 bzero d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 17 ζ d1x3 g0x1 h.q.hi d1x1 high.eq h.q.he.1 g0x0 lm d1x0 ut h.q.hL y y2 ie y3 bzero d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 18 ζ av g0x1 la d0x0 h.q.hi high.eq h.b0 h.q.he.1 h.so h.pay.pos bone un h.q.hL y y2 y3 bzero g0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 19 ζ h.pay.pos g0x1 h.q.hi av la high.eq high.w2 h.b0 h.q.he.1 g0x0 h.so bone d0x1 y y2 y3 bzero d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 20 ζ d0x0 g0x0 h.q.hi lm high.eq ie h.pay.floor cm high.w2 av bone h.q.hL y y2 uv y3 bzero
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 21 ζ av high.eq h.q.he.1 high.w2 g0x1 lm h.b0 h.q.hi h.so h.pay.pos bone un h.q.hL y y2 y3 bzero g0x0
